import PEqualNP.Library.NotProfileComposition
import PEqualNP.MetaComplexity.Helpers.EdgeUpperMono
import PEqualNP.MetaComplexity.Helpers.OneNotRelabel
import PEqualNP.MetaComplexity.Helpers.LowMergeWires

namespace NotProfileGuard

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.EdgeUpperMono
open PEqualNP.MetaComplexity.OneNot NotProfileComposition

attribute [local instance] lineDegreeGateOpDecEq

abbrev Pin (n : ℕ) := Bool ⊕ Fin n

private def ref {n : ℕ} (m : ℕ) : Pin n → ℕ
  | .inl false => m
  | .inl true => m+1
  | .inr i => i

def pinValue {n : ℕ} (x : Fin n → Bool) (p : Pin n) := p.elim id x

private theorem noNot {C : Circuit} (hn : NotBracket.notCount C ≤ 0)
    (g : Gate) (hg : g ∈ C.gates) : g.op ≠ .not := by
  intro ng
  have ne : g ∈ C.gates.filter (fun j => decide (j.op = .not)) := by simp [hg,ng]
  have empty : (C.gates.filter (fun j => decide (j.op = .not))) = [] :=
    List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
  simp [empty] at ne

/-- Each copy can expose existing inputs and share its two constant wires.
Even an out-of-range original output has an ordinary false wire in the copy. -/
theorem project {n l s : ℕ} {D : Rule l} (fit : Budget D 0 s) (p : Fin l → Pin n) :
    Bld n (fun x => D (fun i => pinValue x (p i))) (s+2) := by
  obtain ⟨C,ok,hn,hs,ev⟩ := fit
  intro m hm
  let r (i : ℕ) := if h : i < l then ref m (p ⟨i,h⟩) else m+2+(i-l)
  let init : List Gate := [⟨.or,[]⟩,⟨.and,[]⟩]
  let copies := C.gates.map (on1_relabel r)
  let out := if C.output < l+C.gates.length then r C.output else m
  have room (i : Fin l) : ref m (p i) < m+2 := by
    cases hp : p i with
    | inl b => cases b <;> simp [ref]
    | inr j => simp only [ref]; have := j.isLt; omega
  refine ⟨init ++ copies,out,?_,?_,?_,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · simp [init] at h; rcases h with rfl | rfl <;> simp [Ok]
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      simpa [on1_relabel,Ok] using ok j hj
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · simp [init] at h; rcases h with rfl | rfl <;> decide
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact noNot hn j hj
  · change C.gates.length ≤ s at hs
    simp [init,copies]; omega
  · simp only [init,copies,List.length_append,List.length_map,List.length_cons,List.length_nil]
    dsimp only [out]
    split_ifs with h
    · dsimp only [r]; split_ifs with small
      · have := room ⟨_,small⟩; omega
      · omega
    · omega
  · intro w hw
    let x (i : Fin n) := w.getD i false
    let old := List.ofFn (fun i => pinValue x (p i))
    let v := w ++ [false,true]
    have hv : v.length = m+2 := by simp [v,hw]
    have ho : old.length = l := by simp [old]
    have initial : wiresFrom init w = v := by simp [init,v,on1_wiresFrom_cons,on1_wiresFrom_nil,GateOp.eval]
    have atPin (t : Pin n) : v.getD (ref m t) false = pinValue x t := by
      cases t with
      | inl b =>
        cases b <;> simp [ref,pinValue,v,←hw,List.getD_eq_getElem?_getD]
      | inr j =>
        exact List.getD_append w [false,true] _ _ (by rw [hw]; exact j.isLt.trans_le hm)
    have replay := on1_relabel_sim r C.gates v old
    have allread : ∀ i, (wiresFrom copies v).getD (r i) false = (wiresFrom C.gates old).getD i false := by
      apply replay
      · intro i hi
        rw [ho] at hi
        rw [show r i = ref m (p ⟨i,hi⟩) by simp [r,hi], atPin]
        exact (on1_getD_ofFn (fun j => pinValue x (p j)) i hi).symm
      · intro i hi
        rw [ho] at hi
        left; simpa [r,hi,hv] using room ⟨i,hi⟩
      · intro k _; simp [r,ho,hv]
      · intro i hi; rw [ho] at hi; simp only [hv,r,dif_neg (by omega : ¬ i<l)]; omega
    rw [wiresFrom_append,initial]
    dsimp only [out]
    split_ifs with hi
    · exact (allread _).trans (ev _)
    · have invalid : (wiresFrom C.gates old).length ≤ C.output := by rw [length_wiresFrom,ho]; omega
      rw [getD_wiresFrom _ v m (by omega)]
      have zero := atPin (.inl false)
      change v.getD m false = false at zero
      rw [zero,←ev]
      exact (List.getD_eq_default (wiresFrom C.gates old) false invalid).symm

theorem budgetOfBuilt {n s : ℕ} {f : Rule n} (h : Bld n f s) : Budget f 0 s := by
  obtain ⟨C,ok,pos,rep,sz⟩ := bld_circuit h
  refine ⟨C,ok,?_,sz,fun x => congrFun rep x⟩
  unfold NotBracket.notCount
  rw [List.filter_eq_nil_iff.mpr (by intro g hg; simp [pos g hg])]
  decide

private def sliced {n : ℕ} (b : Bool) (x a : Fin n → Bool) :=
  if b then x ⊔ a else x ⊓ a

private theorem sliceBuild {n s : ℕ} {D : Rule (n+1)} (fit : Budget D 0 s)
    (b z : Bool) (a : Fin n → Bool) :
    Bld n (fun x => D (Fin.cons z (sliced b x a))) (s+2) := by
  let raw (i : Fin n) : Pin n := if a i = b then .inl b else .inr i
  let p : Fin (n+1) → Pin n := Fin.cons (.inl z) raw
  apply bld_congr (project fit p)
  intro x; apply congrArg D
  funext i
  refine Fin.cases (by simp [p,pinValue]) (fun j => ?_) i
  simp only [p,Fin.cons_succ]
  cases b <;> cases ha : a j <;> cases hx : x j <;>
    simp [raw,ha,hx,pinValue,sliced,Pi.inf_apply,Pi.sup_apply]

private theorem baseBuild {n s : ℕ} {D : Rule (n+1)} (fit : Budget D 0 s) (z : Bool) :
    Bld n (fun x => D (Fin.cons z x)) (s+2) := by
  let p : Fin (n+1) → Pin n := Fin.cons (.inl z) (fun i => .inr i)
  apply bld_congr (project fit p)
  intro x; apply congrArg D; funext i
  exact Fin.cases (by simp [p,pinValue]) (fun j => by simp [p,pinValue]) i

private def bank {n : ℕ} (b : Bool) (A : List (Fin n → Bool))
    (base : Rule n) (term : (Fin n → Bool) → Rule n) : Rule n :=
  fun x => if b then base x && A.all (fun a => term a x)
           else base x || A.any (fun a => term a x)

private theorem bankBuild {n v : ℕ} (b : Bool) (base : Rule n)
    (term : (Fin n → Bool) → Rule n) (hb : Bld n base v) (ht : ∀ a, Bld n (term a) v)
    (A : List (Fin n → Bool)) :
    Bld n (bank b A base term) (v + A.length*(v+1)) := by
  induction A with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.add_zero]
    apply bld_congr hb
    intro x; cases b <;> simp [bank]
  | cons a A ih =>
    rw [List.length_cons, Nat.succ_mul]
    cases b with
    | false =>
      apply bld_mono (bld_congr (bld_or (ht a) ih) _) (by omega)
      intro x
      simp [bank,Bool.or_left_comm,Bool.or_comm,Bool.or_assoc]
    | true =>
      apply bld_mono (bld_congr (bld_and (ht a) ih) _) (by omega)
      intro x
      simp [bank,Bool.and_left_comm,Bool.and_comm,Bool.and_assoc]

private theorem eval_mono {n s : ℕ} {D : Rule n} (fit : Budget D 0 s) : Monotone D := by
  obtain ⟨C,ok,hn,_,ev⟩ := fit
  have mono : IsMonotoneCircuit C := by
    intro g hg
    rcases (ok g hg).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    exact (noNot hn g hg h).elim
  intro x y hxy
  rw [←ev,←ev]
  apply Bool.le_iff_imp.mpr
  apply LowMergeProof.wires_mono C mono _ _ (by simp) _ C.output
  intro j hj
  by_cases h : j < n
  · simpa [h] using Bool.le_iff_imp.mp (hxy ⟨j,h⟩) (by simpa [h] using hj)
  · simp [h] at hj

/-- A zero cover uses upper endpoints of zero faces. A one cover uses lower
endpoints of one faces. Either one suffices for a monotone realization. -/
theorem guardCover {n s : ℕ} (f g : Rule n) (D : Rule (n+1)) (b : Bool)
    (A : List (Fin n → Bool)) (hf : Monotone f) (hg : Monotone g) (fit : Budget D 0 s)
    (diag : ∀ x, f x = D (Fin.cons (!(g x)) x))
    (inside : ∀ a ∈ A, g a = b)
    (cover : ∀ x, g x = b → ∃ a ∈ A, if b then a ≤ x else x ≤ a) :
    Budget f 0 ((s+2) + A.length*(s+3)) := by
  let base : Rule n := fun x => D (Fin.cons b x)
  let term := fun a (x : Fin n → Bool) => D (Fin.cons (!b) (sliced b x a))
  have built := bankBuild b base term (baseBuild fit b) (sliceBuild fit b (!b)) A
  have hd := eval_mono fit
  have flag (x : Fin n → Bool) : D (Fin.cons false x) ≤ D (Fin.cons true x) := by
    apply hd
    intro i
    exact Fin.cases (by simp) (fun j => by simp) i
  have value (x : Fin n → Bool) : bank b A base term x = f x := by
    cases b with
    | false =>
      have lower (a) (ha : a ∈ A) : term a x ≤ f x := by
        have side : g (x ⊓ a) = false := by
          have := hg (show x ⊓ a ≤ a from inf_le_right)
          rw [inside a ha] at this; exact le_antisymm this (Bool.false_le _)
        simpa [term,sliced,diag (x ⊓ a),side] using hf (show x ⊓ a ≤ x from inf_le_left)
      have baseline : base x ≤ f x := by
        rw [diag]; cases g x <;> simp [base,flag]
      apply le_antisymm
      · apply Bool.le_iff_imp.mpr
        intro h
        simp only [bank,Bool.false_eq_true,ite_false,Bool.or_eq_true,List.any_eq_true] at h
        rcases h with h | ⟨a,ha,h⟩
        · exact Bool.le_iff_imp.mp baseline h
        · exact Bool.le_iff_imp.mp (lower a ha) h
      · apply Bool.le_iff_imp.mpr
        intro h
        simp only [bank,Bool.false_eq_true,ite_false,Bool.or_eq_true,List.any_eq_true]
        cases hx : g x with
        | false =>
          obtain ⟨a,ha,hxa⟩ := cover x hx
          exact Or.inr ⟨a,ha,by simpa [term,sliced,inf_eq_left.mpr hxa,diag x,hx] using h⟩
        | true => exact Or.inl (by simpa [base,diag x,hx] using h)
    | true =>
      have upper (a) (ha : a ∈ A) : f x ≤ term a x := by
        have side : g (x ⊔ a) = true := by
          have := hg (show a ≤ x ⊔ a from le_sup_right)
          rw [inside a ha] at this; exact le_antisymm (Bool.le_true _) this
        simpa [term,sliced,diag (x ⊔ a),side] using hf (show x ≤ x ⊔ a from le_sup_left)
      have baseline : f x ≤ base x := by
        rw [diag]; cases g x <;> simp [base,flag]
      apply le_antisymm
      · apply Bool.le_iff_imp.mpr
        intro h
        simp only [bank,ite_true,Bool.and_eq_true,List.all_eq_true] at h
        cases hx : g x with
        | true =>
          obtain ⟨a,ha,hax⟩ := cover x hx
          simpa [term,sliced,sup_eq_left.mpr hax,diag x,hx] using h.2 a ha
        | false => simpa [base,diag x,hx] using h.1
      · apply Bool.le_iff_imp.mpr
        intro h
        simpa only [bank,ite_true,Bool.and_eq_true,List.all_eq_true] using
          And.intro (Bool.le_iff_imp.mp baseline h) (fun a ha => Bool.le_iff_imp.mp (upper a ha) h)
  exact budgetOfBuilt (bld_congr built value)

end NotProfileGuard
