import Mathlib
import PEqualNP.Defs

open Finset
open scoped BigOperators

namespace PEqualNP.Outside.L_meta_119410

variable {V : Type} [Fintype V] [DecidableEq V]

def completeOn (N : V → Finset V) (s : Finset V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → b ∈ N a

def strong (N : V → Finset V) (k : ℕ) (u : V) : Finset V :=
  (N u).filter fun w => k - 2 ≤ ((N u) ∩ (N w)).card

def candidates (N : V → Finset V) (k : ℕ) : Finset V :=
  univ.filter fun u => k - 1 ≤ (strong N k u).card

def confirmed (N : V → Finset V) (k : ℕ) : Finset V :=
  (candidates N k).filter fun u => k - 1 ≤ ((N u) ∩ candidates N k).card

theorem storedClique {N : V → Finset V} {s : Finset V} {k : ℕ}
    (ks : s.card = k) (cl : completeOn N s) : k ≤ (confirmed N k).card := by
  classical
  have strongInside {a : V} (ha : a ∈ s) : s.erase a ⊆ strong N k a := by
    intro b hb
    obtain ⟨hba, hbs⟩ := Finset.mem_erase.mp hb
    apply Finset.mem_filter.mpr
    refine ⟨cl a ha b hbs hba.symm, ?_⟩
    have sub : (s.erase a).erase b ⊆ (N a) ∩ (N b) := by
      intro c hc
      obtain ⟨hcb, hca'⟩ := Finset.mem_erase.mp hc
      obtain ⟨hca, hcs⟩ := Finset.mem_erase.mp hca'
      exact Finset.mem_inter.mpr ⟨cl a ha c hcs hca.symm, cl b hbs c hcs hcb.symm⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, ks] at h
    omega
  have inc : s ⊆ candidates N k := by
    intro a ha
    apply Finset.mem_filter.mpr
    have h := Finset.card_le_card (strongInside ha)
    rw [Finset.card_erase_of_mem ha, ks] at h
    exact ⟨Finset.mem_univ _,h⟩
  have sub : s ⊆ confirmed N k := by
    intro a ha
    apply Finset.mem_filter.mpr
    have il : s.erase a ⊆ (N a) ∩ candidates N k := by
      intro b hb
      obtain ⟨hne,hbs⟩ := Finset.mem_erase.mp hb
      exact Finset.mem_inter.mpr ⟨cl a ha b hbs hne.symm,inc hbs⟩
    have h := Finset.card_le_card il
    rw [Finset.card_erase_of_mem ha,ks] at h
    exact ⟨inc ha,h⟩
  simpa [ks] using Finset.card_le_card sub

theorem exactDegreeClique {N : V → Finset V} (noLoop : ∀ a, a ∉ N a)
    (sym : ∀ a b, b ∈ N a → a ∈ N b) {k : ℕ} (hk : 3 ≤ k)
    {a : V} (ha : a ∈ candidates N k) (small : (N a).card < k) :
    ∃ s : Finset V, s.card = k ∧ completeOn N s := by
  classical
  have u : k - 1 ≤ (strong N k a).card := (Finset.mem_filter.mp ha).2
  have sub : strong N k a ⊆ N a := Finset.filter_subset _ _
  have bound := Finset.card_le_card sub
  have exactSize : (N a).card = k-1 := by omega
  have same : strong N k a = N a := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨insert a (N a),?_,?_⟩
  · rw [Finset.card_insert_of_notMem (noLoop a),exactSize]
    omega
  · intro p hp q hq hne
    obtain (rfl | hp) := Finset.mem_insert.mp hp
    · exact (Finset.mem_insert.mp hq).resolve_left hne.symm
    obtain (rfl | hq) := Finset.mem_insert.mp hq
    · exact sym _ _ hp
    have hp' : p ∈ strong N k a := same.symm ▸ hp
    have many := (Finset.mem_filter.mp hp').2
    have inside : (N a) ∩ (N p) ⊆ (N a).erase p := by
      intro b hb
      obtain ⟨hba,hbp⟩ := Finset.mem_inter.mp hb
      exact Finset.mem_erase.mpr ⟨fun h => noLoop p (h ▸ hbp),hba⟩
    have rev : (N a ∩ N p) = (N a).erase p :=
      Finset.eq_of_subset_of_card_le inside (by rw [Finset.card_erase_of_mem hp,exactSize]; omega)
    have hq' : q ∈ (N a).erase p := Finset.mem_erase.mpr ⟨hne.symm,hq⟩
    exact (Finset.mem_inter.mp (rev.symm ▸ hq')).2

theorem linearExcessSound {N : V → Finset V} (noLoop : ∀ a, a ∉ N a)
    (sym : ∀ a b, b ∈ N a → a ∈ N b) {k : ℕ} (hk : 3 ≤ k)
    (budget : ∑ v : V, (N v).card ≤ k*(k+1)) (yes : k ≤ (confirmed N k).card) :
    ∃ s : Finset V, s.card = k ∧ completeOn N s := by
  classical
  by_contra impossible
  let A := candidates N k
  have high (a : V) (ha : a ∈ A) : k ≤ (N a).card := by
    by_contra! short
    exact impossible (exactDegreeClique noLoop sym hk ha short)
  have confSub : confirmed N k ⊆ A := Finset.filter_subset _ _
  have lower : k ≤ A.card := yes.trans (Finset.card_le_card confSub)
  have sumLower : A.card*k ≤ ∑ a ∈ A, (N a).card := by
    simpa using (Finset.sum_le_sum (s:=A) (f:=fun _ => k) (g:=fun a => (N a).card) high)
  have sumBound (S : Finset V) : ∑ a ∈ S, (N a).card ≤ k*(k+1) :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans budget
  by_cases small : A.card ≤ k
  · have size : A.card = k := by omega
    have full : confirmed N k = A := Finset.eq_of_subset_of_card_le confSub (by omega)
    apply impossible
    refine ⟨A,size,?_⟩
    intro a ha b hb hne
    have qualified : a ∈ confirmed N k := full.symm ▸ ha
    have many : k-1 ≤ ((N a) ∩ A).card := (Finset.mem_filter.mp qualified).2
    have sub : (N a) ∩ A ⊆ A.erase a := by
      intro z hz
      obtain ⟨hn,hin⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_erase.mpr ⟨fun he => noLoop a (he ▸ hn),hin⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_erase_of_mem ha,size]; exact many)
    have hmem : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
    exact (Finset.mem_inter.mp (eq.symm ▸ hmem)).1
  · have minSum : k*(k+1) ≤ ∑ a ∈ A, (N a).card := by
      calc
        k*(k+1) = (k+1)*k := Nat.mul_comm _ _
        _ ≤ A.card*k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := sumLower
    have size : A.card = k+1 := by
      by_contra! ne
      have gt : k+2 ≤ A.card := by omega
      have p := Nat.mul_le_mul_right k gt
      have q := sumBound A
      nlinarith
    have inside (a : V) (ha : a ∈ A) : N a ⊆ A := by
      intro b hb
      by_contra hba
      have pos : 0 < (N b).card := Finset.card_pos.mpr ⟨a,sym a b hb⟩
      have total := sumBound (insert b A)
      rw [Finset.sum_insert hba] at total
      omega
    obtain ⟨T,tsub,tcard⟩ := Finset.exists_subset_card_eq lower
    apply impossible
    refine ⟨T,tcard,?_⟩
    intro a ha b hb hne
    have haA := tsub ha
    have sub : N a ⊆ A.erase a := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun he => noLoop a (he ▸ hz),inside a haA hz⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_erase_of_mem haA,size]
      simpa using high a haA)
    have hmem : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hne.symm,tsub hb⟩
    exact eq.symm ▸ hmem

end PEqualNP.Outside.L_meta_119410

open Finset
open scoped BigOperators
namespace PEqualNP.Outside.L_meta_119410

def tri (n : ℕ) := n*(n-1)/2

theorem triStep (n : ℕ) : tri (n+1) = tri n+n := by
  cases n with
  | zero => decide
  | succ a =>
    change (a+2)*(a+1)/2 = (a+1)*a/2+(a+1)
    have h : (a+2)*(a+1) = (a+1)*a+2*(a+1) := by ring
    rw [h]
    omega

theorem triMono : Monotone tri := by
  intro i j h
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [triStep]; omega

theorem rowBefore {a b d : ℕ} (h : a < b) (hd : b < d) :
    tri b+a < tri d := by
  have hh := triMono (show b+1 ≤ d by omega)
  rw [triStep] at hh
  omega

theorem decodeRow {a b c d : ℕ} (ab : a < b) (cd : c < d)
    (e : tri b+a = tri d+c) : a=c ∧ b=d := by
  have bd : b=d := by
    rcases lt_trichotomy b d with h | h | h
    · have := rowBefore ab h
      omega
    · exact h
    · have := rowBefore cd h
      omega
  subst d
  exact ⟨by omega,rfl⟩

def addr (a b : ℕ) := tri (max a b) + min a b

theorem addrAsc {a b : ℕ} (h : a<b) : addr a b = tri b+a := by
  simp [addr,max_eq_right h.le,min_eq_left h.le]

theorem addrDesc {a b : ℕ} (h : b<a) : addr a b = tri a+b := by
  simp [addr,max_eq_left h.le,min_eq_right h.le]

theorem addrBound {v a b : ℕ} (av : a<v) (bv : b<v) (hne : a≠b) : addr a b < tri v := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [addr, max_eq_right h.le,min_eq_left h.le] using rowBefore h bv
  · simpa [addr, max_eq_left h.le,min_eq_right h.le] using rowBefore h av

def edge {v : ℕ} (x : Fin (tri v) → Bool) (a b : Fin v) :=
  if a=b then false else (List.ofFn x).getD (addr a.val b.val) false

def nbr {v : ℕ} (x : Fin (tri v) → Bool) (a : Fin v) :=
  univ.filter (fun b => edge x a b = true)

theorem memNbr {v : ℕ} (x : Fin (tri v) → Bool) (a b : Fin v) :
    b ∈ nbr x a ↔ edge x a b = true := by simp [nbr]

theorem edgeSym {v : ℕ} (x : Fin (tri v) → Bool) (a b : Fin v) : edge x a b = edge x b a := by
  by_cases h : a=b
  · subst b
    rfl
  · have rev : b ≠ a := fun e => h e.symm
    simp only [edge,if_neg h,if_neg rev,addr,max_comm b.val a.val,min_comm b.val a.val]

theorem noLoop {v : ℕ} (x : Fin (tri v) → Bool) (a : Fin v) : a ∉ nbr x a := by simp [nbr,edge]

theorem getInput {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i<n) :
    (List.ofFn x).getD i false = x ⟨i,hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem nbNe {v : ℕ} {x : Fin (tri v) → Bool} {a b : Fin v} (h : b ∈ nbr x a) : a.val ≠ b.val :=
  fun eq => by
    have he : a=b := Fin.ext eq
    subst b
    exact noLoop x a h

theorem countPhysical {n : ℕ} (f : Fin n → Bool) :
    (List.ofFn f).count true = (univ.filter (fun i => f i=true)).card := by
  rw [List.count_eq_countP,List.countP_ofFn]
  simp

theorem handshake {v : ℕ} (x : Fin (tri v) → Bool) :
    ∑ a : Fin v, (nbr x a).card ≤ 2*((List.ofFn x).count true) := by
  classical
  let F := (univ.filter (fun i : Fin (tri v) => x i=true)).image Fin.val
  let E := (univ : Finset (Fin v)).sigma (nbr x)
  let tag (p : Σ _ : Fin v, Fin v) : ℕ × Bool :=
    (addr p.1.val p.2.val,decide (p.1.val<p.2.val))
  have maps : ∀ p ∈ E, tag p ∈ F ×ˢ (univ : Finset Bool) := by
    intro ⟨a,b⟩ hab
    have hn := (Finset.mem_sigma.mp hab).2
    have ne := nbNe hn
    have bound := addrBound a.isLt b.isLt ne
    have bit := (memNbr x a b).mp hn
    have ne' : a≠b := fun eq => ne (congrArg Fin.val eq)
    simp only [edge,if_neg ne',getInput _ _ bound] at bit
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_image.mpr ⟨⟨_,bound⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit⟩,rfl⟩,
      Finset.mem_univ _⟩
  have inj : Set.InjOn tag E := by
    intro ⟨a,b⟩ hp ⟨c,d⟩ hq h
    have ab : a.val ≠ b.val := nbNe (Finset.mem_sigma.mp hp).2
    have cd : c.val ≠ d.val := nbNe (Finset.mem_sigma.mp hq).2
    have eq : addr a.val b.val = addr c.val d.val := congrArg Prod.fst h
    have dir : decide (a.val < b.val) = decide (c.val < d.val) := congrArg Prod.snd h
    have both : a.val=c.val ∧ b.val=d.val := by
      by_cases up : a.val < b.val
      · have up' : c.val < d.val := by simpa [up] using dir.symm
        rw [addrAsc up,addrAsc up'] at eq
        exact decodeRow up up' eq
      · have down : b.val < a.val := by omega
        have lo : ¬ c.val < d.val := by simpa [up] using dir.symm
        have down' : d.val < c.val := by omega
        rw [addrDesc down,addrDesc down'] at eq
        exact (decodeRow down down' eq).symm
    obtain ⟨hac,hbd⟩ := both
    cases Fin.ext hac
    cases Fin.ext hbd
    rfl
  have bound := Finset.card_le_card_of_injOn tag maps inj
  change E.card ≤ (F ×ˢ (univ : Finset Bool)).card at bound
  rw [Finset.card_product] at bound
  have ec : E.card = ∑ a : Fin v,(nbr x a).card := Finset.card_sigma _ _
  have fc : F.card ≤ (List.ofFn x).count true := by
    rw [countPhysical]
    exact Finset.card_image_le
  rw [ec] at bound
  simp at bound
  omega

theorem promiseBudget {v k : ℕ} (x : Fin (tri v) → Bool) (hk : 3≤k)
    (band : (List.ofFn x).count true ≤ tri k+k) :
    ∑ a : Fin v,(nbr x a).card ≤ k*(k+1) := by
  apply (handshake x).trans
  have twice : 2*tri k ≤ k*(k-1) := by unfold tri; omega
  have e : (k-1)+1=k := by omega
  have t := congrArg (fun z : ℕ => k*z) e
  change k*((k-1)+1)=k*k at t
  nlinarith
end PEqualNP.Outside.L_meta_119410

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_119410.Net

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl step x := rfl

theorem step_length (w : List Bool) (g : Gate) :
    (step w g).length = w.length + 1 := by
  simp [step]

theorem foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, step_length, List.length_cons]
    omega

theorem getD_append_left {l1 l2 : List Bool} {i : ℕ} (hi : i < l1.length) :
    (l1 ++ l2).getD i false = l1.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem step_getD_lt (w : List Bool) (g : Gate) {i : ℕ} (hi : i < w.length) :
    (step w g).getD i false = w.getD i false :=
  getD_append_left hi

theorem step_getD_last (w : List Bool) (g : Gate) :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem foldl_getD_lt (gs : List Gate) (w : List Bool) {i : ℕ} (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (step w g).length := by rw [step_length]; omega
    rw [ih (step w g) hlt, step_getD_lt w g hi]

def GateOK (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

structure Stock where
  gates : List Gate
  legal : ∀ g ∈ gates, GateOK g

variable {X : Type}
def Stock.has (s : Stock) (w : X → List Bool) (n : ℕ) (f : X → Bool) : Prop :=
  ∃ i < n+s.gates.length, ∀ x, (s.gates.foldl step (w x)).getD i false = f x

structure Grows (w : X → List Bool) (n : ℕ) (s t : Stock) (cost : ℕ) : Prop where
  keep : ∀ f, s.has w n f → t.has w n f
  size : t.gates.length ≤ s.gates.length + cost

theorem unchanged (w : X → List Bool) (n : ℕ) (s : Stock) : Grows w n s s 0 :=
  ⟨fun _ h => h, by simp⟩

theorem compose {w : X → List Bool} {n a b : ℕ} {s t u : Stock}
    (h : Grows w n s t a) (g : Grows w n t u b) : Grows w n s u (a+b) :=
  ⟨fun f hf => g.keep f (h.keep f hf),by have := h.size; have := g.size; omega⟩

def add (s : Stock) (g : Gate) (hg : GateOK g) : Stock :=
  ⟨s.gates ++ [g],by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact s.legal _ h
    · have eq := List.mem_singleton.mp h
      exact eq.symm ▸ hg⟩

theorem emit (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n)
    (s : Stock) (g : Gate) (hg : GateOK g) :
    Grows w n s (add s g hg) 1 ∧ (add s g hg).has w n
      (fun x => g.op.eval (g.inputs.map fun i => (s.gates.foldl step (w x)).getD i false)) := by
  have length (x : X) : (s.gates.foldl step (w x)).length = n+s.gates.length := by
    rw [foldl_length,len]
  constructor
  · constructor
    · intro f ⟨i,hi,eval⟩
      refine ⟨i,by simp [add] <;> omega,?_⟩
      intro x
      simp only [add,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [step_getD_lt _ _ (by rw [length]; exact hi), eval]
    · simp [add]
  · refine ⟨n+s.gates.length,by simp [add] <;> omega,?_⟩
    intro x
    simp only [add,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [←length x,step_getD_last]

theorem binary (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n) (s : Stock)
    (f g : X → Bool) (hf : s.has w n f) (hg : s.has w n g) (both : Bool) :
    ∃ t, Grows w n s t 1 ∧ t.has w n (fun x => if both then f x && g x else f x || g x) := by
  obtain ⟨i,_,ei⟩ := hf
  obtain ⟨j,_,ej⟩ := hg
  cases both
  · let gate : Gate := ⟨.or,[i,j]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,calcGate⟩ := emit w n len s gate ok
    refine ⟨_,ext,?_⟩
    obtain ⟨o,ho,go⟩ := calcGate
    refine ⟨o,ho,?_⟩
    intro x
    rw [go]
    simp only [gate,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,
      List.all_cons,List.all_nil,id_eq,Bool.or_false,Bool.and_true,ei,ej]
    all_goals rfl
  · let gate : Gate := ⟨.and,[i,j]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,calcGate⟩ := emit w n len s gate ok
    refine ⟨_,ext,?_⟩
    obtain ⟨o,ho,go⟩ := calcGate
    refine ⟨o,ho,?_⟩
    intro x
    rw [go]
    simp only [gate,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,
      List.all_cons,List.all_nil,id_eq,Bool.or_false,Bool.and_true,ei,ej]
    all_goals rfl

theorem constant (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n) (s : Stock) (b : Bool) :
    ∃ t, Grows w n s t 1 ∧ t.has w n (fun _ => b) := by
  cases b
  · let gate : Gate := ⟨.or,[]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,h⟩ := emit w n len s gate ok
    exact ⟨_,ext,by simpa [gate,GateOp.eval] using h⟩
  · let gate : Gate := ⟨.and,[]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,h⟩ := emit w n len s gate ok
    exact ⟨_,ext,by simpa [gate,GateOp.eval] using h⟩

theorem gather {I : Type} {w : X → List Bool} {n : ℕ} {s : Stock} (L : List I) (f : I → X → Bool)
    (cost : ℕ) (make : ∀ t, (∀ h,s.has w n h → t.has w n h) → ∀ i ∈ L,
      ∃ u,Grows w n t u cost ∧ u.has w n (f i)) :
    ∃ t,Grows w n s t (L.length*cost) ∧ ∀ i ∈ L,t.has w n (f i) := by
  induction L with
  | nil => exact ⟨s,by simpa using unchanged w n s,by simp⟩
  | cons a rest ih =>
    obtain ⟨t,st,el⟩ := ih (fun t kt i hi => make t kt i (List.mem_cons_of_mem _ hi))
    obtain ⟨u,tu,ua⟩ := make t st.keep a (by simp)
    refine ⟨u,by simpa [Nat.add_mul] using compose st tu,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ua
    · exact tu.keep _ (el i hi)

def thresh (fs : List (X → Bool)) (k : ℕ) (x : X) : Bool :=
  decide (k ≤ (fs.map (fun f => f x)).count true)

theorem threshStep (fs : List (X → Bool)) (f : X → Bool) (j : ℕ) (x : X) :
    thresh (f::fs) (j+1) x = (thresh fs (j+1) x || (thresh fs j x && f x)) := by
  unfold thresh
  cases e : f x <;> simp [e,List.count_cons] <;> omega

theorem thresholds (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n)
    (s : Stock) (fs : List (X → Bool)) (K : ℕ)
    (off : s.has w n (fun _ => false)) (on_ : s.has w n (fun _ => true))
    (seen : ∀ f ∈ fs,s.has w n f) :
    ∃ t,Grows w n s t (fs.length*(K*2)) ∧ ∀ j ≤ K,t.has w n (thresh fs j) := by
  induction fs with
  | nil =>
    refine ⟨s,by simpa using unchanged w n s,?_⟩
    intro j _
    cases j with
    | zero =>
      rw [show (thresh ([] : List (X → Bool)) 0) = (fun _ => true) by funext x; simp [thresh]]
      exact on_
    | succ j =>
      rw [show (thresh ([] : List (X → Bool)) (j+1)) = (fun _ => false) by funext x; simp [thresh]]
      exact off
  | cons f fs ih =>
    obtain ⟨t,st,bank⟩ := ih (fun q hq => seen q (List.mem_cons_of_mem _ hq))
    have generate (u : Stock) (kept : ∀ h,t.has w n h → u.has w n h) (j : ℕ)
        (hj : j ∈ List.range K) : ∃ v, Grows w n u v 2 ∧ v.has w n (thresh (f::fs) (j+1)) := by
      have jlt := List.mem_range.mp hj
      obtain ⟨r,ur,ab⟩ := binary w n len u _ _ (kept _ (bank j (by omega)))
        (kept _ (st.keep _ (seen f (by simp)))) true
      obtain ⟨v,rv,answer⟩ := binary w n len r _ _ (ur.keep _ (kept _ (bank (j+1) (by omega)))) ab false
      refine ⟨v,compose ur rv,?_⟩
      rw [show thresh (f::fs) (j+1) = (fun x => thresh fs (j+1) x || (thresh fs j x && f x))
        from funext (threshStep fs f j)]
      exact answer
    obtain ⟨u,tu,next⟩ := gather (List.range K) (fun j => thresh (f::fs) (j+1)) 2 generate
    refine ⟨u,by simpa [Nat.add_mul] using compose st tu,?_⟩
    intro j hj
    cases j with
    | zero =>
      rw [show thresh (f::fs) 0 = (fun _ => true) by funext x; simp [thresh]]
      exact tu.keep _ (st.keep _ on_)
    | succ j => exact next j (List.mem_range.mpr (by omega))

end PEqualNP.Outside.L_meta_119410.Net
namespace PEqualNP.Outside.L_meta_119410.Net
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {X : Type}

def Can (w : X → List Bool) (n : ℕ) (f : X → Bool) (cost : ℕ) : Prop :=
  ∀ s : Stock, s.has w n (fun _ => false) → s.has w n (fun _ => true) →
    ∃ t, Grows w n s t cost ∧ t.has w n f

theorem canWeaken {w : X → List Bool} {n a b : ℕ} {f : X → Bool}
    (h : Can w n f a) (le : a ≤ b) : Can w n f b := by
  intro s no yes
  obtain ⟨t,st,good⟩ := h s no yes
  exact ⟨t,⟨st.keep, by have := st.size; omega⟩,good⟩

theorem canZero (w : X → List Bool) (n : ℕ) : Can w n (fun _ => false) 0 :=
  fun s no _ => ⟨s,unchanged w n s,no⟩

theorem canRaw (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n) (i : ℕ) (hi : i < n) :
    Can w n (fun x => (w x).getD i false) 0 := by
  intro s _ _
  refine ⟨s,unchanged w n s,i,by omega,?_⟩
  intro x
  exact foldl_getD_lt _ _ (by rw [len]; exact hi)

theorem canAnd (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n)
    {f g : X → Bool} {a b : ℕ} (fok : Can w n f a) (gok : Can w n g b) :
    Can w n (fun x => f x && g x) ((a+b)+1) := by
  intro s sf st
  obtain ⟨t,e,ft⟩ := fok s sf st
  obtain ⟨u,e',gu⟩ := gok t (e.keep _ sf) (e.keep _ st)
  obtain ⟨v,e'',out⟩ := binary w n len u _ _ (e'.keep _ ft) gu true
  exact ⟨v,compose (compose e e') e'',by simpa using out⟩

theorem cardOfFn {r : ℕ} (f : Fin r → Bool) :
    (List.ofFn f).count true = (Finset.univ.filter (fun i => f i = true)).card := by
  rw [List.count_eq_countP,List.countP_ofFn]
  simp

theorem canThreshold (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n)
    {r : ℕ} (f : Fin r → X → Bool) (cost j : ℕ) (h : ∀ i,Can w n (f i) cost) :
    Can w n (fun x => decide (j ≤ (Finset.univ.filter (fun i => f i x = true)).card))
      (r*cost+r*(j*2)) := by
  intro s sf st
  let L : List (Fin r) := List.ofFn id
  obtain ⟨t,ext,ok⟩ := gather (s:=s) L f cost (fun u ku i _ => h i u (ku _ sf) (ku _ st))
  obtain ⟨u,ext',ans⟩ := thresholds w n len t (L.map f) j (ext.keep _ sf) (ext.keep _ st) (by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    exact ok i hi)
  have good := ans j (le_refl _)
  have formula : thresh (L.map f) j = fun x =>
      decide (j ≤ (Finset.univ.filter fun i => f i x = true).card) := by
    funext x
    simp [thresh,L,List.map_ofFn,Function.comp_def,cardOfFn]
  exact ⟨u,by simpa [L] using compose ext ext',formula ▸ good⟩

theorem finish {n : ℕ} (f : (Fin n → Bool) → Bool) (cost : ℕ)
    (build : Can List.ofFn n f cost) : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ cost+2 ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  let s : Stock := ⟨[],by simp⟩
  have len : ∀ x : Fin n → Bool,(List.ofFn x).length = n := by simp
  obtain ⟨t,st,no⟩ := constant List.ofFn n len s false
  obtain ⟨u,tu,yes⟩ := constant List.ofFn n len t true
  obtain ⟨v,uv,good⟩ := build u (tu.keep _ no) yes
  obtain ⟨out,_,ans⟩ := good
  refine ⟨⟨v.gates,out⟩,v.legal,?_,?_⟩
  · have hs : s.gates.length = 0 := rfl
    change v.gates.length ≤ cost+2
    have := st.size
    have := tu.size
    have := uv.size
    omega
  · exact ans
end PEqualNP.Outside.L_meta_119410.Net
namespace PEqualNP.Outside.L_meta_119410
open Finset Net

abbrev Board (v : ℕ) := Fin (tri v) → Bool
def Paid {v : ℕ} (p : Board v → Prop) [DecidablePred p] (c : ℕ) : Prop :=
  Can List.ofFn (tri v) (fun x => decide (p x)) c

theorem paidAnd {v a b : ℕ} {p q : Board v → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Paid p a) (hq : Paid q b) : Paid (fun x => p x ∧ q x) (a+b+1) := by
  unfold Paid
  have eq : (fun x => decide (p x ∧ q x)) = (fun x => decide (p x) && decide (q x)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
  rw [eq]
  exact canAnd List.ofFn (tri v) (by simp) hp hq

def threshCost (v c : ℕ) := v*c+v*(v*2)

theorem paidCard {v : ℕ} (s : Board v → Finset (Fin v)) {j c : ℕ} (hj : j≤v)
    (h : ∀ i,Paid (fun x => i∈s x) c) : Paid (fun x => j≤(s x).card) (threshCost v c) := by
  let f (i : Fin v) (x : Board v) := decide (i ∈ s x)
  have built := canThreshold List.ofFn (tri v) (by simp) f c j h
  have eq (x : Board v) : (univ.filter fun i => f i x = true) = s x := by
    ext i
    simp [f]
  apply canWeaken (by simpa only [eq] using built)
  unfold threshCost
  gcongr

theorem paidNbr {v : ℕ} (a b : Fin v) : Paid (fun x : Board v => b ∈ nbr x a) 0 := by
  by_cases hab : a=b
  · subst b
    simpa [Paid,nbr,edge] using canZero (X:=Board v) List.ofFn (tri v)
  · have ne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    simpa [Paid,nbr,edge,hab] using
      canRaw (X:=Board v) List.ofFn (tri v) (by simp) _ (addrBound a.isLt b.isLt ne)

theorem paidStrong {v k : ℕ} (hk : k≤v) (a b : Fin v) :
    Paid (fun x : Board v => b ∈ strong (nbr x) k a) (0+threshCost v 1+1) := by
  have inner (i : Fin v) : Paid (fun x : Board v => i ∈ nbr x a ∩ nbr x b) 1 := by
    simpa only [Finset.mem_inter] using paidAnd (paidNbr a i) (paidNbr b i)
  have count := paidCard (fun x : Board v => nbr x a ∩ nbr x b) (j:=k-2) (by omega) inner
  simpa only [strong,Finset.mem_filter] using paidAnd (paidNbr a b) count

def coreCost (v : ℕ) := threshCost v (0+threshCost v 1+1)
theorem paidCandidate {v k : ℕ} (hk : k≤v) (a : Fin v) :
    Paid (fun x : Board v => a ∈ candidates (nbr x) k) (coreCost v) := by
  have h := paidCard (fun x : Board v => strong (nbr x) k a) (j:=k-1) (by omega) (paidStrong hk a)
  simpa [candidates,coreCost] using h

def confCost (v : ℕ) := coreCost v+threshCost v (0+coreCost v+1)+1
theorem paidConfirmed {v k : ℕ} (hk : k≤v) (a : Fin v) :
    Paid (fun x : Board v => a ∈ confirmed (nbr x) k) (confCost v) := by
  have inner (i : Fin v) : Paid (fun x : Board v => i ∈ nbr x a ∩ candidates (nbr x) k)
      (0+coreCost v+1) := by
    simpa only [Finset.mem_inter] using paidAnd (paidNbr a i) (paidCandidate hk i)
  have count := paidCard (fun x : Board v => nbr x a ∩ candidates (nbr x) k)
    (j:=k-1) (by omega) inner
  simpa only [confirmed,confCost,Finset.mem_filter] using paidAnd (paidCandidate hk a) count

theorem costBound (v : ℕ) : threshCost v (confCost v)+2 ≤ (v+2)^8 := by
  unfold confCost coreCost threshCost
  ring_nf
  omega

theorem translateClique {v : ℕ} (x : Board v) (S : Finset (Fin v)) :
    completeOn (nbr x) S ↔ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
      (List.ofFn x).getD (tri j.val+i.val) false = true := by
  have asc (i j : Fin v) (h : i.val < j.val) :
      j∈nbr x i ↔ (List.ofFn x).getD (tri j.val+i.val) false = true := by
    have ne : i≠j := fun e => (ne_of_lt h) (congrArg Fin.val e)
    simp [memNbr,edge,ne,addr,max_eq_right h.le,min_eq_left h.le]
  constructor
  · intro cl i hi j hj lt
    exact (asc i j lt).mp (cl i hi j hj (fun e => (ne_of_lt lt) (congrArg Fin.val e)))
  · intro cl i hi j hj ne
    have nv : i.val ≠ j.val := fun e => ne (Fin.ext e)
    rcases lt_or_gt_of_ne nv with lt | gt
    · exact (asc i j lt).mpr (cl i hi j hj lt)
    · have h := (asc j i gt).mpr (cl j hj i hi gt)
      exact (memNbr x i j).mpr ((edgeSym x i j).trans ((memNbr x j i).mp h))

end PEqualNP.Outside.L_meta_119410

open PEqualNP.Outside.L_meta_119410
theorem PEqualNP.Outside.L_meta_119410 : ∃ c : ℕ, ∀ v k : ℕ, 3 ≤ k → k ≤ v →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ (v + 2) ^ c ∧
    ∀ x : Fin (v * (v - 1) / 2) → Bool,
      k * (k - 1) / 2 ≤ (List.ofFn x).count true → (List.ofFn x).count true ≤ k * (k - 1) / 2 + k →
      (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  refine ⟨8,?_⟩
  intro v k hk kv
  obtain ⟨C,legal,area,eval⟩ := Net.finish _ _
    (paidCard (fun x : Board v => confirmed (nbr x) k) kv (paidConfirmed kv))
  refine ⟨C,legal,area.trans (costBound v),?_⟩
  intro x _ upper
  change C.eval (List.ofFn (n:=tri v) x) = true ↔ _
  rw [eval x]
  change decide (k ≤ (confirmed (nbr x) k).card) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro yes
    have sy (a b : Fin v) (h : b ∈ nbr x a) : a ∈ nbr x b :=
      (memNbr x b a).mpr ((edgeSym x b a).trans ((memNbr x a b).mp h))
    obtain ⟨S,sz,cl⟩ := linearExcessSound (noLoop x) sy hk (promiseBudget x hk upper) yes
    exact ⟨S,sz,(translateClique x S).mp cl⟩
  · rintro ⟨S,sz,cl⟩
    exact storedClique sz ((translateClique x S).mpr cl)
