import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3393_aux

namespace RetainedNormalize3393

open Classical in
inductive Prog {α : Type} (start : Finset (α → Bool)) :
    Nat → Nat → Finset (α → Bool) → Prop where
  | base : Prog start 0 0 start
  | neg {b u S a} (h : Prog start b u S) (ha : a ∈ S) :
      Prog start b (u+1) (insert (fun x => !(a x)) S)
  | conj {b u S a d} (h : Prog start b u S) (ha : a ∈ S) (hd : d ∈ S) (ne : a ≠ d) :
      Prog start (b+1) u (insert (fun x => a x && d x) S)
  | disj {b u S a d} (h : Prog start b u S) (ha : a ∈ S) (hd : d ∈ S) (ne : a ≠ d) :
      Prog start (b+1) u (insert (fun x => a x || d x) S)

noncomputable def inputs (n : Nat) : Finset ((Fin n → Bool) → Bool) :=
  open Classical in Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => x i)

end RetainedNormalize3393

namespace RetainedInputs3393

abbrev Input (n : ℕ) := Fin n → Bool

def coord {n : ℕ} (i : Fin n) (x : Input n) : Bool := x i

theorem coord_injective (n : ℕ) : Function.Injective (@coord n) := by
  intro i j h
  have q := congrFun h (fun k => decide (k = i))
  exact (show j = i by simpa [coord] using q.symm).symm

noncomputable def start (n : ℕ) : Finset (Input n → Bool) :=
  Finset.univ.map ⟨coord, coord_injective n⟩

theorem start_image (n : ℕ) [DecidableEq (Input n → Bool)] :
    start n = (Finset.univ : Finset (Fin n)).image coord := by
  exact Finset.map_eq_image ..

theorem start_val (n : ℕ) : (start n).val =
    (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : Input n => x i) := rfl

theorem start_card (n : ℕ) : (start n).card = n := by
  simp [start]

theorem essential_full {n : ℕ} (f : Input n → Bool) (I : Finset (Input n → Bool))
    (sub : I ⊆ start n)
    (dep : ∀ x y, (∀ g ∈ I, g x = g y) → f x = f y)
    (essential : ∀ i : Fin n, ∃ x : Input n,
      f (Function.update x i false) ≠ f (Function.update x i true)) : I = start n := by
  classical
  refine Finset.Subset.antisymm sub ?_
  intro g hg
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hg
  change coord i ∈ I
  by_contra hi
  obtain ⟨x, hx⟩ := essential i
  apply hx
  apply dep
  intro a ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (sub ha)
  have hji : j ≠ i := by
    intro e
    subst j
    exact hi ha
  change Function.update x i false j = Function.update x i true j
  simp [Function.update_of_ne hji]

end RetainedInputs3393

namespace RetainedNormalize3393

open PEqualNP.CircuitLowerBounds Classical

private abbrev Known {α : Type} (S : Finset (α → Bool)) (a : α → Bool) :=
  a ∈ S ∨ ∃ v : Bool, a = fun _ => v

private theorem known_const {α : Type} (S : Finset (α → Bool)) (v : Bool) :
    Known S (fun _ => v) := Or.inr ⟨v,rfl⟩

private theorem Known.mono {α : Type} {S S' : Finset (α → Bool)} {a : α → Bool}
    (h : Known S a) (ss : S ⊆ S') : Known S' a := h.imp (fun ha => ss ha) id

private abbrev Ext {α : Type} (start S : Finset (α → Bool)) (b u p q : ℕ) (a : α → Bool) :=
  ∃ b' ≤ b+p, ∃ u' ≤ u+q, ∃ S', Prog start b' u' S' ∧ S ⊆ S' ∧ Known S' a

variable {α : Type} {start S : Finset (α → Bool)} {b u : ℕ}

private theorem skip (h : Prog start b u S) {p q : ℕ} {a : α → Bool} (ha : Known S a) :
    Ext start S b u p q a :=
  ⟨b,by omega,u,by omega,S,h,Finset.Subset.rfl,ha⟩

private theorem allowNeg (h : Prog start b u S) {a : α → Bool} (ha : Known S a) :
    Ext start S b u 0 1 (fun x => !(a x)) := by
  rcases ha with ha | ⟨v,rfl⟩
  · exact ⟨b,by omega,u+1,by omega,_,h.neg ha,Finset.subset_insert ..,
      Or.inl (Finset.mem_insert_self ..)⟩
  · exact skip h (known_const _ (!v))

private def bin (o : Bool) (a d : α → Bool) : α → Bool :=
  if o then fun x => a x || d x else fun x => a x && d x

private theorem allowBin (h : Prog start b u S) (o : Bool) {a d : α → Bool}
    (ha : Known S a) (hd : Known S d) : Ext start S b u 1 0 (bin o a d) := by
  rcases ha with ha | ⟨v,rfl⟩
  · rcases hd with hd | ⟨v,rfl⟩
    · by_cases had : a = d
      · subst d
        cases o <;> simpa [bin] using (skip (p:=1) (q:=0) h (Or.inl ha : Known S a))
      · cases o
        · exact ⟨b+1,by omega,u,by omega,_,h.conj ha hd had,Finset.subset_insert ..,
            Or.inl (Finset.mem_insert_self ..)⟩
        · exact ⟨b+1,by omega,u,by omega,_,h.disj ha hd had,Finset.subset_insert ..,
            Or.inl (Finset.mem_insert_self ..)⟩
    · cases o <;> cases v <;> simp [bin] <;> apply skip h <;>
        first | exact Or.inl ha | exact known_const _ _
  · cases o <;> cases v <;> simp [bin] <;> apply skip h <;>
      first | exact hd | exact known_const _ _

private abbrev zeroFun : α → Bool := fun _ => false

private def readGate (ws : List (α → Bool)) (g : Gate) : α → Bool :=
  fun x => g.op.eval (g.inputs.map fun i => (ws.getD i zeroFun) x)

private theorem readGate_eq (ws : List (α → Bool)) (g : Gate) :
    readGate ws g = (fun x => g.op.eval (g.inputs.map fun i => (ws.getD i zeroFun) x)) := rfl

private abbrev legalGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private theorem get_known {ws : List (α → Bool)} (well : ∀ a ∈ ws, Known S a) (i : ℕ) :
    Known S (ws.getD i zeroFun) := by
  rw [List.getD_eq_getElem?_getD]
  cases eq : ws[i]? with
  | none => exact known_const _ _
  | some a => exact well a (List.mem_of_getElem? eq)

private theorem gate_step (h : Prog start b u S) (ws : List (α → Bool))
    (well : ∀ a ∈ ws, Known S a) (g : Gate) (hg : legalGate g) :
    Ext start S b u (if g.op = .not then 0 else 1) (if g.op = .not then 1 else 0)
      (readGate ws g) := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨ops,sz⟩ := hg
  change op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) at ops
  change ins.length ≤ 2 at sz
  rcases ops with rfl | rfl | opEq
  · cases ins with
    | nil => exact skip h (known_const _ true)
    | cons i rest =>
      cases rest with
      | nil => simpa [readGate_eq,GateOp.eval] using (skip (p:=1) (q:=0) h (get_known well i))
      | cons j tail =>
        have : tail = [] := by simpa using sz
        subst tail
        simpa [bin,readGate_eq,GateOp.eval] using
          (allowBin h false (get_known well i) (get_known well j))
  · cases ins with
    | nil => exact skip h (known_const _ false)
    | cons i rest =>
      cases rest with
      | nil => simpa [readGate_eq,GateOp.eval] using (skip (p:=1) (q:=0) h (get_known well i))
      | cons j tail =>
        have : tail = [] := by simpa using sz
        subst tail
        simpa [bin,readGate_eq,GateOp.eval] using
          (allowBin h true (get_known well i) (get_known well j))
  · change op = .not at opEq
    subst op
    cases ins with
    | nil => exact skip h (known_const _ true)
    | cons i tail => simpa [readGate_eq,GateOp.eval] using (allowNeg h (get_known well i))

private def run (gs : List Gate) (ws : List (α → Bool)) :=
  gs.foldl (fun w g => w ++ [readGate w g]) ws

private theorem build (gs : List Gate) (hg : ∀ g ∈ gs, legalGate g) (ws : List (α → Bool))
    (well : ∀ a ∈ ws, Known S a) (h : Prog start b u S) :
    ∃ b' ≤ b+(gs.filter (fun g => g.op ≠ .not)).length,
    ∃ u' ≤ u+(gs.filter (fun g => g.op = .not)).length,
    ∃ S', Prog start b' u' S' ∧ ∀ a ∈ run gs ws, Known S' a := by
  induction gs generalizing b u S ws with
  | nil => exact ⟨b,by simp,u,by simp,S,h,well⟩
  | cons g gs ih =>
    obtain ⟨bc,bh,uc,uh,sc,hc,hsc,out⟩ := gate_step h ws well g (hg g (by simp))
    have extended : ∀ a ∈ ws ++ [readGate ws g], Known sc a := by
      intro a ha
      rcases List.mem_append.mp ha with hw | hw
      · exact (well a hw).mono hsc
      · obtain rfl := List.mem_singleton.mp hw
        exact out
    obtain ⟨bb,hb,uu,hu,ss,hs,hws⟩ :=
      ih (fun z hz => hg z (by simp [hz])) (ws ++ [readGate ws g]) extended hc
    refine ⟨bb,?_,uu,?_,ss,hs,hws⟩ <;> by_cases hnot : g.op = .not <;>
      simp [hnot] at * <;> omega

private theorem read_map (ws : List (α → Bool)) (x : α) (i : ℕ) :
    (ws.map (fun a => a x)).getD i false = (ws.getD i zeroFun) x := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? <;> rfl

private theorem run_map (gs : List Gate) (ws : List (α → Bool)) (x : α) :
    (run gs ws).map (fun a => a x) = gs.foldl (fun w (g : Gate) =>
      w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (ws.map (fun a => a x)) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (ws ++ [readGate ws g])).map _ = _
    rw [ih]
    simp only [List.foldl_cons,List.map_append,List.map_cons,List.map_nil,readGate,read_map]

theorem normalize {n : Nat} {f : (Fin n → Bool) → Bool}
    (C : Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (eval : ∀ x, C.eval (List.ofFn x) = f x)
    (nonconst : ¬ ∃ v : Bool, f = fun _ => v) :
    ∃ b ≤ (C.gates.filter (fun g => g.op ≠ .not)).length,
    ∃ u ≤ (C.gates.filter (fun g => g.op = .not)).length,
    ∃ S, Prog (inputs n) b u S ∧ f ∈ S := by
  let ws := List.ofFn fun (i : Fin n) (x : Fin n → Bool) => x i
  have known : ∀ a ∈ ws, Known (inputs n) a := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨b,hb,u,hu,S,hp,how⟩ := build C.gates hf ws known (.base (start:=inputs n))
  refine ⟨b,by simpa using hb,u,by simpa using hu,S,hp,?_⟩
  have eq : (run C.gates ws).getD C.output zeroFun = f := by
    funext x
    rw [← read_map,run_map,← eval x]
    simp [Circuit.eval,Circuit.wires,ws,List.map_ofFn,Function.comp_def]
  have out := get_known how C.output
  rw [eq] at out
  exact out.resolve_right nonconst

end RetainedNormalize3393

namespace RetainedSchedule3393

open RetainedNormalize3393

abbrev Fn (α : Type) := α → Bool

def keep (k : Bool) (a : β) : Multiset β := if k then {a} else 0
def cost (k : Bool) : ℕ := if k then 1 else 0

def pair (o : Bool) (a d : Fn α) : Fn α :=
  fun x => if o then a x || d x else a x && d x

inductive Run {α : Type} (I : Multiset (Fn α)) :
    ℕ → ℕ → ℕ → Multiset (Fn α) → Prop where
  | base : Run I 0 0 0 I
  | neg {i j r s a} (k : Bool) (h : Run I i j r (s+{a})) :
      Run I i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)})
  | bin {i j r s a d} (k l o : Bool) (h : Run I i j r (s+{a,d})) :
      Run I (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{pair o a d})

theorem keep_card (k : Bool) (a : β) : (keep k a).card = cost k := by
  cases k <;> simp [keep, cost]

theorem count {I : Multiset (Fn α)} {i j r S} (h : Run I i j r S) :
    S.card + i = I.card + r := by
  induction h with
  | base => simp
  | neg k _ ih => simp [keep_card] at ih ⊢; omega
  | bin k l o _ ih => simp [keep_card] at ih ⊢; omega

theorem liftRun {I : Multiset (Fn α)} {b u r S} (h : Run I b u r S)
    (R : ℕ → ℕ → ℕ → Multiset (Fn α) → Prop)
    (base : R 0 0 0 I)
    (neg : ∀ i j r s a k, R i j r (s+{a}) →
      R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)}))
    (bin : ∀ i j r s a d k l, R i j r (s+{a,d}) →
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x})) :
    R b u r S := by
  induction h with
  | base => exact base
  | neg k _ ih => exact neg _ _ _ _ _ k ih
  | bin k l o _ ih =>
    cases o
    · exact (bin _ _ _ _ _ _ k l ih).1
    · exact (bin _ _ _ _ _ _ k l ih).2

def Agree (S : Finset (Fn α)) (x y : α) : Prop := ∀ a ∈ S, a x = a y

def Alloc (start : Finset (Fn α)) (b u : ℕ) (K : Finset (Fn α)) : Prop :=
  ∃ I ⊆ start, (∀ x y, Agree I x y → Agree K x y) ∧
  ∃ i ≤ b, ∃ j ≤ u, ∃ r, Run I.val i j r K.val

private theorem bound {start K : Finset (Fn α)} {b u b' u'}
    (h : Alloc start b u K) (hb : b ≤ b') (hu : u ≤ u') : Alloc start b' u' K := by
  obtain ⟨I,hi,ha,i,hle,j,hje,r,h⟩ := h
  exact ⟨I,hi,ha,i,hle.trans hb,j,hje.trans hu,r,h⟩

private theorem insv {X : Finset β} {a : β} [DecidableEq β] (h : a ∉ X) :
    (insert a X).val = X.val + {a} := by
  rw [Finset.insert_val_of_notMem h, add_comm, Multiset.singleton_add]

private theorem decomp (X : Finset β) (a : β) [DecidableEq β] :
    (insert a X).val = (X.erase a).val + {a} ∧
    X.val = (X.erase a).val + keep (decide (a ∈ X)) a := by
  by_cases h : a ∈ X
  · have h₁ := insv (X:=X.erase a) (a:=a) (Finset.notMem_erase a X)
    rw [Finset.insert_erase h] at h₁
    simpa [h,keep] using And.intro h₁ h₁
  · simpa [h,keep,Finset.erase_eq_of_notMem h] using
      And.intro (insv h) (Eq.refl X.val)

open Classical in
private theorem erase_sub {K S : Finset β} {t : β} (h : K ⊆ insert t S) :
    K.erase t ⊆ S := by
  intro x hx
  obtain ⟨hn,hK⟩ := Finset.mem_erase.mp hx
  exact (Finset.mem_insert.mp (h hK)).resolve_left hn

open Classical in
private theorem unary {start S : Finset (Fn α)} {b u} {a : Fn α}
    (ha : a ∈ S) (ih : ∀ Q ⊆ S, Alloc start b u Q)
    (K : Finset (Fn α)) (hK : K ⊆ insert (fun x => !(a x)) S) :
    Alloc start b (u+1) K := by
  let t : Fn α := fun x => !(a x)
  by_cases ht : t ∈ K
  · let D := K.erase t
    let Q := insert a D
    have hD : D ⊆ S := erase_sub hK
    have hQ : Q ⊆ S := Finset.insert_subset ha hD
    obtain ⟨I,hi,hdep,i,hbi,j,huj,r,hr⟩ := ih Q hQ
    have hd := decomp D a
    have he : K.val = D.val + {t} := by
      simpa [D, Finset.insert_erase ht] using insv (Finset.notMem_erase t K)
    refine ⟨I,hi,?_,i,hbi,j+1,by omega,r+cost (decide (a∈D)),?_⟩
    · intro x y hxy z hz
      have q := hdep x y hxy
      by_cases hzt : z = t
      · subst z
        exact congrArg Bool.not (q a (Finset.mem_insert_self ..))
      · exact q z (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzt,hz⟩))
    · rw [he,hd.2]
      apply Run.neg
      rw [← hd.1]
      exact hr
  · apply bound (ih K ?_) (by omega) (by omega)
    intro z hz
    exact (Finset.mem_insert.mp (hK hz)).resolve_left (fun e => ht (by simpa only [← show z = t from e] using hz))

open Classical in
private theorem binary {start S : Finset (Fn α)} {b u} {a d : Fn α}
    (ha : a ∈ S) (hd : d ∈ S) (hne : a ≠ d) (o : Bool)
    (ih : ∀ Q ⊆ S, Alloc start b u Q)
    (K : Finset (Fn α)) (hK : K ⊆ insert (pair o a d) S) :
    Alloc start (b+1) u K := by
  let t := pair o a d
  by_cases ht : t ∈ K
  · let D := K.erase t
    let Q := insert a (insert d D)
    have hD : D ⊆ S := erase_sub hK
    obtain ⟨I,hi,hdep,i,hbi,j,huj,r,hr⟩ :=
      ih Q (Finset.insert_subset ha (Finset.insert_subset hd hD))
    have he : K.val = D.val + {t} := by
      simpa [D, Finset.insert_erase ht] using insv (Finset.notMem_erase t K)
    let X := D.erase a
    let Z := X.erase d
    have ea := decomp D a
    have ed := decomp X d
    have eqa : Q.val = Z.val + {a,d} := by
      have h1 := (decomp (insert d D) a).1
      rw [Finset.erase_insert_of_ne hne.symm] at h1
      change Q.val = (X.erase d).val + {a,d}
      rw [h1, ed.1]
      simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, add_comm, add_left_comm]
    have eqd : D.val = Z.val + keep (decide (a∈D)) a + keep (decide (d∈X)) d := by
      rw [ea.2,ed.2]
      ac_rfl
    refine ⟨I,hi,?_,i+1,by omega,j,huj,r+cost (decide (a∈D))+cost (decide (d∈X)),?_⟩
    · intro x y hxy z hz
      have q := hdep x y hxy
      by_cases hzt : z = t
      · subst z
        change (if o then a x || d x else a x && d x) =
          (if o then a y || d y else a y && d y)
        rw [q a (Finset.mem_insert_self ..),q d (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))]
      · exact q z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzt,hz⟩)))
    · rw [he,eqd]
      apply Run.bin
      rw [←eqa]
      exact hr
  · apply bound (ih K ?_) (by omega) (by omega)
    intro z hz
    exact (Finset.mem_insert.mp (hK hz)).resolve_left (fun e => ht (by simpa only [← show z = t from e] using hz))

theorem schedule {start S : Finset (Fn α)} {b u} (p : Prog start b u S) :
    ∀ K ⊆ S, Alloc start b u K := by
  induction p with
  | base =>
    intro K hK
    exact ⟨K,hK,fun _ _ h => h,0,le_rfl,0,le_rfl,0,Run.base⟩
  | neg h ha ih => exact unary ha ih
  | conj h ha hd ne ih => exact binary ha hd ne false ih
  | disj h ha hd ne ih => exact binary ha hd ne true ih

end RetainedSchedule3393

namespace RetainedBuild3393

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped Classical

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Sig (n : ℕ) := Word n → Bool
abbrev initial (n : ℕ) : Multiset (Sig n) :=
  (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : Word n => x i)
abbrev keep {n} (k : Bool) (a : Sig n) : Multiset (Sig n) := if k then {a} else 0
abbrev cost (k : Bool) : ℕ := if k then 1 else 0

abbrev Reaches (n b u : ℕ) (f : Sig n) : Prop :=
  ∀ R : ℕ → ℕ → ℕ → Multiset (Sig n) → Prop, R 0 0 0 (initial n) →
    (∀ i j r s (a : Sig n) k, R i j r (s+{a}) →
      R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)})) →
    (∀ i j r s (a d : Sig n) k l, R i j r (s+{a,d}) →
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x})) →
    R b u (b+1-n) {f}

private abbrev wires (gs : List Gate) (x : List Bool) := (Circuit.mk gs 0).wires x

private theorem wire_length (gs : List Gate) (x : List Bool) :
    (wires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wires, Circuit.wires]
  | cons g gs ih =>
    change (wires gs (x ++ [g.op.eval (g.inputs.map fun t => x.getD t false)])).length = _
    rw [ih]
    simp
    omega

private abbrev Has {n : ℕ} (gs : List Gate) (a : Sig n) : Prop :=
  ∃ t, t < n+gs.length ∧ ∀ x, (wires gs (List.ofFn x)).getD t false = a x

private abbrev St (n b u _ : ℕ) (s : Multiset (Sig n)) : Prop :=
  ∃ gs : List Gate, FanInTwo ⟨gs,0⟩ ∧
    (gs.filter (fun g => g.op ≠ GateOp.not)).length ≤ b ∧
    (gs.filter (fun g => g.op = GateOp.not)).length ≤ u ∧
    ∀ a ∈ s, Has gs a

private theorem emit {n b u r : ℕ} {s : Multiset (Sig n)} {gs : List Gate}
    (fan : FanInTwo ⟨gs,0⟩)
    (hb : (gs.filter (fun g => g.op ≠ GateOp.not)).length ≤ b)
    (hu : (gs.filter (fun g => g.op = GateOp.not)).length ≤ u)
    (g : Gate) (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (old : ∀ a ∈ s, Has gs a) (res : Sig n)
    (hr : ∀ x, g.op.eval (g.inputs.map (fun t => (wires gs (List.ofFn x)).getD t false)) = res x) :
    St n (b + (if g.op = GateOp.not then 0 else 1))
      (u + (if g.op = GateOp.not then 1 else 0)) r (s+{res}) := by
  let next := gs ++ [g]
  have run (x : Word n) : wires next (List.ofFn x) = wires gs (List.ofFn x) ++ [res x] := by
    simp [next, wires, Circuit.wires, List.foldl_append] at hr ⊢
    exact hr x
  have len (x : Word n) : (wires gs (List.ofFn x)).length = n + gs.length := by simp [wire_length]
  refine ⟨next, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact fan v hv
    · exact List.mem_singleton.mp hv ▸ legal
  · by_cases h : g.op = GateOp.not <;> simp [next,List.filter_append,h] <;> omega
  · by_cases h : g.op = GateOp.not <;> simp [next,List.filter_append,h] <;> omega
  · intro a ha
    rcases Multiset.mem_add.mp ha with hs | hs
    · obtain ⟨t,ht,read⟩ := old a hs
      refine ⟨t, by simp [next]; omega, fun x => ?_⟩
      rw [run, List.getD_append _ _ _ _ ((len x).symm ▸ ht), read]
    · have eq : a = res := Multiset.mem_singleton.mp hs
      subst a
      refine ⟨n+gs.length, by simp [next], fun x => ?_⟩
      rw [run, ← len x]
      simp

theorem to_circuit {n b u : ℕ} (f : Sig n) (reach : Reaches n b u f) :
    ∃ C : Circuit, FanInTwo C ∧
      (C.gates.filter (fun g => g.op ≠ GateOp.not)).length ≤ b ∧
      (C.gates.filter (fun g => g.op = GateOp.not)).length ≤ u ∧
      ∀ x : Word n, C.eval (List.ofFn x) = f x := by
  have init : St n 0 0 0 (initial n) := by
    refine ⟨[], by simp [FanInTwo], by simp, by simp, ?_⟩
    intro a ha
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    refine ⟨i.val, by simp, fun x => ?_⟩
    change (List.ofFn x).getD i.val false = x i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  have neg : ∀ i j r s (a : Sig n) k, St n i j r (s+{a}) →
      St n i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)}) := by
    rintro i j r s a k ⟨gs,fan,hb,hu,known⟩
    obtain ⟨v,_,read⟩ := known a (by simp)
    have prior (t : Sig n) (ht : t ∈ s+keep k a) : Has gs t := by
      apply known
      cases k <;> simp [keep] at ht ⊢ <;> tauto
    simpa using emit (r := r+cost k) fan hb hu ⟨.not,[v]⟩ (by simp)
      prior (fun x => !(a x)) (by intro x; exact congrArg Bool.not (read x))
  have binary : ∀ i j r s (a d : Sig n) k l, St n i j r (s+{a,d}) →
      St n (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
      St n (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x}) := by
    rintro i j r s a d k l ⟨gs,fan,hb,hu,known⟩
    obtain ⟨v,_,readA⟩ := known a (by simp)
    obtain ⟨z,_,readD⟩ := known d (by simp)
    have prior (t : Sig n) (ht : t ∈ s+keep k a+keep l d) : Has gs t := by
      apply known
      cases k <;> cases l <;> simp [keep] at ht ⊢ <;> tauto
    constructor
    · simpa using emit (r := r+cost k+cost l) fan hb hu ⟨.and,[v,z]⟩ (by simp)
        prior (fun x => a x && d x) (by
          intro x
          simpa [GateOp.eval, List.getD_eq_getElem?_getD] using congrArg₂ Bool.and (readA x) (readD x))
    · simpa using emit (r := r+cost k+cost l) fan hb hu ⟨.or,[v,z]⟩ (by simp)
        prior (fun x => a x || d x) (by
          intro x
          simpa [GateOp.eval, List.getD_eq_getElem?_getD] using congrArg₂ Bool.or (readA x) (readD x))
  obtain ⟨gs,fan,hb,hu,known⟩ := reach (St n) init neg binary
  obtain ⟨idx,_,read⟩ := known f (by simp)
  exact ⟨⟨gs,idx⟩, fan, hb, hu, read⟩

theorem to_circuit_posted {n b u : ℕ} (f : (Fin n → Bool) → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let W := Fin n → Bool
    let T := W → Bool
    let start : Multiset T := (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : W => x i)
    let keepP := fun (k : Bool) (a : T) => if k then ({a} : Multiset T) else 0
    let costP := fun (k : Bool) => if k then (1 : Nat) else 0
    let reaches := fun (v w : Nat) (t : T) =>
      ∀ R : Nat → Nat → Nat → Multiset T → Prop, R 0 0 0 start →
        (∀ i j r (s : Multiset T) (a : T) (k : Bool), R i j r (s+{a}) →
          R i (j+1) (r+costP k) (s+keepP k a+{fun x => !(a x)})) →
        (∀ i j r (s : Multiset T) (a d : T) (k l : Bool), R i j r (s+{a,d}) →
          R (i+1) j (r+costP k+costP l) (s+keepP k a+keepP l d+{fun x => a x && d x}) ∧
          R (i+1) j (r+costP k+costP l) (s+keepP k a+keepP l d+{fun x => a x || d x})) →
        R v w (v+1-n) {t}
    reaches b u f → ∃ C : Circuit, FanInTwo C ∧
      (C.gates.filter (fun g => g.op ≠ GateOp.not)).length ≤ b ∧
      (C.gates.filter (fun g => g.op = GateOp.not)).length ≤ u ∧ ∀ x : W, C.eval (List.ofFn x) = f x := by
  dsimp only
  intro posted
  have h : Reaches n b u f := by
    intro R init neg bin
    apply posted R init
    · intro i j r s a k prev
      have step := neg i j r s a k prev
      cases k <;> simpa [keep,cost] using step
    · intro i j r s a d k l prev
      have step := bin i j r s a d k l prev
      cases k <;> cases l <;> simpa [keep,cost] using step
  obtain ⟨C,fan,cb,cu,he⟩ := to_circuit f h
  refine ⟨C,fan,?_,?_,he⟩
  · convert! cb using 1
    congr!
  · exact cu

end RetainedBuild3393

namespace RetainedBridge3393

theorem main : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let W := Fin n → Bool
  let T := W → Bool
  let start : Multiset T := (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : W => x i)
  let keep := fun (k : Bool) (a : T) => if k then ({a} : Multiset T) else 0
  let cost := fun (k : Bool) => if k then (1 : Nat) else 0
  let reaches := fun (b u : Nat) (f : T) =>
    ∀ R : Nat → Nat → Nat → Multiset T → Prop,
      R 0 0 0 start →
      (∀ i j r (s : Multiset T) (a : T) (k : Bool), R i j r (s+{a}) →
        R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)})) →
      (∀ i j r (s : Multiset T) (a d : T) (k l : Bool), R i j r (s+{a,d}) →
        R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
        R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x})) →
      R b u (b+1-n) {f}
  ∀ (B U : Nat) (f : T),
    (∀ i : Fin n, ∃ x : W, f (Function.update x i false) ≠ f (Function.update x i true)) →
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      (C.gates.filter (fun g => g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ B ∧
      (C.gates.filter (fun g => g.op = PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ U ∧
      ∀ x : W, C.eval (List.ofFn x) = f x) ↔
      ∃ b ≤ B, ∃ u ≤ U, reaches b u f) := by
  classical
  intro n hn
  dsimp only
  intro B U f essential
  constructor
  · rintro ⟨C, legal, hb, hu, eval⟩
    have nonconst : ¬ ∃ v : Bool, f = fun _ => v := by
      rintro ⟨v, hv⟩
      obtain ⟨x, hx⟩ := essential ⟨0, hn⟩
      exact hx (by rw [hv])
    obtain ⟨b, hb', u, hu', S, prog, hf⟩ :=
      RetainedNormalize3393.normalize C legal eval nonconst
    have inputsEq : RetainedNormalize3393.inputs n = RetainedInputs3393.start n :=
      (RetainedInputs3393.start_image n).symm
    rw [inputsEq] at prog
    obtain ⟨I, hI, dep, i, hi, j, hj, r, run⟩ :=
      RetainedSchedule3393.schedule prog {f} (Finset.singleton_subset_iff.mpr hf)
    have essential' : ∀ i : Fin n, ∃ x : Fin n → Bool,
        f (Function.update x i false) ≠ f (Function.update x i true) := by
      intro i
      obtain ⟨x, hx⟩ := essential i
      refine ⟨x, ?_⟩
      convert hx using 1 <;> congr!
    have initial := RetainedInputs3393.essential_full f I hI
      (fun x y hxy => dep x y hxy f (Finset.mem_singleton_self f)) essential'
    rw [initial] at run
    have ledger := RetainedSchedule3393.count run
    simp only [Finset.card_val, Finset.card_singleton, RetainedInputs3393.start_card] at ledger
    have used : r = i+1-n := by omega
    subst r
    refine ⟨i, hi.trans (hb'.trans ?_), j, hj.trans (hu'.trans ?_), ?_⟩
    · convert hb using 1
      congr!
    · exact hu
    intro R base neg binary
    apply RetainedSchedule3393.liftRun run R base
    · intro ii jj rr s a k prior
      specialize neg ii jj rr s a k prior
      cases k <;> simpa [RetainedSchedule3393.cost, RetainedSchedule3393.keep] using neg
    · intro ii jj rr s a d k l prior
      specialize binary ii jj rr s a d k l prior
      cases k <;> cases l <;> simpa [RetainedSchedule3393.cost, RetainedSchedule3393.keep] using binary
  · rintro ⟨b, hb, u, hu, run⟩
    obtain ⟨C, fan, cb, cu, he⟩ := RetainedBuild3393.to_circuit_posted (n:=n) (b:=b) (u:=u) f run
    exact ⟨C, fan, cb.trans hb, cu.trans hu, he⟩

end RetainedBridge3393

end PEqualNP.Outside.L_lib_3393_aux

theorem PEqualNP.Outside.L_lib_3393 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let W := Fin n → Bool
  let T := W → Bool
  let start : Multiset T := (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : W => x i)
  let keep := fun (k : Bool) (a : T) => if k then ({a} : Multiset T) else 0
  let cost := fun (k : Bool) => if k then (1 : Nat) else 0
  let reaches := fun (b u : Nat) (f : T) =>
    ∀ R : Nat → Nat → Nat → Multiset T → Prop,
      R 0 0 0 start →
      (∀ i j r (s : Multiset T) (a : T) (k : Bool), R i j r (s+{a}) →
        R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)})) →
      (∀ i j r (s : Multiset T) (a d : T) (k l : Bool), R i j r (s+{a,d}) →
        R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
        R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x})) →
      R b u (b+1-n) {f}
  ∀ (B U : Nat) (f : T),
    (∀ i : Fin n, ∃ x : W, f (Function.update x i false) ≠ f (Function.update x i true)) →
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      (C.gates.filter (fun g => g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ B ∧
      (C.gates.filter (fun g => g.op = PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ U ∧
      ∀ x : W, C.eval (List.ofFn x) = f x) ↔
      ∃ b ≤ B, ∃ u ≤ U, reaches b u f) :=
  PEqualNP.Outside.L_lib_3393_aux.RetainedBridge3393.main
