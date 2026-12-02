import PEqualNP.Defs
import PEqualNP.MetaComplexity.Helpers.Elim
import PEqualNP.MetaComplexity.Helpers.Shannon
import PEqualNP.MetaComplexity.Helpers.Support
import PEqualNP.MetaComplexity.L014
import PEqualNP.Outside.L_meta_94760
import PEqualNP.Outside.L_meta_94765
import PEqualNP.Outside.L_meta_567

namespace PEqualNP.Outside.L_lib_7481_aux

section inputCoordinates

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

end inputCoordinates

-- Normalize the circuit and schedule only the wires needed for its output.
section normalization

open PEqualNP.CircuitLowerBounds Classical

abbrev Fn (α : Type) := α → Bool

def pair (o : Bool) (a d : Fn α) : Fn α :=
  if o then fun x => a x || d x else fun x => a x && d x

-- A program satisfies every invariant preserved by the gate steps.
def Prog {α : Type} (start : Finset (α → Bool)) (b u : ℕ) (S : Finset (α → Bool)) : Prop :=
  ∀ P : ℕ → ℕ → Finset (α → Bool) → Prop,
    P 0 0 start →
    (∀ {b u S a}, P b u S → a ∈ S → P b (u+1) (insert (fun x => !(a x)) S)) →
    (∀ {b u S a d}, P b u S → a ∈ S → d ∈ S → a ≠ d →
      ∀ o, P (b+1) u (insert (pair o a d) S)) →
    P b u S

private theorem Prog.base {start : Finset (α → Bool)} : Prog start 0 0 start :=
  fun _ base _ _ => base

private theorem Prog.neg {start S : Finset (α → Bool)} {b u a}
    (h : Prog start b u S) (ha : a ∈ S) : Prog start b (u+1) (insert (fun x => !(a x)) S) :=
  fun P base neg binary => neg (h P base neg binary) ha

private theorem Prog.binary {start S : Finset (α → Bool)} {b u a d}
    (h : Prog start b u S) (ha : a ∈ S) (hd : d ∈ S) (ne : a ≠ d) (o : Bool) :
    Prog start (b+1) u (insert (pair o a d) S) :=
  fun P base neg binary => binary (h P base neg binary) ha hd ne o

noncomputable def inputs (n : Nat) : Finset ((Fin n → Bool) → Bool) :=
  open Classical in Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => x i)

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

private theorem allowBin (h : Prog start b u S) (o : Bool) {a d : α → Bool}
    (ha : Known S a) (hd : Known S d) : Ext start S b u 1 0 (pair o a d) := by
  rcases ha with ha | ⟨v,rfl⟩
  · rcases hd with hd | ⟨v,rfl⟩
    · by_cases had : a = d
      · subst d
        cases o <;> simpa [pair] using (skip (p:=1) (q:=0) h (Or.inl ha : Known S a))
      · exact ⟨b+1,by omega,u,by omega,_,h.binary ha hd had o,Finset.subset_insert ..,
          Or.inl (Finset.mem_insert_self ..)⟩
    · cases o <;> cases v <;> simp [pair] <;> apply skip h <;>
        first | exact Or.inl ha | exact known_const _ _
  · cases o <;> cases v <;> simp [pair] <;> apply skip h <;>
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
        simpa [pair,readGate_eq,GateOp.eval] using
          (allowBin h false (get_known well i) (get_known well j))
  · cases ins with
    | nil => exact skip h (known_const _ false)
    | cons i rest =>
      cases rest with
      | nil => simpa [readGate_eq,GateOp.eval] using (skip (p:=1) (q:=0) h (get_known well i))
      | cons j tail =>
        have : tail = [] := by simpa using sz
        subst tail
        simpa [pair,readGate_eq,GateOp.eval] using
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

end normalization

section scheduling

def keep (k : Bool) (a : β) : Multiset β := if k then {a} else 0
def cost (k : Bool) : ℕ := if k then 1 else 0

-- A schedule preserves any invariant closed under its two live-wire updates.
def Run {α : Type} (I : Multiset (Fn α)) (i j r : ℕ) (S : Multiset (Fn α)) : Prop :=
  ∀ R : ℕ → ℕ → ℕ → Multiset (Fn α) → Prop,
    R 0 0 0 I →
    (∀ i j r s a k, R i j r (s+{a}) →
      R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)})) →
    (∀ i j r s a d k l o, R i j r (s+{a,d}) →
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{pair o a d})) →
    R i j r S

private theorem Run.base {I : Multiset (Fn α)} : Run I 0 0 0 I :=
  fun _ base _ _ => base

private theorem Run.neg {I : Multiset (Fn α)} {i j r s a} (k : Bool)
    (h : Run I i j r (s+{a})) : Run I i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)}) :=
  fun R base neg binary => neg i j r s a k (h R base neg binary)

private theorem Run.bin {I : Multiset (Fn α)} {i j r s a d} (k l o : Bool)
    (h : Run I i j r (s+{a,d})) :
    Run I (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{pair o a d}) :=
  fun R base neg binary => binary i j r s a d k l o (h R base neg binary)

theorem keep_card (k : Bool) (a : β) : (keep k a).card = cost k := by
  cases k <;> simp [keep, cost]

theorem count {I : Multiset (Fn α)} {i j r S} (h : Run I i j r S) :
    S.card + i = I.card + r := by
  apply h (fun i _ r S => S.card + i = I.card + r)
  · simp
  · intro i j r s a k ih
    simp [keep_card] at ih ⊢
    omega
  · intro i j r s a d k l o ih
    simp [keep_card] at ih ⊢
    omega

theorem liftRun {I : Multiset (Fn α)} {b u r S} (h : Run I b u r S)
    (R : ℕ → ℕ → ℕ → Multiset (Fn α) → Prop)
    (base : R 0 0 0 I)
    (neg : ∀ i j r s a k, R i j r (s+{a}) →
      R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)}))
    (bin : ∀ i j r s a d k l, R i j r (s+{a,d}) →
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x})) :
    R b u r S := by
  apply h R base neg
  intro i j r s a d k l o ih
  cases o
  · exact (bin i j r s a d k l ih).1
  · exact (bin i j r s a d k l ih).2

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
        have ha := q a (Finset.mem_insert_self ..)
        have hd := q d (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        cases o
        · exact congrArg₂ Bool.and ha hd
        · exact congrArg₂ Bool.or ha hd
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
  apply p (fun b u S => ∀ K ⊆ S, Alloc start b u K)
  · intro K hK
    exact ⟨K,hK,fun _ _ h => h,0,le_rfl,0,le_rfl,0,Run.base⟩
  · intro b u S a ih ha
    exact unary ha ih
  · intro b u S a d ih ha hd ne o
    exact binary ha hd ne o ih

end scheduling

-- Signed and positive trees for schedules with at most one retained operand.
def bop : Bool → Bool → Bool → Bool
  | false, x, y => x && y
  | true, x, y => x || y

def PT {ι W : Type} (B : ι → W → Bool) (m : Multiset ι) (g : W → Bool) : Prop :=
  ∀ M : Multiset ι → (W → Bool) → Prop,
    (∀ i, M {i} (B i)) →
    (∀ a b u v, M a u → M b v →
      M (a + b) (fun x => u x && v x) ∧ M (a + b) (fun x => u x || v x)) →
    M m g

def NT {ι W : Type} (B : ι → W → Bool) (m : Multiset ι) (g : W → Bool) : Prop :=
  ∀ M : Multiset ι → (W → Bool) → Prop,
    (∀ i, M {i} (B i)) →
    (∀ a b u v, M a u → M b v →
      M (a + b) (fun x => u x && v x) ∧ M (a + b) (fun x => u x || v x)) →
    (∀ a u, M a u → M a (fun x => !(u x))) →
    M m g

def Tree {W : Type} (s : Multiset (W → Bool)) (h : W → Bool) : Prop :=
  ∀ M : Multiset (W → Bool) → (W → Bool) → Prop,
    (∀ g, M {g} g) →
    (∀ a b u v, M a u → M b v →
      M (a + b) (fun x => u x && v x) ∧ M (a + b) (fun x => u x || v x)) →
    M s h

section gen

variable {ι W : Type} {B : ι → W → Bool}

theorem PT.leaf (i : ι) : PT B {i} (B i) := fun _ h1 _ => h1 i

theorem PT.bin {a b : Multiset ι} {u v : W → Bool} (ha : PT B a u) (hb : PT B b v) (o : Bool) :
    PT B (a + b) (fun x => bop o (u x) (v x)) := by
  intro M h1 h2
  cases o
  · exact (h2 a b u v (ha M h1 h2) (hb M h1 h2)).1
  · exact (h2 a b u v (ha M h1 h2) (hb M h1 h2)).2

theorem PT.ind {m : Multiset ι} {g : W → Bool} (h : PT B m g)
    (M : Multiset ι → (W → Bool) → Prop) (h1 : ∀ i, M {i} (B i))
    (h2 : ∀ a b u v, PT B a u → PT B b v → M a u → M b v →
      ∀ o, M (a + b) (fun x => bop o (u x) (v x))) : M m g :=
  (h (fun a u => PT B a u ∧ M a u) (fun i => ⟨PT.leaf i, h1 i⟩)
    (fun a b u v ha hb =>
      ⟨⟨PT.bin ha.1 hb.1 false, h2 a b u v ha.1 hb.1 ha.2 hb.2 false⟩,
       ⟨PT.bin ha.1 hb.1 true, h2 a b u v ha.1 hb.1 ha.2 hb.2 true⟩⟩)).2

theorem NT.leaf (i : ι) : NT B {i} (B i) := fun _ h1 _ _ => h1 i

theorem NT.bin {a b : Multiset ι} {u v : W → Bool} (ha : NT B a u) (hb : NT B b v) (o : Bool) :
    NT B (a + b) (fun x => bop o (u x) (v x)) := by
  intro M h1 h2 h3
  cases o
  · exact (h2 a b u v (ha M h1 h2 h3) (hb M h1 h2 h3)).1
  · exact (h2 a b u v (ha M h1 h2 h3) (hb M h1 h2 h3)).2

theorem NT.neg {a : Multiset ι} {u : W → Bool} (ha : NT B a u) : NT B a (fun x => !(u x)) :=
  fun M h1 h2 h3 => h3 a u (ha M h1 h2 h3)

theorem NT.ind {m : Multiset ι} {g : W → Bool} (h : NT B m g)
    (M : Multiset ι → (W → Bool) → Prop) (h1 : ∀ i, M {i} (B i))
    (h2 : ∀ a b u v, M a u → M b v → ∀ o, M (a + b) (fun x => bop o (u x) (v x)))
    (h3 : ∀ a u, M a u → M a (fun x => !(u x))) : M m g :=
  h M h1 (fun a b u v ha hb => ⟨h2 a b u v ha hb false, h2 a b u v ha hb true⟩) h3

theorem PT.congr {B' : ι → W → Bool} {m : Multiset ι} {g : W → Bool} (h : PT B m g) :
    (∀ i ∈ m, B i = B' i) → PT B' m g := by
  refine h.ind (fun a u => (∀ i ∈ a, B i = B' i) → PT B' a u) ?_ ?_
  · intro i hi
    rw [hi i (Multiset.mem_singleton_self i)]
    exact PT.leaf i
  · intro a b u v _ _ iha ihb o hi
    exact PT.bin (iha fun i h => hi i (Multiset.mem_add.mpr (Or.inl h)))
      (ihb fun i h => hi i (Multiset.mem_add.mpr (Or.inr h))) o

theorem NT.congr {B' : ι → W → Bool} {m : Multiset ι} {g : W → Bool} (h : NT B m g) :
    (∀ i ∈ m, B i = B' i) → NT B' m g := by
  refine h.ind (fun a u => (∀ i ∈ a, B i = B' i) → NT B' a u) ?_ ?_ ?_
  · intro i hi
    rw [hi i (Multiset.mem_singleton_self i)]
    exact NT.leaf i
  · intro a b u v iha ihb o hi
    exact NT.bin (iha fun i h => hi i (Multiset.mem_add.mpr (Or.inl h)))
      (ihb fun i h => hi i (Multiset.mem_add.mpr (Or.inr h))) o
  · intro a u ih hi
    exact (ih hi).neg

theorem NT.ne_zero {m : Multiset ι} {g : W → Bool} (h : NT B m g) : m ≠ 0 := by
  refine h.ind (fun a _ => a ≠ 0) ?_ ?_ ?_
  · intro i
    exact Multiset.singleton_ne_zero i
  · intro a b u v iha _ _ hc
    have := congrArg Multiset.card hc
    simp at this
    exact iha this.1
  · intro a u ih
    exact ih

theorem PT.dual {m : Multiset ι} {g : W → Bool} (h : PT B m g) :
    PT (fun i x => !(B i x)) m (fun x => !(g x)) := by
  refine h.ind (fun a u => PT (fun i x => !(B i x)) a (fun x => !(u x))) ?_ ?_
  · intro i
    exact PT.leaf (B := fun i x => !(B i x)) i
  · intro a b u v _ _ iha ihb o
    have := PT.bin iha ihb (!o)
    have e : (fun x => bop (!o) (!(u x)) (!(v x))) = (fun x => !(bop o (u x) (v x))) := by
      funext x
      cases o <;> cases u x <;> cases v x <;> rfl
    rw [e] at this
    exact this

theorem PT.mono {m : Multiset ι} {g : W → Bool} (h : PT B m g) :
    ∀ x y, (∀ i ∈ m, B i x = true → B i y = true) → g x = true → g y = true := by
  refine h.ind (fun a u => ∀ x y, (∀ i ∈ a, B i x = true → B i y = true) →
    u x = true → u y = true) ?_ ?_
  · intro i x y hi
    exact hi i (Multiset.mem_singleton_self i)
  · intro a b u v _ _ iha ihb o x y hi hx
    have ha := iha x y (fun i h => hi i (Multiset.mem_add.mpr (Or.inl h)))
    have hb := ihb x y (fun i h => hi i (Multiset.mem_add.mpr (Or.inr h)))
    cases o
    · have hx' : u x = true ∧ v x = true := by simpa [bop] using hx
      show bop false (u y) (v y) = true
      rw [ha hx'.1, hb hx'.2]
      rfl
    · have hx' : u x = true ∨ v x = true := by simpa [bop] using hx
      show bop true (u y) (v y) = true
      rcases hx' with h | h
      · rw [ha h]
        rfl
      · rw [hb h]
        simp [bop]

theorem PT.dep {m : Multiset ι} {g : W → Bool} (h : PT B m g) (x y : W)
    (heq : ∀ i ∈ m, B i x = B i y) : g x = g y := by
  have h1 := h.mono x y (fun i hi hx => by rw [← heq i hi]; exact hx)
  have h2 := h.mono y x (fun i hi hy => by rw [heq i hi]; exact hy)
  by_cases hx : g x = true
  · rw [hx, h1 hx]
  · have hy : ¬ g y = true := fun hy => hx (h2 hy)
    rw [Bool.not_eq_true] at hx hy
    rw [hx, hy]

theorem PT.const_of {m : Multiset ι} {g : W → Bool} (h : PT B m g) (c : Bool) :
    ∀ x, (∀ i ∈ m, B i x = c) → g x = c := by
  refine h.ind (fun a u => ∀ x, (∀ i ∈ a, B i x = c) → u x = c) ?_ ?_
  · intro i x hi
    exact hi i (Multiset.mem_singleton_self i)
  · intro a b u v _ _ iha ihb o x hi
    show bop o (u x) (v x) = c
    rw [iha x (fun i h => hi i (Multiset.mem_add.mpr (Or.inl h))),
      ihb x (fun i h => hi i (Multiset.mem_add.mpr (Or.inr h)))]
    cases o <;> cases c <;> rfl

theorem PT.leafArg {m : Multiset ι} {g : W → Bool} (h : PT B m g) {x0 x1 : W}
    (h0 : g x0 = false) (h1 : g x1 = true) : ∃ k ∈ m, B k x1 = true ∧ B k x0 = false := by
  by_contra hc
  have := h.mono x1 x0 (fun k hk hk1 => by
    by_contra hk0
    exact hc ⟨k, hk, hk1, by simpa using hk0⟩) h1
  rw [h0] at this
  exact Bool.noConfusion this

theorem PT.subst [DecidableEq ι] {B' : ι → W → Bool} {m m' : Multiset ι} {g : W → Bool} {p : ι}
    (h : PT B m g) (hp' : PT B' m' (B p)) :
    p ∈ m → (∀ i ∈ m.erase p, B i = B' i) → PT B' (m.erase p + m') g := by
  refine h.ind (fun a u => p ∈ a → (∀ i ∈ a.erase p, B i = B' i) → PT B' (a.erase p + m') u) ?_ ?_
  · intro i hp _
    rw [Multiset.mem_singleton] at hp
    subst hp
    simpa using hp'
  · intro a b u v hu hv iha ihb o hp hi
    rcases Multiset.mem_add.mp hp with hpa | hpb
    · rw [Multiset.erase_add_left_pos b hpa] at hi ⊢
      have h1 := iha hpa (fun i h => hi i (Multiset.mem_add.mpr (Or.inl h)))
      have h2 := hv.congr (fun i h => hi i (Multiset.mem_add.mpr (Or.inr h)))
      have := PT.bin h1 h2 o
      rwa [add_right_comm] at this
    · rw [Multiset.erase_add_right_pos a hpb] at hi ⊢
      have h1 := hu.congr (fun i h => hi i (Multiset.mem_add.mpr (Or.inl h)))
      have h2 := ihb hpb (fun i h => hi i (Multiset.mem_add.mpr (Or.inr h)))
      have := PT.bin h1 h2 o
      rwa [← add_assoc] at this

def pr {ι : Type} : ι → (ι → Bool) → Bool := fun k β => β k

theorem PT.formal {m : Multiset ι} {g : W → Bool} (h : PT B m g) :
    ∃ Tf : (ι → Bool) → Bool, PT pr m Tf ∧ ∀ x, g x = Tf (fun k => B k x) := by
  refine h.ind (fun a u => ∃ Tf : (ι → Bool) → Bool, PT pr a Tf ∧ ∀ x, u x = Tf (fun k => B k x))
    ?_ ?_
  · intro i
    exact ⟨pr i, PT.leaf i, fun x => rfl⟩
  · intro a b u v _ _ iha ihb o
    obtain ⟨T1, h1, e1⟩ := iha
    obtain ⟨T2, h2, e2⟩ := ihb
    exact ⟨fun β => bop o (T1 β) (T2 β), PT.bin h1 h2 o, fun x => by
      show bop o (u x) (v x) = bop o (T1 fun k => B k x) (T2 fun k => B k x)
      rw [e1 x, e2 x]⟩

theorem PT.unformal {m : Multiset ι} {T : (ι → Bool) → Bool} (h : PT pr m T) (B : ι → W → Bool) :
    PT B m (fun x => T (fun k => B k x)) := by
  refine h.ind (fun a u => PT B a (fun x => u (fun k => B k x))) ?_ ?_
  · intro i
    exact PT.leaf i
  · intro a b u v _ _ iha ihb o
    exact PT.bin iha ihb o

def sg (B : ι → W → Bool) (ε : ι → Bool) : ι → W → Bool := fun i x => Bool.xor (B i x) (ε i)

theorem signed_flip {η : ι → Bool} {m : Multiset ι} {g : W → Bool} (h : PT (sg B η) m g)
    (c : Bool) : PT (sg B (fun k => Bool.xor (η k) c)) m (fun x => Bool.xor (g x) c) := by
  cases c
  · have e1 : sg B (fun k => Bool.xor (η k) false) = sg B η := by
      funext i x
      simp [sg]
    have e2 : (fun x => Bool.xor (g x) false) = g := by
      funext x
      simp
    rw [e1, e2]
    exact h
  · have e1 : sg B (fun k => Bool.xor (η k) true) = (fun i x => !(sg B η i x)) := by
      funext i x
      cases hb : B i x <;> cases he : η i <;> simp [sg, hb, he]
    have e2 : (fun x => Bool.xor (g x) true) = (fun x => !(g x)) := by
      funext x
      simp
    rw [e1, e2]
    exact h.dual

theorem NT.signed {m : Multiset ι} {g : W → Bool} (h : NT B m g) :
    m.Nodup → ∃ ε : ι → Bool, PT (sg B ε) m g := by
  classical
  refine h.ind (fun a u => a.Nodup → ∃ ε : ι → Bool, PT (sg B ε) a u) ?_ ?_ ?_
  · intro i _
    refine ⟨fun _ => false, ?_⟩
    have e : sg B (fun _ => false) = B := by
      funext i x
      simp [sg]
    rw [e]
    exact PT.leaf i
  · intro a b u v iha ihb o hnd
    obtain ⟨hna, hnb, hdis⟩ := Multiset.nodup_add.mp hnd
    obtain ⟨e1, h1⟩ := iha hna
    obtain ⟨e2, h2⟩ := ihb hnb
    refine ⟨fun i => if i ∈ a then e1 i else e2 i, PT.bin (h1.congr ?_) (h2.congr ?_) o⟩
    · intro i hi
      funext x
      simp [sg, hi]
    · intro i hi
      have : i ∉ a := fun h => Multiset.disjoint_left.mp hdis h hi
      funext x
      simp [sg, this]
  · intro a u ih hnd
    obtain ⟨ε, h⟩ := ih hnd
    have := signed_flip h true
    have e2 : (fun x => Bool.xor (u x) true) = (fun x => !(u x)) := by
      funext x
      simp
    rw [e2] at this
    exact ⟨_, this⟩

theorem PT.toTree {m : Multiset ι} {g : W → Bool} (h : PT B m g) : Tree (m.map B) g := by
  intro M h1 h2
  refine h.ind (fun a u => M (a.map B) u) ?_ ?_
  · intro i
    rw [Multiset.map_singleton]
    exact h1 (B i)
  · intro a b u v _ _ iha ihb o
    rw [Multiset.map_add]
    cases o
    · exact (h2 _ _ u v iha ihb).1
    · exact (h2 _ _ u v iha ihb).2

end gen

section formalA

variable {ι : Type}

def TOC (m : Multiset ι) (T : (ι → Bool) → Bool) : Prop :=
  (∃ c : Bool, T = fun _ => c) ∨ ∃ M', M' ≤ m ∧ PT pr M' T

theorem TOC.op {m1 m2 : Multiset ι} {T1 T2 : (ι → Bool) → Bool} (h1 : TOC m1 T1)
    (h2 : TOC m2 T2) (o : Bool) : TOC (m1 + m2) (fun β => bop o (T1 β) (T2 β)) := by
  rcases h1 with ⟨c1, rfl⟩ | ⟨M1, hM1, hT1⟩
  · rcases h2 with ⟨c2, rfl⟩ | ⟨M2, hM2, hT2⟩
    · exact Or.inl ⟨bop o c1 c2, rfl⟩
    · cases o <;> cases c1
      · exact Or.inl ⟨false, rfl⟩
      · exact Or.inr ⟨M2, hM2.trans (Multiset.le_add_left _ _), hT2⟩
      · exact Or.inr ⟨M2, hM2.trans (Multiset.le_add_left _ _), hT2⟩
      · exact Or.inl ⟨true, rfl⟩
  · rcases h2 with ⟨c2, rfl⟩ | ⟨M2, hM2, hT2⟩
    · cases o <;> cases c2
      · exact Or.inl ⟨false, by funext β; simp [bop]⟩
      · refine Or.inr ⟨M1, hM1.trans (Multiset.le_add_right _ _), ?_⟩
        have e : (fun β => bop false (T1 β) true) = T1 := by
          funext β
          simp [bop]
        rw [e]
        exact hT1
      · refine Or.inr ⟨M1, hM1.trans (Multiset.le_add_right _ _), ?_⟩
        have e : (fun β => bop true (T1 β) false) = T1 := by
          funext β
          simp [bop]
        rw [e]
        exact hT1
      · exact Or.inl ⟨true, by funext β; simp [bop]⟩
    · exact Or.inr ⟨M1 + M2, add_le_add hM1 hM2, PT.bin hT1 hT2 o⟩

end formalA

section formal

variable {ι : Type} [DecidableEq ι]

theorem PT.off {s : Multiset ι} {w : (ι → Bool) → Bool} (hw : PT pr s w) {Q : ι} (hQs : Q ∉ s)
    (c : Bool) (β : ι → Bool) : w (Function.update β Q c) = w β :=
  hw.dep _ _ (fun k hk => by
    have : k ≠ Q := fun e => hQs (e ▸ hk)
    simp [pr, Function.update_of_ne this])

theorem PT.restrict {m : Multiset ι} {T : (ι → Bool) → Bool} (h : PT pr m T) (Q : ι) (c : Bool) :
    Q ∈ m → m.Nodup → TOC (m.erase Q) (fun β => T (Function.update β Q c)) := by
  refine h.ind (fun a u => Q ∈ a → a.Nodup →
    TOC (a.erase Q) (fun β => u (Function.update β Q c))) ?_ ?_
  · intro i hQ _
    rw [Multiset.mem_singleton] at hQ
    subst hQ
    exact Or.inl ⟨c, by funext β; simp [pr]⟩
  · intro a b u v hu hv iha ihb o hQ hnd
    obtain ⟨hna, hnb, hdis⟩ := Multiset.nodup_add.mp hnd
    rcases Multiset.mem_add.mp hQ with hQa | hQb
    · have hQb : Q ∉ b := fun h => Multiset.disjoint_left.mp hdis hQa h
      rw [Multiset.erase_add_left_pos b hQa]
      have := TOC.op (iha hQa hna) (Or.inr ⟨b, le_rfl, hv⟩ : TOC b v) o
      have e : (fun β => bop o (u (Function.update β Q c)) (v (Function.update β Q c))) =
          (fun β => bop o (u (Function.update β Q c)) (v β)) := by
        funext β
        rw [hv.off hQb c β]
      show TOC _ (fun β => bop o (u (Function.update β Q c)) (v (Function.update β Q c)))
      rw [e]
      exact this
    · have hQa : Q ∉ a := fun h => Multiset.disjoint_left.mp hdis h hQb
      rw [Multiset.erase_add_right_pos a hQb]
      have := TOC.op (Or.inr ⟨a, le_rfl, hu⟩ : TOC a u) (ihb hQb hnb) o
      have e : (fun β => bop o (u (Function.update β Q c)) (v (Function.update β Q c))) =
          (fun β => bop o (u β) (v (Function.update β Q c))) := by
        funext β
        rw [hu.off hQa c β]
      show TOC _ (fun β => bop o (u (Function.update β Q c)) (v (Function.update β Q c)))
      rw [e]
      exact this

theorem PT.sens {m : Multiset ι} {T : (ι → Bool) → Bool} (h : PT pr m T) (Q : ι) :
    Q ∈ m → m.Nodup →
      ∃ β, T (Function.update β Q true) = true ∧ T (Function.update β Q false) = false := by
  classical
  refine h.ind (fun a u => Q ∈ a → a.Nodup →
    ∃ β, u (Function.update β Q true) = true ∧ u (Function.update β Q false) = false) ?_ ?_
  · intro i hQ _
    rw [Multiset.mem_singleton] at hQ
    subst hQ
    exact ⟨fun _ => false, by simp [pr], by simp [pr]⟩
  · intro a b u v hu hv iha ihb o hQ hnd
    obtain ⟨hna, hnb, hdis⟩ := Multiset.nodup_add.mp hnd
    have e : ∀ x : Bool, bop o x (!o) = x := by
      intro x
      cases o <;> cases x <;> rfl
    have e' : ∀ x : Bool, bop o (!o) x = x := by
      intro x
      cases o <;> cases x <;> rfl
    rcases Multiset.mem_add.mp hQ with hQa | hQb
    · have hQb : Q ∉ b := fun h => Multiset.disjoint_left.mp hdis hQa h
      obtain ⟨β1, t1, f1⟩ := iha hQa hna
      obtain ⟨β, hβ⟩ : ∃ β : ι → Bool, ∀ k, β k = if k ∈ b then !o else β1 k := ⟨_, fun _ => rfl⟩
      have hu' : ∀ c, u (Function.update β Q c) = u (Function.update β1 Q c) := fun c =>
        hu.dep _ _ (fun k hk => by
          have hkb : k ∉ b := fun h => Multiset.disjoint_left.mp hdis hk h
          simp only [pr, Function.update_apply, hβ, hkb, ite_false])
      have hv' : ∀ c, v (Function.update β Q c) = !o := fun c =>
        hv.const_of (!o) _ (fun k hk => by
          have hkQ : k ≠ Q := fun e => hQb (e ▸ hk)
          simp only [pr, Function.update_of_ne hkQ, hβ, hk, ite_true])
      refine ⟨β, ?_, ?_⟩
      · show bop o (u _) (v _) = true
        rw [hu', hv', t1, e]
      · show bop o (u _) (v _) = false
        rw [hu', hv', f1, e]
    · have hQa : Q ∉ a := fun h => Multiset.disjoint_left.mp hdis h hQb
      obtain ⟨β2, t2, f2⟩ := ihb hQb hnb
      obtain ⟨β, hβ⟩ : ∃ β : ι → Bool, ∀ k, β k = if k ∈ a then !o else β2 k := ⟨_, fun _ => rfl⟩
      have hv' : ∀ c, v (Function.update β Q c) = v (Function.update β2 Q c) := fun c =>
        hv.dep _ _ (fun k hk => by
          have hka : k ∉ a := fun h => Multiset.disjoint_left.mp hdis h hk
          simp only [pr, Function.update_apply, hβ, hka, ite_false])
      have hu' : ∀ c, u (Function.update β Q c) = !o := fun c =>
        hu.const_of (!o) _ (fun k hk => by
          have hkQ : k ≠ Q := fun e => hQa (e ▸ hk)
          simp only [pr, Function.update_of_ne hkQ, hβ, hk, ite_true])
      refine ⟨β, ?_, ?_⟩
      · show bop o (u _) (v _) = true
        rw [hu', hv', t2, e']
      · show bop o (u _) (v _) = false
        rw [hu', hv', f2, e']

def Hyp (P Q : ι) (T : (ι → Bool) → Bool) : Prop :=
  ∀ β, T (Function.update (Function.update β P false) Q true) = true →
    T (Function.update (Function.update β P true) Q false) = true

theorem merge_step {P Q : ι} (o : Bool) {a b : Multiset ι}
    {u v : (ι → Bool) → Bool} (hu : PT pr a u) (hv : PT pr b v) (hnd : (a + b).Nodup)
    (hPa : P ∈ a) (hQ : Q ∈ a + b)
    (iha : Q ∈ a → Hyp P Q u → ∃ T', TOC (a.erase Q) T' ∧ ∀ β, β Q = !(β P) → u β = T' β)
    (hyp : Hyp P Q (fun β => bop o (u β) (v β))) :
    ∃ T', TOC ((a + b).erase Q) T' ∧ ∀ β, β Q = !(β P) → bop o (u β) (v β) = T' β := by
  classical
  obtain ⟨hna, hnb, hdis⟩ := Multiset.nodup_add.mp hnd
  have hPb : P ∉ b := fun h => Multiset.disjoint_left.mp hdis hPa h
  rcases Multiset.mem_add.mp hQ with hQa | hQb
  · have hQb : Q ∉ b := fun h => Multiset.disjoint_left.mp hdis hQa h
    have hyp_u : Hyp P Q u := by
      intro β hβ0
      obtain ⟨β', hβ'⟩ : ∃ β' : ι → Bool, ∀ k, β' k = if k ∈ b then !o else β k :=
        ⟨_, fun _ => rfl⟩
      have hu' : ∀ c d, u (Function.update (Function.update β' P c) Q d) =
          u (Function.update (Function.update β P c) Q d) := fun c d =>
        hu.dep _ _ (fun k hk => by
          have hkb : k ∉ b := fun h => Multiset.disjoint_left.mp hdis hk h
          simp only [pr, Function.update_apply, hβ', hkb, ite_false])
      have hv' : ∀ c d, v (Function.update (Function.update β' P c) Q d) = !o := fun c d =>
        hv.const_of (!o) _ (fun k hk => by
          have hkQ : k ≠ Q := fun e => hQb (e ▸ hk)
          have hkP : k ≠ P := fun e => hPb (e ▸ hk)
          simp only [pr, Function.update_of_ne hkQ, Function.update_of_ne hkP, hβ', hk, ite_true])
      have e : ∀ x : Bool, bop o x (!o) = x := by
        intro x
        cases o <;> cases x <;> rfl
      have h1 := hyp β'
      simp only [hu', hv', e] at h1
      exact h1 hβ0
    obtain ⟨T1, hT1, hag⟩ := iha hQa hyp_u
    refine ⟨fun β => bop o (T1 β) (v β), ?_, ?_⟩
    · rw [Multiset.erase_add_left_pos b hQa]
      exact TOC.op hT1 (Or.inr ⟨b, le_rfl, hv⟩) o
    · intro β hβ
      rw [hag β hβ]
  · have hQa : Q ∉ a := fun h => Multiset.disjoint_left.mp hdis h hQb
    obtain ⟨β2, t2, f2⟩ := hv.sens Q hQb hnb
    have claim : ∀ β1 : ι → Bool, β1 P = o → u β1 = o := by
      intro β1 hP1
      by_contra hne
      have hu1 : u β1 = !o := by
        revert hne
        cases u β1 <;> cases o <;> simp
      obtain ⟨β, hβ⟩ : ∃ β : ι → Bool, ∀ k, β k = if k ∈ a then β1 k else β2 k :=
        ⟨_, fun _ => rfl⟩
      have hu' : ∀ d, u (Function.update (Function.update β P o) Q d) = u β1 := fun d =>
        hu.dep _ _ (fun k hk => by
          have hkQ : k ≠ Q := fun e => hQa (e ▸ hk)
          by_cases hkP : k = P
          · subst hkP
            simp only [pr, Function.update_of_ne hkQ, Function.update_self, hP1]
          · simp only [pr, Function.update_of_ne hkQ, Function.update_of_ne hkP, hβ, hk, ite_true])
      have hv' : ∀ c d, v (Function.update (Function.update β P c) Q d) =
          v (Function.update β2 Q d) := fun c d =>
        hv.dep _ _ (fun k hk => by
          have hkP : k ≠ P := fun e => hPb (e ▸ hk)
          have hka : k ∉ a := fun h => Multiset.disjoint_left.mp hdis h hk
          simp only [pr, Function.update_apply, hβ, hka, hkP, ite_false])
      have h1 := hyp β
      cases o
      · simp only [bop, hu', hv', hu1, t2, f2] at h1
        simp at h1
      · simp only [bop, hu', hv', hu1, t2, f2] at h1
        simp at h1
    refine ⟨fun β => bop o (u β) (v (Function.update β Q o)), ?_, ?_⟩
    · rw [Multiset.erase_add_right_pos a hQb]
      exact TOC.op (Or.inr ⟨a, le_rfl, hu⟩) (hv.restrict Q o hQb hnb) o
    · intro β hβ
      by_cases hP : β P = o
      · show bop o (u β) (v β) = bop o (u β) (v (Function.update β Q o))
        rw [claim β hP]
        cases o <;> rfl
      · have hQo : β Q = o := by
          rw [hβ]
          revert hP
          cases β P <;> cases o <;> simp
        have : Function.update β Q o = β := by
          rw [← hQo]
          exact Function.update_eq_self Q β
        show bop o (u β) (v β) = bop o (u β) (v (Function.update β Q o))
        rw [this]

theorem PT.merge {m : Multiset ι} {T : (ι → Bool) → Bool} (h : PT pr m T) {P Q : ι}
    (hPQ : P ≠ Q) : m.Nodup → P ∈ m → Q ∈ m → Hyp P Q T →
      ∃ T', TOC (m.erase Q) T' ∧ ∀ β, β Q = !(β P) → T β = T' β := by
  refine h.ind (fun a u => a.Nodup → P ∈ a → Q ∈ a → Hyp P Q u →
    ∃ T', TOC (a.erase Q) T' ∧ ∀ β, β Q = !(β P) → u β = T' β) ?_ ?_
  · intro i _ hP hQ _
    rw [Multiset.mem_singleton] at hP hQ
    exact absurd (hP.trans hQ.symm) hPQ
  · intro a b u v hu hv iha ihb o hnd hP hQ hyp
    obtain ⟨hna, hnb, hdis⟩ := Multiset.nodup_add.mp hnd
    rcases Multiset.mem_add.mp hP with hPa | hPb
    · exact merge_step o hu hv hnd hPa hQ (fun hQa hy => iha hna hPa hQa hy) hyp
    · have hnd' : (b + a).Nodup := by
        rw [add_comm]
        exact hnd
      have hQ' : Q ∈ b + a := by
        rw [add_comm]
        exact hQ
      have e : (fun β => bop o (v β) (u β)) = (fun β => bop o (u β) (v β)) := by
        funext β
        cases o <;> cases u β <;> cases v β <;> rfl
      obtain ⟨T', h1, h2⟩ := merge_step o hv hu hnd' hPb hQ'
        (fun hQb hy => ihb hnb hPb hQb hy) (by rw [e]; exact hyp)
      refine ⟨T', by rw [add_comm]; exact h1, fun β hβ => ?_⟩
      show bop o (u β) (v β) = T' β
      rw [← h2 β hβ]
      cases o <;> cases u β <;> cases v β <;> rfl

end formal

section ends

variable {n : ℕ}

def A0 : Fin n ⊕ Bool → (Fin n → Bool) → Bool
  | Sum.inl i, x => x i
  | Sum.inr _, _ => false

def A1 (a : (Fin n → Bool) → Bool) : Fin n ⊕ Bool → (Fin n → Bool) → Bool
  | Sum.inl i, x => x i
  | Sum.inr _, x => a x

def pool0 (n : ℕ) : Multiset (Fin n ⊕ Bool) := (Finset.univ : Finset (Fin n)).val.map Sum.inl

theorem mem_pool0 {k : Fin n ⊕ Bool} : k ∈ pool0 n ↔ ∃ i, k = Sum.inl i := by
  simp [pool0, eq_comm]

theorem nodup_pool0 : (pool0 n).Nodup :=
  Multiset.Nodup.map Sum.inl_injective Finset.univ.nodup

theorem inr_notMem (b : Bool) : (Sum.inr b : Fin n ⊕ Bool) ∉ pool0 n := by
  intro h
  obtain ⟨i, hi⟩ := mem_pool0.mp h
  cases hi

theorem mem_pool1 {m : Multiset (Fin n ⊕ Bool)} {P Q k : Fin n ⊕ Bool}
    (hk : k ∈ pool0 n - m + {P} + {Q}) :
    ((∃ j, k = Sum.inl j) ∧ k ∈ pool0 n ∧ k ∉ m) ∨ k = P ∨ k = Q := by
  rcases Multiset.mem_add.mp hk with h | h
  · rcases Multiset.mem_add.mp h with h | h
    · have := (Multiset.mem_sub_of_nodup nodup_pool0).mp h
      exact Or.inl ⟨mem_pool0.mp this.1, this.1, this.2⟩
    · exact Or.inr (Or.inl (Multiset.mem_singleton.mp h))
  · exact Or.inr (Or.inr (Multiset.mem_singleton.mp h))

theorem nodup_pool1 (m : Multiset (Fin n ⊕ Bool)) {P Q : Fin n ⊕ Bool} (hP : P ∉ pool0 n)
    (hQ : Q ∉ pool0 n) (hPQ : P ≠ Q) : (pool0 n - m + {P} + {Q}).Nodup := by
  have h1 : (pool0 n - m).Nodup := Multiset.nodup_of_le tsub_le_self nodup_pool0
  have hP' : P ∉ pool0 n - m := fun h => hP (Multiset.mem_of_le tsub_le_self h)
  rw [Multiset.nodup_add, Multiset.nodup_add]
  refine ⟨⟨h1, Multiset.nodup_singleton P, ?_⟩, Multiset.nodup_singleton Q, ?_⟩
  · rw [Multiset.disjoint_left]
    intro k hk hk2
    rw [Multiset.mem_singleton] at hk2
    subst hk2
    exact hP' hk
  · rw [Multiset.disjoint_left]
    intro k hk hk2
    rw [Multiset.mem_singleton] at hk2
    subst hk2
    rcases Multiset.mem_add.mp hk with h | h
    · exact hQ (Multiset.mem_of_le tsub_le_self h)
    · exact hPQ (Multiset.mem_singleton.mp h).symm

def Ess (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ i : Fin n, ∃ x0 x1 : Fin n → Bool, f x0 = false ∧ f x1 = true ∧ x0 i = false ∧
    x1 i = true ∧ ∀ j, j ≠ i → x0 j = x1 j

def Form2 (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (m : Multiset (Fin n ⊕ Bool)) (u : (Fin n → Bool) → Bool), m ≤ pool0 n ∧ PT A0 m u ∧
    PT (A1 u) (pool0 n - m + {Sum.inr false} + {Sum.inr true}) f

theorem form1 {f : (Fin n → Bool) → Bool} (hess : Ess f) {M : Multiset (Fin n ⊕ Bool)}
    {ε : Fin n ⊕ Bool → Bool} (hM : M ≤ pool0 n) (h : PT (sg A0 ε) M f) :
    PT A0 (pool0 n) f := by
  have key : ∀ i : Fin n, Sum.inl i ∈ M ∧ ε (Sum.inl i) = false := by
    intro i
    obtain ⟨x0, x1, h0, h1, e0, e1, hne⟩ := hess i
    obtain ⟨k, hk, k1, k0⟩ := h.leafArg h0 h1
    obtain ⟨j, rfl⟩ := mem_pool0.mp (Multiset.mem_of_le hM hk)
    have hj : j = i := by
      by_contra hji
      simp only [sg, A0] at k1 k0
      rw [hne j hji] at k0
      rw [k0] at k1
      exact Bool.noConfusion k1
    subst hj
    refine ⟨hk, ?_⟩
    simp only [sg, A0, e1] at k1
    revert k1
    cases ε (Sum.inl j) <;> simp
  have hle : pool0 n ≤ M := (Multiset.le_iff_subset nodup_pool0).mpr (fun k hk => by
    obtain ⟨i, rfl⟩ := mem_pool0.mp hk
    exact (key i).1)
  have hMe : M = pool0 n := le_antisymm hM hle
  rw [← hMe]
  refine h.congr (fun k hk => ?_)
  obtain ⟨i, rfl⟩ := mem_pool0.mp (Multiset.mem_of_le hM hk)
  funext x
  simp only [sg, (key i).2, Bool.xor_false]

theorem finish1 {f : (Fin n → Bool) → Bool} (hess : Ess f) {m M' : Multiset (Fin n ⊕ Bool)}
    {P' : Fin n ⊕ Bool} (hm : m ≤ pool0 n) {η : Fin n ⊕ Bool → Bool}
    {ua : (Fin n → Bool) → Bool} (hua : PT (sg A0 η) m ua) {ε : Fin n ⊕ Bool → Bool}
    {Bc : Fin n ⊕ Bool → (Fin n → Bool) → Bool}
    (hBi : ∀ j, Bc (Sum.inl j) = sg A0 ε (Sum.inl j)) (hBP : Bc P' = ua)
    (hM' : M' ≤ pool0 n - m + {P'}) (h : PT Bc M' f) : PT A0 (pool0 n) f := by
  classical
  have hsubm : ∀ k, k ∈ pool0 n - m → (∃ j, k = Sum.inl j) ∧ k ∉ m := fun k hk => by
    have := (Multiset.mem_sub_of_nodup nodup_pool0).mp hk
    exact ⟨mem_pool0.mp this.1, this.2⟩
  by_cases hPM : P' ∈ M'
  · have hEr : M'.erase P' ≤ pool0 n - m := by
      have := Multiset.erase_le_erase P' hM'
      rwa [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self P'),
        Multiset.erase_singleton, add_zero] at this
    obtain ⟨B', hB'⟩ : ∃ B' : Fin n ⊕ Bool → (Fin n → Bool) → Bool,
        ∀ k, B' k = if k ∈ m then sg A0 η k else Bc k := ⟨_, fun _ => rfl⟩
    have hp' : PT B' m (Bc P') := by
      rw [hBP]
      exact hua.congr (fun k hk => by simp only [hB', hk, ite_true])
    have hsub := h.subst hp' hPM (fun i hi => by
      have := (hsubm i (Multiset.mem_of_le hEr hi)).2
      simp only [hB', this, ite_false])
    refine form1 hess (ε := fun k => if k ∈ m then η k else ε k) ?_ (hsub.congr ?_)
    · calc M'.erase P' + m ≤ pool0 n - m + m := add_le_add hEr le_rfl
        _ = pool0 n := tsub_add_cancel_of_le hm
    · intro k hk
      by_cases hkm : k ∈ m
      · funext x
        simp only [hB', sg, hkm, ite_true]
      · have hk' : k ∈ M'.erase P' := by
          rcases Multiset.mem_add.mp hk with h | h
          · exact h
          · exact absurd h hkm
        obtain ⟨⟨j, rfl⟩, -⟩ := hsubm k (Multiset.mem_of_le hEr hk')
        funext x
        simp only [hB', hkm, ite_false, hBi, sg]
  · have hle : M' ≤ pool0 n - m := by
      rw [add_comm, Multiset.singleton_add] at hM'
      exact (Multiset.le_cons_of_notMem hPM).mp hM'
    refine form1 hess (ε := ε) (hle.trans tsub_le_self) (h.congr ?_)
    intro k hk
    obtain ⟨⟨j, rfl⟩, -⟩ := hsubm k (Multiset.mem_of_le hle hk)
    exact hBi j

theorem phase0 {f : (Fin n → Bool) → Bool} (hess : Ess f) {M : Multiset (Fin n ⊕ Bool)}
    (hM : M ≤ pool0 n) (hf : NT A0 M f) : PT A0 (pool0 n) f := by
  obtain ⟨ε, hε⟩ := hf.signed (Multiset.nodup_of_le hM nodup_pool0)
  exact form1 hess hM hε

theorem mixed {f : (Fin n → Bool) → Bool}
    (hmono : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (hess : Ess f) {m M : Multiset (Fin n ⊕ Bool)} {a : (Fin n → Bool) → Bool}
    (hm : m ≤ pool0 n) {η : Fin n ⊕ Bool → Bool} (hη : PT (sg A0 η) m a)
    {ε : Fin n ⊕ Bool → Bool} (hε : PT (sg (A1 a) ε) M f) {bP bQ : Bool} (hb : bP ≠ bQ)
    (hM : M ≤ pool0 n - m + {Sum.inr bP} + {Sum.inr bQ}) (hP : Sum.inr bP ∈ M)
    (hQ : Sum.inr bQ ∈ M) (hεPQ : ε (Sum.inr bQ) = !(ε (Sum.inr bP)))
    {i : Fin n} {x0 x1 : Fin n → Bool} (h0 : f x0 = false) (h1 : f x1 = true)
    (e0 : x0 i = false) (hne : ∀ j, j ≠ i → x0 j = x1 j)
    (k1 : sg (A1 a) ε (Sum.inr bP) x1 = true) (k0 : sg (A1 a) ε (Sum.inr bP) x0 = false) :
    PT A0 (pool0 n) f := by
  classical
  have hPQ : (Sum.inr bP : Fin n ⊕ Bool) ≠ Sum.inr bQ := fun e => hb (Sum.inr.inj e)
  have hpool := nodup_pool1 m (inr_notMem bP) (inr_notMem bQ) hPQ
  have hND : M.Nodup := Multiset.nodup_of_le hM hpool
  have hadep : ∀ x y : Fin n → Bool, (∀ j, Sum.inl j ∈ m → x j = y j) → a x = a y :=
    fun x y hxy => hη.dep x y (fun k hk => by
      obtain ⟨j, rfl⟩ := mem_pool0.mp (Multiset.mem_of_le hm hk)
      simp only [sg, A0, hxy j hk])
  obtain ⟨T, hT, hfT⟩ := hε.formal
  have hyp : Hyp (Sum.inr bP) (Sum.inr bQ) T := by
    intro β hβ
    obtain ⟨y0, hy0⟩ : ∃ y0 : Fin n → Bool, ∀ j, y0 j = if Sum.inl j ∈ m then x0 j
        else Bool.xor (β (Sum.inl j)) (ε (Sum.inl j)) := ⟨_, fun _ => rfl⟩
    obtain ⟨y1, hy1⟩ : ∃ y1 : Fin n → Bool, ∀ j, y1 j = if Sum.inl j ∈ m then x1 j
        else Bool.xor (β (Sum.inl j)) (ε (Sum.inl j)) := ⟨_, fun _ => rfl⟩
    have ha0 : a y0 = a x0 := hadep _ _ (fun j hj => by simp only [hy0, hj, ite_true])
    have ha1 : a y1 = a x1 := hadep _ _ (fun j hj => by simp only [hy1, hj, ite_true])
    have hf0 : f y0 = T (Function.update (Function.update β (Sum.inr bP) false)
        (Sum.inr bQ) true) := by
      rw [hfT]
      apply hT.dep
      intro k hk
      rcases mem_pool1 (Multiset.mem_of_le hM hk) with ⟨⟨j, rfl⟩, -, hjm⟩ | rfl | rfl
      · have hne1 : (Sum.inl j : Fin n ⊕ Bool) ≠ Sum.inr bP := by
          intro e
          cases e
        have hne2 : (Sum.inl j : Fin n ⊕ Bool) ≠ Sum.inr bQ := by
          intro e
          cases e
        simp only [pr, sg, A1, hy0, hjm, ite_false, Function.update_of_ne hne1,
          Function.update_of_ne hne2]
        cases β (Sum.inl j) <;> cases ε (Sum.inl j) <;> rfl
      · simp only [pr, Function.update_of_ne hPQ, Function.update_self]
        have : sg (A1 a) ε (Sum.inr bP) y0 = sg (A1 a) ε (Sum.inr bP) x0 := by
          simp only [sg, A1, ha0]
        rw [this, k0]
      · simp only [pr, Function.update_self]
        have : sg (A1 a) ε (Sum.inr bQ) y0 = !(sg (A1 a) ε (Sum.inr bP) x0) := by
          simp only [sg, A1, ha0, hεPQ]
          cases a x0 <;> cases ε (Sum.inr bP) <;> rfl
        rw [this, k0]
        rfl
    have hf1 : f y1 = T (Function.update (Function.update β (Sum.inr bP) true)
        (Sum.inr bQ) false) := by
      rw [hfT]
      apply hT.dep
      intro k hk
      rcases mem_pool1 (Multiset.mem_of_le hM hk) with ⟨⟨j, rfl⟩, -, hjm⟩ | rfl | rfl
      · have hne1 : (Sum.inl j : Fin n ⊕ Bool) ≠ Sum.inr bP := by
          intro e
          cases e
        have hne2 : (Sum.inl j : Fin n ⊕ Bool) ≠ Sum.inr bQ := by
          intro e
          cases e
        simp only [pr, sg, A1, hy1, hjm, ite_false, Function.update_of_ne hne1,
          Function.update_of_ne hne2]
        cases β (Sum.inl j) <;> cases ε (Sum.inl j) <;> rfl
      · simp only [pr, Function.update_of_ne hPQ, Function.update_self]
        have : sg (A1 a) ε (Sum.inr bP) y1 = sg (A1 a) ε (Sum.inr bP) x1 := by
          simp only [sg, A1, ha1]
        rw [this, k1]
      · simp only [pr, Function.update_self]
        have : sg (A1 a) ε (Sum.inr bQ) y1 = !(sg (A1 a) ε (Sum.inr bP) x1) := by
          simp only [sg, A1, ha1, hεPQ]
          cases a x1 <;> cases ε (Sum.inr bP) <;> rfl
        rw [this, k1]
        rfl
    have hy01 : ∀ j, y0 j = true → y1 j = true := by
      intro j hj
      by_cases hjm : Sum.inl j ∈ m
      · simp only [hy0, hy1, hjm, ite_true] at hj ⊢
        by_cases hji : j = i
        · rw [hji, e0] at hj
          exact Bool.noConfusion hj
        · rw [← hne j hji]
          exact hj
      · simp only [hy0, hy1, hjm, ite_false] at hj ⊢
        exact hj
    have := hmono y0 y1 hy01
    rw [hf0, hf1] at this
    exact this hβ
  obtain ⟨T', hTOC, hag⟩ := hT.merge hPQ hND hP hQ hyp
  have hfT' : ∀ x, f x = T' (fun k => sg (A1 a) ε k x) := fun x => by
    rw [hfT x]
    apply hag
    simp only [sg, A1, hεPQ]
    cases a x <;> cases ε (Sum.inr bP) <;> rfl
  rcases hTOC with ⟨c, rfl⟩ | ⟨M', hM', hT'⟩
  · exfalso
    have h0' : c = false := (hfT' x0).symm.trans h0
    have h1' : c = true := (hfT' x1).symm.trans h1
    rw [h0'] at h1'
    exact Bool.noConfusion h1'
  · have hf' : PT (sg (A1 a) ε) M' f := by
      have := hT'.unformal (sg (A1 a) ε)
      have e : (fun x => T' (fun k => sg (A1 a) ε k x)) = f := (funext hfT').symm
      rw [e] at this
      exact this
    have hEr : M.erase (Sum.inr bQ) ≤ pool0 n - m + {Sum.inr bP} := by
      have := Multiset.erase_le_erase (Sum.inr bQ) hM
      rwa [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _),
        Multiset.erase_singleton, add_zero] at this
    exact finish1 hess hm (signed_flip hη (ε (Sum.inr bP))) (Bc := sg (A1 a) ε) (ε := ε)
      (P' := Sum.inr bP) (fun j => by funext x; rfl) (by funext x; rfl) (hM'.trans hEr) hf'

theorem phase1 {f : (Fin n → Bool) → Bool}
    (hmono : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (hess : Ess f) {m : Multiset (Fin n ⊕ Bool)} {a : (Fin n → Bool) → Bool}
    (hm : m ≤ pool0 n) (ha : NT A0 m a) {M : Multiset (Fin n ⊕ Bool)}
    (hM : M ≤ pool0 n - m + {Sum.inr false} + {Sum.inr true}) (hf : NT (A1 a) M f) :
    PT A0 (pool0 n) f ∨ Form2 f := by
  classical
  have hpq : (Sum.inr false : Fin n ⊕ Bool) ≠ Sum.inr true :=
    fun e => Bool.noConfusion (Sum.inr.inj e)
  have hpool := nodup_pool1 m (inr_notMem false) (inr_notMem true) hpq
  have hND : M.Nodup := Multiset.nodup_of_le hM hpool
  have hmnd : m.Nodup := Multiset.nodup_of_le hm nodup_pool0
  obtain ⟨η, hη⟩ := ha.signed hmnd
  obtain ⟨ε, hε⟩ := hf.signed hND
  have hadep : ∀ x y : Fin n → Bool, (∀ j, Sum.inl j ∈ m → x j = y j) → a x = a y :=
    fun x y hxy => hη.dep x y (fun k hk => by
      obtain ⟨j, rfl⟩ := mem_pool0.mp (Multiset.mem_of_le hm hk)
      simp only [sg, A0, hxy j hk])
  by_cases hq : (Sum.inr true : Fin n ⊕ Bool) ∈ M
  swap
  · left
    have hle : M ≤ pool0 n - m + {Sum.inr false} := by
      rw [add_comm _ ({Sum.inr true} : Multiset (Fin n ⊕ Bool)), Multiset.singleton_add] at hM
      exact (Multiset.le_cons_of_notMem hq).mp hM
    exact finish1 hess hm (signed_flip hη (ε (Sum.inr false))) (Bc := sg (A1 a) ε) (ε := ε)
      (P' := Sum.inr false) (fun j => by funext x; rfl) (by funext x; rfl) hle hε
  by_cases hp : (Sum.inr false : Fin n ⊕ Bool) ∈ M
  swap
  · left
    have hle : M ≤ pool0 n - m + {Sum.inr true} := by
      rw [add_right_comm, add_comm _ ({Sum.inr false} : Multiset (Fin n ⊕ Bool)),
        Multiset.singleton_add] at hM
      exact (Multiset.le_cons_of_notMem hp).mp hM
    exact finish1 hess hm (signed_flip hη (ε (Sum.inr true))) (Bc := sg (A1 a) ε) (ε := ε)
      (P' := Sum.inr true) (fun j => by funext x; rfl) (by funext x; rfl) hle hε
  by_cases hpq' : ε (Sum.inr false) = ε (Sum.inr true)
  · right
    have hu := signed_flip hη (ε (Sum.inr false))
    obtain ⟨u, hudef⟩ : ∃ u : (Fin n → Bool) → Bool,
        ∀ x, u x = Bool.xor (a x) (ε (Sum.inr false)) := ⟨_, fun _ => rfl⟩
    have hu' : PT (sg A0 (fun k => Bool.xor (η k) (ε (Sum.inr false)))) m u := by
      have e : u = fun x => Bool.xor (a x) (ε (Sum.inr false)) := funext hudef
      rw [e]
      exact hu
    have hBp : ∀ x, sg (A1 a) ε (Sum.inr false) x = u x := fun x => by
      rw [hudef]
      rfl
    have hBq : ∀ x, sg (A1 a) ε (Sum.inr true) x = u x := fun x => by
      rw [hudef, hpq']
      rfl
    have hout : ∀ i : Fin n, Sum.inl i ∉ m → Sum.inl i ∈ M ∧ ε (Sum.inl i) = false := by
      intro i him
      obtain ⟨x0, x1, h0, h1, e0, e1, hne⟩ := hess i
      have hax : a x0 = a x1 := hadep _ _ (fun j hj => hne j (fun e => him (e ▸ hj)))
      have hux : u x0 = u x1 := by rw [hudef, hudef, hax]
      obtain ⟨k, hk, k1, k0⟩ := hε.leafArg h0 h1
      rcases mem_pool1 (Multiset.mem_of_le hM hk) with ⟨⟨j, rfl⟩, -, hjm⟩ | rfl | rfl
      · have hj : j = i := by
          by_contra hji
          simp only [sg, A1] at k1 k0
          rw [hne j hji] at k0
          rw [k0] at k1
          exact Bool.noConfusion k1
        subst hj
        refine ⟨hk, ?_⟩
        simp only [sg, A1, e1] at k1
        revert k1
        cases ε (Sum.inl j) <;> simp
      · rw [hBp] at k1 k0
        rw [hux, k1] at k0
        exact Bool.noConfusion k0
      · rw [hBq] at k1 k0
        rw [hux, k1] at k0
        exact Bool.noConfusion k0
    have hin : ∀ i : Fin n, Sum.inl i ∈ m →
        Bool.xor (η (Sum.inl i)) (ε (Sum.inr false)) = false := by
      intro i him
      by_contra hc
      have hc' : Bool.xor (η (Sum.inl i)) (ε (Sum.inr false)) = true := by simpa using hc
      obtain ⟨x0, x1, h0, h1, e0, e1, hne⟩ := hess i
      have hux : u x1 = true → u x0 = true := hu'.mono x1 x0 (fun k hk hk1 => by
        obtain ⟨j, rfl⟩ := mem_pool0.mp (Multiset.mem_of_le hm hk)
        by_cases hji : j = i
        · rw [hji] at hk1
          simp only [sg, A0, e1, hc'] at hk1
          exact absurd hk1 (by decide)
        · simp only [sg, A0] at hk1 ⊢
          rw [hne j hji]
          exact hk1)
      obtain ⟨k, hk, k1, k0⟩ := hε.leafArg h0 h1
      rcases mem_pool1 (Multiset.mem_of_le hM hk) with ⟨⟨j, rfl⟩, -, hjm⟩ | rfl | rfl
      · have hji : j ≠ i := fun e => hjm (e ▸ him)
        simp only [sg, A1] at k1 k0
        rw [hne j hji] at k0
        rw [k0] at k1
        exact Bool.noConfusion k1
      · rw [hBp] at k1 k0
        rw [hux k1] at k0
        exact Bool.noConfusion k0
      · rw [hBq] at k1 k0
        rw [hux k1] at k0
        exact Bool.noConfusion k0
    have hPTu : PT A0 m u := hu'.congr (fun k hk => by
      obtain ⟨j, rfl⟩ := mem_pool0.mp (Multiset.mem_of_le hm hk)
      funext x
      simp only [sg, hin j hk, Bool.xor_false])
    have hPTf : PT (A1 u) M f := hε.congr (fun k hk => by
      rcases mem_pool1 (Multiset.mem_of_le hM hk) with ⟨⟨j, rfl⟩, -, hjm⟩ | rfl | rfl
      · funext x
        simp only [sg, A1, (hout j hjm).2, Bool.xor_false]
      · funext x
        rw [hBp]
        rfl
      · funext x
        rw [hBq]
        rfl)
    have hMe : M = pool0 n - m + {Sum.inr false} + {Sum.inr true} :=
      le_antisymm hM ((Multiset.le_iff_subset hpool).mpr (fun k hk => by
        rcases mem_pool1 hk with ⟨⟨j, rfl⟩, -, hjm⟩ | rfl | rfl
        · exact (hout j hjm).1
        · exact hp
        · exact hq))
    exact ⟨m, u, hm, hPTu, by rw [← hMe]; exact hPTf⟩
  · left
    obtain ⟨k0', hk0'⟩ := Multiset.exists_mem_of_ne_zero ha.ne_zero
    obtain ⟨i, rfl⟩ := mem_pool0.mp (Multiset.mem_of_le hm hk0')
    obtain ⟨x0, x1, h0, h1, e0, e1, hne⟩ := hess i
    obtain ⟨k, hk, k1, k0⟩ := hε.leafArg h0 h1
    have hεne : ε (Sum.inr true) = !(ε (Sum.inr false)) := by
      revert hpq'
      cases ε (Sum.inr false) <;> cases ε (Sum.inr true) <;> simp
    rcases mem_pool1 (Multiset.mem_of_le hM hk) with ⟨⟨j, rfl⟩, -, hjm⟩ | rfl | rfl
    · exfalso
      have hji : j ≠ i := fun e => hjm (e ▸ hk0')
      simp only [sg, A1] at k1 k0
      rw [hne j hji] at k0
      rw [k0] at k1
      exact Bool.noConfusion k1
    · exact mixed hmono hess hm hη hε (bP := false) (bQ := true) (by decide) hM hp hq hεne
        h0 h1 e0 hne k1 k0
    · have hM2 : M ≤ pool0 n - m + {Sum.inr true} + {Sum.inr false} := by
        rw [add_right_comm]
        exact hM
      have hεne2 : ε (Sum.inr false) = !(ε (Sum.inr true)) := by
        rw [hεne]
        simp
      exact mixed hmono hess hm hη hε (bP := true) (bQ := false) (by decide) hM2 hq hp hεne2
        h0 h1 e0 hne k1 k0

end ends

section proc

variable {n : ℕ}

def Good (B : Fin n ⊕ Bool → (Fin n → Bool) → Bool) (pool : Multiset (Fin n ⊕ Bool))
    (s : Multiset ((Fin n → Bool) → Bool)) : Prop :=
  ∃ t : Multiset (Multiset (Fin n ⊕ Bool) × ((Fin n → Bool) → Bool)),
    t.map Prod.snd = s ∧ (∀ p ∈ t, NT B p.1 p.2) ∧ (t.map Prod.fst).sum ≤ pool

theorem Good.extract {B : Fin n ⊕ Bool → (Fin n → Bool) → Bool} {pool : Multiset (Fin n ⊕ Bool)}
    {s : Multiset ((Fin n → Bool) → Bool)} {a : (Fin n → Bool) → Bool}
    (h : Good B pool (s + {a})) : ∃ m, NT B m a ∧ m ≤ pool ∧ Good B (pool - m) s := by
  obtain ⟨t, ht, hnt, hsum⟩ := h
  have ha : a ∈ t.map Prod.snd := by
    rw [ht]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self a))
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hp
  rw [Multiset.map_cons, add_comm, Multiset.singleton_add] at ht
  have ht' : t'.map Prod.snd = s := (Multiset.cons_inj_right _).mp ht
  rw [Multiset.map_cons, Multiset.sum_cons] at hsum
  refine ⟨p.1, hnt p (Multiset.mem_cons_self p t'), le_trans (Multiset.le_add_right _ _) hsum,
    t', ht', fun q hq => hnt q (Multiset.mem_cons_of_mem hq), ?_⟩
  exact le_tsub_of_add_le_left hsum

theorem Good.insert {B : Fin n ⊕ Bool → (Fin n → Bool) → Bool} {pool : Multiset (Fin n ⊕ Bool)}
    {s : Multiset ((Fin n → Bool) → Bool)} (h : Good B pool s) {m : Multiset (Fin n ⊕ Bool)}
    {g : (Fin n → Bool) → Bool} (hg : NT B m g) : Good B (pool + m) (s + {g}) := by
  obtain ⟨t, ht, hnt, hsum⟩ := h
  refine ⟨(m, g) ::ₘ t, ?_, ?_, ?_⟩
  · rw [Multiset.map_cons, ht, add_comm, Multiset.singleton_add]
  · intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · exact hg
    · exact hnt p hp
  · rw [Multiset.map_cons, Multiset.sum_cons, add_comm]
    exact add_le_add hsum le_rfl

theorem Good.mono {B : Fin n ⊕ Bool → (Fin n → Bool) → Bool} {pool pool' : Multiset (Fin n ⊕ Bool)}
    {s : Multiset ((Fin n → Bool) → Bool)} (h : Good B pool s) (hp : pool ≤ pool') :
    Good B pool' s := by
  obtain ⟨t, ht, hnt, hsum⟩ := h
  exact ⟨t, ht, hnt, hsum.trans hp⟩

theorem Good.congr {B B' : Fin n ⊕ Bool → (Fin n → Bool) → Bool} {pool : Multiset (Fin n ⊕ Bool)}
    {s : Multiset ((Fin n → Bool) → Bool)} (h : Good B pool s)
    (hB : ∀ k ∈ pool, B k = B' k) : Good B' pool s := by
  obtain ⟨t, ht, hnt, hsum⟩ := h
  refine ⟨t, ht, fun p hp => (hnt p hp).congr (fun k hk => hB k ?_), hsum⟩
  obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hp
  rw [Multiset.map_cons, Multiset.sum_cons] at hsum
  exact Multiset.mem_of_le (le_trans (Multiset.le_add_right _ _) hsum) hk

theorem Good.neg {B : Fin n ⊕ Bool → (Fin n → Bool) → Bool} {pool : Multiset (Fin n ⊕ Bool)}
    {s : Multiset ((Fin n → Bool) → Bool)} {a : (Fin n → Bool) → Bool}
    (h : Good B pool (s + {a})) : Good B pool (s + {fun x => !(a x)}) := by
  obtain ⟨m, hm, hle, hg⟩ := h.extract
  have := hg.insert hm.neg
  rwa [tsub_add_cancel_of_le hle] at this

theorem Good.bin {B : Fin n ⊕ Bool → (Fin n → Bool) → Bool} {pool : Multiset (Fin n ⊕ Bool)}
    {s : Multiset ((Fin n → Bool) → Bool)} {a d : (Fin n → Bool) → Bool}
    (h : Good B pool (s + {a} + {d})) (o : Bool) :
    Good B pool (s + {fun x => bop o (a x) (d x)}) := by
  obtain ⟨m2, hm2, hle2, hg2⟩ := h.extract
  obtain ⟨m1, hm1, hle1, hg1⟩ := hg2.extract
  have := hg1.insert (hm1.bin hm2 o)
  refine this.mono ?_
  calc pool - m2 - m1 + (m1 + m2) = (pool - m2 - m1 + m1) + m2 := by rw [add_assoc]
    _ = pool - m2 + m2 := by rw [tsub_add_cancel_of_le hle1]
    _ = pool := tsub_add_cancel_of_le hle2
    _ ≤ pool := le_rfl

def P1 (s : Multiset ((Fin n → Bool) → Bool)) : Prop :=
  ∃ (m : Multiset (Fin n ⊕ Bool)) (a : (Fin n → Bool) → Bool), m ≤ pool0 n ∧ NT A0 m a ∧
    Good (A1 a) (pool0 n - m + {Sum.inr false} + {Sum.inr true}) s

theorem dup {s : Multiset ((Fin n → Bool) → Bool)} {a : (Fin n → Bool) → Bool}
    (h : Good A0 (pool0 n) (s + {a})) : P1 (s + {a} + {a}) := by
  obtain ⟨m, hm, hle, hg⟩ := h.extract
  refine ⟨m, a, hle, hm, ?_⟩
  have hg' : Good (A1 a) (pool0 n - m) s := hg.congr (fun k hk => by
    obtain ⟨i, rfl⟩ := mem_pool0.mp (Multiset.mem_of_le tsub_le_self hk)
    rfl)
  exact (hg'.insert (NT.leaf (B := A1 a) (Sum.inr false))).insert (NT.leaf (B := A1 a) (Sum.inr true))

def R0 (n : ℕ) : ℕ → ℕ → ℕ → Multiset ((Fin n → Bool) → Bool) → Prop :=
  fun _ _ r s => (r = 0 ∧ Good A0 (pool0 n) s) ∨ (r = 1 ∧ P1 s) ∨ 2 ≤ r

theorem R0_base : R0 n 0 0 0 ((Finset.univ : Finset (Fin n)).val.map (fun i => fun x : Fin n → Bool => x i)) := by
  refine Or.inl ⟨rfl, (pool0 n).map (fun k => ({k}, A0 k)), ?_, ?_, ?_⟩
  · rw [Multiset.map_map, pool0, Multiset.map_map]
    rfl
  · intro p hp
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hp
    exact NT.leaf k
  · rw [Multiset.map_map]
    exact le_of_eq (Multiset.sum_map_singleton (pool0 n))

theorem R0_neg (i j r : ℕ) (s : Multiset ((Fin n → Bool) → Bool)) (a : (Fin n → Bool) → Bool)
    (h : R0 n i j r (s + {a})) :
    R0 n i (j + 1) r (s + {fun x => !(a x)}) ∧
    R0 n i (j + 1) (r + 1) (s + {a} + {fun x => !(a x)}) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · refine ⟨Or.inl ⟨rfl, h.neg⟩, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
    obtain ⟨m, a', hm, ha', hg⟩ := dup h
    exact ⟨m, a', hm, ha', hg.neg⟩
  · refine ⟨Or.inr (Or.inl ⟨rfl, ?_⟩), Or.inr (Or.inr (by omega))⟩
    obtain ⟨m, a', hm, ha', hg⟩ := h
    exact ⟨m, a', hm, ha', hg.neg⟩
  · exact ⟨Or.inr (Or.inr h), Or.inr (Or.inr (by omega))⟩

theorem R0_bin (i j r : ℕ) (s : Multiset ((Fin n → Bool) → Bool)) (a d : (Fin n → Bool) → Bool)
    (h : R0 n i j r (s + {a} + {d})) (o : Bool) :
    R0 n (i + 1) j r (s + {fun x => bop o (a x) (d x)}) ∧
    R0 n (i + 1) j (r + 1) (s + {a} + {fun x => bop o (a x) (d x)}) ∧
    R0 n (i + 1) j (r + 1) (s + {d} + {fun x => bop o (a x) (d x)}) ∧
    R0 n (i + 1) j (r + 1 + 1) (s + {a} + {d} + {fun x => bop o (a x) (d x)}) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · refine ⟨Or.inl ⟨rfl, h.bin o⟩, Or.inr (Or.inl ⟨rfl, ?_⟩), Or.inr (Or.inl ⟨rfl, ?_⟩),
      Or.inr (Or.inr (by omega))⟩
    · have h' : Good A0 (pool0 n) (s + {d} + {a}) := by
        rw [add_right_comm]
        exact h
      obtain ⟨m, a', hm, ha', hg⟩ := dup h'
      have hg' : Good (A1 a') (pool0 n - m + {Sum.inr false} + {Sum.inr true})
          (s + {a} + {a} + {d}) := by
        have e : s + {a} + {a} + {d} = s + {d} + {a} + {a} := by
          rw [add_right_comm (s + {a}) {a} {d}, add_right_comm s {a} {d}]
        rw [e]
        exact hg
      exact ⟨m, a', hm, ha', hg'.bin o⟩
    · obtain ⟨m, a', hm, ha', hg⟩ := dup h
      have hg' : Good (A1 a') (pool0 n - m + {Sum.inr false} + {Sum.inr true})
          (s + {d} + {a} + {d}) := by
        have e : s + {d} + {a} + {d} = s + {a} + {d} + {d} := by
          rw [add_right_comm s {d} {a}]
        rw [e]
        exact hg
      exact ⟨m, a', hm, ha', hg'.bin o⟩
  · refine ⟨Or.inr (Or.inl ⟨rfl, ?_⟩), Or.inr (Or.inr (by omega)), Or.inr (Or.inr (by omega)),
      Or.inr (Or.inr (by omega))⟩
    obtain ⟨m, a', hm, ha', hg⟩ := h
    exact ⟨m, a', hm, ha', hg.bin o⟩
  · exact ⟨Or.inr (Or.inr h), Or.inr (Or.inr (by omega)), Or.inr (Or.inr (by omega)),
      Or.inr (Or.inr (by omega))⟩

theorem R0_final {b u : ℕ} (hb : b + 1 - n ≤ 1) {g : (Fin n → Bool) → Bool}
    (h : R0 n b u (b + 1 - n) {g}) :
    (∃ M, M ≤ pool0 n ∧ NT A0 M g) ∨
    ∃ (m : Multiset (Fin n ⊕ Bool)) (a : (Fin n → Bool) → Bool) (M : Multiset (Fin n ⊕ Bool)),
      m ≤ pool0 n ∧ NT A0 m a ∧ M ≤ pool0 n - m + {Sum.inr false} + {Sum.inr true} ∧
      NT (A1 a) M g := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | h
  · left
    have h' : Good A0 (pool0 n) (0 + {g}) := by
      rw [zero_add]
      exact h
    obtain ⟨M, hM, hle, -⟩ := h'.extract
    exact ⟨M, hle, hM⟩
  · right
    obtain ⟨m, a, hm, ha, hg⟩ := h
    have h' : Good (A1 a) (pool0 n - m + {Sum.inr false} + {Sum.inr true}) (0 + {g}) := by
      rw [zero_add]
      exact hg
    obtain ⟨M, hM, hle, -⟩ := h'.extract
    exact ⟨m, a, M, hm, ha, hle, hM⟩
  · omega

end proc

section bridge

variable {n : ℕ}

def lv (S : Finset (Fin n)) : Multiset ((Fin n → Bool) → Bool) :=
  S.val.map (fun i => fun x : Fin n → Bool => x i)

theorem tree_of_form1 {f : (Fin n → Bool) → Bool} (h : PT A0 (pool0 n) f) :
    Tree (lv Finset.univ) f := by
  have := h.toTree
  rw [pool0, Multiset.map_map] at this
  exact this

theorem tree_of_form2 {f : (Fin n → Bool) → Bool} (h : Form2 f) :
    ∃ S Sc : Finset (Fin n), (∀ i, i ∈ Sc ↔ i ∉ S) ∧ ∃ u : (Fin n → Bool) → Bool,
      Tree (lv S) u ∧ Tree (lv Sc + {u} + {u}) f := by
  classical
  obtain ⟨m, u, hm, hu, hf⟩ := h
  have hmnd : m.Nodup := Multiset.nodup_of_le hm nodup_pool0
  have e1 : m = (Finset.univ.filter (fun i : Fin n => Sum.inl i ∈ m)).val.map Sum.inl := by
    refine (Multiset.Nodup.ext hmnd
      (Multiset.Nodup.map Sum.inl_injective (Finset.nodup _))).mpr ?_
    intro k
    constructor
    · intro hk
      obtain ⟨i, rfl⟩ := mem_pool0.mp (Multiset.mem_of_le hm hk)
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hk⟩), rfl⟩
    · intro hk
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hk
      exact (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2
  have e2 : pool0 n - m =
      (Finset.univ.filter (fun i : Fin n => Sum.inl i ∉ m)).val.map Sum.inl := by
    refine (Multiset.Nodup.ext (Multiset.nodup_of_le tsub_le_self nodup_pool0)
      (Multiset.Nodup.map Sum.inl_injective (Finset.nodup _))).mpr ?_
    intro k
    constructor
    · intro hk
      have := (Multiset.mem_sub_of_nodup nodup_pool0).mp hk
      obtain ⟨i, rfl⟩ := mem_pool0.mp this.1
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, this.2⟩), rfl⟩
    · intro hk
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hk
      exact (Multiset.mem_sub_of_nodup nodup_pool0).mpr
        ⟨mem_pool0.mpr ⟨i, rfl⟩, (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2⟩
  refine ⟨Finset.univ.filter (fun i : Fin n => Sum.inl i ∈ m),
    Finset.univ.filter (fun i : Fin n => Sum.inl i ∉ m), ?_, u, ?_, ?_⟩
  · intro i
    simp
  · have := hu.toTree
    rw [e1, Multiset.map_map] at this
    exact this
  · have := hf.toTree
    rw [Multiset.map_add, Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton,
      e2, Multiset.map_map] at this
    exact this

theorem run_tree {R : ℕ → Multiset ((Fin n → Bool) → Bool) → Prop}
    (hbin : ∀ i s a d, R i (s + {a} + {d}) →
      R (i + 1) (s + {fun x => a x && d x}) ∧ R (i + 1) (s + {fun x => a x || d x}))
    {a : Multiset ((Fin n → Bool) → Bool)} {g : (Fin n → Bool) → Bool} (h : Tree a g) :
    ∀ i s, R i (s + a) → ∃ i', R i' (s + {g}) ∧ i' + 1 = i + Multiset.card a := by
  refine h (fun a g => ∀ i s, R i (s + a) →
    ∃ i', R i' (s + {g}) ∧ i' + 1 = i + Multiset.card a) ?_ ?_
  · intro g i s hR
    exact ⟨i, hR, by simp⟩
  · intro a b u v iha ihb
    have key : ∀ i s, R i (s + (a + b)) →
        ∃ i2, R i2 (s + {u} + {v}) ∧ i2 + 1 + 1 = i + Multiset.card (a + b) := by
      intro i s hR
      have h1 : R i (s + b + a) := by
        rw [add_assoc, add_comm b a]
        exact hR
      obtain ⟨i1, hR1, e1⟩ := iha i (s + b) h1
      have h2 : R i1 (s + {u} + b) := by
        rw [add_right_comm]
        exact hR1
      obtain ⟨i2, hR2, e2⟩ := ihb i1 (s + {u}) h2
      exact ⟨i2, hR2, by rw [Multiset.card_add]; omega⟩
    refine ⟨?_, ?_⟩
    · intro i s hR
      obtain ⟨i2, hR2, e⟩ := key i s hR
      exact ⟨i2 + 1, (hbin i2 s u v hR2).1, e⟩
    · intro i s hR
      obtain ⟨i2, hR2, e⟩ := key i s hR
      exact ⟨i2 + 1, (hbin i2 s u v hR2).2, e⟩

theorem card_lv (S : Finset (Fin n)) : Multiset.card (lv S) = S.card := by
  simp [lv]

end bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped Classical

private theorem classify {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool)
    (mono : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (ess : ∀ i : Fin n, ∃ x, f (Function.update x i false) = false ∧
      f (Function.update x i true) = true)
    (C : Circuit) (fan : FanInTwo C) (ev : ∀ x, C.eval (List.ofFn x) = f x)
    (budget : (C.gates.filter (fun g => g.op ≠ GateOp.not)).length ≤ n) :
    Tree (lv Finset.univ) f ∨
      ∃ S Sc : Finset (Fin n), (∀ i, i ∈ Sc ↔ i ∉ S) ∧ ∃ u,
        Tree (lv S) u ∧ Tree (lv Sc + {u} + {u}) f := by
  classical
  have essential : ∀ i : Fin n, ∃ x, f (Function.update x i false) ≠
      f (Function.update x i true) := by
    intro i
    obtain ⟨x, h0, h1⟩ := ess i
    exact ⟨x, by simp [h0, h1]⟩
  have hess : Ess f := by
    intro i
    obtain ⟨x, h0, h1⟩ := ess i
    exact ⟨_, _, h0, h1, by simp, by simp, fun j hj => by simp [hj]⟩
  have nonconst : ¬ ∃ v : Bool, f = fun _ => v := by
    rintro ⟨v, hv⟩
    obtain ⟨x, hx⟩ := essential ⟨0, hn⟩
    exact hx (by rw [hv])
  obtain ⟨b, hb, u, _, S, prog, hf⟩ := normalize C fan ev nonconst
  have inputsEq : inputs n = start n := (start_image n).symm
  rw [inputsEq] at prog
  obtain ⟨I, hI, dep, i, hi, j, _, r, run⟩ :=
    schedule prog {f} (Finset.singleton_subset_iff.mpr hf)
  have initial := essential_full f I hI
    (fun x y hxy => dep x y hxy f (Finset.mem_singleton_self f)) essential
  rw [initial] at run
  have ledger := count run
  simp only [Finset.card_val, Finset.card_singleton, start_card] at ledger
  have used : r = i + 1 - n := by omega
  subst r
  have hR := liftRun run (R0 n) R0_base
      (by
        intro ii jj rr s a k h
        have := R0_neg ii jj rr s a h
        cases k
        · simpa [keep, cost] using this.1
        · simpa [keep, cost] using this.2)
      (by
        intro ii jj rr s a d k l h
        have h' : R0 n ii jj rr (s + {a} + {d}) := by
          rw [add_assoc]
          exact h
        have hA := R0_bin ii jj rr s a d h' false
        have hO := R0_bin ii jj rr s a d h' true
        cases k <;> cases l
        · simpa [bop, keep, cost] using And.intro hA.1 hO.1
        · simpa [bop, keep, cost] using And.intro hA.2.2.1 hO.2.2.1
        · simpa [bop, keep, cost] using And.intro hA.2.1 hO.2.1
        · simpa [bop, keep, cost] using And.intro hA.2.2.2 hO.2.2.2)
  rcases R0_final (by omega) hR with ⟨M, hM, hNT⟩ | ⟨m, a, M, hm, ha, hM, hNT⟩
  · exact Or.inl (tree_of_form1 (phase0 hess hM hNT))
  · rcases phase1 mono hess hm ha hM hNT with h1 | h2
    · exact Or.inl (tree_of_form1 h1)
    · exact Or.inr (tree_of_form2 h2)

-- Each member of the multiset has a wire. Equal members may read the same wire.
private abbrev Built (n b : ℕ) (signals : Multiset ((Fin n → Bool) → Bool)) : Prop :=
  ∃ gs : List Gate, Monotone2 ⟨gs, 0⟩ ∧ gs.length ≤ b ∧
    ∀ a ∈ signals, ∃ t < n + gs.length, ∀ x, ((Circuit.mk gs 0).wires (List.ofFn x)).getD t false = a x

private theorem initialBuilt (n : ℕ) : Built n 0 (lv Finset.univ) := by
  refine ⟨[], by simp [Monotone2], by simp, ?_⟩
  intro a ha
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
  refine ⟨i.val, by simp, fun x => ?_⟩
  change (List.ofFn x).getD i.val false = x i
  simp [List.getD_eq_getElem?_getD, i.isLt]

private theorem binaryBuilt {n : ℕ} (i : ℕ) (s : Multiset ((Fin n → Bool) → Bool)) (a d)
    (h : Built n i (s + {a} + {d})) :
    Built n (i+1) (s + {fun x => a x && d x}) ∧
    Built n (i+1) (s + {fun x => a x || d x}) := by
  obtain ⟨gs, legal, size, known⟩ := h
  obtain ⟨p, _, rp⟩ := known a (by simp)
  obtain ⟨q, _, rq⟩ := known d (by simp)
  have step (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
      (v : (Fin n → Bool) → Bool) (hv : ∀ x, op.eval [a x, d x] = v x) :
      Built n (i+1) (s + {v}) := by
    let g : Gate := ⟨op, [p,q]⟩
    let next := gs ++ [g]
    have run (x : Fin n → Bool) : (Circuit.mk next 0).wires (List.ofFn x) =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [v x] := by
      simp [Circuit.wires, next, g, List.foldl_append] at rp rq ⊢
      rw [rp x, rq x, hv]
    have len (x : Fin n → Bool) : ((Circuit.mk gs 0).wires (List.ofFn x)).length =
        n + gs.length := by simp [L_meta_94760_aux.wires_len, Circuit.size]
    refine ⟨next, ?_, by simp [next]; omega, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact legal z h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨hop, le_rfl⟩
    · intro z hz
      rcases Multiset.mem_add.mp hz with hs | hv'
      · obtain ⟨t, ht, read⟩ := known z (by simp [hs])
        refine ⟨t, by simp [next]; omega, fun x => ?_⟩
        rw [run, List.getD_append _ _ _ _ ((len x).symm ▸ ht), read]
      · obtain rfl := Multiset.mem_singleton.mp hv'
        refine ⟨n+gs.length, by simp [next], fun x => ?_⟩
        rw [run, ← len x]
        simp
  exact ⟨step .and (by simp) _ (by simp [GateOp.eval]),
    step .or (by simp) _ (by simp [GateOp.eval])⟩

private theorem compileShared {n : ℕ} {S Sc : Finset (Fin n)} (hSc : ∀ i, i ∈ Sc ↔ i ∉ S)
    {u f : (Fin n → Bool) → Bool} (hu : Tree (lv S) u) (hf : Tree (lv Sc + {u} + {u}) f) :
    Built n n {f} := by
  have base := initialBuilt n
  have hsplit : (Finset.univ : Finset (Fin n)).val = Sc.val + S.val := by
    refine (Multiset.Nodup.ext Finset.univ.nodup ?_).mpr ?_
    · rw [Multiset.nodup_add]
      refine ⟨Sc.nodup, S.nodup, ?_⟩
      rw [Multiset.disjoint_left]
      intro i hi hi2
      exact (hSc i).mp (Finset.mem_val.mp hi) (Finset.mem_val.mp hi2)
    · intro i
      simp only [Finset.mem_val, Finset.mem_univ, Multiset.mem_add, true_iff]
      by_cases h : i ∈ S
      · exact Or.inr h
      · exact Or.inl ((hSc i).mpr h)
  have hlv : lv (Finset.univ : Finset (Fin n)) = lv Sc + lv S := by
    simp only [lv, hsplit, Multiset.map_add]
  have hcard : n = Sc.card + S.card := by
    have := congrArg Multiset.card hsplit
    simpa using this
  rw [hlv] at base
  obtain ⟨i1, hR1, e1⟩ := run_tree binaryBuilt hu 0 (lv Sc) base
  obtain ⟨gs, legal, size, known⟩ := hR1
  have shared : Built n i1 (0 + (lv Sc + {u} + {u})) := by
    refine ⟨gs, legal, size, ?_⟩
    intro a ha
    exact known a (by simpa using ha)
  obtain ⟨i2, hR2, e2⟩ := run_tree binaryBuilt hf i1 0 shared
  rw [card_lv] at e1
  rw [Multiset.card_add, Multiset.card_add, card_lv, Multiset.card_singleton] at e2
  have hi : i2 = n := by omega
  simpa [hi] using hR2

private theorem compileTree {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Tree (lv Finset.univ) f) :
    Built n (n-1) {f} := by
  have base : Built n 0 (0 + lv Finset.univ) := by simpa using initialBuilt n
  obtain ⟨i, built, e⟩ := run_tree binaryBuilt hf 0 0 base
  rw [card_lv, Finset.card_univ, Fintype.card_fin] at e
  have hi : i = n-1 := by omega
  simpa [hi] using built

private theorem outputBuilt {n b s : ℕ} {f : (Fin n → Bool) → Bool}
    (h : Built n b {f}) (bound : b ≤ s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨gs, legal, size, known⟩ := h
  obtain ⟨t, _, ev⟩ := known f (by simp)
  exact ⟨⟨gs, t⟩, legal, size.trans bound, ev⟩

end PEqualNP.Outside.L_lib_7481_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_lib_7481_aux in
theorem PEqualNP.Outside.L_lib_7481 : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) → (∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i))) → (∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ n + 2 ∧ ∀ x : Fin n → Bool, M.eval (List.ofFn x) = f x) → ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n f s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  classical
  intro n f mono dep ⟨M, hM, msize, mEval⟩ s ⟨C, fan, size, ev⟩
  by_cases enough : M.size ≤ s
  · exact ⟨M, hM, enough, mEval⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hg, op⟩ := hasNot
    obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.mp hg
    have lower := PEqualNP.Outside.L_meta_94760 n f C 1 dep fan ev
      ⟨{k}, by simp, by
        intro t ht
        obtain rfl := Finset.mem_singleton.mp ht
        exact ⟨g, by simpa [hk] using congrArg some ek, op⟩⟩
    by_cases hn : 0 < n
    · have budget : (C.gates.filter (fun a => a.op ≠ GateOp.not)).length ≤ n := by
        have lt : (C.gates.filter (fun a => a.op ≠ GateOp.not)).length < C.gates.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨g, hg, by simp [op]⟩
        change C.gates.length ≤ s at size
        omega
      have ess : ∀ i : Fin n, ∃ x, f (Function.update x i false) = false ∧
          f (Function.update x i true) = true := by
        intro i
        obtain ⟨x, hx⟩ := dep i
        have same : Function.update x i (x i) = x := Function.update_eq_self i x
        have ne : f (Function.update x i false) ≠ f (Function.update x i true) := by
          cases h : x i with
          | false =>
            rw [h] at same
            rw [same]
            simpa only [h, Bool.not_false] using hx
          | true =>
            rw [h] at same
            rw [same]
            simpa only [h, Bool.not_true] using hx.symm
        have order := mono (Function.update x i false) (Function.update x i true) (by
          intro j hj
          by_cases eq : j = i <;> simp_all [Function.update_of_ne])
        exact ⟨x, by cases h0 : f (Function.update x i false) <;>
          cases h1 : f (Function.update x i true) <;> simp_all⟩
      rcases classify hn f mono ess C fan ev budget with tree | ⟨S, Sc, part, u, hu, hf⟩
      · exact outputBuilt (compileTree tree) (by omega)
      · exact outputBuilt (compileShared part hu hf) (by omega)
    · have hz : n = 0 := by omega
      subst n
      let x : Fin 0 → Bool := Fin.elim0
      let op0 : GateOp := if f x then .and else .or
      refine ⟨⟨[⟨op0, []⟩], 0⟩, ?_, by change 1 ≤ s; omega, ?_⟩
      · intro a ha
        obtain rfl := List.mem_singleton.mp ha
        cases h : f x <;> simp [op0, h]
      · intro y
        have e : y = x := Subsingleton.elim _ _
        subst y
        cases h : f x <;> simp [Circuit.eval, Circuit.wires, List.ofFn_zero, op0, h, GateOp.eval]
  · refine ⟨C, ?_, size, ev⟩
    intro g hg
    obtain ⟨ops, arity⟩ := fan g hg
    have hnot : g.op ≠ GateOp.not := fun h => hasNot ⟨g, hg, h⟩
    exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff, hnot] using ops, arity⟩
