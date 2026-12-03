import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115553

-- Ported from 1e5eb9e13b0a942ac6ddbc7036dd2ba104cbfbea, lean/PEqualNP/Outside/L_meta_25705.lean.
-- Renamed the helper namespace and theorem, and matched the posted spacing of the modulo operator.
-- Selected circuit, elimination, probe and packing helpers adapted from
-- a009b0186537f9b5964ce3423d019b199be76de4, lean/PEqualNP/Outside/L_meta_25905.lean.

abbrev F := ZMod 2
abbrev W (k : ℕ) := Fin k → F

def ix {k : ℕ} (hk : 0 < k) (n : ℕ) : Fin k := ⟨n % k, Nat.mod_lt _ hk⟩
def shift {k : ℕ} (hk : 0 < k) (j : Fin k) (s : ℕ) := ix hk (j.val+k-s%k)
def start (b : Bool) : ℕ := if b then 3 else 1
def delay (b : Bool) : ℕ := if b then 2 else 1
def feed (b : Bool) (i : ℕ) := if b then 3*(i+1)+1 else 2*i

def deps {k r : ℕ} (hk : 0 < k) (b : Bool) (i : Fin r) (old : Fin k → Finset (Fin k)) :=
  let mix := fun j : Fin k => old j ∪ old (ix hk (j.val+delay b)) ∪ old (shift hk j (delay b))
  fun j : Fin k => insert (shift hk j (feed b i.val)) (mix j ∪ mix (ix hk (j.val+1)) ∪ mix (ix hk (j.val+2)))

def depRun {k r : ℕ} (hk : 0 < k) (b : Bool) (l : List (Fin r)) :=
  l.foldl (fun old i => deps hk b i old) (fun j => {shift hk j (start b)})

def run {k r : ℕ} (hk : 0 < k) (b : Bool) (name : W k) (c : Fin r → W k) (w : W k) (l : List (Fin r)) :=
  l.foldl (fun z i =>
    let mix := fun j : Fin k => z j + z (ix hk (j.val+delay b)) + z (shift hk j (delay b))
    fun j : Fin k => mix j + (1+mix (ix hk (j.val+1)))*mix (ix hk (j.val+2)) + w (shift hk j (feed b i.val)) + c i j)
    ((fun j => w (shift hk j (start b))) + name)

def Agree {k : ℕ} (S : Finset (Fin k)) (x y : W k) : Prop := ∀ j ∈ S, x j = y j

theorem run_congr {k r : ℕ} (hk : 0 < k) (b : Bool) (name : W k) (c : Fin r → W k) (x y : W k)
    (l : List (Fin r)) (j : Fin k) (h : Agree (depRun hk b l j) x y) :
    run hk b name c x l j = run hk b name c y l j := by
  induction l using List.reverseRecOn generalizing j with
  | nil =>
    change x (shift hk j (start b)) + _ = y (shift hk j (start b)) + _
    rw [h _ (Finset.mem_singleton_self _)]
  | append_singleton l i ih =>
    let D := depRun hk b l
    let mixD := fun a : Fin k => D a ∪ D (ix hk (a.val+delay b)) ∪ D (shift hk a (delay b))
    let mix := fun (w : W k) (a : Fin k) => run hk b name c w l a +
      run hk b name c w l (ix hk (a.val+delay b)) + run hk b name c w l (shift hk a (delay b))
    have he : ∀ a : Fin k, Agree (mixD a) x y → mix x a = mix y a := by
      intro a ha
      unfold mix
      rw [ih a (fun p hp => ha p (by simp [mixD, D, hp])),
        ih (ix hk (a.val+delay b)) (fun p hp => ha p (by simp [mixD, D, hp])),
        ih (shift hk a (delay b)) (fun p hp => ha p (by simp [mixD, D, hp]))]
    simp only [depRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    change Agree (insert _ (mixD j ∪ mixD (ix hk (j.val+1)) ∪ mixD (ix hk (j.val+2)))) x y at h
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change mix x j + (1+mix x (ix hk (j.val+1)))*mix x (ix hk (j.val+2)) + _ + _ =
      mix y j + (1+mix y (ix hk (j.val+1)))*mix y (ix hk (j.val+2)) + _ + _
    rw [he j (fun p hp => h p (by simp [hp])), he (ix hk (j.val+1)) (fun p hp => h p (by simp [hp])),
      he (ix hk (j.val+2)) (fun p hp => h p (by simp [hp])), h _ (Finset.mem_insert_self _ _)]

private def linGen {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun a := ∑ h : Fin m, a h • gen h
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

abbrev Sig (N : ℕ) := (Fin N → Bool) → Bool

def Scheduled (N : ℕ) (k : ℕ) (S : Set (Sig N)) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack N ⟨gs, 0⟩ ∧ FanInTwo ⟨gs, 0⟩ ∧
    ∀ a ∈ S, ∃ i : ℕ, i < N + k ∧
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = a x

theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem startSched (N : ℕ) :
    Scheduled N 0 (Set.range (fun i : Fin N => fun x : Fin N → Bool => x i)) := by
  refine ⟨[], rfl, by simp [ReadsBack], by simp [FanInTwo], ?_⟩
  intro a ha
  obtain ⟨i, rfl⟩ := Set.mem_range.mp ha
  refine ⟨i.val, by simp, fun x => ?_⟩
  change (List.ofFn x).getD i.val false = x i
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem realizeDeps {N k : ℕ} {S : Set (Sig N)} {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : ℕ, i < N + k ∧
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = a x)
    (deps : List (Sig N)) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List ℕ, is.length = deps.length ∧ (∀ i ∈ is, i < N + k) ∧
      ∀ x : Fin N → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false) =
          deps.map (fun a => a x) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun x => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval x, hvals x]

theorem pushSched {N k : ℕ} {S : Set (Sig N)}
    (h : Scheduled N k S) (op : GateOp) (deps : List (Sig N)) (out : Sig N)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ x, out x = op.eval (deps.map fun a => a x)) :
    Scheduled N (k + 1) (insert out S) := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (x : Fin N → Bool) :
      ((Circuit.mk gs 0).wires (List.ofFn x)).length = N + k := by
    rw [wireLength]; simpa using congrArg (N + ·) hgs
  have hsnoc (x : Fin N → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (List.ofFn x) =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [out x] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (List.ofFn x) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false)] =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [out x]
    rw [hvalues x, hval x]
  refine ⟨gs ++ [g], by simp [hgs], ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases hj' : j < gs.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact hr j hj' i hi
    · have heq : j = gs.length := by simp at hj; omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · rw [List.mem_singleton.mp hg']
      exact ⟨hop, by change is.length ≤ 2; simpa only [his] using hlen⟩
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨N + k, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append_right _ _ _ _ (by simp [hlength x])]
      simp [hlength x]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append _ _ _ _ (by simpa [hlength x] using hi), hval' x]

theorem finishFinBits {N k L : ℕ} {S : Set (Sig N)}
    (h : Scheduled N k S) (bits : Fin L → Sig N) (hbits : ∀ p, bits p ∈ S) :
    ∃ (C : Circuit) (out : Fin L → Fin (N + C.size)),
      FanInTwo C ∧ ReadsBack N C ∧ C.size = k ∧
      ∀ (p : Fin L) (x : Fin N → Bool),
        (C.wires (List.ofFn x)).getD (out p).val false = bits p x := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  have hcho : ∀ p : Fin L, ∃ i : Fin (N + gs.length),
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i.val false = bits p x := by
    intro p
    obtain ⟨i, hi, hv⟩ := hw (bits p) (hbits p)
    exact ⟨⟨i, by omega⟩, hv⟩
  choose out hout using hcho
  refine ⟨⟨gs, 0⟩, out, hf, hr, hgs, ?_⟩
  intro p x
  exact hout p x

structure Build {N : ℕ} (A B : Set (Sig N)) (b : ℕ) : Prop where
  run : ∀ {k : ℕ} {S : Set (Sig N)}, Scheduled N k S → A ⊆ S →
    ∃ c ≤ b, Scheduled N (k + c) (S ∪ B)

theorem idleB {N : ℕ} {A B : Set (Sig N)} (h : B ⊆ A) : Build A B 0 :=
  ⟨fun hs ha => ⟨0, le_rfl, by simpa [Set.union_eq_left.mpr (h.trans ha)] using hs⟩⟩

theorem relaxB {N : ℕ} {A A' B B' : Set (Sig N)} {b b' : ℕ}
    (H : Build A B b) (hA : A ⊆ A') (hB : B' ⊆ A' ∪ B) (hb : b ≤ b') : Build A' B' b' :=
  ⟨fun hs ha => by
    obtain ⟨c, hc, hsc⟩ := H.run hs (hA.trans ha)
    obtain ⟨gs, hgs, hr, hf, hw⟩ := hsc
    refine ⟨c, hc.trans hb, gs, hgs, hr, hf, fun a hmem => ?_⟩
    rcases hmem with h1 | h2
    · exact hw a (Or.inl h1)
    · rcases hB h2 with h2a | h2b
      · exact hw a (Or.inl (ha h2a))
      · exact hw a (Or.inr h2b)⟩

theorem seqB {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build (A ∪ B) C c) : Build A (B ∪ C) (b + c) :=
  ⟨fun hs ha => by
    obtain ⟨c1, hc1, hs1⟩ := H1.run hs ha
    obtain ⟨c2, hc2, hs2⟩ := H2.run hs1
      (Set.union_subset (ha.trans Set.subset_union_left) Set.subset_union_right)
    refine ⟨c1 + c2, Nat.add_le_add hc1 hc2, ?_⟩
    simpa [Nat.add_assoc, Set.union_assoc] using hs2⟩

theorem seq2B {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build (A ∪ B) C c) : Build A C (b + c) :=
  relaxB (seqB H1 H2) le_rfl (fun _ h => Or.inr (Or.inr h)) le_rfl

theorem extB {N : ℕ} {A B : Set (Sig N)} {b : ℕ} (H : Build A B b) : Build A (A ∪ B) b :=
  relaxB H le_rfl le_rfl le_rfl

theorem transB {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build B C c) : Build A C (b + c) :=
  relaxB (seqB H1 (relaxB H2 Set.subset_union_right Set.subset_union_right le_rfl))
    le_rfl (fun _ h => Or.inr (Or.inr h)) le_rfl

theorem gateB {N : ℕ} {A : Set (Sig N)} (op : GateOp) (deps : List (Sig N)) (out : Sig N)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ A)
    (hval : ∀ x, out x = op.eval (deps.map fun a => a x)) :
    Build A {out} 1 :=
  ⟨fun hs ha => ⟨1, le_rfl, by
    simpa [Set.union_singleton] using
      pushSched hs op deps out hop hlen (fun a hm => ha (hdeps a hm)) hval⟩⟩

theorem constB {N : ℕ} {A : Set (Sig N)} (b : Bool) : Build A {fun _ => b} 1 := by
  cases b with
  | false => exact gateB .or [] (fun _ => false) (by simp) (by simp) (by simp) (fun _ => rfl)
  | true => exact gateB .and [] (fun _ => true) (by simp) (by simp) (by simp) (fun _ => rfl)

theorem notB {N : ℕ} {A : Set (Sig N)} {f : Sig N} (hf : f ∈ A) :
    Build A {fun x => !(f x)} 1 :=
  gateB .not [f] (fun x => !(f x)) (by simp) (by simp) (by simpa using hf) (fun _ => rfl)

theorem andB {N : ℕ} {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {fun x => f x && g x} 1 :=
  gateB .and [f, g] (fun x => f x && g x) (by simp) (by simp)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption)
    (fun _ => by simp [GateOp.eval])

theorem orB {N : ℕ} {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {fun x => f x || g x} 1 :=
  gateB .or [f, g] (fun x => f x || g x) (by simp) (by simp)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption)
    (fun _ => by simp [GateOp.eval])

theorem xor_eq_or_and_not_and (a b : Bool) :
    xor a b = ((a || b) && !(a && b)) := by
  cases a <;> cases b <;> rfl

theorem xorB {N : ℕ} {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {fun x => xor (f x) (g x)} 4 := by
  let s1 : Sig N := fun x => f x || g x
  let s2 : Sig N := fun x => f x && g x
  let s3 : Sig N := fun x => !(s2 x)
  let s4 : Sig N := fun x => s1 x && s3 x
  have h1 : Build A {s1} 1 := orB hf hg
  have h2 : Build (A ∪ {s1}) {s2} 1 := andB (Or.inl hf) (Or.inl hg)
  have h3 : Build (A ∪ ({s1} ∪ {s2})) {s3} 1 := notB (Or.inr (Or.inr rfl))
  have h4 : Build (A ∪ (({s1} ∪ {s2}) ∪ {s3})) {s4} 1 :=
    andB (Or.inr (Or.inl (Or.inl rfl))) (Or.inr (Or.inr rfl))
  have heq : s4 = fun x => xor (f x) (g x) := by
    funext x
    simp only [s4, s3, s2, s1]
    exact (xor_eq_or_and_not_and (f x) (g x)).symm
  refine relaxB (seqB (seqB (seqB h1 h2) h3) h4) le_rfl ?_ (by omega)
  intro h hm
  rw [Set.mem_singleton_iff.mp hm, ← heq]
  exact Or.inr (Or.inr rfl)

theorem iteB {N : ℕ} {A : Set (Sig N)} {c a b : Sig N}
    (hc : c ∈ A) (ha : a ∈ A) (hb : b ∈ A) :
    Build A {fun x => if c x then a x else b x} 4 := by
  let nc : Sig N := fun x => !(c x)
  let t1 : Sig N := fun x => c x && a x
  let t2 : Sig N := fun x => nc x && b x
  let out : Sig N := fun x => t1 x || t2 x
  have h1 : Build A {nc} 1 := notB hc
  have h2 : Build (A ∪ {nc}) {t1} 1 := andB (Or.inl hc) (Or.inl ha)
  have h3 : Build (A ∪ ({nc} ∪ {t1})) {t2} 1 :=
    andB (Or.inr (Or.inl rfl)) (Or.inl hb)
  have h4 : Build (A ∪ (({nc} ∪ {t1}) ∪ {t2})) {out} 1 :=
    orB (Or.inr (Or.inl (Or.inr rfl))) (Or.inr (Or.inr rfl))
  have heq : out = fun x => if c x then a x else b x := by
    funext x
    simp only [out, t1, t2, nc]
    cases c x <;> cases a x <;> cases b x <;> rfl
  refine relaxB (seqB (seqB (seqB h1 h2) h3) h4) le_rfl ?_ (by omega)
  intro h hm
  rw [Set.mem_singleton_iff.mp hm, ← heq]
  exact Or.inr (Or.inr rfl)

theorem listB {N : ℕ} {α : Type*} {A : Set (Sig N)} (F : α → Set (Sig N)) (c : ℕ)
    (xs : List α) (h : ∀ a ∈ xs, Build A (F a) c) :
    Build A (⋃ a ∈ xs, F a) (xs.length * c) := by
  induction xs with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    exact idleB (by simp)
  | cons a xs ih =>
    have h1 := h a List.mem_cons_self
    have h2 : Build (A ∪ F a) (⋃ b ∈ xs, F b) (xs.length * c) :=
      relaxB (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))
        Set.subset_union_left Set.subset_union_right le_rfl
    have hseq := seqB h1 h2
    refine relaxB hseq le_rfl ?_ (by simp [Nat.succ_mul, Nat.add_comm])
    intro f hf
    simp only [Set.mem_iUnion, List.mem_cons] at hf
    rcases hf with ⟨b, rfl | hb, hfb⟩
    · exact Or.inr (Or.inl hfb)
    · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, hfb⟩⟩))

theorem finB {N n : ℕ} {A : Set (Sig N)} (F : Fin n → Set (Sig N)) (c : ℕ)
    (h : ∀ i : Fin n, Build A (F i) c) :
    Build A (⋃ i : Fin n, F i) (n * c) := by
  have hl := listB F c (List.finRange n) (fun i _ => h i)
  refine relaxB hl le_rfl ?_ (by simp)
  intro f hf
  rcases Set.mem_iUnion.mp hf with ⟨i, hfi⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨List.mem_finRange i, hfi⟩⟩)

theorem finSigB {N n : ℕ} {A : Set (Sig N)} (F : Fin n → Sig N) (c : ℕ)
    (h : ∀ i : Fin n, Build A {F i} c) :
    Build A (Set.range F) (n * c) := by
  refine relaxB (finB (fun i => {F i}) c h) le_rfl ?_ le_rfl
  intro f hf
  rcases Set.mem_range.mp hf with ⟨i, rfl⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, rfl⟩)

theorem fin2SigB {N n1 n2 : ℕ} {A : Set (Sig N)} (F : Fin n1 → Fin n2 → Sig N) (c : ℕ)
    (h : ∀ i j, Build A {F i j} c) :
    Build A {f | ∃ i j, F i j = f} (n1 * (n2 * c)) := by
  have h1 : Build A (⋃ i : Fin n1, Set.range (F i)) (n1 * (n2 * c)) :=
    finB (fun i => Set.range (F i)) (n2 * c) (fun i => finSigB (F i) c (fun j => h i j))
  refine relaxB h1 le_rfl ?_ le_rfl
  rintro f ⟨i, j, rfl⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨j, rfl⟩⟩)

theorem unionB {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build A C c) : Build A (B ∪ C) (b + c) :=
  seqB H1 (relaxB H2 Set.subset_union_left Set.subset_union_right le_rfl)

theorem andListB {N : ℕ} {A : Set (Sig N)} (xs : List (Sig N))
    (hxs : ∀ f ∈ xs, f ∈ A) (htrue : (fun _ => true) ∈ A) :
    Build A {fun x => xs.all (fun f => f x)} xs.length := by
  induction xs with
  | nil =>
    exact idleB (by simpa using htrue)
  | cons f xs ih =>
    have h1 := ih (fun g hg => hxs g (List.mem_cons_of_mem f hg))
    have h2 : Build (A ∪ {fun x => xs.all (fun g => g x)})
        {fun x => (f :: xs).all (fun g => g x)} 1 := by
      have heq : (fun x => (f :: xs).all (fun g => g x)) =
          (fun x => f x && xs.all (fun g => g x)) := by
        funext x; simp [List.all_cons]
      rw [heq]
      exact andB (Or.inl (hxs f List.mem_cons_self)) (Or.inr rfl)
    exact relaxB (seqB h1 h2) le_rfl (by intro a ha; exact Or.inr (Or.inr ha)) (by simp)

theorem orListB {N : ℕ} {A : Set (Sig N)} (xs : List (Sig N))
    (hxs : ∀ f ∈ xs, f ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A {fun x => xs.any (fun f => f x)} xs.length := by
  induction xs with
  | nil =>
    exact idleB (by simpa using hfalse)
  | cons f xs ih =>
    have h1 := ih (fun g hg => hxs g (List.mem_cons_of_mem f hg))
    have h2 : Build (A ∪ {fun x => xs.any (fun g => g x)})
        {fun x => (f :: xs).any (fun g => g x)} 1 := by
      have heq : (fun x => (f :: xs).any (fun g => g x)) =
          (fun x => f x || xs.any (fun g => g x)) := by
        funext x; simp [List.any_cons]
      rw [heq]
      exact orB (Or.inl (hxs f List.mem_cons_self)) (Or.inr rfl)
    exact relaxB (seqB h1 h2) le_rfl (by intro a ha; exact Or.inr (Or.inr ha)) (by simp)

def xorList (bs : List Bool) : Bool :=
  bs.foldr xor false

theorem xorListB {N : ℕ} {A : Set (Sig N)} (xs : List (Sig N))
    (hxs : ∀ f ∈ xs, f ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A {fun x => xorList (xs.map fun f => f x)} (4 * xs.length) := by
  induction xs with
  | nil =>
    exact idleB (by simpa [xorList] using hfalse)
  | cons f xs ih =>
    have h1 := ih (fun g hg => hxs g (List.mem_cons_of_mem f hg))
    have h2 : Build (A ∪ {fun x => xorList (xs.map fun g => g x)})
        {fun x => xorList ((f :: xs).map fun g => g x)} 4 := by
      have heq : (fun x => xorList ((f :: xs).map fun g => g x)) =
          (fun x => xor (f x) (xorList (xs.map fun g => g x))) := by
        funext x; rfl
      rw [heq]
      exact xorB (Or.inl (hxs f List.mem_cons_self)) (Or.inr rfl)
    exact relaxB (seqB h1 h2) le_rfl (by intro a ha; exact Or.inr (Or.inr ha)) (by simp; omega)

theorem iterB {N : ℕ} {α : Type*} (Sigs : ((Fin N → Bool) → α) → Set (Sig N))
    (step : ℕ → α → α) (c : ℕ) (Base : Set (Sig N))
    (hstep : ∀ t (st : (Fin N → Bool) → α),
      Build (Base ∪ Sigs st) (Sigs (fun x => step t (st x))) c) :
    ∀ T (st0 : (Fin N → Bool) → α),
      Build (Base ∪ Sigs st0)
        (Sigs (fun x => (List.range T).foldl (fun s t => step t s) (st0 x)))
        (T * c) := by
  intro T
  induction T with
  | zero =>
    intro st0
    simpa using idleB (A := Base ∪ Sigs st0) (B := Sigs st0) Set.subset_union_right
  | succ T ih =>
    intro st0
    let stT : (Fin N → Bool) → α :=
      fun x => (List.range T).foldl (fun s t => step t s) (st0 x)
    have h1 : Build (Base ∪ Sigs st0) (Sigs stT) (T * c) := ih st0
    have h2 : Build ((Base ∪ Sigs st0) ∪ Sigs stT) (Sigs (fun x => step T (stT x))) c :=
      relaxB (hstep T stT)
        (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right)
        Set.subset_union_right le_rfl
    have heq : (fun x => (List.range (T + 1)).foldl (fun s t => step t s) (st0 x)) =
        (fun x => step T (stT x)) := by
      funext x
      simp [List.range_succ, List.foldl_append, stT]
    rw [heq]
    exact relaxB (seq2B h1 h2) le_rfl Set.subset_union_right (by simp [Nat.succ_mul])

def faSum (a b c : Bool) : Bool := xor (xor a b) c

def faCarry (a b c : Bool) : Bool := (a && b) || (xor a b && c)

theorem fullAdderB {N : ℕ} {A : Set (Sig N)} {fa fb fc : Sig N}
    (ha : fa ∈ A) (hb : fb ∈ A) (hc : fc ∈ A) :
    Build A ({fun x => faSum (fa x) (fb x) (fc x), fun x => faCarry (fa x) (fb x) (fc x)}) 9 := by
  let abOr : Sig N := fun x => fa x || fb x
  let abAnd : Sig N := fun x => fa x && fb x
  let abNand : Sig N := fun x => !(abAnd x)
  let t1 : Sig N := fun x => abOr x && abNand x
  let tcOr : Sig N := fun x => t1 x || fc x
  let tcAnd : Sig N := fun x => t1 x && fc x
  let tcNand : Sig N := fun x => !(tcAnd x)
  let sOut : Sig N := fun x => tcOr x && tcNand x
  let cOut : Sig N := fun x => abAnd x || tcAnd x
  have h1 : Build A {abOr} 1 := orB ha hb
  have h2 : Build (A ∪ {abOr}) {abAnd} 1 := andB (Or.inl ha) (Or.inl hb)
  have h3 : Build (A ∪ ({abOr} ∪ {abAnd})) {abNand} 1 := notB (Or.inr (Or.inr rfl))
  have h4 : Build (A ∪ (({abOr} ∪ {abAnd}) ∪ {abNand})) {t1} 1 :=
    andB (Or.inr (Or.inl (Or.inl rfl))) (Or.inr (Or.inr rfl))
  have h5 : Build (A ∪ ((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1})) {tcOr} 1 :=
    orB (Or.inr (Or.inr rfl)) (Or.inl hc)
  have h6 : Build (A ∪ (((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr})) {tcAnd} 1 :=
    andB (Or.inr (Or.inl (Or.inr rfl))) (Or.inl hc)
  have h7 : Build (A ∪ ((((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr}) ∪ {tcAnd})) {tcNand} 1 :=
    notB (Or.inr (Or.inr rfl))
  have h8 : Build (A ∪ (((((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr}) ∪ {tcAnd}) ∪ {tcNand})) {sOut} 1 :=
    andB (Or.inr (Or.inl (Or.inl (Or.inr rfl)))) (Or.inr (Or.inr rfl))
  have h9 : Build (A ∪ ((((((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr}) ∪ {tcAnd}) ∪ {tcNand}) ∪ {sOut})) {cOut} 1 :=
    orB (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))))
        (Or.inr (Or.inl (Or.inl (Or.inr rfl))))
  have hall := seqB (seqB (seqB (seqB (seqB (seqB (seqB (seqB h1 h2) h3) h4) h5) h6) h7) h8) h9
  have hsEq : sOut = fun x => faSum (fa x) (fb x) (fc x) := by
    funext x
    simp only [sOut, tcOr, tcNand, tcAnd, t1, abOr, abNand, abAnd, faSum]
    rw [xor_eq_or_and_not_and (fa x) (fb x), xor_eq_or_and_not_and _ (fc x)]
  have hcEq : cOut = fun x => faCarry (fa x) (fb x) (fc x) := by
    funext x
    simp only [cOut, tcAnd, t1, abOr, abNand, abAnd, faCarry]
    rw [xor_eq_or_and_not_and (fa x) (fb x)]
  refine relaxB hall le_rfl ?_ (by omega)
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl
  · rw [← hsEq]
    exact Or.inr (Or.inl (Or.inr rfl))
  · rw [← hcEq]
    exact Or.inr (Or.inr rfl)

def rippleCarry (a b : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => faCarry (a.testBit j) (b.testBit j) (rippleCarry a b j)

theorem testBit_eq_decide_div_mod (x j : ℕ) :
    x.testBit j = decide ((x / 2 ^ j) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hlt : (x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hcases : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1 := by omega
  rcases hcases with h | h <;> simp [h]

theorem mod_two_pow_succ_eq (a j : ℕ) :
    a % 2 ^ (j + 1) = a % 2 ^ j + (if a.testBit j then 2 ^ j else 0) := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hdiv1 := Nat.div_add_mod a (2 ^ j)
  have hdiv2 := Nat.div_add_mod (a / 2 ^ j) 2
  have ha_eq : a = (a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2)) + 2 ^ (j + 1) * (a / 2 ^ j / 2) := by
    rw [Nat.pow_succ]
    have h1 : 2 ^ j * (a / 2 ^ j) = 2 ^ j * (2 * (a / 2 ^ j / 2) + (a / 2 ^ j) % 2) := by
      rw [hdiv2]
    rw [Nat.mul_add] at h1
    have h2 : 2 ^ j * (2 * (a / 2 ^ j / 2)) = 2 ^ j * 2 * (a / 2 ^ j / 2) := by ring
    omega
  have hlt_rem : a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) < 2 ^ (j + 1) := by
    have h1 : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
    have h2 : (a / 2 ^ j) % 2 ≤ 1 := by have := Nat.mod_lt (a / 2 ^ j) (by omega : 0 < 2); omega
    have h3 : 2 ^ j * ((a / 2 ^ j) % 2) ≤ 2 ^ j := by
      calc 2 ^ j * ((a / 2 ^ j) % 2) ≤ 2 ^ j * 1 := Nat.mul_le_mul_left _ h2
        _ = 2 ^ j := Nat.mul_one _
    rw [Nat.pow_succ]; omega
  have h1 : a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) := by
    conv_lhs => rw [ha_eq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
  rw [h1, testBit_eq_decide_div_mod a j]
  have hcases : (a / 2 ^ j) % 2 = 0 ∨ (a / 2 ^ j) % 2 = 1 := by
    have := Nat.mod_lt (a / 2 ^ j) (by omega : 0 < 2); omega
  rcases hcases with h | h <;> simp [h]

theorem rippleCarry_spec (a b : ℕ) :
    ∀ j : ℕ,
      rippleCarry a b j = decide (2 ^ j ≤ a % 2 ^ j + b % 2 ^ j) ∧
      (a + b).testBit j = faSum (a.testBit j) (b.testBit j) (rippleCarry a b j) := by
  intro j
  have hcarry : ∀ k : ℕ, rippleCarry a b k = decide (2 ^ k ≤ a % 2 ^ k + b % 2 ^ k) := by
    intro k
    induction k with
    | zero => simp [rippleCarry, Nat.mod_one]
    | succ k ih =>
      unfold rippleCarry
      rw [ih, mod_two_pow_succ_eq a k, mod_two_pow_succ_eq b k]
      have ha_lt : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hb_lt : b % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      cases h1 : a.testBit k <;> cases h2 : b.testBit k <;>
        by_cases h3 : 2 ^ k ≤ a % 2 ^ k + b % 2 ^ k <;>
        simp [faCarry, h3, hp] <;> omega
  refine ⟨hcarry j, ?_⟩
  rw [hcarry j]
  have hdiv : (a + b) / 2 ^ j =
      a / 2 ^ j + b / 2 ^ j + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j := by
    have ha := Nat.div_add_mod a (2 ^ j)
    have hb := Nat.div_add_mod b (2 ^ j)
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hsum : a + b = (a % 2 ^ j + b % 2 ^ j) + (a / 2 ^ j + b / 2 ^ j) * 2 ^ j := by
      have : 2 ^ j * (a / 2 ^ j) = (a / 2 ^ j) * 2 ^ j := Nat.mul_comm _ _
      have : 2 ^ j * (b / 2 ^ j) = (b / 2 ^ j) * 2 ^ j := Nat.mul_comm _ _
      rw [Nat.add_mul]; omega
    rw [hsum, Nat.add_mul_div_right _ _ hpos]
    omega
  have hcdiv : (a % 2 ^ j + b % 2 ^ j) / 2 ^ j = if 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j then 1 else 0 := by
    have ha_lt : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
    have hb_lt : b % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
    by_cases hle : 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j
    · simp only [hle, ↓reduceIte]
      have hsub : a % 2 ^ j + b % 2 ^ j = (a % 2 ^ j + b % 2 ^ j - 2 ^ j) + 1 * 2 ^ j := by omega
      rw [hsub, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt (by omega)]
    · simp only [hle, ↓reduceIte]
      exact Nat.div_eq_of_lt (by omega)
  rw [testBit_eq_decide_div_mod (a + b) j, testBit_eq_decide_div_mod a j,
    testBit_eq_decide_div_mod b j, hdiv, hcdiv]
  have ha2 : (a / 2 ^ j) % 2 = 0 ∨ (a / 2 ^ j) % 2 = 1 := by
    have := Nat.mod_lt (a / 2 ^ j) (by omega : 0 < 2); omega
  have hb2 : (b / 2 ^ j) % 2 = 0 ∨ (b / 2 ^ j) % 2 = 1 := by
    have := Nat.mod_lt (b / 2 ^ j) (by omega : 0 < 2); omega
  have hmod : (a / 2 ^ j + b / 2 ^ j + if 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j then 1 else 0) % 2 =
      ((a / 2 ^ j) % 2 + (b / 2 ^ j) % 2 + if 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j then 1 else 0) % 2 := by
    omega
  rw [hmod]
  by_cases hc : 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j <;>
  rcases ha2 with ha | ha <;>
  rcases hb2 with hb | hb <;>
  simp [faSum, hc, ha, hb]

def bitsOf {N : ℕ} (L : ℕ) (F : (Fin N → Bool) → ℕ) : Fin L → Sig N :=
  fun j x => (F x).testBit j.val

theorem rippleB {N : ℕ} {A : Set (Sig N)} (F G : (Fin N → Bool) → ℕ)
    (hfalse : (fun _ => false) ∈ A) :
    ∀ L : ℕ,
      (∀ j : Fin L, (fun x => (F x).testBit j.val) ∈ A) →
      (∀ j : Fin L, (fun x => (G x).testBit j.val) ∈ A) →
      Build A
        ((Set.range (bitsOf L (fun x => F x + G x))) ∪ {fun x => rippleCarry (F x) (G x) L})
        (9 * L) := by
  intro L
  induction L with
  | zero =>
    intro _ _
    simp only [Nat.mul_zero]
    apply idleB
    intro f hf
    rcases hf with ⟨j, _⟩ | rfl
    · exact Fin.elim0 j
    · exact hfalse
  | succ L ih =>
    intro hF hG
    have hprev := ih (fun j => hF j.castSucc) (fun j => hG j.castSucc)
    have hstep : Build
        (A ∪ (Set.range (bitsOf L (fun x => F x + G x)) ∪ {fun x => rippleCarry (F x) (G x) L}))
        ({fun x => faSum ((F x).testBit L) ((G x).testBit L) (rippleCarry (F x) (G x) L),
          fun x => faCarry ((F x).testBit L) ((G x).testBit L) (rippleCarry (F x) (G x) L)}) 9 :=
      fullAdderB (Or.inl (hF (Fin.last L))) (Or.inl (hG (Fin.last L))) (Or.inr (Or.inr rfl))
    have hseq := seqB hprev hstep
    refine relaxB hseq le_rfl ?_ (by omega)
    intro f hf
    rcases hf with ⟨j, rfl⟩ | rfl
    · by_cases hj : j.val < L
      · have hjeq : bitsOf (L + 1) (fun x => F x + G x) j =
            bitsOf L (fun x => F x + G x) ⟨j.val, hj⟩ := rfl
        rw [hjeq]
        exact Or.inr (Or.inl (Or.inl ⟨⟨j.val, hj⟩, rfl⟩))
      · have hjeq : j.val = L := by omega
        have hfeq : bitsOf (L + 1) (fun x => F x + G x) j =
            fun x => faSum ((F x).testBit L) ((G x).testBit L) (rippleCarry (F x) (G x) L) := by
          funext x
          unfold bitsOf
          rw [hjeq]
          exact (rippleCarry_spec (F x) (G x) L).2
        rw [hfeq]
        exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem sumTwoB {N : ℕ} {A : Set (Sig N)} (L : ℕ) (F G : (Fin N → Bool) → ℕ)
    (hfalse : (fun _ => false) ∈ A)
    (hF : ∀ j : Fin L, bitsOf L F j ∈ A)
    (hG : ∀ j : Fin L, bitsOf L G j ∈ A) :
    Build A (Set.range (bitsOf L (fun x => F x + G x))) (9 * L) :=
  relaxB (rippleB F G hfalse L hF hG) le_rfl
    (fun _ hf => Or.inr (Or.inl hf)) le_rfl

def sumListVal {N : ℕ} : List ((Fin N → Bool) → ℕ) → (Fin N → Bool) → ℕ
  | [] => fun _ => 0
  | f :: fs => fun x => f x + sumListVal fs x

theorem sumListB {N : ℕ} {A : Set (Sig N)} (L : ℕ)
    (hfalse : (fun _ => false) ∈ A)
    (Fs : List ((Fin N → Bool) → ℕ))
    (hFs : ∀ F ∈ Fs, ∀ j : Fin L, bitsOf L F j ∈ A) :
    Build A (Set.range (bitsOf L (sumListVal Fs))) (Fs.length * (9 * L)) := by
  induction Fs with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    apply idleB
    rintro _ ⟨j, rfl⟩
    have : bitsOf L (sumListVal ([] : List ((Fin N → Bool) → ℕ))) j = fun _ => false := by
      funext x; simp [bitsOf, sumListVal]
    rw [this]; exact hfalse
  | cons F Fs ih =>
    have h1 := ih (fun G hG => hFs G (List.mem_cons_of_mem F hG))
    have h2 : Build (A ∪ Set.range (bitsOf L (sumListVal Fs)))
        (Set.range (bitsOf L (fun x => F x + sumListVal Fs x))) (9 * L) :=
      sumTwoB L F (sumListVal Fs) (Or.inl hfalse)
        (fun j => Or.inl (hFs F List.mem_cons_self j))
        (fun j => Or.inr ⟨j, rfl⟩)
    refine relaxB (seq2B h1 h2) le_rfl Set.subset_union_right ?_
    simp only [List.length_cons]
    ring_nf
    omega

def firstTrue {n : ℕ} (cond : Fin n → Bool) (i : Fin n) : Bool :=
  cond i && !(List.finRange n |>.filter (fun j => decide (j.val < i.val)) |>.any cond)

theorem firstTrue_spec {n : ℕ} (cond : Fin n → Bool) (i : Fin n) :
    firstTrue cond i = true ↔ cond i = true ∧ ∀ j : Fin n, j.val < i.val → cond j = false := by
  unfold firstTrue
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by
      have := h2 j hj
      cases h : cond j <;> simp_all⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by simp [h2 j hj]⟩

theorem firstTrue_unique {n : ℕ} (cond : Fin n → Bool) {i j : Fin n}
    (hi : firstTrue cond i = true) (hj : firstTrue cond j = true) : i = j := by
  have hi' := (firstTrue_spec cond i).mp hi
  have hj' := (firstTrue_spec cond j).mp hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := hj'.2 i hlt
    rw [hi'.1] at this
    exact Bool.noConfusion this
  · have := hi'.2 j hgt
    rw [hj'.1] at this
    exact Bool.noConfusion this

theorem exists_firstTrue_iff {n : ℕ} (cond : Fin n → Bool) :
    (∃ i : Fin n, firstTrue cond i = true) ↔ (∃ i : Fin n, cond i = true) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, ((firstTrue_spec cond i).mp hi).1⟩
  · rintro ⟨i0, hi0⟩
    classical
    have hex : ∃ k : ℕ, ∃ h : k < n, cond ⟨k, h⟩ = true := ⟨i0.val, i0.isLt, hi0⟩
    let k := Nat.find hex
    rcases Nat.find_spec hex with ⟨hk, hcond⟩
    refine ⟨⟨k, hk⟩, (firstTrue_spec cond ⟨k, hk⟩).mpr ⟨hcond, ?_⟩⟩
    intro j hj
    by_contra hne
    have hjtrue : cond j = true := by cases h : cond j <;> simp_all
    exact Nat.find_min hex hj ⟨j.isLt, hjtrue⟩

theorem firstTrueB {N n : ℕ} {A : Set (Sig N)} (cond : Fin n → Sig N)
    (hfalse : (fun _ => false) ∈ A)
    (hcond : ∀ i : Fin n, cond i ∈ A) :
    Build A (Set.range (fun i : Fin n => fun x => firstTrue (fun j => cond j x) i)) (n * (n + 2)) := by
  refine finSigB (fun i : Fin n => fun x => firstTrue (fun j => cond j x) i) (n + 2) ?_
  intro i
  let xs : List (Sig N) := (List.finRange n |>.filter (fun j => decide (j.val < i.val))).map cond
  have hxs : ∀ f ∈ xs, f ∈ A := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨j, _, rfl⟩
    exact hcond j
  have h1 : Build A {fun x => xs.any (fun f => f x)} xs.length := orListB xs hxs hfalse
  have h2 : Build (A ∪ {fun x => xs.any (fun f => f x)})
      {fun x => !(xs.any (fun f => f x))} 1 := notB (Or.inr rfl)
  have h3 : Build ((A ∪ {fun x => xs.any (fun f => f x)}) ∪ {fun x => !(xs.any (fun f => f x))})
      {fun x => cond i x && !(xs.any (fun f => f x))} 1 :=
    andB (Or.inl (Or.inl (hcond i))) (Or.inr rfl)
  have hlen : xs.length ≤ n := by
    calc
      xs.length = (List.finRange n |>.filter (fun j => decide (j.val < i.val))).length :=
        List.length_map _
      _ ≤ (List.finRange n).length := List.length_filter_le _ _
      _ = n := List.length_finRange
  have heq : (fun x => cond i x && !(xs.any (fun f => f x))) =
      (fun x => firstTrue (fun j => cond j x) i) := by
    funext x
    simp [firstTrue, xs, List.any_map]
  rw [← heq]
  exact relaxB (transB (transB (extB h1) (extB h2)) h3) le_rfl Set.subset_union_right (by omega)

def z2b (x : ZMod 2) : Bool := decide (x ≠ 0)

def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem z2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> decide +kernel

theorem b2z_z2b (x : ZMod 2) : b2z (z2b x) = x := by
  rcases z2_cases x with rfl | rfl <;> rfl

theorem z2b_zero : z2b 0 = false := by decide +kernel

theorem z2b_one : z2b 1 = true := by decide +kernel

theorem z2b_add (x y : ZMod 2) : z2b (x + y) = xor (z2b x) (z2b y) := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> rfl

theorem z2b_mul (x y : ZMod 2) : z2b (x * y) = (z2b x && z2b y) := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> rfl

theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> rfl

theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> rfl

theorem z2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases z2_cases x with rfl | rfl <;> rfl

theorem z2_mul_self (x : ZMod 2) : x * x = x := by
  rcases z2_cases x with rfl | rfl <;> rfl

theorem z2b_sum {α : Type*} (l : List α) (f : α → ZMod 2) :
    z2b (l.map f).sum = xorList (l.map (fun a => z2b (f a))) := by
  induction l with
  | nil => simp [xorList, z2b_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, z2b_add, ih, xorList, List.foldr_cons]

theorem z2b_fin_sum {n : ℕ} (f : Fin n → ZMod 2) :
    z2b (∑ i : Fin n, f i) = xorList ((List.finRange n).map (fun i => z2b (f i))) := by
  rw [Fin.sum_univ_def, z2b_sum]

structure GaussState (R C P : ℕ) where
  used : Fin R → Bool
  M : Fin R → Fin C → ZMod 2
  Pay : Fin R → Fin P → ZMod 2

def gaussStep {R C P : ℕ} (col : ℕ) (st : GaussState R C P) : GaussState R C P :=
  if hcol : col < C then
    let c0 : Fin C := ⟨col, hcol⟩
    let cond : Fin R → Bool := fun r => !(st.used r) && z2b (st.M r c0)
    let isPiv : Fin R → Bool := firstTrue cond
    let pivM : Fin C → ZMod 2 := fun c =>
      b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.M r c)))
    let pivP : Fin P → ZMod 2 := fun p =>
      b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.Pay r p)))
    { used := fun r => st.used r || isPiv r
      M := fun r c => if !(isPiv r) && z2b (st.M r c0) then st.M r c + pivM c else st.M r c
      Pay := fun r p => if !(isPiv r) && z2b (st.M r c0) then st.Pay r p + pivP p else st.Pay r p }
  else st

def gaussElim {R C P : ℕ} (M0 : Fin R → Fin C → ZMod 2) (Pay0 : Fin R → Fin P → ZMod 2) :
    GaussState R C P :=
  (List.range C).foldl (fun st col => gaussStep col st) ⟨fun _ => false, M0, Pay0⟩

theorem gaussStep_spec {R C P : ℕ} (col : ℕ) (hcol : col < C) (st : GaussState R C P) :
    let c0 : Fin C := ⟨col, hcol⟩
    let cond : Fin R → Bool := fun r => !(st.used r) && z2b (st.M r c0)
    let st' := gaussStep col st
    (∀ r, st'.used r = true ↔ st.used r = true ∨ firstTrue cond r = true) ∧
    ((∀ r, cond r = false) → st' = st) ∧
    (∀ p0, firstTrue cond p0 = true →
      st'.M p0 = st.M p0 ∧ st'.Pay p0 = st.Pay p0 ∧
      ∀ r, r ≠ p0 →
        st'.M r = st.M r + (st.M r c0) • st.M p0 ∧
        st'.Pay r = st.Pay r + (st.M r c0) • st.Pay p0) := by
  intro c0 cond st'
  have hst' : st' =
      let isPiv : Fin R → Bool := firstTrue cond
      let pivM : Fin C → ZMod 2 := fun c =>
        b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.M r c)))
      let pivP : Fin P → ZMod 2 := fun p =>
        b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.Pay r p)))
      { used := fun r => st.used r || isPiv r
        M := fun r c => if !(isPiv r) && z2b (st.M r c0) then st.M r c + pivM c else st.M r c
        Pay := fun r p => if !(isPiv r) && z2b (st.M r c0) then st.Pay r p + pivP p else st.Pay r p } := by
    simp only [st', gaussStep, hcol, ↓reduceDIte, c0, cond]
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [hst']
    simp
  · intro hnone
    have hnoPiv : ∀ r, firstTrue cond r = false := by
      intro r
      cases h : firstTrue cond r
      · rfl
      · have := ((firstTrue_spec cond r).mp h).1
        rw [hnone r] at this
        exact Bool.noConfusion this
    rw [hst']
    cases st with
    | mk u M Pay =>
      have hany0 : ((List.finRange R).any (fun _ => false)) = false := by simp
      dsimp only
      congr 1
      · funext r; simp [hnoPiv r]
      · funext r c
        simp only [hnoPiv, Bool.false_and, hany0, b2z, Bool.false_eq_true, ↓reduceIte, add_zero, ite_self]
      · funext r p
        simp only [hnoPiv, Bool.false_and, hany0, b2z, Bool.false_eq_true, ↓reduceIte, add_zero, ite_self]
  · intro p0 hp0
    have huniq : ∀ r, firstTrue cond r = true ↔ r = p0 := fun r =>
      ⟨fun h => firstTrue_unique cond h hp0, fun h => h ▸ hp0⟩
    have hpivM : ∀ c, b2z ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.M r c))) =
        st.M p0 c := by
      intro c
      have hany : ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.M r c))) =
          z2b (st.M p0 c) := by
        cases h : z2b (st.M p0 c)
        · rw [List.any_eq_false]
          intro r _
          by_cases hr : r = p0
          · subst hr; simp [h]
          · have hf : firstTrue cond r = false := by
              cases h' : firstTrue cond r
              · rfl
              · exact absurd ((huniq r).mp h') hr
            simp [hf]
        · rw [List.any_eq_true]
          exact ⟨p0, List.mem_finRange p0, by simp [hp0, h]⟩
      rw [hany, b2z_z2b]
    have hpivP : ∀ p, b2z ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.Pay r p))) =
        st.Pay p0 p := by
      intro p
      have hany : ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.Pay r p))) =
          z2b (st.Pay p0 p) := by
        cases h : z2b (st.Pay p0 p)
        · rw [List.any_eq_false]
          intro r _
          by_cases hr : r = p0
          · subst hr; simp [h]
          · have hf : firstTrue cond r = false := by
              cases h' : firstTrue cond r
              · rfl
              · exact absurd ((huniq r).mp h') hr
            simp [hf]
        · rw [List.any_eq_true]
          exact ⟨p0, List.mem_finRange p0, by simp [hp0, h]⟩
      rw [hany, b2z_z2b]
    rw [hst']
    refine ⟨?_, ?_, ?_⟩
    · funext c; simp [hp0]
    · funext p; simp [hp0]
    · intro r hr
      have hrf : firstTrue cond r = false := by
        cases h' : firstTrue cond r
        · rfl
        · exact absurd ((huniq r).mp h') hr
      refine ⟨?_, ?_⟩
      · funext c
        simp only [hrf, Bool.not_false, Bool.true_and, hpivM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases z2_cases (st.M r c0) with h0 | h1
        · simp [h0, z2b_zero]
        · simp [h1, z2b_one]
      · funext p
        simp only [hrf, Bool.not_false, Bool.true_and, hpivP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases z2_cases (st.M r c0) with h0 | h1
        · simp [h0, z2b_zero]
        · simp [h1, z2b_one]

theorem gaussElim_invariants {R C P : ℕ}
    (M0 : Fin R → Fin C → ZMod 2) (Pay0 : Fin R → Fin P → ZMod 2) :
    let st := gaussElim M0 Pay0
    Submodule.span (ZMod 2) (Set.range st.M) = Submodule.span (ZMod 2) (Set.range M0) ∧
    (∀ r, st.used r = true → ∃ c : Fin C, st.M r c = 1 ∧ ∀ j, j ≠ r → st.M j c = 0) ∧
    (∀ r, st.used r = false → ∀ c : Fin C, st.M r c = 0) ∧
    (∀ (α : Type) [AddCommGroup α] [Module (ZMod 2) α] (f : (Fin C → ZMod 2) → (Fin P → ZMod 2) → α),
      (∀ m1 m2 p1 p2, f (m1 + m2) (p1 + p2) = f m1 p1 + f m2 p2) →
      ((∀ r, f (st.M r) (st.Pay r) = 0) ↔ (∀ r, f (M0 r) (Pay0 r) = 0))) ∧
    (∀ (PropRow : (Fin C → ZMod 2) → Prop),
      PropRow 0 → (∀ u v, PropRow u → PropRow v → PropRow (u + v)) →
      (∀ r, PropRow (M0 r)) → (∀ r, PropRow (st.M r))) := by
  have hloop : ∀ t ≤ C,
      let st := (List.range t).foldl (fun s col => gaussStep col s) ⟨fun _ => false, M0, Pay0⟩
      Submodule.span (ZMod 2) (Set.range st.M) = Submodule.span (ZMod 2) (Set.range M0) ∧
      (∀ r, st.used r = true → ∃ c : Fin C, c.val < t ∧ st.M r c = 1 ∧ ∀ j, j ≠ r → st.M j c = 0) ∧
      (∀ r, st.used r = false → ∀ c : Fin C, c.val < t → st.M r c = 0) ∧
      (∀ (α : Type) [AddCommGroup α] [Module (ZMod 2) α] (f : (Fin C → ZMod 2) → (Fin P → ZMod 2) → α),
        (∀ m1 m2 p1 p2, f (m1 + m2) (p1 + p2) = f m1 p1 + f m2 p2) →
        ((∀ r, f (st.M r) (st.Pay r) = 0) ↔ (∀ r, f (M0 r) (Pay0 r) = 0))) ∧
      (∀ (PropRow : (Fin C → ZMod 2) → Prop),
        PropRow 0 → (∀ u v, PropRow u → PropRow v → PropRow (u + v)) →
        (∀ r, PropRow (M0 r)) → (∀ r, PropRow (st.M r))) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro r h; exact Bool.noConfusion h
      · intro r _ c hc; omega
      · intro _ _ _ _ _; exact Iff.rfl
      · intro _ _ _ h; exact h
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨hspan, hpiv, hzero, hlin, hprop⟩
      let st := (List.range t).foldl (fun s col => gaussStep col s) ⟨fun _ => false, M0, Pay0⟩
      have hst_next : (List.range (t + 1)).foldl (fun s col => gaussStep col s)
          ⟨fun _ => false, M0, Pay0⟩ = gaussStep t st := by
        simp [List.range_succ, List.foldl_append, st]
      rw [hst_next]
      have hcol : t < C := by omega
      let c0 : Fin C := ⟨t, hcol⟩
      let cond : Fin R → Bool := fun r => !(st.used r) && z2b (st.M r c0)
      rcases gaussStep_spec t hcol st with ⟨hused, hnone, hsome⟩
      by_cases hex : ∃ r : Fin R, cond r = true
      · rcases (exists_firstTrue_iff cond).mpr hex with ⟨p0, hp0⟩
        rcases hsome p0 hp0 with ⟨hMp0, hPp0, hother⟩
        have hp0_cond := ((firstTrue_spec cond p0).mp hp0).1
        have hp0_unused : st.used p0 = false := by
          simp only [cond, Bool.and_eq_true, Bool.not_eq_true'] at hp0_cond
          exact hp0_cond.1
        have hp0_one : st.M p0 c0 = 1 := by
          simp only [cond, Bool.and_eq_true] at hp0_cond
          have := hp0_cond.2
          rcases z2_cases (st.M p0 c0) with h | h
          · simp [h, z2b_zero] at this
          · exact h
        have hstep_span : Submodule.span (ZMod 2) (Set.range (gaussStep t st).M) =
            Submodule.span (ZMod 2) (Set.range st.M) := by
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨r, rfl⟩
            by_cases hr : r = p0
            · subst hr; rw [hMp0]; exact Submodule.subset_span ⟨r, rfl⟩
            · rw [(hother r hr).1]
              exact Submodule.add_mem _ (Submodule.subset_span ⟨r, rfl⟩)
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p0, rfl⟩))
          · rw [Submodule.span_le]
            rintro _ ⟨r, rfl⟩
            by_cases hr : r = p0
            · subst hr; rw [← hMp0]; exact Submodule.subset_span ⟨r, rfl⟩
            · have heq : st.M r = (gaussStep t st).M r + (st.M r c0) • (gaussStep t st).M p0 := by
                rw [(hother r hr).1, hMp0, add_assoc]
                have h2 : (st.M r c0) • st.M p0 + (st.M r c0) • st.M p0 = 0 := by
                  funext c; simp [z2_add_self]
                rw [h2, add_zero]
              rw [heq]
              exact Submodule.add_mem _ (Submodule.subset_span ⟨r, rfl⟩)
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p0, rfl⟩))
        refine ⟨hstep_span.trans hspan, ?_, ?_, ?_, ?_⟩
        · intro r hr
          rcases (hused r).mp hr with hr_old | hr_new
          · rcases hpiv r hr_old with ⟨c, hct, hrc1, hoth⟩
            have hp0_ne : p0 ≠ r := fun h => by rw [h, hr_old] at hp0_unused; exact Bool.noConfusion hp0_unused
            have hp0c0 : st.M p0 c = 0 := hoth p0 hp0_ne
            refine ⟨c, by omega, ?_, ?_⟩
            · have hrp0 : r ≠ p0 := Ne.symm hp0_ne
              have := congrFun (hother r hrp0).1 c
              rw [this, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0c0, mul_zero, add_zero, hrc1]
            · intro j hj
              by_cases hjp0 : j = p0
              · subst hjp0; rw [hMp0]; exact hp0c0
              · have := congrFun (hother j hjp0).1 c
                rw [this, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0c0, mul_zero, add_zero, hoth j hj]
          · have hrp0 : r = p0 := firstTrue_unique cond hr_new hp0
            subst hrp0
            refine ⟨c0, by simp [c0], by rw [hMp0]; exact hp0_one, ?_⟩
            intro j hj
            have := congrFun (hother j hj).1 c0
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0_one, mul_one] at this
            rw [this, z2_add_self]
        · intro r hr c hc
          have hr_old : st.used r = false := by
            cases hu : st.used r
            · rfl
            · have := (hused r).mpr (Or.inl hu)
              rw [hr] at this; exact Bool.noConfusion this
          have hr_ne : r ≠ p0 := by
            intro h; subst h
            have := (hused r).mpr (Or.inr hp0)
            rw [hr] at this; exact Bool.noConfusion this
          have hm := congrFun (hother r hr_ne).1 c
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
          by_cases hct : c.val < t
          · rw [hm, hzero r hr_old c hct, hzero p0 hp0_unused c hct, mul_zero, add_zero]
          · have hce : c = c0 := Fin.ext (by dsimp [c0]; omega)
            subst hce
            rw [hm, hp0_one, mul_one, z2_add_self]
        · intro α _ _ f hf
          rw [← hlin α f hf]
          have hscale : ∀ (s : ZMod 2) m1 m2 p1 p2,
              f (m1 + s • m2) (p1 + s • p2) = f m1 p1 + s • f m2 p2 := by
            intro s m1 m2 p1 p2
            rcases z2_cases s with rfl | rfl
            · simp
            · simpa using hf m1 m2 p1 p2
          constructor
          · intro hall r
            by_cases hr : r = p0
            · subst hr; rw [← hMp0, ← hPp0]; exact hall r
            · have h1 := hall r
              have h2 := hall p0
              rw [(hother r hr).1, (hother r hr).2, hscale, ← hMp0, ← hPp0, h2, smul_zero, add_zero] at h1
              exact h1
          · intro hall r
            by_cases hr : r = p0
            · subst hr; rw [hMp0, hPp0]; exact hall r
            · rw [(hother r hr).1, (hother r hr).2, hscale, hall r, hall p0, smul_zero, add_zero]
        · intro PropRow hP0 hPadd hPM0 r
          have hPrev := hprop PropRow hP0 hPadd hPM0
          by_cases hr : r = p0
          · subst hr; rw [hMp0]; exact hPrev r
          · rw [(hother r hr).1]
            rcases z2_cases (st.M r c0) with h0 | h1
            · rw [h0, zero_smul, add_zero]; exact hPrev r
            · rw [h1, one_smul]; exact hPadd _ _ (hPrev r) (hPrev p0)
      · push Not at hex
        have hallf : ∀ r, cond r = false := fun r => by
          cases h : cond r
          · rfl
          · exact absurd h (hex r)
        rw [hnone hallf]
        refine ⟨hspan, ?_, ?_, hlin, hprop⟩
        · intro r hr
          rcases hpiv r hr with ⟨c, hct, h1, h2⟩
          exact ⟨c, by omega, h1, h2⟩
        · intro r hr c hc
          by_cases hct : c.val < t
          · exact hzero r hr c hct
          · have hce : c = c0 := Fin.ext (by dsimp [c0]; omega)
            subst hce
            have hcf := hallf r
            simp only [cond, hr, Bool.not_false, Bool.true_and] at hcf
            rcases z2_cases (st.M r c0) with h | h
            · exact h
            · simp [h, z2b_one] at hcf
  rcases hloop C le_rfl with ⟨hspan, hpiv, hzero, hlin, hprop⟩
  refine ⟨hspan, ?_, ?_, hlin, hprop⟩
  · intro r hr
    rcases hpiv r hr with ⟨c, _, h1, h2⟩
    exact ⟨c, h1, h2⟩
  · intro r hr c
    exact hzero r hr c c.isLt

theorem gaussElim_rank_eq {R C P : ℕ}
    (M0 : Fin R → Fin C → ZMod 2) (Pay0 : Fin R → Fin P → ZMod 2) :
    let st := gaussElim M0 Pay0
    (Finset.univ.filter (fun r : Fin R => st.used r = true)).card =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M0)) := by
  classical
  intro st
  rcases gaussElim_invariants M0 Pay0 with ⟨hspan, hpiv, hzero, _, _⟩
  let U : Finset (Fin R) := Finset.univ.filter (fun r : Fin R => st.used r = true)
  let S : Submodule (ZMod 2) (Fin C → ZMod 2) := Submodule.span (ZMod 2) (Set.range M0)
  have hmemS : ∀ r : U, st.M r.val ∈ S := by
    intro r
    change st.M r.val ∈ Submodule.span (ZMod 2) (Set.range M0)
    rw [← hspan]
    exact Submodule.subset_span ⟨r.val, rfl⟩
  let v : U → S := fun r => ⟨st.M r.val, hmemS r⟩
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha r
    have hval := congrArg Subtype.val ha
    simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, v] at hval
    rcases hpiv r.val (Finset.mem_filter.mp r.2).2 with ⟨c, h1, hoth⟩
    have hc := congrFun hval c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    rw [Finset.sum_eq_single r] at hc
    · change a r * (gaussElim M0 Pay0).M r.val c = 0 at hc
      rw [h1, mul_one] at hc
      exact hc
    · intro j _ hj
      have hne : j.val ≠ r.val := fun h => hj (Subtype.ext h)
      change a j * (gaussElim M0 Pay0).M j.val c = 0
      rw [hoth j.val hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ Submodule.span (ZMod 2) (Set.range st.M) := by rwa [hspan]
    have hmap : Submodule.span (ZMod 2) (Set.range st.M) ≤
        Submodule.map S.subtype (Submodule.span (ZMod 2) (Set.range v)) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      by_cases hu : st.used r = true
      · have hrU : r ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        exact ⟨v ⟨r, hrU⟩, Submodule.subset_span ⟨⟨r, hrU⟩, rfl⟩, rfl⟩
      · have huf : st.used r = false := by cases h : st.used r <;> simp_all
        have hr0 : st.M r = 0 := funext (hzero r huf)
        rw [hr0]
        exact Submodule.zero_mem _
    rcases hmap hy' with ⟨w, hw, hwy⟩
    have : w = ⟨y, hy⟩ := Subtype.ext hwy
    rwa [← this]
  let b : Module.Basis U (ZMod 2) S := Module.Basis.mk hli htop
  have hcard : Fintype.card U = Module.finrank (ZMod 2) S := (Module.finrank_eq_card_basis b).symm
  rw [← Fintype.card_coe]
  exact hcard

def gaussSigs {N R C P : ℕ} (st : (Fin N → Bool) → GaussState R C P) : Set (Sig N) :=
  Set.range (fun r : Fin R => fun x => (st x).used r) ∪
  {f | ∃ r c, (fun x => z2b ((st x).M r c)) = f} ∪
  {f | ∃ r p, (fun x => z2b ((st x).Pay r p)) = f}

theorem gaussStepB {N R C P : ℕ} (Base : Set (Sig N))
    (hfalse : (fun _ => false) ∈ Base)
    (col : ℕ) (st : (Fin N → Bool) → GaussState R C P) :
    Build (Base ∪ gaussSigs st) (gaussSigs (fun x => gaussStep col (st x)))
      (R * (R + 4) + (C + P) * (2 * R) + R * (1 + (C + P) * 10)) := by
  by_cases hcol : col < C
  · let c0 : Fin C := ⟨col, hcol⟩
    let cond : Fin R → Sig N := fun r x => !((st x).used r) && z2b ((st x).M r c0)
    let isPiv : Fin R → Sig N := fun r x => firstTrue (fun j => cond j x) r
    let pivM : Fin C → Sig N := fun c x =>
      (List.finRange R).any (fun r => isPiv r x && z2b ((st x).M r c))
    let pivP : Fin P → Sig N := fun p x =>
      (List.finRange R).any (fun r => isPiv r x && z2b ((st x).Pay r p))
    have hcondB : Build (Base ∪ gaussSigs st) (Set.range cond) (R * 2) := by
      refine finSigB cond 2 (fun r => ?_)
      have h1 : Build (Base ∪ gaussSigs st) {fun x => !((st x).used r)} 1 :=
        notB (Or.inr (Or.inl (Or.inl ⟨r, rfl⟩)))
      have h2 : Build ((Base ∪ gaussSigs st) ∪ {fun x => !((st x).used r)}) {cond r} 1 :=
        andB (Or.inr rfl) (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c0, rfl⟩))))
      exact seq2B h1 h2
    have hftB : Build ((Base ∪ gaussSigs st) ∪ Set.range cond) (Set.range isPiv) (R * (R + 2)) :=
      firstTrueB cond (Or.inl (Or.inl hfalse)) (fun r => Or.inr ⟨r, rfl⟩)
    let A1 := (Base ∪ gaussSigs st) ∪ (Set.range cond ∪ Set.range isPiv)
    have h1 : Build (Base ∪ gaussSigs st) (Set.range cond ∪ Set.range isPiv) (R * 2 + R * (R + 2)) :=
      seqB hcondB hftB
    have hpivMB : Build A1 (Set.range pivM) (C * (2 * R)) := by
      refine finSigB pivM (2 * R) (fun c => ?_)
      let term : Fin R → Sig N := fun r x => isPiv r x && z2b ((st x).M r c)
      have ht : Build A1 (Set.range term) (R * 1) :=
        finSigB term 1 (fun r =>
          andB (Or.inr (Or.inr ⟨r, rfl⟩)) (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c, rfl⟩)))))
      have hor : Build (A1 ∪ Set.range term) {pivM c} R := by
        have h := orListB (A := A1 ∪ Set.range term) ((List.finRange R).map term)
          (fun f hf => by rcases List.mem_map.mp hf with ⟨r, _, rfl⟩; exact Or.inr ⟨r, rfl⟩)
          (Or.inl (Or.inl (Or.inl hfalse)))
        have heq : (fun x => ((List.finRange R).map term).any (fun f => f x)) = pivM c := by
          funext x; simp [pivM, term, List.any_map]; rfl
        rw [heq, List.length_map, List.length_finRange] at h
        exact h
      exact relaxB (seq2B ht hor) le_rfl Set.subset_union_right (by omega)
    have hpivPB : Build A1 (Set.range pivP) (P * (2 * R)) := by
      refine finSigB pivP (2 * R) (fun p => ?_)
      let term : Fin R → Sig N := fun r x => isPiv r x && z2b ((st x).Pay r p)
      have ht : Build A1 (Set.range term) (R * 1) :=
        finSigB term 1 (fun r =>
          andB (Or.inr (Or.inr ⟨r, rfl⟩)) (Or.inl (Or.inr (Or.inr ⟨r, p, rfl⟩))))
      have hor : Build (A1 ∪ Set.range term) {pivP p} R := by
        have h := orListB (A := A1 ∪ Set.range term) ((List.finRange R).map term)
          (fun f hf => by rcases List.mem_map.mp hf with ⟨r, _, rfl⟩; exact Or.inr ⟨r, rfl⟩)
          (Or.inl (Or.inl (Or.inl hfalse)))
        have heq : (fun x => ((List.finRange R).map term).any (fun f => f x)) = pivP p := by
          funext x; simp [pivP, term, List.any_map]; rfl
        rw [heq, List.length_map, List.length_finRange] at h
        exact h
      exact relaxB (seq2B ht hor) le_rfl Set.subset_union_right (by omega)
    have h2 : Build A1 (Set.range pivM ∪ Set.range pivP) (C * (2 * R) + P * (2 * R)) :=
      unionB hpivMB hpivPB
    let A2 := A1 ∪ (Set.range pivM ∪ Set.range pivP)
    have h3 : Build A2 (gaussSigs (fun x => gaussStep col (st x))) (R * (1 + (C + P) * 10)) := by
      have husedB : Build A2 (Set.range (fun r : Fin R => fun x => (gaussStep col (st x)).used r)) (R * 1) :=
        finSigB _ 1 (fun r => by
          have heq : (fun x => (gaussStep col (st x)).used r) = fun x => (st x).used r || isPiv r x := by
            funext x; simp [gaussStep, hcol, isPiv, cond, c0]
          rw [heq]
          exact orB (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl ⟨r, rfl⟩)))))
            (Or.inl (Or.inr (Or.inr ⟨r, rfl⟩))))
      have hMB : Build A2 {f | ∃ r c, (fun x => z2b ((gaussStep col (st x)).M r c)) = f} (R * (C * 10)) :=
        fin2SigB _ 10 (fun r c => by
          let np : Sig N := fun x => !(isPiv r x)
          let flag : Sig N := fun x => np x && z2b ((st x).M r c0)
          let xored : Sig N := fun x => xor (z2b ((st x).M r c)) (pivM c x)
          let out : Sig N := fun x => if flag x then xored x else z2b ((st x).M r c)
          have hb1 : Build A2 {np} 1 := notB (Or.inl (Or.inr (Or.inr ⟨r, rfl⟩)))
          have hb2 : Build (A2 ∪ {np}) {flag} 1 :=
            andB (Or.inr rfl) (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c0, rfl⟩))))))
          have hb3 : Build ((A2 ∪ {np}) ∪ {flag}) {xored} 4 :=
            xorB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c, rfl⟩)))))))
              (Or.inl (Or.inl (Or.inr (Or.inl ⟨c, rfl⟩))))
          have hb4 : Build (((A2 ∪ {np}) ∪ {flag}) ∪ {xored}) {out} 4 :=
            iteB (Or.inl (Or.inr rfl)) (Or.inr rfl)
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c, rfl⟩))))))))
          have heq : out = fun x => z2b ((gaussStep col (st x)).M r c) := by
            funext x
            simp only [out, flag, np, xored, gaussStep, hcol, ↓reduceDIte, isPiv, cond, c0, pivM]
            cases hf : (!(firstTrue (fun j => !((st x).used j) && z2b ((st x).M j c0)) r) &&
                z2b ((st x).M r c0)) <;> simp [z2b_add, z2b_b2z]
          rw [← heq]
          exact relaxB (transB (transB (transB (extB hb1) (extB hb2)) (extB hb3)) hb4)
            le_rfl Set.subset_union_right (by omega))
      have hPB : Build A2 {f | ∃ r p, (fun x => z2b ((gaussStep col (st x)).Pay r p)) = f} (R * (P * 10)) :=
        fin2SigB _ 10 (fun r p => by
          let np : Sig N := fun x => !(isPiv r x)
          let flag : Sig N := fun x => np x && z2b ((st x).M r c0)
          let xored : Sig N := fun x => xor (z2b ((st x).Pay r p)) (pivP p x)
          let out : Sig N := fun x => if flag x then xored x else z2b ((st x).Pay r p)
          have hb1 : Build A2 {np} 1 := notB (Or.inl (Or.inr (Or.inr ⟨r, rfl⟩)))
          have hb2 : Build (A2 ∪ {np}) {flag} 1 :=
            andB (Or.inr rfl) (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c0, rfl⟩))))))
          have hb3 : Build ((A2 ∪ {np}) ∪ {flag}) {xored} 4 :=
            xorB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨r, p, rfl⟩))))))
              (Or.inl (Or.inl (Or.inr (Or.inr ⟨p, rfl⟩))))
          have hb4 : Build (((A2 ∪ {np}) ∪ {flag}) ∪ {xored}) {out} 4 :=
            iteB (Or.inl (Or.inr rfl)) (Or.inr rfl)
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨r, p, rfl⟩)))))))
          have heq : out = fun x => z2b ((gaussStep col (st x)).Pay r p) := by
            funext x
            simp only [out, flag, np, xored, gaussStep, hcol, ↓reduceDIte, isPiv, cond, c0, pivP]
            cases hf : (!(firstTrue (fun j => !((st x).used j) && z2b ((st x).M j c0)) r) &&
                z2b ((st x).M r c0)) <;> simp [z2b_add, z2b_b2z]
          rw [← heq]
          exact relaxB (transB (transB (transB (extB hb1) (extB hb2)) (extB hb3)) hb4)
            le_rfl Set.subset_union_right (by omega))
      exact relaxB (unionB (unionB husedB hMB) hPB) le_rfl Set.subset_union_right
        (by ring_nf; omega)
    have hall := transB (transB (extB h1) (extB h2)) h3
    exact relaxB hall le_rfl Set.subset_union_right (by ring_nf; omega)
  · have heq : (fun x => gaussStep col (st x)) = st := by
      funext x; simp [gaussStep, hcol]
    rw [heq]
    exact relaxB (idleB (A := Base ∪ gaussSigs st) (B := gaussSigs st) Set.subset_union_right)
      le_rfl Set.subset_union_right (Nat.zero_le _)

theorem gaussElimB {N R C P : ℕ} (Base : Set (Sig N))
    (hfalse : (fun _ => false) ∈ Base)
    (M0 : (Fin N → Bool) → Fin R → Fin C → ZMod 2)
    (Pay0 : (Fin N → Bool) → Fin R → Fin P → ZMod 2)
    (hM0 : ∀ r c, (fun x => z2b (M0 x r c)) ∈ Base)
    (hPay0 : ∀ r p, (fun x => z2b (Pay0 x r p)) ∈ Base) :
    Build Base (gaussSigs (fun x => gaussElim (M0 x) (Pay0 x)))
      (C * (R * (R + 4) + (C + P) * (2 * R) + R * (1 + (C + P) * 10))) := by
  let st0 : (Fin N → Bool) → GaussState R C P := fun x => ⟨fun _ => false, M0 x, Pay0 x⟩
  have hst0 : gaussSigs st0 ⊆ Base := by
    rintro f ((⟨r, rfl⟩ | ⟨r, c, rfl⟩) | ⟨r, p, rfl⟩)
    · exact hfalse
    · exact hM0 r c
    · exact hPay0 r p
  have hit := iterB (Sigs := gaussSigs) (step := gaussStep)
    (c := R * (R + 4) + (C + P) * (2 * R) + R * (1 + (C + P) * 10))
    (Base := Base) (fun col st => gaussStepB Base hfalse col st) C st0
  exact relaxB hit (Set.union_subset le_rfl hst0) Set.subset_union_right le_rfl

def shiftOneHot {L : ℕ} (p : Fin (L + 1) → Bool) : Fin (L + 1) → Bool :=
  fun k => if h0 : k.val = 0 then false else p ⟨k.val - 1, by omega⟩

theorem shiftOneHot_spec {L e : ℕ} (_he : e < L) :
    shiftOneHot (fun k : Fin (L + 1) => decide (k.val = e)) =
      fun k : Fin (L + 1) => decide (k.val = e + 1) := by
  funext k
  unfold shiftOneHot
  by_cases h0 : k.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    by_cases hk : k.val = e + 1
    · simp [hk]
    · simp only [hk, decide_false, decide_eq_false_iff_not]; omega
def countOneHot {m : ℕ} (u : Fin m → Bool) : Fin (m + 1) → Bool :=
  (List.range m).foldl
    (fun p r => if hr : r < m then (if u ⟨r, hr⟩ then shiftOneHot p else p) else p)
    (fun k => decide (k.val = 0))

theorem countOneHot_spec {m : ℕ} (u : Fin m → Bool) :
    countOneHot u = fun k : Fin (m + 1) =>
      decide (k.val = (Finset.univ.filter (fun j : Fin m => u j = true)).card) := by
  have hloop : ∀ r ≤ m,
      (List.range r).foldl
        (fun p i => if hi : i < m then (if u ⟨i, hi⟩ then shiftOneHot p else p) else p)
        (fun k : Fin (m + 1) => decide (k.val = 0)) =
      fun k : Fin (m + 1) =>
        decide (k.val = (Finset.univ.filter (fun j : Fin m => j.val < r ∧ u j = true)).card) := by
    intro r
    induction r with
    | zero =>
      intro _; funext k; simp
    | succ r ih =>
      intro hr
      have hrm : r < m := by omega
      let j0 : Fin m := ⟨r, hrm⟩
      set Sr := Finset.univ.filter (fun j : Fin m => j.val < r ∧ u j = true)
      set Sr1 := Finset.univ.filter (fun j : Fin m => j.val < r + 1 ∧ u j = true)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      simp only [hrm, ↓reduceDIte]
      by_cases hu : u j0 = true
      · have hSr1_eq : Sr1 = insert j0 Sr := by
          ext j
          simp only [Sr1, Sr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hju⟩
            by_cases hje : j.val = r
            · left; exact Fin.ext hje
            · right; exact ⟨by omega, hju⟩
          · rintro (rfl | ⟨hlt, hju⟩)
            · exact ⟨by simp [j0], hu⟩
            · exact ⟨by omega, hju⟩
        have hj0_not : j0 ∉ Sr := by simp [Sr, j0]
        have hlt_m : Sr.card < m := by
          have hsub : Sr1.card ≤ m := by
            calc Sr1.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
              _ = m := Fintype.card_fin m
          rw [hSr1_eq, Finset.card_insert_of_notMem hj0_not] at hsub
          omega
        simp only [j0, hu, ↓reduceIte]
        rw [shiftOneHot_spec hlt_m, hSr1_eq, Finset.card_insert_of_notMem hj0_not]
      · have huf : u j0 = false := by cases h' : u j0 <;> simp_all
        have hSr1_eq : Sr1 = Sr := by
          ext j
          simp only [Sr1, Sr, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hju⟩
            refine ⟨?_, hju⟩
            by_contra hge
            have hje : j = j0 := Fin.ext (by dsimp [j0]; omega)
            rw [hje, huf] at hju; exact Bool.noConfusion hju
          · rintro ⟨hlt, hju⟩; exact ⟨by omega, hju⟩
        simp only [j0, huf, Bool.false_eq_true, ↓reduceIte, hSr1_eq]
  rw [countOneHot, hloop m le_rfl]
  funext k
  congr 1
  congr 1
  congr 1
  ext j
  simp

theorem countOneHotB {N m : ℕ} (Base : Set (Sig N))
    (hfalse : (fun _ => false) ∈ Base) (htrue : (fun _ => true) ∈ Base)
    (u : (Fin N → Bool) → Fin m → Bool)
    (hu : ∀ j : Fin m, (fun x => u x j) ∈ Base) :
    Build Base (Set.range (fun k : Fin (m + 1) => fun x => countOneHot (u x) k))
      (m * ((m + 1) * 4)) := by
  let Sigs : ((Fin N → Bool) → (Fin (m + 1) → Bool)) → Set (Sig N) :=
    fun p => Set.range (fun k : Fin (m + 1) => fun x => p x k)
  let st0 : (Fin N → Bool) → (Fin (m + 1) → Bool) := fun _ k => decide (k.val = 0)
  have hst0 : Sigs st0 ⊆ Base := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    by_cases hk : k = 0
    · have heq : (fun x : Fin N → Bool => st0 x k) = (fun _ => true) := by
        funext _; simp [st0, hk]
      rw [heq]; exact htrue
    · have heq : (fun x : Fin N → Bool => st0 x k) = (fun _ => false) := by
        funext _; simp [st0, hk]
      rw [heq]; exact hfalse
  have hloop : ∀ r, Build Base (Sigs (fun x =>
      (List.range r).foldl
        (fun p i => if hi : i < m then (if u x ⟨i, hi⟩ then shiftOneHot p else p) else p)
        (st0 x))) (r * ((m + 1) * 4)) := by
    intro r
    induction r with
    | zero => simpa using idleB (A := Base) (B := Sigs st0) hst0
    | succ r ih =>
      let pr : (Fin N → Bool) → (Fin (m + 1) → Bool) := fun x =>
        (List.range r).foldl
          (fun p i => if hi : i < m then (if u x ⟨i, hi⟩ then shiftOneHot p else p) else p)
          (st0 x)
      have hstep : Build (Base ∪ Sigs pr)
          (Sigs (fun x => if hr : r < m then (if u x ⟨r, hr⟩ then shiftOneHot (pr x) else pr x) else pr x))
          ((m + 1) * 4) := by
        by_cases hr : r < m
        · refine finSigB _ 4 (fun k => ?_)
          have hsh : (fun x => shiftOneHot (pr x) k) ∈ Base ∪ Sigs pr := by
            unfold shiftOneHot
            by_cases h0 : k.val = 0
            · simp only [h0, ↓reduceDIte]; exact Or.inl hfalse
            · simp only [h0, ↓reduceDIte]; exact Or.inr ⟨⟨k.val - 1, by omega⟩, rfl⟩
          have heq : (fun x => (if hr' : r < m then (if u x ⟨r, hr'⟩ then shiftOneHot (pr x) else pr x) else pr x) k) =
              fun x => if u x ⟨r, hr⟩ then shiftOneHot (pr x) k else pr x k := by
            funext x; simp only [hr, ↓reduceDIte]; cases u x ⟨r, hr⟩ <;> rfl
          rw [heq]
          exact iteB (Or.inl (hu ⟨r, hr⟩)) hsh (Or.inr ⟨k, rfl⟩)
        · have heq : (fun x => if hr' : r < m then (if u x ⟨r, hr'⟩ then shiftOneHot (pr x) else pr x) else pr x) = pr := by
            funext x; simp [hr]
          rw [heq]
          exact relaxB (idleB (A := Base ∪ Sigs pr) (B := Sigs pr) Set.subset_union_right)
            le_rfl Set.subset_union_right (Nat.zero_le _)
      have heq : (fun x => (List.range (r + 1)).foldl
          (fun p i => if hi : i < m then (if u x ⟨i, hi⟩ then shiftOneHot p else p) else p) (st0 x)) =
          fun x => if hr : r < m then (if u x ⟨r, hr⟩ then shiftOneHot (pr x) else pr x) else pr x := by
        funext x; simp [List.range_succ, List.foldl_append, pr]
      rw [heq]
      exact relaxB (seq2B ih hstep) le_rfl Set.subset_union_right (by simp [Nat.succ_mul])
  exact hloop m
theorem bankAnyB {N n} {A : Set (Sig N)} (f : Fin n → Sig N)
    (hf : ∀ i, f i ∈ A) (hz : (fun _ => false) ∈ A) :
    Build A {fun x => (List.finRange n).any (fun i => f i x)} n := by
  simpa [List.any_map,Function.comp_def] using orListB ((List.finRange n).map f) (by simpa using hf) hz
theorem bankAllB {N n} {A : Set (Sig N)} (f : Fin n → Sig N)
    (hf : ∀ i, f i ∈ A) (hz : (fun _ => true) ∈ A) :
    Build A {fun x => (List.finRange n).all (fun i => f i x)} n := by
  simpa [List.all_map,Function.comp_def] using andListB ((List.finRange n).map f) (by simpa using hf) hz

section Compile
variable {N : ℕ}
private abbrev X (N : ℕ) := Fin N → Bool
private abbrev Single (A : Set (Sig N)) (f : Sig N) (cost : ℕ) := Build A {f} cost
private theorem given {A : Set (Sig N)} {f : Sig N} (h : f ∈ A) : Single A f 0 := idleB (Set.singleton_subset_iff.mpr h)
private theorem widen {A : Set (Sig N)} {B : Set (Sig N)} {a b : ℕ} (h : Build A B a) (he : a ≤ b) : Build A B b := relaxB h le_rfl Set.subset_union_right he
private theorem bothB {A : Set (Sig N)} {f g : Sig N} {a b : ℕ} (h : Single A f a) (h' : Single A g b) :
    Single A (fun x => f x && g x) (a+b+1) := seq2B (unionB h h') (andB (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
private theorem diffB {A : Set (Sig N)} {f g : Sig N} {a b : ℕ} (h : Single A f a) (h' : Single A g b) :
    Single A (fun x => xor (f x) (g x)) (a+b+4) := seq2B (unionB h h') (xorB (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
private theorem negB {A : Set (Sig N)} {f : Sig N} {a : ℕ} (h : Single A f a) : Single A (fun x => !(f x)) (a+1) := seq2B h (notB (Or.inr rfl))
private theorem plusB {A : Set (Sig N)} {f g : X N → F} {a b : ℕ} (h : Single A (fun x => z2b (f x)) a) (h' : Single A (fun x => z2b (g x)) b) :
    Single A (fun x => z2b (f x + g x)) (a+b+4) := by simpa only [z2b_add] using diffB h h'
private theorem timesB {A : Set (Sig N)} {f g : X N → F} {a b : ℕ} (h : Single A (fun x => z2b (f x)) a) (h' : Single A (fun x => z2b (g x)) b) :
    Single A (fun x => z2b (f x * g x)) (a+b+1) := by simpa only [z2b_mul] using bothB h h'
private theorem eqFB {A : Set (Sig N)} {f g : X N → F} {a b : ℕ} (h : Single A (fun x => z2b (f x)) a) (h' : Single A (fun x => z2b (g x)) b) :
    Single A (fun x => decide (f x = g x)) (a+b+5) := by
  have he : ∀ a b : F, decide (a = b) = !xor (z2b a) (z2b b) := by decide +kernel
  simpa only [he,Nat.add_assoc] using negB (diffB h h')
private theorem orFinCost {A : Set (Sig N)} {m c : ℕ} (f : Fin m → Sig N) (hf : ∀ i, Single A (f i) c) (h0 : (fun _ => false) ∈ A) :
    Single A (fun x => (List.finRange m).any (fun i => f i x)) (m*c+m) := seq2B (finSigB f c hf) (bankAnyB f (fun i => Or.inr ⟨i,rfl⟩) (Or.inl h0))
private theorem allFinCost {A : Set (Sig N)} {m c : ℕ} (f : Fin m → Sig N) (hf : ∀ i, Single A (f i) c) (h1 : (fun _ => true) ∈ A) :
    Single A (fun x => (List.finRange m).all (fun i => f i x)) (m*c+m) := seq2B (finSigB f c hf) (bankAllB f (fun i => Or.inr ⟨i,rfl⟩) (Or.inl h1))
private def wordS {k} (v : X N → W k) : Set (Sig N) := Set.range fun j => fun x => z2b (v x j)
private abbrev WordIn {k} (A : Set (Sig N)) (v : X N → W k) := ∀ j, (fun x => z2b (v x j)) ∈ A
private theorem leading {A : Set (Sig N)} {k} {v : X N → W k} : WordIn (A ∪ wordS v) v := fun j => Or.inr ⟨j,rfl⟩
private theorem runBuild {k r} (hk : 0 < k) (b : Bool) (name w : X N → W k) (ct : X N → Fin r → W k) (A : Set (Sig N))
    (hc : ∀ b : Bool, (fun _ => b) ∈ A) (hn : WordIn A name) (hw : WordIn A w) (hct : ∀ i, WordIn A (fun x => ct x i)) (l : List (Fin r)) :
    Build A (wordS fun x => run hk b (name x) (ct x) (w x) l) (k*4 + l.length*(k*60)) := by
  induction l using List.reverseRecOn with
  | nil => simpa [run,wordS] using finSigB _ 4 (fun j => plusB (given (hw (shift hk j (start b)))) (given (hn j)))
  | append_singleton l i ih =>
    let z := fun x => run hk b (name x) (ct x) (w x) l
    let B := A ∪ wordS z
    let mix := fun (j : Fin k) (x : X N) => z x j + z x (ix hk (j.val+delay b)) + z x (shift hk j (delay b))
    have mixB (j : Fin k) : Single B (fun x => z2b (mix j x)) 8 :=
      plusB (plusB (given (leading j)) (given (leading (ix hk (j.val+delay b))))) (given (leading (shift hk j (delay b))))
    have one : Single B (fun _ => z2b (1:F)) 0 := given (Or.inl (hc _))
    have hstep : Build B (wordS fun x => run hk b (name x) (ct x) (w x) (l++[i])) (k*60) := by
      refine finSigB _ 60 (fun j => ?_)
      have bus := plusB (plusB (plusB (mixB j) (timesB (plusB one (mixB (ix hk (j.val+1)))) (mixB (ix hk (j.val+2)))))
        (given (Or.inl (hw (shift hk j (feed b i.val)))) : Single B _ 0)) (given (Or.inl (hct i j)) : Single B _ 0)
      simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,mix,z] using widen bus (show _ ≤ 60 by decide +kernel)
    exact widen (seq2B ih hstep) (by simp [Nat.add_mul,Nat.add_assoc])

end Compile

noncomputable section OracleBuild
variable {N k m : ℕ}
private def genCost (k m : ℕ) := k*(m+m*4)
private theorem produceB (A : Set (Sig N)) (hc : (fun _ => false) ∈ A) (g : X N → Fin m → W k) (a : X N → W m)
    (hg : ∀ j, WordIn A (fun x => g x j)) (ha : WordIn A a) : Build A (wordS fun x => linGen (g x) (a x)) (genCost k m) := by
  refine finSigB _ _ (fun p => ?_)
  let z := fun (i : Fin m) (x : X N) => z2b (a x i * g x i p)
  have hh := finSigB z 1 (fun i => timesB (given (ha i)) (given (hg i p)))
  have ht := xorListB (A := A ∪ Set.range z) ((List.finRange m).map z) (by intro f hf; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf; exact Or.inr ⟨i,rfl⟩) (Or.inl hc)
  have he : (fun x => z2b (linGen (g x) (a x) p)) = fun x => xorList (((List.finRange m).map z).map (fun f => f x)) := by
    funext x; simp only [linGen,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,z2b_fin_sum,List.map_map,Function.comp_def,z]
  rw [he]; simpa [Nat.mul_comm] using seq2B hh ht
end OracleBuild

section RawInputs
private abbrev InputN (k m t r : ℕ) := (m+3+2*r)*k+t
private abbrev Slot (k m t r : ℕ) := Fin k ⊕ ((Fin m × Fin k) ⊕ ((Bool × Fin k) ⊕ ((Bool × Fin r × Fin k) ⊕ Fin t)))
private def sBase {k m t r} (j : Fin k) : Slot k m t r := Sum.inl j
private def sGen {k m t r} (i : Fin m) (j : Fin k) : Slot k m t r := Sum.inr (Sum.inl (i,j))
private def sName {k m t r} (b : Bool) (j : Fin k) : Slot k m t r := Sum.inr (Sum.inr (Sum.inl (b,j)))
private def sCT {k m t r} (b : Bool) (i : Fin r) (j : Fin k) : Slot k m t r := Sum.inr (Sum.inr (Sum.inr (Sum.inl (b,i,j))))
private def sTar {k m t r} (i : Fin t) : Slot k m t r := Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
private def slots (k m t r : ℕ) : List (Slot k m t r) :=
  List.ofFn sBase ++ (List.ofFn fun i => List.ofFn (sGen i)).flatten ++ List.ofFn (sName false) ++ List.ofFn (sName true) ++
    (List.ofFn fun i => List.ofFn (sCT false i)).flatten ++ (List.ofFn fun i => List.ofFn (sCT true i)).flatten ++ List.ofFn sTar
private theorem sizeSlots (k m t r : ℕ) : (slots k m t r).length = InputN k m t r := by
  simp [slots,List.length_flatten, InputN, Function.comp_def, List.ofFn_const]; ring
private theorem allSlots {k m t r} (s : Slot k m t r) : s ∈ slots k m t r := by
  rcases s with j | (⟨i,j⟩ | (⟨b,j⟩ | (⟨b,i,j⟩ | i)))
  · simp [slots,sBase,List.mem_ofFn]
  · simp [slots,sGen,List.mem_flatten,List.mem_ofFn]
  · cases b <;> simp [slots,sName,List.mem_ofFn]
  · cases b <;> simp [slots,sCT,List.mem_flatten,List.mem_ofFn] <;> tauto
  · simp [slots,sTar,List.mem_ofFn]
private def sIx {k m t r} (s : Slot k m t r) : Fin (InputN k m t r) :=
  ⟨(slots k m t r).idxOf s, sizeSlots k m t r ▸ List.idxOf_lt_length_of_mem (allSlots s)⟩
private def raw {k m t r} (x : X (InputN k m t r)) (s : Slot k m t r) := b2z (x (sIx s))
private def vec {k m t r} (f : Slot k m t r → F) : X (InputN k m t r) :=
  fun i => z2b (f ((slots k m t r).get ⟨i.val,by rw [sizeSlots]; exact i.isLt⟩))
private theorem raw_vec {k m t r} (f : Slot k m t r → F) : raw (vec f) = f := by
  funext s; simp [raw,vec,sIx,b2z_z2b,List.get_eq_getElem,List.getElem_idxOf]
private def assignment {k m t r} (base : W k) (gen : Fin m → W k) (name : Bool → W k) (ct : Bool → Fin r → W k) (tar : Fin t → F) : Slot k m t r → F :=
  Sum.elim base (Sum.elim (fun p => gen p.1 p.2) (Sum.elim (fun p => name p.1 p.2) (Sum.elim (fun p => ct p.1 p.2.1 p.2.2) tar)))
private theorem vec_spec {k m t r} (base : W k) (gen : Fin m → W k) (name : Bool → W k) (ct : Bool → Fin r → W k) (tar : Fin t → F) :
    let pack := fun w : W k => List.ofFn (fun j => decide (w j ≠ 0))
    List.ofFn (vec (assignment base gen name ct tar)) = pack base ++ (List.ofFn (fun i => pack (gen i))).flatten ++ pack (name false) ++ pack (name true) ++
    (List.ofFn (fun i => pack (ct false i))).flatten ++ (List.ofFn (fun i => pack (ct true i))).flatten ++ List.ofFn (fun i => decide (tar i ≠ 0)) := by
  intro pack
  let f := assignment base gen name ct tar
  have he : List.ofFn (vec f) = (slots k m t r).map (fun s => z2b (f s)) := by
    apply List.ext_getElem
    · simp [sizeSlots]
    · intro i hi hj; simp [vec]
  rw [he]; simp only [slots,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def]; rfl
end RawInputs



noncomputable section Probes
variable {k m t r : ℕ}
private abbrev Fields := Slot k m t r → F
private def bg (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (j : Fin k) := z (sBase j)
private def gg (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (i : Fin m) (j : Fin k) := z (sGen i j)
private def nm (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (b : Bool) (j : Fin k) := z (sName b j)
private def ctAt (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (b : Bool) (i : Fin r) (j : Fin k) := z (sCT b i j)
private def tarAt (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (i : Fin t) := z (sTar i)
private def traceOf (time : Fin t → Fin (r+1)) (j : Fin t) := (List.finRange r).take (time j).val
private def scopeOf (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1)) (j : Fin t) := depRun hk (col j) (traceOf time j) (site j)

private abbrev ZB (p : Prop) := @decide p (Classical.propDecidable _)
private def ProbeBuild {N k t : ℕ} (A : Set (Sig N)) (ok : X N → Fin t → W k → Prop) (pc : ℕ) :=
  ∀ D, A ⊆ D → ∀ v, WordIn D v → ∀ j, Single D (fun x => ZB (ok x j (v x))) pc

private def probe (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1))
    (z : Fields (m:=m)) (j : Fin t) (w : W k) := run hk (col j) (nm z (col j)) (ctAt z (col j)) w (traceOf time j) (site j) = tarAt z j
private def probeCost (k r : ℕ) := k*4 + ((k*4+r*(k*60))+5)
private def plusKey (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (w : W k) := bg z + w
private def wires0 (N : ℕ) := Set.range (fun i : Fin N => fun x : X N => x i)
private def startSet (N : ℕ) : Set (Sig N) := wires0 N ∪ ({fun _ => false} ∪ {fun _ => true})
private lemma constants0 {N} (b : Bool) : (fun _ => b) ∈ startSet N := by cases b <;> simp [startSet]
private lemma field0 (s : Slot k m t r) : (fun x => z2b (raw x s)) ∈ startSet (InputN k m t r) := by
  left; exact ⟨sIx s,funext (fun x => (z2b_b2z (x (sIx s))).symm)⟩
private theorem compileProbe (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1)) :
    ProbeBuild (startSet (InputN k m t r)) (fun x j w => probe hk site col time (raw x) j (plusKey (raw x) w)) (probeCost k r) := by
  intro D hD v hv j
  let w := fun x => plusKey (raw x) (v x)
  have Wb : Build D (wordS w) (k*4) := finSigB _ 4 (fun l => plusB (given (hD (field0 (sBase l)))) (given (hv l)))
  let B := D ∪ wordS w
  have hB (s : Slot k m t r) : (fun x => z2b (raw x s)) ∈ B := Or.inl (hD (field0 s))
  let l := traceOf time j
  let z := fun x => run hk (col j) (nm (raw x) (col j)) (ctAt (raw x) (col j)) (w x) l
  have R := runBuild hk (col j) (fun x => nm (raw x) (col j)) w (fun x => ctAt (raw x) (col j)) B
    (fun b => Or.inl (hD (constants0 b))) (fun a => hB (sName (col j) a)) leading (fun i a => hB (sCT (col j) i a)) l
  have hl : l.length ≤ r := by simp [l,traceOf]
  have hh : k*4+l.length*(k*60) ≤ k*4+r*(k*60) := by gcongr
  have E := eqFB (A := B ∪ wordS z) (given (leading (site j))) (given (Or.inl (hB (sTar j))))
  have he (x : X (InputN k m t r)) : decide (z x (site j) = raw x (sTar j)) = ZB (probe hk site col time (raw x) j (w x)) := by
    change decide (z x (site j) = raw x (sTar j)) = ZB (z x (site j) = raw x (sTar j))
    by_cases h : z x (site j) = raw x (sTar j) <;> simp [h,ZB]
  apply seq2B Wb
  apply seq2B (widen R hh)
  simpa only [he,zero_add] using E
private def answer (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1)) (z : Fields (m:=m)) :=
  Nat.card {w : W k // w ∈ Set.range (fun a : W m => bg z + ∑ j : Fin m, a j • gg z j) ∧ ∀ j, probe hk site col time z j w}
end Probes

section PeriodRows
variable {m k : ℕ}

private abbrev Form (k : ℕ) := W k →ₗ[F] F

private def wordSpan (g : Fin m → W k) : Submodule F (W k) :=
  Submodule.span F (Set.range g)

private lemma gen_mem_wordSpan (g : Fin m → W k) (j : Fin m) :
    g j ∈ wordSpan g :=
  Submodule.subset_span ⟨j, rfl⟩

private lemma linGen_range (g : Fin m → W k) :
    (linGen g).range = wordSpan g := by
  apply le_antisymm
  · rintro w ⟨c, rfl⟩
    change (∑ j : Fin m, c j • g j) ∈ wordSpan g
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) (gen_mem_wordSpan g j)
  · rw [wordSpan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    simp [linGen, Pi.single_apply, ite_smul]

private lemma form_zero_on_span (g : Fin m → W k) (a : Form k)
    (ha : ∀ j, a (g j) = 0) {w : W k} (hw : w ∈ wordSpan g) : a w = 0 := by
  exact (show wordSpan g ≤ a.ker from
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ha j)) hw

private def quadProd (l a b : Form k) (A B : F) (x : W k) : F :=
  l x + (A + a x) * (B + b x)

private def radRow (a b : Form k) (v : W k) : Form k :=
  b v • a + a v • b

private def prodDiag (a b : Form k) (g : Fin m → W k) : F :=
  b2z ((List.finRange m).any fun j => z2b (a (g j)) && z2b (b (g j)))

private def linRow (l a b : Form k) (A B c : F) : Form k :=
  l + (B + c) • a + A • b

private lemma prodDiag_mul (a b : Form k) (g : Fin m → W k) (d : W k)
    (hd : d ∈ wordSpan g) (hr : ∀ j, radRow a b (g j) d = 0) :
    a d * b d = prodDiag a b g * a d := by
  have hrow (j : Fin m) : b (g j) * a d + a (g j) * b d = 0 := by
    simpa only [radRow, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using hr j
  by_cases h : ∃ j, a (g j) = 1 ∧ b (g j) = 1
  · obtain ⟨j, hj, hj'⟩ := h
    have hc : prodDiag a b g = 1 := by
      unfold prodDiag
      have hx : (List.finRange m).any (fun j => z2b (a (g j)) && z2b (b (g j))) = true :=
        List.any_eq_true.mpr ⟨j, List.mem_finRange j, by simp [hj, hj', z2b_one]⟩
      rw [hx]; rfl
    have he : b d = a d := by
      have hh : a d + b d = 0 := by simpa [hj, hj'] using hrow j
      linear_combination hh - z2_add_self (a d)
    rw [hc, he, one_mul, z2_mul_self]
  · have hc : prodDiag a b g = 0 := by
      unfold prodDiag
      have hx : (List.finRange m).any (fun j => z2b (a (g j)) && z2b (b (g j))) = false := by
        apply Bool.eq_false_iff.mpr
        intro ha
        obtain ⟨j, _, hj⟩ := List.any_eq_true.mp ha
        rcases z2_cases (a (g j)) with h0 | h1
        · simp [h0, z2b_zero] at hj
        rcases z2_cases (b (g j)) with h0 | h2
        · simp [h0, z2b_zero] at hj
        exact h ⟨j, h1, h2⟩
      rw [hx]; rfl
    by_cases ha : ∃ j, a (g j) = 1
    · obtain ⟨j, haj⟩ := ha
      have hbj : b (g j) = 0 := (z2_cases _).resolve_right (fun hbj => h ⟨j, haj, hbj⟩)
      have hb : b d = 0 := by simpa [haj, hbj] using hrow j
      simp [hc, hb]
    · have ha' : a d = 0 := form_zero_on_span g a
        (fun j => (z2_cases _).resolve_right (fun h1 => ha ⟨j, h1⟩)) hd
      simp [hc, ha']

private lemma quadProd_diff (l a b : Form k) (A B : F) (w d : W k) :
    quadProd l a b A B (w + d) - quadProd l a b A B w =
      l d + B * a d + A * b d + a d * b d + (b w * a d + a w * b d) := by
  simp only [quadProd, map_add]
  ring

private theorem quadProd_period_rows (l a b : Form k) (A B : F) (g : Fin m → W k)
    (d : W k) (hd : d ∈ wordSpan g) :
    (∀ w ∈ wordSpan g, quadProd l a b A B (w + d) = quadProd l a b A B w) ↔
      ((∀ j, radRow a b (g j) d = 0) ∧ linRow l a b A B (prodDiag a b g) d = 0) := by
  let c := l d + B * a d + A * b d + a d * b d
  have hdiff (w : W k) :
      quadProd l a b A B (w + d) = quadProd l a b A B w ↔ c + radRow a b w d = 0 := by
    rw [← sub_eq_zero, quadProd_diff]
    rfl
  have hrw (w : W k) : radRow a b w d = radRow a b d w := by
    simp only [radRow, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hlin (hr : ∀ j, radRow a b (g j) d = 0) :
      c = linRow l a b A B (prodDiag a b g) d := by
    simp only [c, linRow, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      prodDiag_mul a b g d hd hr]
    ring
  constructor
  · intro h
    have hc : c = 0 := by
      simpa [radRow] using (hdiff 0).mp (h 0 (Submodule.zero_mem _))
    have hr (j : Fin m) : radRow a b (g j) d = 0 := by
      simpa [hc] using (hdiff (g j)).mp (h _ (gen_mem_wordSpan g j))
    exact ⟨hr, (hlin hr).symm.trans hc⟩
  · rintro ⟨hr, h0⟩ w hw
    have hw' : radRow a b w d = 0 :=
      (hrw w).trans (form_zero_on_span g (radRow a b d) (fun j => (hrw (g j)).symm.trans (hr j)) hw)
    apply (hdiff w).mpr
    simp [hw', hlin hr, h0]

end PeriodRows

section ProbeRows
variable {k m t r : ℕ}

private def atCoord (p : Fin k) : Form k :=
  { toFun := fun w => w p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private def startForm (hk : 0 < k) (b : Bool) (p : Fin k) : Form k :=
  atCoord (shift hk p (start b))

private def mixForm (hk : 0 < k) (b : Bool) (p : Fin k) : Form k :=
  startForm hk b p + startForm hk b (ix hk (p.val + delay b)) +
    startForm hk b (shift hk p (delay b))

private def startVal (hk : 0 < k) (b : Bool) (u w : W k) (p : Fin k) : F :=
  w (shift hk p (start b)) + u p

private def mixVal (hk : 0 < k) (b : Bool) (u w : W k) (p : Fin k) : F :=
  startVal hk b u w p + startVal hk b u w (ix hk (p.val + delay b)) +
    startVal hk b u w (shift hk p (delay b))

private lemma mixVal_add (hk : 0 < k) (b : Bool) (u w d : W k) (p : Fin k) :
    mixVal hk b u (w + d) p = mixVal hk b u w p + mixForm hk b p d := by
  simp only [mixVal, startVal, mixForm, startForm, atCoord, LinearMap.add_apply, Pi.add_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  abel

private def earlyForm (hk : 0 < k) (b : Bool) (p : Fin k) (l : List (Fin r)) : Form k :=
  match l with
  | [] => startForm hk b p
  | i :: _ => mixForm hk b p + atCoord (shift hk p (feed b i.val))

private def earlyLeft (hk : 0 < k) (b : Bool) (p : Fin k) (l : List (Fin r)) : Form k :=
  if l.isEmpty then 0 else mixForm hk b (ix hk (p.val + 1))

private def earlyRight (hk : 0 < k) (b : Bool) (p : Fin k) (l : List (Fin r)) : Form k :=
  if l.isEmpty then 0 else mixForm hk b (ix hk (p.val + 2))

private def earlyValLeft (hk : 0 < k) (b : Bool) (p : Fin k) (l : List (Fin r)) (u base : W k) : F :=
  if l.isEmpty then 0 else 1 + mixVal hk b u base (ix hk (p.val + 1))

private def earlyValRight (hk : 0 < k) (b : Bool) (p : Fin k) (l : List (Fin r)) (u base : W k) : F :=
  if l.isEmpty then 0 else mixVal hk b u base (ix hk (p.val + 2))

private lemma early_run_quad (hk : 0 < k) (b : Bool) (p : Fin k) (l : List (Fin r))
    (u base : W k) (c : Fin r → W k) (hl : l.length ≤ 1) :
    ∃ offset : F, ∀ w,
      run hk b u c (base + w) l p = offset +
        quadProd (earlyForm hk b p l) (earlyLeft hk b p l) (earlyRight hk b p l)
          (earlyValLeft hk b p l u base) (earlyValRight hk b p l u base) w := by
  cases l with
  | nil =>
      refine ⟨startVal hk b u base p, fun w => ?_⟩
      simp only [run, List.foldl_nil, quadProd, earlyForm, earlyLeft, earlyRight, earlyValLeft,
        earlyValRight, List.isEmpty_nil, ↓reduceIte, LinearMap.zero_apply, zero_add, mul_zero, add_zero,
        startVal, startForm, atCoord, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      abel
  | cons i l =>
      cases l with
      | cons j l => simp at hl
      | nil =>
          refine ⟨mixVal hk b u base p + base (shift hk p (feed b i.val)) + c i p, fun w => ?_⟩
          change mixVal hk b u (base + w) p +
              (1 + mixVal hk b u (base + w) (ix hk (p.val + 1))) *
              mixVal hk b u (base + w) (ix hk (p.val + 2)) +
              (base + w) (shift hk p (feed b i.val)) + c i p = _
          simp only [mixVal_add, Pi.add_apply, quadProd, earlyForm, earlyLeft, earlyRight,
            earlyValLeft, earlyValRight, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            LinearMap.add_apply, atCoord, LinearMap.coe_mk, AddHom.coe_mk]
          ring

private def periodRows (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (q : Fin 3)
    (row : Fin t × (Option (Fin m) ⊕ Fin k)) : Form k :=
  let j := row.1
  if own j ≠ q then 0
  else if (time j).val ≤ 1 then
    let l := traceOf time j
    let a := earlyLeft hk (col j) (site j) l
    let b := earlyRight hk (col j) (site j) l
    match row.2 with
    | Sum.inl (some v) => radRow a b (gg z v)
    | Sum.inl none =>
        linRow (earlyForm hk (col j) (site j) l) a b
          (earlyValLeft hk (col j) (site j) l (nm z (col j)) (bg z))
          (earlyValRight hk (col j) (site j) l (nm z (col j)) (bg z))
          (prodDiag a b (gg z))
    | Sum.inr _ => 0
  else match row.2 with
    | Sum.inl _ => 0
    | Sum.inr v => if v ∈ scopeOf hk site col time j then atCoord v else 0

private theorem periodRows_spec (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (q : Fin 3)
    (d : W k) (hd : d ∈ wordSpan (gg z)) :
    (∀ row, periodRows hk site col time own z q row d = 0) ↔
    ∀ j, own j = q → if (time j).val ≤ 1 then
      ∀ w ∈ Set.range (fun c => bg z + linGen (gg z) c),
        run hk (col j) (nm z (col j)) (ctAt z (col j)) (w+d) (traceOf time j) (site j) =
        run hk (col j) (nm z (col j)) (ctAt z (col j)) w (traceOf time j) (site j)
    else ∀ p ∈ scopeOf hk site col time j, d p = 0 := by
  classical
  rw [Prod.forall]
  apply forall_congr' fun j => ?_
  by_cases hq : own j = q
  · simp only [hq, ne_self_iff_false, ↓reduceIte, true_implies, periodRows]
    by_cases ht : (time j).val ≤ 1
    · have hl : (traceOf time j).length ≤ 1 := by
        simp only [traceOf, List.length_take, List.length_finRange]
        exact (min_le_left _ _).trans ht
      obtain ⟨a, ha⟩ := early_run_quad hk (col j) (site j) (traceOf time j)
        (nm z (col j)) (bg z) (ctAt z (col j)) hl
      simp only [ht, ↓reduceIte, Sum.forall, Option.forall, LinearMap.zero_apply, and_true,
        Set.forall_mem_range, add_assoc, ha, add_left_cancel_iff, forall_true_iff, true_and]
      rw [and_comm, ← quadProd_period_rows _ _ _ _ _ _ d hd]
      constructor
      · intro H c
        have he : linGen (gg z) c ∈ wordSpan (gg z) := by
          rw [← linGen_range]
          exact ⟨c,rfl⟩
        exact H _ he
      · intro H w hw
        obtain ⟨c,rfl⟩ : w ∈ (linGen (gg z)).range := by rwa [linGen_range]
        exact H c
    · simp only [ht, ↓reduceIte, Sum.forall, LinearMap.zero_apply, implies_true, true_and]
      constructor
      · intro h p hp
        simpa [hp, atCoord] using h p
      · intro h p
        by_cases hp : p ∈ scopeOf hk site col time j
        · simpa [hp, atCoord] using h p hp
        · simp [hp]
  · simp [periodRows, hq]

end ProbeRows

section KernelBank
variable {m n k N : ℕ}

private def kernelBank (rows : Fin n → Form k) (g : Fin m → W k) : Fin m → W k :=
  let st := gaussElim (fun i j => rows j (g i)) g
  fun i => if st.used i then 0 else st.Pay i

private theorem kernelBank_spec (rows : Fin n → Form k) (g : Fin m → W k) (d : W k) :
    d ∈ wordSpan (kernelBank rows g) ↔ d ∈ wordSpan g ∧ ∀ j, rows j d = 0 := by
  let M : Fin m → W n := fun i j => rows j (g i)
  let st := gaussElim M g
  obtain ⟨_, hp, hz, he, _⟩ := gaussElim_invariants M g
  let f (T : Submodule F (W k)) (_ : W n) (p : W k) : (W k) ⧸ T :=
    Submodule.Quotient.mk p
  have hspan : wordSpan st.Pay = wordSpan g := by
    have hh (T : Submodule F (W k)) : (∀ i, st.Pay i ∈ T) ↔ ∀ i, g i ∈ T := by
      simpa [f] using he _ (f T) (by intros; simp [f])
    apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (hh _).mpr (gen_mem_wordSpan g) i)
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (hh _).mp (gen_mem_wordSpan st.Pay) i)
  have hgraph (i : Fin m) (j : Fin n) : st.M i j = rows j (st.Pay i) := by
    let f' (u : W n) (v : W k) : W n := fun j => u j - rows j v
    have hd : ∀ i, f' (st.M i) (st.Pay i) = 0 :=
      (he _ f' (by intros; funext j; simp only [f', Pi.add_apply, map_add]; abel)).mpr
        (by intro i; ext j; simp [f', M])
    exact sub_eq_zero.mp (congrFun (hd i) j)
  constructor
  · intro hd
    have hs : wordSpan (kernelBank rows g) ≤ wordSpan g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change (if st.used i then 0 else st.Pay i) ∈ wordSpan g
      rw [← hspan]
      split
      · exact Submodule.zero_mem _
      · exact gen_mem_wordSpan st.Pay i
    refine ⟨hs hd, fun j => form_zero_on_span _ _ ?_ hd⟩
    intro i
    change rows j (if st.used i then 0 else st.Pay i) = 0
    cases hi : st.used i
    · simpa [hi] using (hgraph i j).symm.trans (hz i hi j)
    · simp [hi]
  · rintro ⟨hd, hd0⟩
    have hc' : d ∈ (linGen st.Pay).range := by rwa [linGen_range, hspan]
    obtain ⟨a, ha⟩ := hc'
    change (∑ i, a i • st.Pay i) = d at ha
    have hau (i : Fin m) (hi : st.used i = true) : a i = 0 := by
      obtain ⟨j, hj, hj'⟩ := hp i hi
      have hh := congrArg (rows j) ha
      simp only [map_sum, map_smul, smul_eq_mul, ← hgraph, hd0] at hh
      rw [Fintype.sum_eq_single i] at hh
      · change a i * st.M i j = 0 at hh
        rwa [show st.M i j = 1 from hj, mul_one] at hh
      · intro u hu; rw [hj' u hu, mul_zero]
    rw [← linGen_range]
    refine ⟨a, ?_⟩
    change (∑ i, a i • (if st.used i then 0 else st.Pay i)) = d
    rw [← ha]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : st.used i
    · simp [hi]
    · simp [hi, hau i hi]

private def elimCost (m n k : ℕ) :=
  n * (m * (m + 4) + (n + k) * (2 * m) + m * (1 + (n + k) * 10))

private theorem kernelBankB (A : Set (Sig N)) (hc : (fun _ => false) ∈ A)
    (rows : X N → Fin n → Form k) (g : X N → Fin m → W k)
    (hM : ∀ i j, (fun x => z2b (rows x j (g x i))) ∈ A)
    (hg : ∀ i, WordIn A (fun x => g x i)) :
    Build A (⋃ i : Fin m, wordS (fun x => kernelBank (rows x) (g x) i))
      (elimCost m n k + m * (k * 4)) := by
  let st (x : X N) := gaussElim (fun i j => rows x j (g x i)) (g x)
  have H := gaussElimB A hc (fun x i j => rows x j (g x i)) g hM (fun i j => hg i j)
  refine seq2B H (finB _ _ (fun i => finSigB _ 4 (fun j => ?_)))
  have h1 : (fun x => (st x).used i) ∈ A ∪ gaussSigs st := Or.inr (Or.inl (Or.inl ⟨i, rfl⟩))
  have h2 : (fun x => z2b ((st x).Pay i j)) ∈ A ∪ gaussSigs st := Or.inr (Or.inr ⟨i, j, rfl⟩)
  have E := iteB h1 (Or.inl hc) h2
  have hE : (fun x => z2b (kernelBank (rows x) (g x) i j)) =
      (fun x => if (st x).used i then false else z2b ((st x).Pay i j)) := by
    funext x
    by_cases hi : (st x).used i <;> simp [kernelBank, st, hi, z2b_zero]
  simpa only [hE] using E

end KernelBank

section RankTest
variable {k m N : ℕ}

private def familySpan {I : Type} (f : I → W k) : Submodule F (W k) :=
  Submodule.span F (Set.range f)

private lemma mem_familySpan {I : Type} (f : I → W k) (i : I) : f i ∈ familySpan f :=
  Submodule.subset_span (Set.mem_range_self i)

private def rankCost (m k : ℕ) := elimCost m k 0 + m * ((m+1)*4)

private theorem finRankEqB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (g : X N → Fin m → W k) (hg : ∀ i, WordIn A (fun x => g x i)) (d : ℕ) :
    Single A (fun x => ZB (Module.finrank F (familySpan (g x)) = d)) (rankCost m k) := by
  let st (x : X N) := gaussElim (g x) (fun _ => Fin.elim0)
  by_cases hd : d ≤ m
  · let j : Fin (m+1) := ⟨d, by omega⟩
    have H := gaussElimB A (hc false) g (fun _ _ => Fin.elim0) (fun i p => hg i p)
      (fun i p => p.elim0)
    have T := countOneHotB (A ∪ gaussSigs st) (Or.inl (hc false)) (Or.inl (hc true))
      (fun x => (st x).used) (fun i => Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))
    refine seq2B H (relaxB T le_rfl ?_ le_rfl)
    rintro s rfl
    right
    refine ⟨j, funext fun x => ?_⟩
    change countOneHot (st x).used j = ZB (Module.finrank F (familySpan (g x)) = d)
    rw [countOneHot_spec]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, j]
    rw [gaussElim_rank_eq (g x) (fun _ => Fin.elim0)]
    exact eq_comm
  · have hb (x : X N) : Module.finrank F (familySpan (g x)) ≤ m := by
      change Module.finrank F (Submodule.span F (Set.range (g x))) ≤ m
      rw [← gaussElim_rank_eq (g x) (fun _ => Fin.elim0)]
      simpa using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin m))) _)
    have he : (fun x => ZB (Module.finrank F (familySpan (g x)) = d)) =
        (fun _ => false : Sig N) := funext fun x => by
      have hx := hb x
      simp [ZB, show Module.finrank F (familySpan (g x)) ≠ d by omega]
    rw [he]
    exact widen (given (hc false)) (Nat.zero_le _)

private theorem rankEqB {I : Type} [Fintype I] (A : Set (Sig N))
    (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (g : X N → I → W k) (hg : ∀ i, WordIn A (fun x => g x i)) (d : ℕ) :
    Single A (fun x => ZB (Module.finrank F (familySpan (g x)) = d))
      (rankCost (Fintype.card I) k) := by
  let e := (Fintype.equivFin I).symm
  have he (x : X N) : familySpan (g x ∘ e) = familySpan (g x) := by
    unfold familySpan
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  have H := finRankEqB A hc (fun x => g x ∘ e) (fun i => hg (e i)) d
  have E : (fun x => ZB (Module.finrank F (familySpan (g x ∘ e)) = d)) =
      (fun x => ZB (Module.finrank F (familySpan (g x)) = d)) := funext fun x => by rw [he x]
  rwa [E] at H

private def addRow {I : Type} (g : I → W k) (v : W k) : Option I → W k :=
  fun i => i.elim v g

private lemma addRow_span {I : Type} (g : I → W k) (v : W k) :
    familySpan (addRow g v) = familySpan g ⊔ Submodule.span F {v} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | none => exact (le_sup_right : Submodule.span F {v} ≤ _) (Submodule.subset_span rfl)
    | some i => exact (le_sup_left : familySpan g ≤ _) (mem_familySpan g i)
  · apply sup_le
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact mem_familySpan (addRow g v) (some i))
    · exact Submodule.span_le.mpr (by rintro _ rfl; exact mem_familySpan (addRow g _) none)

private theorem addRow_rank_eq_iff {I : Type} (g : I → W k) (v : W k) (d : ℕ)
    (hd : Module.finrank F (familySpan g) = d) :
    Module.finrank F (familySpan (addRow g v)) = d ↔ v ∈ familySpan g := by
  rw [addRow_span]
  by_cases hv : v ∈ familySpan g
  · have hspan : Submodule.span F {v} ≤ familySpan g :=
      Submodule.span_le.mpr (by rintro _ rfl; exact hv)
    rw [sup_eq_left.mpr hspan, hd]
    simp [hv]
  · rw [Submodule.finrank_sup_span_singleton hv, hd]
    simp [hv]

private def chooseRow (g : Fin m → W k) (c : Fin m → Bool) : W k :=
  linGen g (fun i => b2z (firstTrue c i))

private lemma chooseRow_mem (g : Fin m → W k) (c : Fin m → Bool) :
    chooseRow g c ∈ wordSpan g := by rw [← linGen_range]; exact ⟨_, rfl⟩

private lemma chooseRow_eq (g : Fin m → W k) (c : Fin m → Bool) :
    (∃ i, c i = true) → ∃ i, c i = true ∧ chooseRow g c = g i := by
  intro h
  obtain ⟨i, hi⟩ := (exists_firstTrue_iff c).mpr h
  refine ⟨i, ((firstTrue_spec c i).mp hi).1, ?_⟩
  change (∑ j, b2z (firstTrue c j) • g j) = _
  rw [Fintype.sum_eq_single i]
  · simp [hi, b2z]
  · intro j hj
    have h' : firstTrue c j = false := Bool.eq_false_iff.mpr (fun h => hj (firstTrue_unique c h hi))
    simp [h', b2z]

private theorem chooseRowB (A : Set (Sig N)) (hz : (fun _ => false) ∈ A)
    (g : X N → Fin m → W k) (c : X N → Fin m → Bool)
    (hg : ∀ i, WordIn A (fun x => g x i))
    (hc : ∀ i, (fun x => c x i) ∈ A) :
    Build A (wordS (fun x => chooseRow (g x) (c x))) (m * (m+2) + genCost k m) := by
  have H := firstTrueB (fun i x => c x i) hz hc
  refine seq2B H (produceB _ (Or.inl hz) g (fun x i => b2z (firstTrue (c x) i))
    (fun i p => Or.inl (hg i p)) (fun i => ?_))
  right
  refine ⟨i, funext fun x => ?_⟩
  exact (z2b_b2z _).symm

end RankTest

open scoped BigOperators

section PeriodQuotas

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

noncomputable def quotaSpace (P : Fin 3 → Submodule (ZMod 2) V)
    (S : Submodule (ZMod 2) V) (J : Finset (Fin 3)) : Submodule (ZMod 2) V :=
  S ⊔ ⨆ i : Fin 3, ⨆ (_ : i ∈ J), P i

def quotaTotal (q : Fin 3 → ℕ) (J : Finset (Fin 3)) : ℕ := ∑ i ∈ J, q i

def quotaDec (q : Fin 3 → ℕ) (i : Fin 3) : Fin 3 → ℕ :=
  fun j => if j = i then q j - 1 else q j

def quotaBound (P : Fin 3 → Submodule (ZMod 2) V) (S : Submodule (ZMod 2) V)
    (q : Fin 3 → ℕ) : Prop :=
  ∀ J, quotaTotal q J ≤ Module.finrank (ZMod 2) (quotaSpace P S J) - Module.finrank (ZMod 2) S

def quotaTight (P : Fin 3 → Submodule (ZMod 2) V) (S : Submodule (ZMod 2) V)
    (q : Fin 3 → ℕ) (J : Finset (Fin 3)) : Prop :=
  Module.finrank (ZMod 2) (quotaSpace P S J) = Module.finrank (ZMod 2) S + quotaTotal q J

def quotaSafe (P : Fin 3 → Submodule (ZMod 2) V) (S : Submodule (ZMod 2) V)
    (q : Fin 3 → ℕ) (i : Fin 3) (v : V) : Prop :=
  ∀ J, i ∉ J → quotaTight P S q J → v ∉ quotaSpace P S J

variable {P : Fin 3 → Submodule (ZMod 2) V} {S : Submodule (ZMod 2) V}
variable {q : Fin 3 → ℕ}

private lemma quotaSpace_base (J : Finset (Fin 3)) : S ≤ quotaSpace P S J := le_sup_left

lemma quotaSpace_component {J : Finset (Fin 3)} {i : Fin 3} (hi : i ∈ J) :
    P i ≤ quotaSpace P S J := by
  unfold quotaSpace
  exact le_sup_of_le_right (le_iSup_of_le i (le_iSup (fun _ : i ∈ J => P i) hi))

private lemma quotaSpace_le {J : Finset (Fin 3)} {U : Submodule (ZMod 2) V}
    (hS : S ≤ U) (hP : ∀ i ∈ J, P i ≤ U) : quotaSpace P S J ≤ U := by
  unfold quotaSpace
  exact sup_le hS (iSup_le fun i => iSup_le fun hi => hP i hi)

lemma quotaSpace_mono {A B : Finset (Fin 3)} (h : A ⊆ B) :
    quotaSpace P S A ≤ quotaSpace P S B :=
  quotaSpace_le (quotaSpace_base B) fun _ hi => quotaSpace_component (h hi)

private lemma quotaSpace_empty : quotaSpace P S ∅ = S := by
  apply le_antisymm (quotaSpace_le le_rfl ?_) (quotaSpace_base ∅)
  simp

private lemma quotaSpace_union (A B : Finset (Fin 3)) :
    quotaSpace P S (A ∪ B) = quotaSpace P S A ⊔ quotaSpace P S B := by
  apply le_antisymm
  · refine quotaSpace_le ((quotaSpace_base A).trans le_sup_left) ?_
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (quotaSpace_component hi).trans le_sup_left
    · exact (quotaSpace_component hi).trans le_sup_right
  · exact sup_le (quotaSpace_mono Finset.subset_union_left) (quotaSpace_mono Finset.subset_union_right)

private lemma quotaTotal_dec {i : Fin 3} (hi : 0 < q i) (J : Finset (Fin 3)) :
    quotaTotal (quotaDec q i) J + (if i ∈ J then 1 else 0) = quotaTotal q J := by
  by_cases hJ : i ∈ J
  · have hsum : quotaTotal (quotaDec q i) (J.erase i) = quotaTotal q (J.erase i) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [quotaDec, (Finset.mem_erase.mp hj).1]
    have h₁ : quotaTotal (quotaDec q i) (J.erase i) + quotaDec q i i =
        quotaTotal (quotaDec q i) J := Finset.sum_erase_add _ _ hJ
    have h₂ : quotaTotal q (J.erase i) + q i = quotaTotal q J := Finset.sum_erase_add _ _ hJ
    simp [quotaDec] at h₁
    simp only [if_pos hJ]
    omega
  · simp only [if_neg hJ, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hJ (h ▸ hj)
    simp [quotaDec, hji]

variable [FiniteDimensional (ZMod 2) V]

lemma quotaBound_add (H : quotaBound P S q) (J : Finset (Fin 3)) :
    Module.finrank (ZMod 2) S + quotaTotal q J ≤ Module.finrank (ZMod 2) (quotaSpace P S J) := by
  have hmono := Submodule.finrank_mono (quotaSpace_base (P := P) (S := S) J)
  have hJ := H J
  omega

private lemma quotaRank_submodular (A B : Finset (Fin 3)) :
    Module.finrank (ZMod 2) (quotaSpace P S (A ∪ B)) +
        Module.finrank (ZMod 2) (quotaSpace P S (A ∩ B)) ≤
      Module.finrank (ZMod 2) (quotaSpace P S A) +
        Module.finrank (ZMod 2) (quotaSpace P S B) := by
  have hle : quotaSpace P S (A ∩ B) ≤ quotaSpace P S A ⊓ quotaSpace P S B :=
    le_inf (quotaSpace_mono Finset.inter_subset_left) (quotaSpace_mono Finset.inter_subset_right)
  rw [quotaSpace_union, ← Submodule.finrank_sup_add_finrank_inf_eq (quotaSpace P S A) (quotaSpace P S B)]
  exact Nat.add_le_add_left (Submodule.finrank_mono hle) _

lemma quotaTight_union (H : quotaBound P S q) {A B : Finset (Fin 3)}
    (hA : quotaTight P S q A) (hB : quotaTight P S q B) : quotaTight P S q (A ∪ B) := by
  have hU := quotaBound_add H (A ∪ B)
  have hI := quotaBound_add H (A ∩ B)
  have hr := quotaRank_submodular (P := P) (S := S) A B
  have hq : quotaTotal q (A ∪ B) + quotaTotal q (A ∩ B) = quotaTotal q A + quotaTotal q B :=
    Finset.sum_union_inter
  unfold quotaTight at hA hB ⊢
  omega

private lemma quotaTight_empty : quotaTight P S q ∅ := by
  unfold quotaTight
  rw [show quotaSpace P S ∅ = S from quotaSpace_empty]
  simp [quotaTotal]

lemma quotaTight_max (H : quotaBound P S q) (i : Fin 3) :
    ∃ T : Finset (Fin 3), i ∉ T ∧ quotaTight P S q T ∧
      ∀ J, i ∉ J → quotaTight P S q J → J ⊆ T := by
  classical
  let tight : Finset (Finset (Fin 3)) := Finset.univ.filter fun J => i ∉ J ∧ quotaTight P S q J
  have hmem (J : Finset (Fin 3)) : J ∈ tight ↔ i ∉ J ∧ quotaTight P S q J := by
    simp [tight]
  have hne : tight.Nonempty := ⟨∅, (hmem ∅).mpr ⟨by simp, quotaTight_empty⟩⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image tight Finset.card hne
  obtain ⟨hTi, hTtight⟩ := (hmem T).mp hT
  refine ⟨T, hTi, hTtight, ?_⟩
  intro J hJi hJtight
  have hTJ : T ∪ J ∈ tight :=
    (hmem _).mpr ⟨fun h => (Finset.mem_union.mp h).elim hTi hJi, quotaTight_union H hTtight hJtight⟩
  have heq : T = T ∪ J := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hmax _ hTJ)
  rw [heq]
  exact Finset.subset_union_right

lemma quotaSafe_exists (H : quotaBound P S q) {i : Fin 3} (hi : 0 < q i) (bank : Set V)
    (hbank : Submodule.span (ZMod 2) bank = P i) :
    ∃ v ∈ bank, v ∈ P i ∧ quotaSafe P S q i v := by
  classical
  obtain ⟨T, hTi, hTtight, hmax⟩ := quotaTight_max H i
  have hnle : ¬ P i ≤ quotaSpace P S T := by
    intro hle
    have hspaces : quotaSpace P S (insert i T) = quotaSpace P S T := by
      refine le_antisymm (quotaSpace_le (quotaSpace_base T) ?_) (quotaSpace_mono (Finset.subset_insert i T))
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hle
      · exact quotaSpace_component hj
    have hbound := quotaBound_add H (insert i T)
    have hsum : quotaTotal q (insert i T) = q i + quotaTotal q T := Finset.sum_insert hTi
    rw [hspaces, hsum] at hbound
    unfold quotaTight at hTtight
    omega
  obtain ⟨v, hvb, hvT⟩ : ∃ v ∈ bank, v ∉ quotaSpace P S T := by
    by_contra! hall
    apply hnle
    rw [← hbank]
    exact Submodule.span_le.mpr hall
  refine ⟨v, hvb, ?_, ?_⟩
  · rw [← hbank]
    exact Submodule.subset_span hvb
  · intro J hJi hJtight hvJ
    exact hvT (quotaSpace_mono (hmax J hJi hJtight) hvJ)

lemma quotaSafe_step (H : quotaBound P S q) {i : Fin 3} (hi : 0 < q i) {v : V}
    (hv : quotaSafe P S q i v) :
    v ∉ S ∧ quotaBound P (S ⊔ Submodule.span (ZMod 2) {v}) (quotaDec q i) := by
  have hvS : v ∉ S := by
    simpa only [quotaSpace_empty] using hv ∅ (by simp) quotaTight_empty
  refine ⟨hvS, ?_⟩
  intro J
  change quotaTotal (quotaDec q i) J ≤
    Module.finrank (ZMod 2) (quotaSpace P (S ⊔ Submodule.span (ZMod 2) {v}) J) -
    Module.finrank (ZMod 2) ↥(S ⊔ Submodule.span (ZMod 2) {v})
  have hS := Submodule.finrank_sup_span_singleton hvS
  have hspace : quotaSpace P (S ⊔ Submodule.span (ZMod 2) {v}) J =
      quotaSpace P S J ⊔ Submodule.span (ZMod 2) {v} := by
    unfold quotaSpace
    ac_rfl
  rw [hspace, hS]
  have hmono := Submodule.finrank_mono (le_sup_left : quotaSpace P S J ≤
      quotaSpace P S J ⊔ Submodule.span (ZMod 2) {v})
  have hJ := quotaBound_add H J
  have hdec := quotaTotal_dec hi J
  by_cases hmem : i ∈ J
  · simp only [if_pos hmem] at hdec
    omega
  · simp only [if_neg hmem, add_zero] at hdec
    by_cases hT : quotaTight P S q J
    · rw [Submodule.finrank_sup_span_singleton (hv J hmem hT)]
      unfold quotaTight at hT
      omega
    · unfold quotaTight at hT
      omega

lemma quotaStep (H : quotaBound P S q) {i : Fin 3} (hi : 0 < q i) (bank : Set V)
    (hbank : Submodule.span (ZMod 2) bank = P i) :
    ∃ v ∈ bank, v ∈ P i ∧ v ∉ S ∧ quotaBound P (S ⊔ Submodule.span (ZMod 2) {v}) (quotaDec q i) := by
  obtain ⟨v, hvb, hvP, hv⟩ := quotaSafe_exists H hi bank hbank
  exact ⟨v, hvb, hvP, quotaSafe_step H hi hv⟩

lemma quotaBound_of_independent (dirs : (Σ i : Fin 3, Fin (q i)) → V)
    (hdirs : LinearIndependent (ZMod 2) dirs) (hmem : ∀ s, dirs s ∈ P s.1)
    (hS : Disjoint S (Submodule.span (ZMod 2) (Set.range dirs))) : quotaBound P S q := by
  classical
  intro J
  let e : (Σ i : J, Fin (q i)) ↪ (Σ i : Fin 3, Fin (q i)) :=
    (Function.Embedding.subtype fun i : Fin 3 => i ∈ J).sigmaMap fun i =>
      Function.Embedding.refl (Fin (q i))
  let U := Submodule.span (ZMod 2) (Set.range (dirs ∘ e))
  have hUall : U ≤ Submodule.span (ZMod 2) (Set.range dirs) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (e s))
  have hUS : S ⊔ U ≤ quotaSpace P S J := by
    refine sup_le (quotaSpace_base J) (Submodule.span_le.mpr ?_)
    rintro _ ⟨s, rfl⟩
    exact quotaSpace_component s.1.2 (hmem (e s))
  have hcard : Module.finrank (ZMod 2) U = quotaTotal q J := by
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (dirs ∘ e))) = _
    rw [finrank_span_eq_card (hdirs.comp e e.injective), Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_coe_sort, quotaTotal]
  have hrank := Submodule.finrank_mono hUS
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq S U
  rw [(hS.mono_right hUall).eq_bot, finrank_bot, add_zero, hcard] at hadd
  change quotaTotal q J ≤ Module.finrank (ZMod 2) (quotaSpace P S J) - Module.finrank (ZMod 2) S
  omega

end PeriodQuotas

section GreedyPeriods
variable {m n k N : ℕ}

private def quotaBank (prev : Fin n → W k) (bank : Fin 3 → Fin m → W k)
    (J : Finset (Fin 3)) : Fin n ⊕ (Fin 3 × Fin m) → W k :=
  Sum.elim prev (fun ij => if ij.1 ∈ J then bank ij.1 ij.2 else 0)

private lemma quotaBank_span (prev : Fin n → W k) (bank : Fin 3 → Fin m → W k)
    (J : Finset (Fin 3)) :
    familySpan (quotaBank prev bank J) = quotaSpace (fun i => wordSpan (bank i)) (familySpan prev) J := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    rcases p with i | ⟨i, j⟩
    · exact (show familySpan prev ≤ quotaSpace (fun i => wordSpan (bank i)) (familySpan prev) J from le_sup_left)
        (mem_familySpan prev i)
    · by_cases hi : i ∈ J
      · simpa [quotaBank, hi] using quotaSpace_component hi (gen_mem_wordSpan (bank i) j)
      · simp [quotaBank, hi]
  · unfold quotaSpace
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact mem_familySpan (quotaBank prev bank J) (Sum.inl i)
    · apply iSup_le
      intro i
      apply iSup_le
      intro hi
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change bank i j ∈ familySpan (quotaBank prev bank J)
      simpa [quotaBank, hi] using mem_familySpan (quotaBank prev bank J) (Sum.inr (i,j))
 
noncomputable section QuotaAlgorithm

private def quotaList : List (Finset (Fin 3)) := (Finset.univ : Finset (Fin 3)).powerset.toList

private lemma quotaList_mem (J : Finset (Fin 3)) : J ∈ quotaList := by simp [quotaList]

private lemma quotaList_length : quotaList.length = 8 := by simp [quotaList, Finset.card_powerset]

private def quotaEntry (prev : Fin n → W k) (bank : Fin 3 → Fin m → W k)
    (q : Fin 3 → ℕ) (i : Fin 3) (v : W k) (J : Finset (Fin 3)) : Bool :=
  if i ∈ J then true else
    let rows := quotaBank prev bank J
    let d := n + quotaTotal q J
    (Bool.not (ZB (Module.finrank F (familySpan rows) = d))) ||
      (Bool.not (ZB (Module.finrank F (familySpan (addRow rows v)) = d)))

private def quotaCond (prev : Fin n → W k) (bank : Fin 3 → Fin m → W k)
    (q : Fin 3 → ℕ) (i : Fin 3) (v : W k) : Bool :=
  quotaList.all (quotaEntry prev bank q i v)

private theorem quotaCond_spec (prev : Fin n → W k) (bank : Fin 3 → Fin m → W k)
    (q : Fin 3 → ℕ) (i : Fin 3) (v : W k) (hd : Module.finrank F (familySpan prev) = n) :
    quotaCond prev bank q i v = true ↔ quotaSafe (fun i => wordSpan (bank i)) (familySpan prev) q i v := by
  rw [quotaCond, List.all_eq_true, quotaSafe]
  constructor
  · intro h J hJ ht hmem
    have hr : Module.finrank F (familySpan (quotaBank prev bank J)) = n + quotaTotal q J := by
      unfold quotaTight at ht
      rw [quotaBank_span prev bank J]
      exact ht.trans (congrArg (· + quotaTotal q J) hd)
    have ha := (addRow_rank_eq_iff _ v _ hr).mpr (by rwa [quotaBank_span])
    have hs := h J (quotaList_mem J)
    simp [quotaEntry, hJ, ZB, hr, ha] at hs
  · intro h J _
    by_cases hJ : i ∈ J
    · simp [quotaEntry, hJ]
    · let rows := quotaBank prev bank J
      let d := n + quotaTotal q J
      by_cases hr : Module.finrank F (familySpan rows) = d
      · have ht : quotaTight (fun i => wordSpan (bank i)) (familySpan prev) q J := by
          unfold quotaTight
          rw [← quotaBank_span prev bank J, hd]
          exact hr
        have ha : Module.finrank F (familySpan (addRow rows v)) ≠ d := fun he =>
          h J hJ ht (by
            rw [← quotaBank_span prev bank J]
            exact (addRow_rank_eq_iff _ v _ hr).mp he)
        simpa [quotaEntry, hJ, ZB, rows, d, hr] using ha
      · simp [quotaEntry, hJ, ZB, rows, d, hr]

private def quotaPick (prev : Fin n → W k) (bank : Fin 3 → Fin m → W k)
    (q : Fin 3 → ℕ) (i : Fin 3) : W k :=
  chooseRow (bank i) (quotaCond prev bank q i ∘ bank i)

private lemma quotaPick_mem (prev : Fin n → W k) (bank : Fin 3 → Fin m → W k)
    (q : Fin 3 → ℕ) (i : Fin 3) : quotaPick prev bank q i ∈ wordSpan (bank i) :=
  chooseRow_mem _ _

private theorem quotaPick_safe (prev : Fin n → W k) (bank : Fin 3 → Fin m → W k)
    (q : Fin 3 → ℕ) (i : Fin 3) (hi : 0 < q i)
    (hd : Module.finrank F (familySpan prev) = n)
    (hQ : quotaBound (fun i => wordSpan (bank i)) (familySpan prev) q) :
    quotaPick prev bank q i ∉ familySpan prev ∧
    quotaBound (fun i => wordSpan (bank i))
      (familySpan prev ⊔ Submodule.span F {quotaPick prev bank q i}) (quotaDec q i) := by
  obtain ⟨w, ⟨j, rfl⟩, _, h⟩ := quotaSafe_exists hQ hi (Set.range (bank i)) rfl
  have hw := (quotaCond_spec prev bank q i (bank i j) hd).mpr h
  obtain ⟨a, ha, he⟩ := chooseRow_eq (bank i) (quotaCond prev bank q i ∘ bank i) ⟨j, hw⟩
  have hsa : quotaSafe (fun i => wordSpan (bank i)) (familySpan prev) q i (bank i a) :=
    (quotaCond_spec prev bank q i (bank i a) hd).mp ha
  simpa only [quotaPick, he] using quotaSafe_step hQ hi hsa

private def quotaEntryCost (n m k : ℕ) : ℕ := rankCost (n + 3*m) k + rankCost (n + 3*m+1) k + 3

private theorem quotaEntryB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (prev : X N → Fin n → W k) (bank : X N → Fin 3 → Fin m → W k)
    (hprev : ∀ i, WordIn A (fun x => prev x i)) (hbank : ∀ i j, WordIn A (fun x => bank x i j))
    (q : Fin 3 → ℕ) (i : Fin 3) (v : X N → W k) (hv : WordIn A v) (J : Finset (Fin 3)) :
    Single A (fun x => quotaEntry (prev x) (bank x) q i (v x) J) (quotaEntryCost n m k) := by
  by_cases hJ : i ∈ J
  · simpa [quotaEntry, hJ] using widen (given (hc true)) (Nat.zero_le (quotaEntryCost n m k))
  · let rows (x : X N) := quotaBank (prev x) (bank x) J
    let d := n + quotaTotal q J
    have hr (r) : WordIn A (fun x => rows x r) := by
      rcases r with r | ⟨r,j⟩
      · exact hprev r
      · by_cases hh : r ∈ J
        · simpa [rows, quotaBank, hh] using hbank r j
        · intro p
          simpa [rows, quotaBank, hh, z2b_zero] using hc false
    have h1 := rankEqB A hc rows hr d
    have h2 := rankEqB A hc (fun x => addRow (rows x) (v x))
      (by intro r; cases r with | none => exact hv | some s => exact hr s) d
    have T := unionB (negB h1) (negB h2)
    have S := seq2B T (orB (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    have c0 : Fintype.card (Fin n ⊕ (Fin 3 × Fin m)) = n + 3*m := by simp
    have c1 : Fintype.card (Option (Fin n ⊕ (Fin 3 × Fin m))) = n + 3*m + 1 := by simp [c0]
    rw [c0, c1] at S
    have ec : (rankCost (n+3*m) k + 1 + (rankCost (n+3*m+1) k + 1)) + 1 = quotaEntryCost n m k := by
      unfold quotaEntryCost
      omega
    rw [ec] at S
    simpa [quotaEntry, hJ, rows, d] using S

private def quotaPickCost (n m k : ℕ) := m * (8 * quotaEntryCost n m k + 8) + (m*(m+2) + genCost k m)

private theorem quotaPickB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (prev : X N → Fin n → W k) (bank : X N → Fin 3 → Fin m → W k)
    (hprev : ∀ i, WordIn A (fun x => prev x i)) (hbank : ∀ i j, WordIn A (fun x => bank x i j))
    (q : Fin 3 → ℕ) (i : Fin 3) :
    Build A (wordS (fun x => quotaPick (prev x) (bank x) q i)) (quotaPickCost n m k) := by
  let c (j : Fin m) (x : X N) := quotaCond (prev x) (bank x) q i (bank x i j)
  have H : Build A (Set.range c) (m * (8 * quotaEntryCost n m k + 8)) := by
    refine finSigB c _ fun j => ?_
    let entry (J : Finset (Fin 3)) (x : X N) := quotaEntry (prev x) (bank x) q i (bank x i j) J
    have B := listB (fun J => ({entry J} : Set (Sig N))) (quotaEntryCost n m k) quotaList
      (fun J _ => quotaEntryB A hc prev bank hprev hbank q i _ (hbank i j) J)
    let A' := A ∪ ⋃ J ∈ quotaList, ({entry J} : Set (Sig N))
    have D := andListB (A := A') (quotaList.map entry) (by
      intro f hf
      obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hf
      right
      exact Set.mem_iUnion₂.mpr ⟨J, hJ, rfl⟩) (Or.inl (hc true))
    simpa [c, entry, quotaCond, List.all_map, Function.comp_def, quotaList_length] using seq2B B D
  exact seq2B H (chooseRowB _ (Or.inl (hc false)) (fun x => bank x i) (fun x j => c j x)
    (fun j p => Or.inl (hbank i j p)) (fun j => Or.inr ⟨j, rfl⟩))

end QuotaAlgorithm

end GreedyPeriods

-- lean/PEqualNP/Outside/L_meta_25905.lean, via the preceding compiler declarations.
section CompilePeriodRows

variable {N k m t r : ℕ}

private theorem zeroPeriodEntryB {A : Set (Sig N)} (h0 : (fun _ => false) ∈ A) (c : ℕ) :
    Single A (fun _ => z2b (0 : F)) c := by
  simpa only [z2b_zero] using widen (given h0) (Nat.zero_le c)

private theorem startPeriodFormB (hk : 0 < k) (b : Bool) (p : Fin k)
    {A : Set (Sig N)} {w : X N → W k} (hw : WordIn A w) :
    Single A (fun x => z2b (startForm hk b p (w x))) 0 :=
  given (hw (shift hk p (start b)))

private theorem mixPeriodFormB (hk : 0 < k) (b : Bool) (p : Fin k)
    {A : Set (Sig N)} {w : X N → W k} (hw : WordIn A w) :
    Single A (fun x => z2b (mixForm hk b p (w x))) 8 := by
  simpa only [mixForm, LinearMap.add_apply] using
    plusB (plusB (startPeriodFormB hk b p hw)
      (startPeriodFormB hk b (ix hk (p.val + delay b)) hw))
      (startPeriodFormB hk b (shift hk p (delay b)) hw)

private theorem earlyPeriodFormB (hk : 0 < k) (b : Bool) (p : Fin k) (l : List (Fin r))
    {A : Set (Sig N)} {w : X N → W k} (hw : WordIn A w) :
    Single A (fun x => z2b (earlyForm hk b p l (w x))) 12 := by
  cases l with
  | nil => exact widen (startPeriodFormB hk b p hw) (Nat.zero_le 12)
  | cons j l =>
      simpa only [earlyForm, LinearMap.add_apply, atCoord, LinearMap.coe_mk, AddHom.coe_mk] using
        plusB (mixPeriodFormB hk b p hw) (given (hw (shift hk p (feed b j.val))))

private theorem periodWingB (hk : 0 < k) (b : Bool) (p : Fin k) (l : List (Fin r))
    {A : Set (Sig N)} {w : X N → W k} (hw : WordIn A w) (h0 : (fun _ => false) ∈ A) :
    Single A (fun x => z2b ((if l.isEmpty then 0 else mixForm hk b p) (w x))) 8 := by
  cases l with
  | nil =>
      simpa only [List.isEmpty_nil, ↓reduceIte, LinearMap.zero_apply] using zeroPeriodEntryB h0 8
  | cons j l =>
      simpa only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] using mixPeriodFormB hk b p hw

private theorem mixPeriodValueB (hk : 0 < k) (b : Bool) (p : Fin k)
    {A : Set (Sig N)} {u v : X N → W k} (hu : WordIn A u) (hv : WordIn A v) :
    Single A (fun x => z2b (mixVal hk b (u x) (v x) p)) 20 := by
  have hs (j : Fin k) : Single A (fun x => z2b (startVal hk b (u x) (v x) j)) 4 :=
    plusB (given (hv (shift hk j (start b)))) (given (hu j))
  exact plusB (plusB (hs p) (hs (ix hk (p.val + delay b)))) (hs (shift hk p (delay b)))

private theorem leftPeriodValueB (hk : 0 < k) (b : Bool) (p : Fin k) (l : List (Fin r))
    {A : Set (Sig N)} {u v : X N → W k} (hu : WordIn A u) (hv : WordIn A v)
    (h0 : (fun _ => false) ∈ A) (h1 : (fun _ => true) ∈ A) :
    Single A (fun x => z2b (earlyValLeft hk b p l (u x) (v x))) 24 := by
  cases l with
  | nil => exact zeroPeriodEntryB h0 24
  | cons j l =>
      have hOne : Single A (fun _ => z2b (1 : F)) 0 := by
        simpa only [z2b_one] using given h1
      exact plusB hOne (mixPeriodValueB hk b (ix hk (p.val + 1)) hu hv)

private theorem rightPeriodValueB (hk : 0 < k) (b : Bool) (p : Fin k) (l : List (Fin r))
    {A : Set (Sig N)} {u v : X N → W k} (hu : WordIn A u) (hv : WordIn A v)
    (h0 : (fun _ => false) ∈ A) :
    Single A (fun x => z2b (earlyValRight hk b p l (u x) (v x))) 20 := by
  cases l with
  | nil => exact zeroPeriodEntryB h0 20
  | cons j l => exact mixPeriodValueB hk b (ix hk (p.val + 2)) hu hv

private theorem periodDiagB {A : Set (Sig N)} (a b : Form k) (g : X N → Fin m → W k)
    (ha : ∀ j, Single A (fun x => z2b (a (g x j))) 8)
    (hb : ∀ j, Single A (fun x => z2b (b (g x j))) 8)
    (h0 : (fun _ => false) ∈ A) :
    Single A (fun x => z2b (prodDiag a b (g x))) (m * 17 + m) := by
  -- Build one product per generator and OR that bank, also when it is empty.
  let f : Fin m → Sig N := fun j x => z2b (a (g x j)) && z2b (b (g x j))
  simpa only [prodDiag, z2b_b2z, f] using
    orFinCost (c := 17) f (fun j => bothB (ha j) (hb j)) h0

private theorem periodRowsB (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (A : Set (Sig (InputN k m t r))) (hA : startSet (InputN k m t r) ⊆ A)
    (q : Fin 3) (row : Fin t × (Option (Fin m) ⊕ Fin k)) (i : Fin m) :
    Single A (fun x => z2b (periodRows hk site col time own (raw x) q row
      (gg (raw (k := k) (m := m) (t := t) (r := r) x) i)))
      (64 * (m+3)) := by
  have h0 : (fun _ => false) ∈ A := hA (constants0 false)
  have h1 : (fun _ => true) ∈ A := hA (constants0 true)
  let gen (x : X (InputN k m t r)) := gg (raw (k := k) (m := m) (t := t) (r := r) x)
  have hgen (v : Fin m) : WordIn A (fun x => gen x v) :=
    fun p => hA (field0 (sGen (t := t) (r := r) v p))
  rcases row with ⟨j, row⟩
  by_cases howner : own j ≠ q
  · simpa only [periodRows, if_pos howner, LinearMap.zero_apply] using
      zeroPeriodEntryB h0 (64 * (m+3))
  · by_cases htime : (time j).val ≤ 1
    · simp only [periodRows, if_neg howner, if_pos htime]
      let l := traceOf time j
      let a := earlyLeft hk (col j) (site j) l
      let b := earlyRight hk (col j) (site j) l
      have ha (v : Fin m) : Single A (fun x => z2b (a (gen x v))) 8 :=
        periodWingB hk (col j) (ix hk ((site j).val + 1)) l (hgen v) h0
      have hb (v : Fin m) : Single A (fun x => z2b (b (gen x v))) 8 :=
        periodWingB hk (col j) (ix hk ((site j).val + 2)) l (hgen v) h0
      cases row with
      | inl row =>
          cases row with
          | some v =>
              simpa only [radRow, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using
                widen (plusB (timesB (hb v) (ha i)) (timesB (ha v) (hb i)))
                  (show 38 ≤ 64 * (m+3) by omega)
          | none =>
              let u (x : X (InputN k m t r)) := nm (raw (k := k) (m := m) (t := t) (r := r) x) (col j)
              let base (x : X (InputN k m t r)) := bg (raw (k := k) (m := m) (t := t) (r := r) x)
              have hu : WordIn A u := fun p => hA (field0 (sName (m := m) (t := t) (r := r) (col j) p))
              have hbase : WordIn A base := fun p => hA (field0 (sBase (m := m) (t := t) (r := r) p))
              have hL := earlyPeriodFormB hk (col j) (site j) l (hgen i)
              have hLeft := leftPeriodValueB hk (col j) (site j) l hu hbase h0 h1
              have hRight := rightPeriodValueB hk (col j) (site j) l hu hbase h0
              have hDiag := periodDiagB a b gen ha hb h0
              have hEntry := plusB (plusB hL (timesB (plusB hRight hDiag) (ha i)))
                (timesB hLeft (hb i))
              simpa only [linRow, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using
                widen hEntry (show 12 + ((20 + (m*17+m) + 4) + 8 + 1) + 4 + (24 + 8 + 1) + 4 ≤
                  64 * (m+3) by omega)
      | inr v => simpa only [LinearMap.zero_apply] using zeroPeriodEntryB h0 (64 * (m+3))
    · simp only [periodRows, if_neg howner, if_neg htime]
      cases row with
      | inl row => simpa only [LinearMap.zero_apply] using zeroPeriodEntryB h0 (64 * (m+3))
      | inr v =>
          by_cases hv : v ∈ scopeOf hk site col time j
          · simp only [hv, ↓reduceIte]
            exact widen (given (hgen i v)) (Nat.zero_le _)
          · simpa only [hv, ↓reduceIte, LinearMap.zero_apply] using zeroPeriodEntryB h0 (64 * (m+3))

end CompilePeriodRows

private theorem wordLinearCost (w : ℕ) : 11 * w ≤ 128 * (w + 1)^3 := by
  nlinarith only [Nat.zero_le w, Nat.zero_le (w * w), Nat.zero_le (w * w * w)]

private theorem wordAddLinearB {N : ℕ} {A : Set (Sig N)} (w : ℕ)
    (F G : (Fin N → Bool) → ZMod (2^w)) (hfalse : (fun _ => false) ∈ A)
    (hF : ∀ j : Fin w, (fun x => (F x).val.testBit j.val) ∈ A)
    (hG : ∀ j : Fin w, (fun x => (G x).val.testBit j.val) ∈ A) :
    Build A (Set.range (fun j : Fin w => fun x => (F x + G x).val.testBit j.val)) (9 * w) := by
  refine relaxB (sumTwoB w (fun x => (F x).val) (fun x => (G x).val) hfalse hF hG)
    le_rfl ?_ le_rfl
  rintro _ ⟨j, rfl⟩
  refine Or.inr ⟨j, ?_⟩
  funext x
  simp [bitsOf, ZMod.val_add, j.isLt]

theorem wordAddB {N : ℕ} {A : Set (Sig N)} (w : ℕ)
    (F G : (Fin N → Bool) → ZMod (2^w)) (hfalse : (fun _ => false) ∈ A)
    (hF : ∀ j : Fin w, (fun x => (F x).val.testBit j.val) ∈ A)
    (hG : ∀ j : Fin w, (fun x => (G x).val.testBit j.val) ∈ A) :
    Build A (Set.range (fun j : Fin w => fun x => (F x + G x).val.testBit j.val))
      (128 * (w + 1)^3) :=
  relaxB (wordAddLinearB w F G hfalse hF hG) le_rfl Set.subset_union_right
    ((show 9 * w ≤ 11 * w by omega).trans (wordLinearCost w))

private def wordCompl {w : ℕ} (a : ZMod (2^w)) : ZMod (2^w) :=
  (~~~(BitVec.ofNat w a.val)).toNat

private theorem wordCompl_eq {w : ℕ} (a : ZMod (2^w)) : wordCompl a = -a - 1 := by
  have he : (~~~(BitVec.ofNat w a.val)).toNat + a.val + 1 = 2 ^ w := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ZMod.val_lt a)]
    have hp := Nat.two_pow_pos w
    have ha := ZMod.val_lt a
    omega
  have hc := congrArg (fun n : ℕ => (n : ZMod (2^w))) he
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_self] at hc
  change wordCompl a + a + 1 = 0 at hc
  calc
    wordCompl a = (wordCompl a + a + 1) - a - 1 := by ring
    _ = -a - 1 := by rw [hc, zero_sub]

private theorem wordComplBit {w : ℕ} (a : ZMod (2^w)) (j : Fin w) :
    (wordCompl a).val.testBit j.val = !(a.val.testBit j.val) := by
  unfold wordCompl
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.testBit_toNat,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  simp [j.isLt]

private theorem wordComplB {N : ℕ} {A : Set (Sig N)} (w : ℕ)
    (F : (Fin N → Bool) → ZMod (2^w))
    (hF : ∀ j : Fin w, (fun x => (F x).val.testBit j.val) ∈ A) :
    Build A (Set.range (fun j : Fin w => fun x => (wordCompl (F x)).val.testBit j.val)) w := by
  have h (j : Fin w) : Build A {fun x => (wordCompl (F x)).val.testBit j.val} 1 := by
    have he : (fun x => (wordCompl (F x)).val.testBit j.val) =
        (fun x => !((F x).val.testBit j.val)) := by
      funext x
      exact wordComplBit (F x) j
    rw [he]
    exact notB (hF j)
  simpa only [Nat.mul_one] using
    finSigB (fun j : Fin w => fun x => (wordCompl (F x)).val.testBit j.val) 1 h

-- Complementing both sides of the addition implements subtraction without an initial carry.
theorem wordSubB {N : ℕ} {A : Set (Sig N)} (w : ℕ)
    (F G : (Fin N → Bool) → ZMod (2^w)) (hfalse : (fun _ => false) ∈ A)
    (hF : ∀ j : Fin w, (fun x => (F x).val.testBit j.val) ∈ A)
    (hG : ∀ j : Fin w, (fun x => (G x).val.testBit j.val) ∈ A) :
    Build A (Set.range (fun j : Fin w => fun x => (F x - G x).val.testBit j.val))
      (128 * (w + 1)^3) := by
  let C : (Fin N → Bool) → ZMod (2^w) := fun x => wordCompl (F x)
  let D : (Fin N → Bool) → ZMod (2^w) := fun x => C x + G x
  have h1 : Build A (Set.range (fun j : Fin w => fun x => (C x).val.testBit j.val)) w :=
    wordComplB w F hF
  have h2 : Build (A ∪ Set.range (fun j : Fin w => fun x => (C x).val.testBit j.val))
      (Set.range (fun j : Fin w => fun x => (D x).val.testBit j.val)) (9 * w) :=
    wordAddLinearB w C G (Or.inl hfalse) (fun j => Or.inr ⟨j, rfl⟩) (fun j => Or.inl (hG j))
  have h3 : Build (A ∪ Set.range (fun j : Fin w => fun x => (D x).val.testBit j.val))
      (Set.range (fun j : Fin w => fun x => (wordCompl (D x)).val.testBit j.val)) w :=
    wordComplB w D (fun j => Or.inr ⟨j, rfl⟩)
  refine relaxB (seq2B (seq2B h1 h2) h3) le_rfl ?_
    ((show w + 9 * w + w ≤ 11 * w by omega).trans (wordLinearCost w))
  rintro _ ⟨j, rfl⟩
  refine Or.inr ⟨j, ?_⟩
  funext x
  have he : wordCompl (D x) = F x - G x := by
    simp only [D, C, wordCompl_eq]
    ring
  change (wordCompl (D x)).val.testBit j.val = (F x - G x).val.testBit j.val
  rw [he]

-- After s steps the accumulator uses precisely the low s bits of the multiplier.
private theorem wordMulNatB {N : ℕ} {A : Set (Sig N)} (w : ℕ)
    (F G : (Fin N → Bool) → ℕ) (hfalse : (fun _ => false) ∈ A)
    (hF : ∀ j : Fin w, bitsOf w F j ∈ A) (hG : ∀ j : Fin w, bitsOf w G j ∈ A)
    (s : ℕ) (hs : s ≤ w) :
    Build A (Set.range (bitsOf w (fun x => F x * (G x % 2^s)))) (s * (10 * w)) := by
  induction s with
  | zero =>
    simp only [Nat.zero_mul]
    apply idleB
    rintro _ ⟨j, rfl⟩
    have he : bitsOf w (fun x => F x * (G x % 2^0)) j = (fun _ => false) := by
      funext x
      simp [bitsOf, Nat.mod_one]
    rw [he]
    exact hfalse
  | succ s ih =>
    let P : (Fin N → Bool) → ℕ := fun x => F x * (G x % 2^s)
    let R : (Fin N → Bool) → ℕ := fun x => if (G x).testBit s then F x * 2^s else 0
    have hP : Build A (Set.range (bitsOf w P)) (s * (10 * w)) := ih (by omega)
    have hR : Build (A ∪ Set.range (bitsOf w P)) (Set.range (bitsOf w R)) (w * 1) := by
      apply finSigB
      intro j
      by_cases hsj : s ≤ j.val
      · let k : Fin w := ⟨j.val - s, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
        have he : bitsOf w R j = (fun x => (G x).testBit s && (F x).testBit k.val) := by
          funext x
          cases h : (G x).testBit s <;> simp [bitsOf, R, h, Nat.testBit_mul_two_pow, hsj, k]
        rw [he]
        exact andB (Or.inl (hG ⟨s, hs⟩)) (Or.inl (hF k))
      · have he : bitsOf w R j = (fun _ => false) := by
          funext x
          cases h : (G x).testBit s <;> simp [bitsOf, R, h, Nat.testBit_mul_two_pow, hsj]
        rw [he]
        refine relaxB (idleB (A := A) (B := {fun _ => false}) ?_) Set.subset_union_left
          Set.subset_union_right (Nat.zero_le _)
        rintro _ rfl
        exact hfalse
    have hSum : Build ((A ∪ Set.range (bitsOf w P)) ∪ Set.range (bitsOf w R))
        (Set.range (bitsOf w (fun x => P x + R x))) (9 * w) :=
      sumTwoB w P R (Or.inl (Or.inl hfalse)) (fun j => Or.inl (Or.inr ⟨j, rfl⟩))
        (fun j => Or.inr ⟨j, rfl⟩)
    have he : (fun x => F x * (G x % 2^(s + 1))) = (fun x => P x + R x) := by
      funext x
      rw [mod_two_pow_succ_eq, Nat.mul_add]
      cases h : (G x).testBit s <;> simp [P, R, h]
    rw [he]
    refine relaxB (seq2B hP (seq2B hR hSum)) le_rfl Set.subset_union_right ?_
    simp only [Nat.mul_one, Nat.succ_mul]
    omega

theorem wordMulB {N : ℕ} {A : Set (Sig N)} (w : ℕ)
    (F G : (Fin N → Bool) → ZMod (2^w)) (hfalse : (fun _ => false) ∈ A)
    (hF : ∀ j : Fin w, (fun x => (F x).val.testBit j.val) ∈ A)
    (hG : ∀ j : Fin w, (fun x => (G x).val.testBit j.val) ∈ A) :
    Build A (Set.range (fun j : Fin w => fun x => (F x * G x).val.testBit j.val))
      (128 * (w + 1)^3) := by
  refine relaxB (wordMulNatB w (fun x => (F x).val) (fun x => (G x).val) hfalse hF hG w le_rfl)
    le_rfl ?_ ?_
  · rintro _ ⟨j, rfl⟩
    refine Or.inr ⟨j, ?_⟩
    funext x
    simp [bitsOf, ZMod.val_mul, Nat.mod_eq_of_lt (ZMod.val_lt (G x)), j.isLt]
  · nlinarith only [Nat.zero_le w, Nat.zero_le (w * w), Nat.zero_le (w * w * w)]

section SevenProduct

open scoped BigOperators

-- The block decomposition and scheduling follow L_meta_32566.lean in
-- lean/PEqualNP/Outside at a009b0186537f9b5964ce3423d019b199be76de4.
-- Here the encoding, word operators and their common cost are parameters of Build.

variable {N : ℕ} {R : Type*} [Ring R]

abbrev SevenWord (N : ℕ) (R : Type*) := (Fin N → Bool) → R

abbrev SevenMatrix (N : ℕ) (R : Type*) (n : ℕ) := Fin n → Fin n → SevenWord N R

def SevenWordBuild (Base : Set (Sig N)) (bits : SevenWord N R → Set (Sig N)) (K : ℕ)
    (op : R → R → R) : Prop :=
  ∀ {A : Set (Sig N)}, Base ⊆ A → ∀ f g : SevenWord N R,
    bits f ⊆ A → bits g ⊆ A → Build A (bits (fun x => op (f x) (g x))) K

def sevenMatrixSignals (bits : SevenWord N R → Set (Sig N)) {n : ℕ}
    (F : SevenMatrix N R n) : Set (Sig N) :=
  {z | ∃ i j, z ∈ bits (F i j)}

private theorem sevenEntriesB (bits : SevenWord N R → Set (Sig N)) {n : ℕ}
    {A : Set (Sig N)} (F : SevenMatrix N R n) (K : ℕ)
    (h : ∀ i j, Build A (bits (F i j)) K) :
    Build A (sevenMatrixSignals bits F) (n * n * K) := by
  have H := finB (fun i : Fin n => ⋃ j : Fin n, bits (F i j)) (n * K)
    (fun i => finB (fun j : Fin n => bits (F i j)) K (h i))
  refine relaxB H le_rfl ?_ (by rw [Nat.mul_assoc])
  rintro z ⟨i, j, hz⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hz⟩⟩)

private def sevenFamilySignals (bits : SevenWord N R → Set (Sig N)) {n t : ℕ}
    (F : Fin t → SevenMatrix N R n) : Set (Sig N) :=
  {z | ∃ i, z ∈ sevenMatrixSignals bits (F i)}

private theorem sevenFamilyB (bits : SevenWord N R → Set (Sig N)) {n t : ℕ}
    {A : Set (Sig N)} (F : Fin t → SevenMatrix N R n) (c : ℕ)
    (h : ∀ i, Build A (sevenMatrixSignals bits (F i)) c) :
    Build A (sevenFamilySignals bits F) (t * c) := by
  refine relaxB (finB (fun i => sevenMatrixSignals bits (F i)) c h) le_rfl ?_ le_rfl
  rintro z ⟨i, hz⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, hz⟩)

private abbrev SevenLinear (N : ℕ) (R : Type*) (n : ℕ) :=
  Bool × SevenMatrix N R n × SevenMatrix N R n

private def sevenLinearOutput {n : ℕ} (T : SevenLinear N R n) : SevenMatrix N R n :=
  match T.1 with
  | false => fun i j x => T.2.1 i j x + T.2.2 i j x
  | true => fun i j x => T.2.1 i j x - T.2.2 i j x

private theorem sevenLinearFamilyB (bits : SevenWord N R → Set (Sig N)) (K : ℕ)
    {Base A : Set (Sig N)} (hAdd : SevenWordBuild Base bits K (· + ·))
    (hSub : SevenWordBuild Base bits K (· - ·)) (hBase : Base ⊆ A) {n t : ℕ}
    (T : Fin t → SevenLinear N R n)
    (hL : ∀ i, sevenMatrixSignals bits (T i).2.1 ⊆ A)
    (hR : ∀ i, sevenMatrixSignals bits (T i).2.2 ⊆ A) :
    Build A (sevenFamilySignals bits (fun i => sevenLinearOutput (T i))) (t * (n * n * K)) := by
  apply sevenFamilyB
  intro i
  unfold sevenLinearOutput
  split
  · exact sevenEntriesB bits _ K fun j l => hAdd hBase _ _
      (fun _ hz => hL i ⟨j, l, hz⟩) (fun _ hz => hR i ⟨j, l, hz⟩)
  · exact sevenEntriesB bits _ K fun j l => hSub hBase _ _
      (fun _ hz => hL i ⟨j, l, hz⟩) (fun _ hz => hR i ⟨j, l, hz⟩)

def sevenMatrixProduct {n : ℕ} (F G : SevenMatrix N R n) : SevenMatrix N R n :=
  fun i j x => ∑ l, F i l x * G l j x

private def sevenSplitEquiv (d : ℕ) : Fin (2^d) ⊕ Fin (2^d) ≃ Fin (2^(d+1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

private def sevenEmbed (d : ℕ) (b : Bool) (i : Fin (2^d)) : Fin (2^(d+1)) :=
  sevenSplitEquiv d (if b then Sum.inr i else Sum.inl i)

private def sevenQuadrant (d : ℕ) (F : SevenMatrix N R (2^(d+1)))
    (b c : Bool) : SevenMatrix N R (2^d) :=
  fun i j => F (sevenEmbed d b i) (sevenEmbed d c j)

private theorem sevenQuadrantSignals_subset (bits : SevenWord N R → Set (Sig N)) (d : ℕ)
    (F : SevenMatrix N R (2^(d+1))) (b c : Bool) :
    sevenMatrixSignals bits (sevenQuadrant d F b c) ⊆ sevenMatrixSignals bits F := by
  rintro _ ⟨i, j, hj⟩
  exact ⟨sevenEmbed d b i, sevenEmbed d c j, hj⟩

private theorem sevenQuadrantSignals_cover (bits : SevenWord N R → Set (Sig N)) (d : ℕ)
    {A : Set (Sig N)} (F : SevenMatrix N R (2^(d+1)))
    (h : ∀ b c, sevenMatrixSignals bits (sevenQuadrant d F b c) ⊆ A) :
    sevenMatrixSignals bits F ⊆ A := by
  rintro _ ⟨i, j, hj⟩
  obtain ⟨i, rfl⟩ := (sevenSplitEquiv d).surjective i
  obtain ⟨j, rfl⟩ := (sevenSplitEquiv d).surjective j
  rcases i with i | i <;> rcases j with j | j
  · exact h false false ⟨i, j, hj⟩
  · exact h false true ⟨i, j, hj⟩
  · exact h true false ⟨i, j, hj⟩
  · exact h true true ⟨i, j, hj⟩

private theorem sevenQuadrant_mul (d : ℕ) (F G : SevenMatrix N R (2^(d+1))) (b c : Bool) :
    sevenQuadrant d (sevenMatrixProduct F G) b c = fun i j x =>
      sevenMatrixProduct (sevenQuadrant d F b false) (sevenQuadrant d G false c) i j x +
      sevenMatrixProduct (sevenQuadrant d F b true) (sevenQuadrant d G true c) i j x := by
  funext i j x
  let f := fun l : Fin (2^(d+1)) => F (sevenEmbed d b i) l x * G l (sevenEmbed d c j) x
  change (∑ l, f l) = _
  rw [← (sevenSplitEquiv d).sum_comp f, Fintype.sum_sum_type] <;> rfl

theorem sevenProductIdentity (a b c d e f g h : R) :
    let p₀ := (a + d) * (e + h)
    let p₁ := (c + d) * e
    let p₂ := a * (f - h)
    let p₃ := d * (g - e)
    let p₄ := (a + b) * h
    let p₅ := (c - a) * (e + f)
    let p₆ := (b - d) * (g + h)
    ((p₀ + p₃) + (p₆ - p₄) = a * e + b * g) ∧
    (p₂ + p₄ = a * f + b * h) ∧ (p₁ + p₃ = c * e + d * g) ∧
    ((p₀ - p₁) + (p₂ + p₅) = c * f + d * h) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring

-- Each interior node uses ten input and eight output block combinations.
private def sevenSquareCost : ℕ → ℕ
  | 0 => 1
  | d+1 => 7 * sevenSquareCost d + 18 * (2^d * 2^d)

private theorem sevenSquareCost_bound (d : ℕ) : sevenSquareCost d + 6 * 4^d = 7 * 7^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hd : (2 : ℕ)^d * 2^d = 4^d := by rw [← mul_pow] <;> norm_num
    calc
      _ = 7 * (sevenSquareCost d + 6 * 4^d) := by
        simp only [sevenSquareCost, hd, pow_succ (4 : ℕ) d]
        ring
      _ = _ := by rw [ih, pow_succ (7 : ℕ) d]; ring

set_option maxHeartbeats 2000000 in
private theorem sevenMatrixProductAtCostB (bits : SevenWord N R → Set (Sig N)) (K : ℕ)
    {Base : Set (Sig N)} (hAdd : SevenWordBuild Base bits K (· + ·))
    (hSub : SevenWordBuild Base bits K (· - ·)) (hMul : SevenWordBuild Base bits K (· * ·))
    (s : ℕ) {A : Set (Sig N)} (hBase : Base ⊆ A) (F G : SevenMatrix N R (2^s))
    (hF : sevenMatrixSignals bits F ⊆ A) (hG : sevenMatrixSignals bits G ⊆ A) :
    Build A (sevenMatrixSignals bits (sevenMatrixProduct F G)) (K * sevenSquareCost s) := by
  induction s generalizing A with
  | zero =>
    have H := hMul hBase (F 0 0) (G 0 0) (fun _ hz => hF ⟨0, 0, hz⟩)
      (fun _ hz => hG ⟨0, 0, hz⟩)
    refine relaxB H le_rfl ?_ (by simp [sevenSquareCost])
    rintro _ ⟨i, j, hij⟩
    have hi : i = 0 := by
      apply Fin.ext
      have ht : i.val < 1 := i.isLt
      change i.val = 0
      omega
    have hj : j = 0 := by
      apply Fin.ext
      have ht : j.val < 1 := j.isLt
      change j.val = 0
      omega
    subst i
    subst j
    have hentry : sevenMatrixProduct F G 0 0 = (fun x => F 0 0 x * G 0 0 x) := by
      funext x
      change (∑ l : Fin 1, F 0 l x * G l 0 x) = _
      exact Fin.sum_univ_one _
    rw [hentry] at hij
    exact Or.inr hij
  | succ s ih =>
    let n := 2^s
    let a := sevenQuadrant s F false false
    let b := sevenQuadrant s F false true
    let c := sevenQuadrant s F true false
    let d := sevenQuadrant s F true true
    let e := sevenQuadrant s G false false
    let f := sevenQuadrant s G false true
    let g := sevenQuadrant s G true false
    let h := sevenQuadrant s G true true
    have ha : sevenMatrixSignals bits a ⊆ A := (sevenQuadrantSignals_subset bits s F false false).trans hF
    have hb : sevenMatrixSignals bits b ⊆ A := (sevenQuadrantSignals_subset bits s F false true).trans hF
    have hc : sevenMatrixSignals bits c ⊆ A := (sevenQuadrantSignals_subset bits s F true false).trans hF
    have hd : sevenMatrixSignals bits d ⊆ A := (sevenQuadrantSignals_subset bits s F true true).trans hF
    have he : sevenMatrixSignals bits e ⊆ A := (sevenQuadrantSignals_subset bits s G false false).trans hG
    have hf : sevenMatrixSignals bits f ⊆ A := (sevenQuadrantSignals_subset bits s G false true).trans hG
    have hg : sevenMatrixSignals bits g ⊆ A := (sevenQuadrantSignals_subset bits s G true false).trans hG
    have hh : sevenMatrixSignals bits h ⊆ A := (sevenQuadrantSignals_subset bits s G true true).trans hG
    let T : Fin 10 → SevenLinear N R n :=
      ![⟨false,a,d⟩, ⟨false,e,h⟩, ⟨false,c,d⟩, ⟨true,f,h⟩, ⟨true,g,e⟩,
        ⟨false,a,b⟩, ⟨true,c,a⟩, ⟨false,e,f⟩, ⟨true,b,d⟩, ⟨false,g,h⟩]
    let U := fun i => sevenLinearOutput (T i)
    let B := sevenFamilySignals bits U
    have HT : Build A B (10 * (n * n * K)) := sevenLinearFamilyB bits K hAdd hSub hBase T
      (by intro i; fin_cases i <;> first | exact ha | exact he | exact hc | exact hf | exact hg | exact hb)
      (by intro i; fin_cases i <;> first | exact hd | exact hh | exact he | exact hb | exact ha | exact hf)
    have hU : ∀ i, sevenMatrixSignals bits (U i) ⊆ A ∪ B := fun i _ hz => Or.inr ⟨i, hz⟩
    let L : Fin 7 → SevenMatrix N R n := ![U 0, U 2, a, d, U 5, U 6, U 8]
    let J : Fin 7 → SevenMatrix N R n := ![U 1, e, U 3, U 4, h, U 7, U 9]
    let P := fun i => sevenMatrixProduct (L i) (J i)
    let C := sevenFamilySignals bits P
    have HP : Build (A ∪ B) C (7 * (K * sevenSquareCost s)) := sevenFamilyB bits P _ (by
      intro i
      refine ih (hBase.trans Set.subset_union_left) (L i) (J i) ?_ ?_
      · fin_cases i
        · exact hU 0
        · exact hU 2
        · exact ha.trans Set.subset_union_left
        · exact hd.trans Set.subset_union_left
        · exact hU 5
        · exact hU 6
        · exact hU 8
      · fin_cases i
        · exact hU 1
        · exact he.trans Set.subset_union_left
        · exact hU 3
        · exact hU 4
        · exact hh.trans Set.subset_union_left
        · exact hU 7
        · exact hU 9)
    let S := A ∪ (B ∪ C)
    have hP : ∀ i, sevenMatrixSignals bits (P i) ⊆ S := fun i _ hz => Or.inr (Or.inr ⟨i, hz⟩)
    let V : Fin 6 → SevenLinear N R n :=
      ![⟨false,P 0,P 3⟩, ⟨true,P 6,P 4⟩, ⟨false,P 2,P 4⟩,
        ⟨false,P 1,P 3⟩, ⟨true,P 0,P 1⟩, ⟨false,P 2,P 5⟩]
    let Q := fun i => sevenLinearOutput (V i)
    let D := sevenFamilySignals bits Q
    have HQ : Build S D (6 * (n * n * K)) := sevenLinearFamilyB bits K hAdd hSub
      (hBase.trans Set.subset_union_left) V
      (by intro i; fin_cases i <;> first | exact hP 0 | exact hP 6 | exact hP 2 | exact hP 1)
      (by intro i; fin_cases i <;> first | exact hP 3 | exact hP 4 | exact hP 1 | exact hP 5)
    let S' := A ∪ ((B ∪ C) ∪ D)
    have hQ : ∀ i, sevenMatrixSignals bits (Q i) ⊆ S' := fun i _ hz => Or.inr (Or.inr ⟨i, hz⟩)
    let W : Fin 2 → SevenLinear N R n := ![⟨false,Q 0,Q 1⟩, ⟨false,Q 4,Q 5⟩]
    let O := fun i => sevenLinearOutput (W i)
    let E := sevenFamilySignals bits O
    have HO : Build S' E (2 * (n * n * K)) := sevenLinearFamilyB bits K hAdd hSub
      (hBase.trans Set.subset_union_left) W
      (by intro i; fin_cases i <;> first | exact hQ 0 | exact hQ 4)
      (by intro i; fin_cases i <;> first | exact hQ 1 | exact hQ 5)
    let asMatrix := fun (X : SevenMatrix N R n) (x : Fin N → Bool) =>
      show Matrix (Fin n) (Fin n) R from fun i j => X i j x
    have hs (x : Fin N → Bool) := sevenProductIdentity (asMatrix a x) (asMatrix b x)
      (asMatrix c x) (asMatrix d x) (asMatrix e x) (asMatrix f x) (asMatrix g x) (asMatrix h x)
    have h00 : sevenQuadrant s (sevenMatrixProduct F G) false false = O 0 := by
      rw [sevenQuadrant_mul]
      funext i j x
      exact congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) (hs x).1.symm
    have h01 : sevenQuadrant s (sevenMatrixProduct F G) false true = Q 2 := by
      rw [sevenQuadrant_mul]
      funext i j x
      exact congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) (hs x).2.1.symm
    have h10 : sevenQuadrant s (sevenMatrixProduct F G) true false = Q 3 := by
      rw [sevenQuadrant_mul]
      funext i j x
      exact congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) (hs x).2.2.1.symm
    have h11 : sevenQuadrant s (sevenMatrixProduct F G) true true = O 1 := by
      rw [sevenQuadrant_mul]
      funext i j x
      exact congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) (hs x).2.2.2.symm
    refine relaxB (seqB (seqB (seqB HT HP) HQ) HO) le_rfl ?_ ?_
    · apply sevenQuadrantSignals_cover
      intro b₀ c₀
      cases b₀ <;> cases c₀
      · rw [h00]; intro z hz; exact Or.inr (Or.inr ⟨0, hz⟩)
      · rw [h01]; intro z hz; exact Or.inr (Or.inl (Or.inr ⟨2, hz⟩))
      · rw [h10]; intro z hz; exact Or.inr (Or.inl (Or.inr ⟨3, hz⟩))
      · rw [h11]; intro z hz; exact Or.inr (Or.inr ⟨1, hz⟩)
    · apply le_of_eq
      simp only [sevenSquareCost, n]
      ring

theorem sevenMatrixProductB (bits : SevenWord N R → Set (Sig N)) (K : ℕ)
    {Base : Set (Sig N)} (hAdd : SevenWordBuild Base bits K (· + ·))
    (hSub : SevenWordBuild Base bits K (· - ·)) (hMul : SevenWordBuild Base bits K (· * ·))
    (d : ℕ) {A : Set (Sig N)} (hBase : Base ⊆ A) (F G : SevenMatrix N R (2^d))
    (hF : sevenMatrixSignals bits F ⊆ A) (hG : sevenMatrixSignals bits G ⊆ A) :
    Build A (sevenMatrixSignals bits (sevenMatrixProduct F G)) (K * (7 * 7^d)) := by
  refine relaxB (sevenMatrixProductAtCostB bits K hAdd hSub hMul d hBase F G hF hG)
    le_rfl Set.subset_union_right ?_
  exact Nat.mul_le_mul_left K ((Nat.le_add_right _ _).trans (le_of_eq (sevenSquareCost_bound d)))

def sevenZModSignals {w : ℕ} (f : SevenWord N (ZMod (2^w))) : Set (Sig N) :=
  Set.range fun o : Fin w => fun x => (f x).val.testBit o.val

theorem sevenProductB {w : ℕ} (d K : ℕ) {Base : Set (Sig N)}
    (hAdd : SevenWordBuild Base (sevenZModSignals (w := w)) K (· + ·))
    (hSub : SevenWordBuild Base (sevenZModSignals (w := w)) K (· - ·))
    (hMul : SevenWordBuild Base (sevenZModSignals (w := w)) K (· * ·))
    {A : Set (Sig N)} (hBase : Base ⊆ A)
    (U V : (Fin N → Bool) → Matrix (Fin (2^d)) (Fin (2^d)) (ZMod (2^w)))
    (hU : ∀ i j (o : Fin w), (fun x => (U x i j).val.testBit o.val) ∈ A)
    (hV : ∀ i j (o : Fin w), (fun x => (V x i j).val.testBit o.val) ∈ A) :
    Build A {f | ∃ i j, ∃ o : Fin w, (fun x => ((U x * V x) i j).val.testBit o.val) = f}
      (K * (7 * 7^d)) := by
  let F : SevenMatrix N (ZMod (2^w)) (2^d) := fun i j x => U x i j
  let G : SevenMatrix N (ZMod (2^w)) (2^d) := fun i j x => V x i j
  have H := sevenMatrixProductB _ K hAdd hSub hMul d hBase F G
    (by rintro _ ⟨i, j, o, rfl⟩; exact hU i j o)
    (by rintro _ ⟨i, j, o, rfl⟩; exact hV i j o)
  refine relaxB H le_rfl ?_ le_rfl
  rintro _ ⟨i, j, o, rfl⟩
  exact Or.inr ⟨i, j, o, rfl⟩

end SevenProduct

noncomputable section CompleteBasis
variable {k m N s n : ℕ}

private lemma familySpan_fin0 (v : Fin 0 → W k) : familySpan v = ⊥ := by
  simp [familySpan, Set.range_eq_empty]

private lemma familySpan_snoc (prev : Fin n → W k) (v : W k) :
    familySpan (Fin.snoc prev v) = familySpan prev ⊔ Submodule.span F {v} := by
  have h : Set.range (Fin.snoc prev v) = Set.range (addRow prev v) := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => exact ⟨none, by simp [addRow]⟩
      | cast i => exact ⟨some i, by simp [addRow]⟩
    · rintro ⟨i, rfl⟩
      cases i with
      | none => exact ⟨Fin.last n, by simp [addRow]⟩
      | some i => exact ⟨i.castSucc, by simp [addRow]⟩
  unfold familySpan
  rw [h]
  exact addRow_span prev v

private def pickGroup (h n : ℕ) : Fin 3 := if n < h then 0 else if n < 2*h then 1 else 2

private def quotaLeft (h n : ℕ) (i : Fin 3) : ℕ := h - min h (n - i.val * h)

private lemma quotaLeft_zero (h : ℕ) : quotaLeft h 0 = fun _ => h := by
  funext i; simp [quotaLeft]

private lemma quotaLeft_pos {h n : ℕ} (hn : n < 3*h) : 0 < quotaLeft h n (pickGroup h n) := by
  unfold pickGroup
  split_ifs with h0 h1 <;> simp [quotaLeft] <;> omega

private lemma quotaLeft_succ {h n : ℕ} (hn : n < 3*h) :
    quotaLeft h (n+1) = quotaDec (quotaLeft h n) (pickGroup h n) := by
  funext i
  unfold pickGroup
  split_ifs with h0 h1 <;> fin_cases i <;> simp [quotaDec, quotaLeft] <;> omega

private def selected (h : ℕ) (bank : Fin 3 → Fin m → W k) : (n : ℕ) → Fin n → W k
  | 0 => Fin.elim0
  | n+1 => Fin.snoc (selected h bank n) (quotaPick (selected h bank n) bank (quotaLeft h n) (pickGroup h n))

private theorem selected_rank_quota (h : ℕ) (bank : Fin 3 → Fin m → W k)
    (hQ : quotaBound (fun i => wordSpan (bank i)) ⊥ (fun _ => h)) (n : ℕ) (hn : n ≤ 3*h) :
    Module.finrank F (familySpan (selected h bank n)) = n ∧
      quotaBound (fun i => wordSpan (bank i)) (familySpan (selected h bank n)) (quotaLeft h n) := by
  induction n with
  | zero =>
      have he : familySpan (selected h bank 0) = ⊥ := familySpan_fin0 _
      simpa [he, quotaLeft_zero] using hQ
  | succ n ih =>
      obtain ⟨hr, hq⟩ := ih (by omega)
      have hs := quotaPick_safe (selected h bank n) bank _ _ (quotaLeft_pos (by omega : n < 3*h)) hr hq
      rw [selected, familySpan_snoc]
      refine ⟨?_, ?_⟩
      · rw [Submodule.finrank_sup_span_singleton hs.1, hr]
      · rw [show quotaLeft h (n+1) = _ from quotaLeft_succ (by omega)]
        exact hs.2

private lemma selected_at (h : ℕ) (bank : Fin 3 → Fin m → W k) (n : ℕ) (i : Fin n) :
    selected h bank n i = quotaPick (selected h bank i.val) bank (quotaLeft h i.val) (pickGroup h i.val) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
      induction i using Fin.lastCases with
      | last => simp [selected]
      | cast i => simpa only [selected, Fin.snoc_castSucc, Fin.val_castSucc] using ih i

private def periodIdx {h : ℕ} (i : Fin 3) (a : Fin h) : Fin (3*h) := finProdFinEquiv (i,a)

private lemma group_periodIdx {h : ℕ} (i : Fin 3) (a : Fin h) :
    pickGroup h (periodIdx i a).val = i := by
  have he : (periodIdx i a).val = i.val*h+a.val := by
    change a.val + h * i.val = _
    ac_rfl
  have ha := a.isLt
  rw [he]
  fin_cases i <;> simp only [pickGroup, Fin.val_zero, Fin.val_one] <;> norm_num <;>
    (try split_ifs) <;> first | rfl | omega

private lemma selected_period_mem (h : ℕ) (bank : Fin 3 → Fin m → W k) (i : Fin 3) (a : Fin h) :
    selected h bank (3*h) (periodIdx i a) ∈ wordSpan (bank i) := by
  rw [selected_at, group_periodIdx]
  exact quotaPick_mem _ _ _ _

private def growPick (g : Fin m → W k) (prev : Fin n → W k) : W k :=
  chooseRow g fun i => Bool.not (ZB (Module.finrank F (familySpan (addRow prev (g i))) = n))

private lemma growPick_mem (g : Fin m → W k) (prev : Fin n → W k) : growPick g prev ∈ wordSpan g :=
  chooseRow_mem _ _

private lemma growPick_fresh (g : Fin m → W k) (prev : Fin n → W k)
    (hr : Module.finrank F (familySpan prev) = n) (hn : n < Module.finrank F (wordSpan g)) :
    growPick g prev ∉ familySpan prev := by
  have h : ∃ i, g i ∉ familySpan prev := by
    by_contra! he
    have hl : wordSpan g ≤ familySpan prev := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he i)
    exact (Nat.not_le.mpr hn) ((Submodule.finrank_mono hl).trans_eq hr)
  obtain ⟨i, hi⟩ := h
  let c := fun i => Bool.not (ZB (Module.finrank F (familySpan (addRow prev (g i))) = n))
  have hc (i : Fin m) : c i = true ↔ g i ∉ familySpan prev := by
    simp [c, ZB, addRow_rank_eq_iff _ _ _ hr]
  obtain ⟨j, hj, he⟩ := chooseRow_eq g c ⟨i, (hc i).mpr hi⟩
  change chooseRow g c ∉ familySpan prev
  rw [he]
  exact (hc j).mp hj

private def extendRows (g : Fin m → W k) (prev : Fin s → W k) : (d : ℕ) → Fin (s+d) → W k
  | 0 => prev
  | d+1 => Fin.snoc (extendRows g prev d) (growPick g (extendRows g prev d))

private lemma extendRows_original (g : Fin m → W k) (prev : Fin s → W k) (d : ℕ) (i : Fin s) :
    extendRows g prev d (i.castAdd d) = prev i := by
  induction d with
  | zero => rfl
  | succ d ih =>
      have h : i.castAdd (d+1) = (i.castAdd d).castSucc := rfl
      rw [h, extendRows, Fin.snoc_castSucc, ih]

private lemma extendRows_sub (g : Fin m → W k) (prev : Fin s → W k)
    (h : familySpan prev ≤ wordSpan g) (d : ℕ) : familySpan (extendRows g prev d) ≤ wordSpan g := by
  induction d with
  | zero => exact h
  | succ d ih =>
      rw [extendRows, familySpan_snoc]
      refine sup_le ih (Submodule.span_le.mpr ?_)
      rintro _ rfl
      exact growPick_mem _ _

private theorem extendRows_rank (g : Fin m → W k) (prev : Fin s → W k)
    (h : Module.finrank F (familySpan prev) = s) (d : ℕ) (hd : s+d ≤ Module.finrank F (wordSpan g)) :
    Module.finrank F (familySpan (extendRows g prev d)) = s+d := by
  induction d with
  | zero => exact h
  | succ d ih =>
      have hs := ih (by omega)
      rw [extendRows, familySpan_snoc, Submodule.finrank_sup_span_singleton (growPick_fresh g _ hs (by omega)), hs]
      omega

private def bankS {I : Type} (v : X N → I → W k) : Set (Sig N) := ⋃ i, wordS (fun x => v x i)

private lemma bankS_mem {I : Type} {v : X N → I → W k} (i : I) : WordIn (bankS v) (fun x => v x i) :=
  fun j => Set.mem_iUnion.mpr ⟨i, ⟨j, rfl⟩⟩

private theorem snocBankB (A : Set (Sig N)) (prev : X N → Fin n → W k) (v : X N → W k)
    (p : ℕ) (H : Build A (wordS v) p) (hprev : bankS prev ⊆ A) :
    Build A (bankS (fun x => Fin.snoc (prev x) (v x))) p := by
  refine relaxB H le_rfl ?_ le_rfl
  intro f hf
  obtain ⟨i, ⟨j, rfl⟩⟩ := Set.mem_iUnion.mp hf
  refine Fin.lastCases (motive := fun i =>
    (fun x => z2b ((Fin.snoc (prev x) (v x) : Fin (n+1) → W k) i j)) ∈ A ∪ wordS v)
    ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last, Set.mem_union]
    exact Or.inr ⟨j,rfl⟩
  · simp only [Fin.snoc_castSucc, Set.mem_union]
    exact Or.inl (hprev (bankS_mem (v := prev) i j))

private theorem selectedB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (h : ℕ) (bank : X N → Fin 3 → Fin m → W k)
    (hb : ∀ i j, WordIn A (fun x => bank x i j)) (n : ℕ)
    (p : ℕ) (hcost : ∀ i < n, quotaPickCost i m k ≤ p) :
    Build A (bankS (fun x => selected h (bank x) n)) (n*p) := by
  induction n with
  | zero =>
      simp only [Nat.zero_mul]
      apply idleB
      intro f hf
      obtain ⟨i, _⟩ := Set.mem_iUnion.mp hf
      exact i.elim0
  | succ n ih =>
      have H := ih (fun i hi => hcost i (by omega))
      let prev (x : X N) := selected h (bank x) n
      let A' := A ∪ bankS prev
      have P := quotaPickB A' (fun b => Or.inl (hc b)) prev bank (fun i p => Or.inr (bankS_mem i p))
        (fun i j p => Or.inl (hb i j p)) (quotaLeft h n) (pickGroup h n)
      have D := snocBankB A' prev _ _ P Set.subset_union_right
      exact widen (seq2B H D) (by rw [Nat.succ_mul]; gcongr; exact hcost _ (by omega))

private def growPickCost (n m k : ℕ) := m*(rankCost (n+1) k + 1) + (m*(m+2) + genCost k m)

private theorem growPickB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (prev : X N → Fin n → W k) (g : X N → Fin m → W k)
    (hp : ∀ i, WordIn A (fun x => prev x i)) (hg : ∀ i, WordIn A (fun x => g x i)) :
    Build A (wordS (fun x => growPick (g x) (prev x))) (growPickCost n m k) := by
  let c (i : Fin m) (x : X N) := Bool.not (ZB (Module.finrank F (familySpan (addRow (prev x) (g x i))) = n))
  have H : Build A (Set.range c) (m*(rankCost (n+1) k + 1)) := by
    refine finSigB c _ (fun i => ?_)
    simpa [c] using negB (rankEqB A hc (fun x => addRow (prev x) (g x i))
      (by intro j; cases j with | none => exact hg i | some j => exact hp j) n)
  exact seq2B H (chooseRowB _ (Or.inl (hc false)) g (fun x i => c i x)
    (fun i j => Or.inl (hg i j)) (fun i => Or.inr ⟨i, rfl⟩))

private theorem extendRowsB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (prev : X N → Fin s → W k) (g : X N → Fin m → W k) (hp : bankS prev ⊆ A)
    (hg : ∀ i, WordIn A (fun x => g x i)) (d p : ℕ) (hcost : ∀ i < d, growPickCost (s+i) m k ≤ p) :
    Build A (bankS (fun x => extendRows (g x) (prev x) d)) (d*p) := by
  induction d with
  | zero => simpa only [extendRows, Nat.zero_mul] using idleB hp
  | succ d ih =>
      let cur (x : X N) := extendRows (g x) (prev x) d
      let A' := A ∪ bankS cur
      have H := ih (fun i hi => hcost i (by omega))
      have G := growPickB A' (fun b => Or.inl (hc b)) cur g
        (fun i p => Or.inr (bankS_mem i p)) (fun i p => Or.inl (hg i p))
      have D := snocBankB A' cur _ _ G Set.subset_union_right
      exact widen (seq2B H D) (by rw [Nat.succ_mul]; gcongr; exact hcost _ (by omega))

end CompleteBasis

section BlockCount
variable {k m t r d h : ℕ}

private abbrev Ix (d : ℕ) := Fin (2^d)
private abbrev TriParam (d h : ℕ) := Ix d × (Ix h × (Ix h × Ix h))

private noncomputable def readParam (d : ℕ) : Ix d ≃ W d :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

private noncomputable def blockAt (q : Fin 3) (p : TriParam d h) : Ix h :=
  ![p.2.1, p.2.2.1, p.2.2.2] q

private noncomputable def coeffAt (p : TriParam d h) : W (3*h+d) :=
  Fin.addCases
    (fun i => let a := finProdFinEquiv.symm i; readParam h (blockAt a.1 p) a.2)
    (readParam d p.1)

private lemma coeffAt_period (p : TriParam d h) (i : Fin 3) (j : Fin h) :
    coeffAt p ((periodIdx i j).castAdd d) = readParam h (blockAt i p) j := by
  unfold coeffAt
  rw [Fin.addCases_left]
  change (readParam h (blockAt (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 p))
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

private lemma coeffAt_tail (p : TriParam d h) (j : Fin d) :
    coeffAt p (j.natAdd (3*h)) = readParam d p.1 j := by
  simp [coeffAt]

private lemma coeffAt_bijective : Function.Bijective (@coeffAt d h) := by
  constructor
  · intro a b E
    have ep : a.1 = b.1 := (readParam d).injective (funext fun j => by
      simpa only [coeffAt_tail] using congrFun E (j.natAdd (3*h)))
    have eq (i : Fin 3) : blockAt i a = blockAt i b := (readParam h).injective (funext fun j => by
      simpa only [coeffAt_period] using congrFun E ((periodIdx i j).castAdd d))
    exact Prod.ext ep (Prod.ext (eq 0) (Prod.ext (eq 1) (eq 2)))
  · intro B
    let v (i : Fin 3) := (readParam h).symm (fun j => B ((periodIdx i j).castAdd d))
    let t := (readParam d).symm (fun j : Fin d => B (j.natAdd (3*h)))
    let p : TriParam d h := (t,v 0,v 1,v 2)
    refine ⟨p, funext fun i => ?_⟩
    refine Fin.addCases (motive := fun i => coeffAt p i = B i) (fun i => ?_) (fun j => ?_) i
    · obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective i
      rw [← periodIdx, coeffAt_period]
      have ee : blockAt a p = v a := by fin_cases a <;> rfl
      simp [ee, v]
    · simp [coeffAt_tail, p, t]

private noncomputable def omitParam (q : Fin 3) (p : TriParam d h) : TriParam d h :=
  if q = 0 then (p.1,0,p.2.2.1,p.2.2.2)
  else if q = 1 then (p.1,p.2.1,0,p.2.2.2)
  else (p.1,p.2.1,p.2.2.1,0)

private lemma omitParam_base (q : Fin 3) (p : TriParam d h) : (omitParam q p).1 = p.1 := by
  fin_cases q <;> rfl

private lemma omitParam_other (q i : Fin 3) (p : TriParam d h) (hi : i ≠ q) :
    blockAt i (omitParam q p) = blockAt i p := by
  fin_cases q <;> fin_cases i <;> first | rfl | contradiction

private lemma basis_diff_mem (B : Fin (3*h+d) → W k) (P : Fin 3 → Submodule F (W k))
    (hB : ∀ i (j : Fin h), B ((periodIdx i j).castAdd d) ∈ P i) (q : Fin 3) (p : TriParam d h) :
    linGen B (coeffAt p) - linGen B (coeffAt (omitParam q p)) ∈ P q := by
  rw [← map_sub]
  change (∑ i, (coeffAt p - coeffAt (omitParam q p)) i • B i) ∈ P q
  apply Submodule.sum_mem
  intro i _
  refine Fin.addCases (motive := fun i => (coeffAt p - coeffAt (omitParam q p)) i • B i ∈ P q)
    (fun i => ?_) (fun i => ?_) i
  · obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [← periodIdx]
    by_cases ha : a = q
    · subst a
      exact Submodule.smul_mem _ _ (hB q j)
    · simp only [Pi.sub_apply, coeffAt_period, omitParam_other _ _ _ ha, sub_self, zero_smul]
      exact Submodule.zero_mem _
  · simp only [Pi.sub_apply, coeffAt_tail, omitParam_base, sub_self, zero_smul]
    exact Submodule.zero_mem _

private def groupParam (q : Fin 3) (p : Ix d) (a b : Ix h) : TriParam d h :=
  if q = 0 then (p,0,a,b) else if q = 1 then (p,b,0,a) else (p,a,b,0)

private lemma omitParam_eq_group (q : Fin 3) (p : TriParam d h) :
    omitParam q p = groupParam q p.1 (if q = 0 then p.2.2.1 else if q = 1 then p.2.2.2 else p.2.1)
      (if q = 0 then p.2.2.2 else if q = 1 then p.2.1 else p.2.2.1) := by
  fin_cases q <;> rfl

private lemma linearBasis_inj (B : Fin d → W k) (hb : LinearIndependent F B) :
    Function.Injective (linGen B) := by
  intro a b hab
  have he : (∑ i, (a-b) i • B i) = 0 := by
    change linGen B (a-b) = 0
    rw [map_sub, hab, sub_self]
  have h0 := (Fintype.linearIndependent_iff.mp hb) (a-b) he
  apply sub_eq_zero.mp
  ext i
  exact h0 i

private lemma table_agrees (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (z : Fields (k:=k) (m:=m) (t:=t) (r:=r))
    (B : Fin (3*h+d) → W k) (P : Fin 3 → Submodule F (W k))
    (hB : ∀ i j, B ((periodIdx i j).castAdd d) ∈ P i)
    (hspan : familySpan B = wordSpan (gg z))
    (hP : ∀ q w, w ∈ P q → w ∈ wordSpan (gg z) ∧ ∀ row, periodRows hk site col time own z q row w = 0)
    (p : TriParam d h) (j : Fin t) :
    probe hk site col time z j (plusKey z (linGen B (coeffAt (omitParam (own j) p)))) ↔
      probe hk site col time z j (plusKey z (linGen B (coeffAt p))) := by
  let u := linGen B (coeffAt (omitParam (own j) p))
  let v := linGen B (coeffAt p)
  let a := v-u
  have ha : a ∈ P (own j) := basis_diff_mem B P hB (own j) p
  obtain ⟨ha', h0⟩ := hP _ _ ha
  have h := (periodRows_spec hk site col time own z (own j) a ha').mp h0 j rfl
  have hu : u ∈ wordSpan (gg z) := by
    rw [← hspan]
    show u ∈ wordSpan B
    rw [← linGen_range]
    exact ⟨_, rfl⟩
  have hsum : plusKey z u + a = plusKey z v := by simp [plusKey, a, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  have hrun : run hk (col j) (nm z (col j)) (ctAt z (col j)) (plusKey z u) (traceOf time j) (site j) =
      run hk (col j) (nm z (col j)) (ctAt z (col j)) (plusKey z v) (traceOf time j) (site j) := by
    by_cases ht : (time j).val ≤ 1
    · rw [if_pos ht] at h
      have hr : plusKey z u ∈ Set.range (fun c => bg z + linGen (gg z) c) := by
        rw [← linGen_range] at hu
        obtain ⟨b, hb⟩ := hu
        exact ⟨b, by simp [plusKey, hb]⟩
      exact (show _ = _ from (h (plusKey z u) hr).symm.trans (by rw [hsum]))
    · rw [if_neg ht] at h
      apply run_congr
      intro q hq
      have hz := h q hq
      have hh := congrFun hsum q
      change plusKey z u q + a q = plusKey z v q at hh
      rwa [hz, add_zero] at hh
  exact ⟨fun E => hrun.symm.trans E, fun E => hrun.trans E⟩

end BlockCount

section TriangleCount

open scoped BigOperators Matrix

variable {N d h : ℕ}

abbrev TriangleTable (N d h : ℕ) :=
  (Fin N → Bool) → Fin (2^d) → Fin (2^h) → Fin (2^h) → Bool

noncomputable def triangleCount (A0 A1 A2 : TriangleTable N d h) (x : Fin N → Bool) : ℕ :=
  Nat.card {q : Fin (2^d) × (Fin (2^h) × (Fin (2^h) × Fin (2^h))) //
    A0 x q.1 q.2.2.1 q.2.2.2 = true ∧ A1 x q.1 q.2.2.2 q.2.1 = true ∧
      A2 x q.1 q.2.1 q.2.2.1 = true}

private theorem triangleCount_eq_sum (A0 A1 A2 : TriangleTable N d h) (x : Fin N → Bool) :
    triangleCount A0 A1 A2 x = ∑ p, ∑ a, ∑ b, ∑ c,
      if A0 x p b c = true ∧ A1 x p c a = true ∧ A2 x p a b = true then 1 else 0 := by
  classical
  simp only [triangleCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

-- The natural-cast and Boolean-encoding bit arguments adapt `wordBit_natCast` and
-- `wordBool_bit` from lean/PEqualNP/Outside/L_meta_32566.lean at
-- a009b0186537f9b5964ce3423d019b199be76de4, here at width w (including width zero).
private theorem triangleNatCastBit (w v : ℕ) (o : Fin w) :
    (v : ZMod (2^w)).val.testBit o.val = v.testBit o.val := by
  simp [ZMod.val_natCast, o.isLt]

private theorem triangleBoolBits {A : Set (Sig N)} (w : ℕ) (f : Sig N)
    (hfalse : (fun _ => false) ∈ A) (hf : f ∈ A) :
    sevenZModSignals (fun x => ((f x).toNat : ZMod (2^w))) ⊆ A := by
  rintro _ ⟨o, rfl⟩
  by_cases ho : o.val = 0
  · have he : (fun x => ((f x).toNat : ZMod (2^w)).val.testBit o.val) = f := by
      funext x
      rw [triangleNatCastBit w _ o, ho]
      cases f x <;> rfl
    simpa only [he] using hf
  · have he : (fun x => ((f x).toNat : ZMod (2^w)).val.testBit o.val) = (fun _ => false) := by
      funext x
      rw [triangleNatCastBit w _ o]
      apply Nat.testBit_lt_two_pow
      exact lt_of_le_of_lt (by cases f x <;> decide) (Nat.one_lt_two_pow ho)
    change (fun x => ((f x).toNat : ZMod (2^w)).val.testBit o.val) ∈ A
    rw [he]
    exact hfalse

-- Evaluate the checked `sumListB` donor (L_meta_25905.lean, same pin) on canonical
-- finite enumerations. The natural representatives need not sum to a value below 2^w.
private theorem triangleSumListVal_ofFn {n : ℕ} (F : Fin n → (Fin N → Bool) → ℕ)
    (x : Fin N → Bool) : sumListVal (List.ofFn F) x = ∑ i, F i x := by
  induction n with
  | zero => simp [sumListVal]
  | succ n ih =>
    rw [List.ofFn_succ, sumListVal, Fin.sum_univ_succ]
    change F 0 x + sumListVal (List.ofFn (fun i : Fin n => F i.succ)) x = _
    rw [ih]

private theorem triangleFinSumB {n : ℕ} {A : Set (Sig N)} (w : ℕ)
    (F : Fin n → SevenWord N (ZMod (2^w))) (hfalse : (fun _ => false) ∈ A)
    (hF : ∀ i, sevenZModSignals (F i) ⊆ A) :
    Build A (sevenZModSignals (fun x => ∑ i, F i x)) (n * (128 * (w+1)^3)) := by
  let G : Fin n → (Fin N → Bool) → ℕ := fun i x => (F i x).val
  have H := sumListB w hfalse (List.ofFn G) (by
    intro g hg o
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact hF i ⟨o, rfl⟩)
  refine relaxB H le_rfl ?_ ?_
  · rintro _ ⟨o, rfl⟩
    refine Or.inr ⟨o, ?_⟩
    funext x
    change (sumListVal (List.ofFn G) x).testBit o.val = (∑ i, F i x).val.testBit o.val
    have hc : (↑(∑ i, G i x) : ZMod (2^w)) = ∑ i, F i x := by
      simp only [Nat.cast_sum, G, ZMod.natCast_zmod_val]
    rw [triangleSumListVal_ofFn, ← hc, triangleNatCastBit w _ o]
  · rw [List.length_ofFn]
    apply Nat.mul_le_mul_left
    nlinarith only [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w*w*w)]

private def triangleMatrix (w : ℕ) (T : TriangleTable N d h) (p : Fin (2^d))
    (x : Fin N → Bool) : Matrix (Fin (2^h)) (Fin (2^h)) (ZMod (2^w)) :=
  fun i j => (T x p i j).toNat

private noncomputable def trianglePrefixValue (w : ℕ) (A0 A1 A2 : TriangleTable N d h)
    (p : Fin (2^d)) (x : Fin N → Bool) : ZMod (2^w) :=
  ∑ a, ∑ b, (triangleMatrix w A0 p x * triangleMatrix w A1 p x) b a *
    triangleMatrix w A2 p x a b

private theorem triangleValue_eq (w : ℕ) (A0 A1 A2 : TriangleTable N d h) (x : Fin N → Bool) :
    (∑ p, trianglePrefixValue w A0 A1 A2 p x) = (triangleCount A0 A1 A2 x : ZMod (2^w)) := by
  rw [triangleCount_eq_sum]
  simp only [trianglePrefixValue, Matrix.mul_apply, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun a _ =>
    Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))))
  cases e0 : A0 x p b c <;> cases e1 : A1 x p c a <;> cases e2 : A2 x p a b <;>
    simp [triangleMatrix, e0, e1, e2]

set_option maxHeartbeats 1000000 in
private theorem trianglePrefixB {A : Set (Sig N)} (w : ℕ) (A0 A1 A2 : TriangleTable N d h)
    (p : Fin (2^d)) (hfalse : (fun _ => false) ∈ A)
    (h0 : ∀ i j, (fun x => A0 x p i j) ∈ A)
    (h1 : ∀ i j, (fun x => A1 x p i j) ∈ A)
    (h2 : ∀ i j, (fun x => A2 x p i j) ∈ A) :
    Build A (sevenZModSignals (trianglePrefixValue w A0 A1 A2 p))
      (10 * (128 * (w+1)^3) * 7^h) := by
  let K := 128 * (w+1)^3
  let n := 2^h
  have hAdd : SevenWordBuild A (sevenZModSignals (w := w)) K (· + ·) := by
    intro B hAB F G hF hG
    exact wordAddB w F G (hAB hfalse) (fun o => hF ⟨o, rfl⟩) (fun o => hG ⟨o, rfl⟩)
  have hSub : SevenWordBuild A (sevenZModSignals (w := w)) K (· - ·) := by
    intro B hAB F G hF hG
    exact wordSubB w F G (hAB hfalse) (fun o => hF ⟨o, rfl⟩) (fun o => hG ⟨o, rfl⟩)
  have hMul : SevenWordBuild A (sevenZModSignals (w := w)) K (· * ·) := by
    intro B hAB F G hF hG
    exact wordMulB w F G (hAB hfalse) (fun o => hF ⟨o, rfl⟩) (fun o => hG ⟨o, rfl⟩)
  let U := triangleMatrix w A0 p
  let V := triangleMatrix w A1 p
  let Q := triangleMatrix w A2 p
  let M : Set (Sig N) :=
    {f | ∃ i j, ∃ o : Fin w, (fun x => ((U x * V x) i j).val.testBit o.val) = f}
  have hM : Build A M (K * (7 * 7^h)) :=
    sevenProductB h K hAdd hSub hMul le_rfl U V
      (fun i j o => triangleBoolBits w _ hfalse (h0 i j) ⟨o, rfl⟩)
      (fun i j o => triangleBoolBits w _ hfalse (h1 i j) ⟨o, rfl⟩)
  let P : Fin n → Fin n → SevenWord N (ZMod (2^w)) :=
    fun a b x => (U x * V x) b a * Q x a b
  let E : Set (Sig N) := ⋃ a, ⋃ b, sevenZModSignals (P a b)
  have hE : Build (A ∪ M) E (n * (n * K)) := by
    apply finB
    intro a
    apply finB
    intro b
    exact wordMulB w (fun x => (U x * V x) b a) (fun x => Q x a b) (Or.inl hfalse)
      (fun o => Or.inr ⟨b, a, o, rfl⟩)
      (fun o => Or.inl (triangleBoolBits w _ hfalse (h2 a b) ⟨o, rfl⟩))
  let Row : Fin n → SevenWord N (ZMod (2^w)) := fun a x => ∑ b, P a b x
  let R : Set (Sig N) := ⋃ a, sevenZModSignals (Row a)
  have hR : Build ((A ∪ M) ∪ E) R (n * (n * K)) := by
    apply finB
    intro a
    exact triangleFinSumB w (P a) (Or.inl (Or.inl hfalse)) (fun b _ hb =>
      Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, hb⟩⟩))
  have hSum : Build (((A ∪ M) ∪ E) ∪ R) (sevenZModSignals (trianglePrefixValue w A0 A1 A2 p))
      (n * K) :=
    triangleFinSumB w Row (Or.inl (Or.inl (Or.inl hfalse))) (fun a _ ha =>
      Or.inr (Set.mem_iUnion.mpr ⟨a, ha⟩))
  refine relaxB (seq2B hM (seq2B hE (seq2B hR hSum))) le_rfl Set.subset_union_right ?_
  have hn : n ≤ 7^h := Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 7) h
  have hnn : n*n ≤ 7^h := by
    change (2 : ℕ)^h * 2^h ≤ 7^h
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide : (4 : ℕ) ≤ 7) h
  calc
    _ = 7 * (K * 7^h) + (n*n)*K + (n*n)*K + n*K := by ring
    _ ≤ 7 * (K * 7^h) + 7^h*K + 7^h*K + 7^h*K :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right K hnn))
        (Nat.mul_le_mul_right K hnn)) (Nat.mul_le_mul_right K hn)
    _ = _ := by change _ = 10 * K * 7^h; ring

set_option maxHeartbeats 1000000 in
theorem triangleCountB {A : Set (Sig N)} (w : ℕ) (A0 A1 A2 : TriangleTable N d h)
    (hfalse : (fun _ => false) ∈ A)
    (h0 : ∀ p i j, (fun x => A0 x p i j) ∈ A)
    (h1 : ∀ p i j, (fun x => A1 x p i j) ∈ A)
    (h2 : ∀ p i j, (fun x => A2 x p i j) ∈ A) :
    Build A (Set.range (bitsOf w (triangleCount A0 A1 A2)))
      (2^d * 32 * (128 * (w+1)^3) * 7^h) := by
  let K := 128 * (w+1)^3
  let F := trianglePrefixValue w A0 A1 A2
  let B : Set (Sig N) := ⋃ p, sevenZModSignals (F p)
  have hB : Build A B (2^d * (10 * K * 7^h)) :=
    finB (fun p => sevenZModSignals (F p)) _ (fun p => trianglePrefixB w A0 A1 A2 p hfalse
      (h0 p) (h1 p) (h2 p))
  have hSum : Build (A ∪ B) (sevenZModSignals (fun x => ∑ p, F p x)) (2^d * K) :=
    triangleFinSumB w F (Or.inl hfalse) (fun p _ hp => Or.inr (Set.mem_iUnion.mpr ⟨p, hp⟩))
  refine relaxB (seq2B hB hSum) le_rfl ?_ ?_
  · rintro _ ⟨o, rfl⟩
    refine Or.inr ⟨o, ?_⟩
    funext x
    change (∑ p, trianglePrefixValue w A0 A1 A2 p x).val.testBit o.val =
      (triangleCount A0 A1 A2 x).testBit o.val
    rw [triangleValue_eq, triangleNatCastBit w _ o]
  · have hh : 1 ≤ (7 : ℕ)^h := pow_pos (by decide : 0 < (7 : ℕ)) h
    have hK : K ≤ K * 7^h := by simpa using Nat.mul_le_mul_left K hh
    calc
      _ ≤ (2^d) * (10*K*7^h) + (2^d) * (K*7^h) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (2^d) hK) _
      _ = (2^d) * (11 * (K*7^h)) := by ring
      _ ≤ (2^d) * (32 * (K*7^h)) :=
        Nat.mul_le_mul_left (2^d) (Nat.mul_le_mul_right (K*7^h) (by decide))
      _ = _ := by change _ = 2^d * 32 * K * 7^h; ring

end TriangleCount

noncomputable section Assembly
variable {k m t r h d : ℕ}

private abbrev RawIn (k m t r : ℕ) := X (InputN k m t r)
private abbrev ConstraintRow (k m t : ℕ) := Fin t × (Option (Fin m) ⊕ Fin k)
private abbrev rowN (k m t : ℕ) := Fintype.card (ConstraintRow k m t)

private def rowLookup (k m t : ℕ) : Fin (rowN k m t) ≃ ConstraintRow k m t :=
  (Fintype.equivFin _).symm

private def periodBank (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (q : Fin 3) : Fin m → W k :=
  kernelBank (periodRows hk site col time own z q ∘ rowLookup k m t) (gg z)

private theorem periodBank_iff (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (q : Fin 3) (w : W k) :
    w ∈ wordSpan (periodBank hk site col time own z q) ↔
    w ∈ wordSpan (gg z) ∧ ∀ row, periodRows hk site col time own z q row w = 0 := by
  rw [periodBank, kernelBank_spec]
  constructor
  · rintro ⟨hg, he⟩
    exact ⟨hg, fun row => by
      obtain ⟨i,rfl⟩ := (rowLookup k m t).surjective row
      exact he i⟩
  · rintro ⟨hg, he⟩
    exact ⟨hg, fun i => he (rowLookup k m t i)⟩

private def dataAdmissible (h : ℕ) (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) : Prop :=
  ∃ dirs : (Fin 3 × Fin h) → W k,
    LinearIndependent F dirs ∧ (∀ s, dirs s ∈ (linGen (gg z)).range) ∧
    ∀ (j : Fin t) (s : Fin h),
      if (time j).val ≤ 1 then
        ∀ w ∈ Set.range (fun c => bg z + linGen (gg z) c),
          run hk (col j) (nm z (col j)) (ctAt z (col j)) (w + dirs (own j,s)) (traceOf time j) (site j) =
          run hk (col j) (nm z (col j)) (ctAt z (col j)) w (traceOf time j) (site j)
      else ∀ p ∈ scopeOf hk site col time j, dirs (own j,s) p = 0

private theorem dataAdmissible_iff (h : ℕ) (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) :
    dataAdmissible h hk site col time own z ↔
    ∃ dirs : (Fin 3 × Fin h) → W k,
      LinearIndependent F dirs ∧ ∀ s, dirs s ∈ wordSpan (periodBank hk site col time own z s.1) := by
  constructor
  · rintro ⟨dirs, hi, hg, hr⟩
    refine ⟨dirs, hi, ?_⟩
    rintro ⟨q,s⟩
    rw [periodBank_iff]
    have hs := hg (q,s)
    rw [linGen_range] at hs
    refine ⟨hs, (periodRows_spec hk site col time own z q _ hs).mpr ?_⟩
    intro j hj
    simpa only [hj] using hr j s
  · rintro ⟨dirs, hi, hr⟩
    refine ⟨dirs, hi, fun s => ?_, fun j s => ?_⟩
    · rw [linGen_range]
      exact ((periodBank_iff hk site col time own z s.1 _).mp (hr s)).1
    · have hh := (periodBank_iff hk site col time own z (own j) _).mp (hr (own j,s))
      exact (periodRows_spec hk site col time own z (own j) _ hh.1).mp hh.2 j rfl

private lemma rankOfBank_iff {n : ℕ} (B : Fin n → W k) :
    Module.finrank F (familySpan B) = n ↔ LinearIndependent F B := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Module.finrank F (familySpan B) = n ↔ Fintype.card (Fin n) = Module.finrank F (familySpan B)
  simp [eq_comm]

private theorem selected_rank_iff (h : ℕ) (bank : Fin 3 → Fin m → W k) :
    Module.finrank F (familySpan (selected h bank (3*h))) = 3*h ↔
    ∃ dirs : (Fin 3 × Fin h) → W k, LinearIndependent F dirs ∧ ∀ s, dirs s ∈ wordSpan (bank s.1) := by
  constructor
  · intro H
    let e : Fin 3 × Fin h ≃ Fin (3*h) := finProdFinEquiv
    exact ⟨selected h bank (3*h) ∘ e, ((rankOfBank_iff _).mp H).comp e e.injective,
      fun j => selected_period_mem h bank j.1 j.2⟩
  · rintro ⟨dirs, Hi, Hm⟩
    let e : (Σ i : Fin 3, Fin h) ≃ Fin 3 × Fin h := Equiv.sigmaEquivProd _ _
    have Hq : quotaBound (fun i => wordSpan (bank i)) ⊥ (fun _ => h) :=
      quotaBound_of_independent (dirs ∘ e) (Hi.comp e e.injective) (fun i => Hm (e i)) disjoint_bot_left
    exact (selected_rank_quota h bank Hq (3*h) le_rfl).1

private def dataTable (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (B : RawIn k m t r → Fin (3*h+d) → W k) (q : Fin 3) : TriangleTable (InputN k m t r) d h :=
  fun x p a b => (List.finRange t).all fun j => if own j = q then
    ZB (probe hk site col time (raw x) j (plusKey (raw x) (linGen (B x) (coeffAt (groupParam q p a b)))))
    else true

private theorem dataTable_spec (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (B : RawIn k m t r → Fin (3*h+d) → W k) (q : Fin 3) (x : RawIn k m t r) (p : Ix d) (a b : Ix h) :
    dataTable hk site col time own B q x p a b = true ↔ ∀ j, own j = q →
      probe hk site col time (raw x) j (plusKey (raw x) (linGen (B x) (coeffAt (groupParam q p a b)))) := by
  simp only [dataTable, List.all_eq_true, List.mem_finRange, true_implies]
  apply forall_congr' fun j => ?_
  by_cases hh : own j = q <;> simp [hh, ZB]

private theorem dataTable_count (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (B : RawIn k m t r → Fin (3*h+d) → W k) (x : RawIn k m t r)
    (hb : LinearIndependent F (B x)) (hs : familySpan (B x) = wordSpan (gg (raw x)))
    (hp : ∀ i j, B x ((periodIdx i j).castAdd d) ∈ wordSpan (periodBank hk site col time own (raw x) i)) :
    triangleCount (dataTable hk site col time own B 0) (dataTable hk site col time own B 1)
      (dataTable hk site col time own B 2) x = answer hk site col time (raw x) := by
  classical
  let z := raw (k:=k) (m:=m) (t:=t) (r:=r) x
  let key (p : TriParam d h) := plusKey z (linGen (B x) (coeffAt p))
  let yes (p : TriParam d h) : Prop :=
    dataTable hk site col time own B 0 x p.1 p.2.2.1 p.2.2.2 = true ∧
      dataTable hk site col time own B 1 x p.1 p.2.2.2 p.2.1 = true ∧
      dataTable hk site col time own B 2 x p.1 p.2.1 p.2.2.1 = true
  have hmatch (p : TriParam d h) : yes p ↔ ∀ j, probe hk site col time z j (key p) := by
    have H (q : Fin 3) (j : Fin t) (hq : own j = q) :
        probe hk site col time z j (plusKey z (linGen (B x) (coeffAt (omitParam q p)))) ↔
          probe hk site col time z j (key p) := by
      rw [← hq]
      exact table_agrees hk site col time own z (B x) (fun q => wordSpan (periodBank hk site col time own z q))
        hp hs (fun q w => (periodBank_iff hk site col time own z q w).mp) p j
    simp only [yes, dataTable_spec]
    constructor
    · rintro ⟨H0,H1,H2⟩ j
      rcases Fin.eq_zero_or_eq_succ (own j) with h0 | ⟨i,hi⟩
      · exact (H 0 j h0).mp (H0 j h0)
      · fin_cases i
        · exact (H 1 j hi).mp (H1 j hi)
        · exact (H 2 j hi).mp (H2 j hi)
    · intro Hkey
      exact ⟨fun j hj => (H 0 j hj).mpr (Hkey j), fun j hj => (H 1 j hj).mpr (Hkey j),
        fun j hj => (H 2 j hj).mpr (Hkey j)⟩
  let goodKey (w : W k) : Prop := w ∈ Set.range (fun c => bg z + linGen (gg z) c) ∧
    ∀ j, probe hk site col time z j w
  have hrange : Set.range key = Set.range (fun c => bg z + linGen (gg z) c) := by
    have hv : Set.range (linGen (B x)) = Set.range (linGen (gg z)) := by
      change ((linGen (B x)).range : Set (W k)) = ((linGen (gg z)).range : Set (W k))
      rw [linGen_range, linGen_range]
      exact congrArg SetLike.coe hs
    have h1 : Set.range key = (fun y => bg z + y) '' Set.range (linGen (B x)) := by
      ext w
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨_, ⟨coeffAt p,rfl⟩, rfl⟩
      · rintro ⟨u,⟨c,rfl⟩,rfl⟩
        obtain ⟨p,rfl⟩ := coeffAt_bijective.surjective c
        exact ⟨p,rfl⟩
    rw [h1,hv, ← Set.range_comp]
    rfl
  let f : Subtype yes → Subtype goodKey := fun p => ⟨key p, hrange ▸ Set.mem_range_self (p : TriParam d h), (hmatch p).mp p.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      apply Subtype.ext
      apply coeffAt_bijective.injective
      apply linearBasis_inj (B x) hb
      have hv : bg z + linGen (B x) (coeffAt p) = bg z + linGen (B x) (coeffAt q) := congrArg Subtype.val he
      exact add_left_cancel hv
    · intro w
      obtain ⟨p,hp⟩ : w.val ∈ Set.range key := hrange.symm ▸ w.2.1
      exact ⟨⟨p,(hmatch p).mpr (hp ▸ w.2.2)⟩, Subtype.ext hp⟩
  exact Nat.card_congr (Equiv.ofBijective f hf)

end Assembly

noncomputable section BuildAssembly
variable {k m t r h d : ℕ}

private def periodCost (k m t : ℕ) :=
  3 * (m * (rowN k m t * (64*(m+3))) + (elimCost m (rowN k m t) k + m*(k*4)))

private theorem periodBankBuild (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3) (A : Set (Sig (InputN k m t r)))
    (hA : startSet (InputN k m t r) ⊆ A) :
    Build A (⋃ q : Fin 3, bankS (fun x => periodBank hk site col time own (raw x) q)) (periodCost k m t) := by
  unfold periodCost
  refine finB _ _ fun q => ?_
  let rows (x : RawIn k m t r) := periodRows hk site col time own (raw x) q ∘ rowLookup k m t
  let gen (x : RawIn k m t r) := gg (raw x)
  let M : Fin m → Fin (rowN k m t) → Sig (InputN k m t r) := fun i j x => z2b (rows x j (gen x i))
  let D : Set (Sig (InputN k m t r)) := {f | ∃ i j, M i j = f}
  have H : Build A D (m * (rowN k m t * (64*(m+3)))) := by
    refine fin2SigB M _ (fun i j => ?_)
    exact periodRowsB hk site col time own A hA q (rowLookup k m t j) i
  exact seq2B H (kernelBankB (A ∪ D) (Or.inl (hA (constants0 false))) rows gen
    (fun i j => Or.inr ⟨i,j,rfl⟩) (fun i j => Or.inl (hA (field0 (sGen i j)))))

private def cellCost (k t r n : ℕ) := genCost k n + (t * probeCost k r + t)

private theorem dataCellB (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (B : RawIn k m t r → Fin (3*h+d) → W k) (A : Set (Sig (InputN k m t r)))
    (hA : startSet (InputN k m t r) ⊆ A) (hB : bankS B ⊆ A)
    (q : Fin 3) (p : Ix d) (a b : Ix h) :
    Single A (fun x => dataTable hk site col time own B q x p a b) (cellCost k t r (3*h+d)) := by
  let z := coeffAt (groupParam q p a b)
  let v (x : RawIn k m t r) := linGen (B x) z
  have Hv : Build A (wordS v) (genCost k (3*h+d)) :=
    produceB A (hA (constants0 false)) B (fun _ => z)
      (fun i j => hB (bankS_mem i j)) (fun i => hA (constants0 (z2b (z i))))
  let A' := A ∪ wordS v
  let f (j : Fin t) (x : RawIn k m t r) : Bool := if own j = q then
    ZB (probe hk site col time (raw x) j (plusKey (raw x) (v x))) else true
  have Hf (j : Fin t) : Single A' (f j) (probeCost k r) := by
    by_cases hj : own j = q
    · simpa [f, hj] using compileProbe hk site col time A' (hA.trans Set.subset_union_left) v
        leading j
    · simpa only [f, if_neg hj] using widen (given (Or.inl (hA (constants0 true)))) (Nat.zero_le (probeCost k r))
  have Hf' := finSigB f _ Hf
  exact seq2B Hv (seq2B Hf' (bankAllB f (fun i => Or.inr ⟨i,rfl⟩) (Or.inl (Or.inl (hA (constants0 true))))))

private def tableCost (k t r d h n : ℕ) := 3*(2^d*((2^h)*(2^h*cellCost k t r n)))

private def tableS (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (B : RawIn k m t r → Fin (3*h+d) → W k) : Set (Sig (InputN k m t r)) :=
  ⋃ q : Fin 3, ⋃ p : Ix d, ⋃ a : Ix h, Set.range fun b : Ix h => fun x => dataTable hk site col time own B q x p a b

private theorem dataTableB (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3)
    (B : RawIn k m t r → Fin (3*h+d) → W k) (A : Set (Sig (InputN k m t r)))
    (hA : startSet (InputN k m t r) ⊆ A) (hB : bankS B ⊆ A) :
    Build A (tableS hk site col time own B) (tableCost k t r d h (3*h+d)) := by
  unfold tableS tableCost
  refine finB _ _ fun q => finB _ _ fun p => finB _ _ fun a => finSigB _ _ fun b => ?_
  exact dataCellB hk site col time own B A hA hB q p a b

private def flagSig (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3) (g h : ℕ) : Sig (InputN k m t r) := fun x =>
  let z := raw (k := k) (m := m) (t := t) (r := r) x
  let bank := periodBank hk site col time own z
  ZB (Module.finrank F (wordSpan (gg z)) = g) &&
    ZB (Module.finrank F (familySpan (selected h bank (3*h))) = 3*h)

private def flagCost (m k h : ℕ) := rankCost m k + rankCost (3*h) k + 1

private theorem flagSigB (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3) (g h : ℕ)
    (A : Set (Sig (InputN k m t r))) (hA : startSet (InputN k m t r) ⊆ A)
    (hs : bankS (fun x => selected h (periodBank hk site col time own (raw x)) (3*h)) ⊆ A) :
    Single A (flagSig (m := m) hk site col time own g h) (flagCost m k h) := by
  have c (b : Bool) := hA (constants0 b)
  have H := finRankEqB A c (fun x => gg (raw x)) (fun i j => hA (field0 (sGen i j))) g
  have T := finRankEqB A c (fun x => selected h (periodBank hk site col time own (raw x)) (3*h))
    (fun i j => hs (bankS_mem i j)) (3*h)
  exact bothB H T

private theorem flagSig_spec (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3) (g h : ℕ)
    (x : RawIn k m t r) : flagSig hk site col time own g h x = true ↔
    Matrix.rank (gg (raw x) : Matrix (Fin m) (Fin k) F) = g ∧ dataAdmissible h hk site col time own (raw x) := by
  have he : Matrix.rank (gg (raw x) : Matrix (Fin m) (Fin k) F) = Module.finrank F (wordSpan (gg (raw x))) := by
    exact Matrix.rank_eq_finrank_span_row (Matrix.of (gg (raw x)))
  rw [he, dataAdmissible_iff]
  simp only [flagSig, Bool.and_eq_true, ZB, decide_eq_true_eq, selected_rank_iff]

private def countCost (k h d : ℕ) : ℕ := 2^d * 32 * (128*(k+2)^3) * 7^h

private theorem solveRaw (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (own : Fin t → Fin 3) (g h d p bound : ℕ)
    (hd : 3*h+d = g)
    (hq : ∀ i < 3*h, quotaPickCost i m k ≤ p)
    (hg : ∀ i < d, growPickCost (3*h+i) m k ≤ p)
    (hc : 2 + (periodCost k m t + (3*h*p +
      (d*p + (flagCost m k h + (tableCost k t r d h (3*h+d) + countCost k h d))))) ≤ bound) :
    ∃ (C : Circuit) (flag : Fin (InputN k m t r+C.size)) (out : Fin (k+1) → Fin (InputN k m t r+C.size)),
      FanInTwo C ∧ ReadsBack (InputN k m t r) C ∧ C.size ≤ bound ∧
      ∀ x : RawIn k m t r,
        ((C.wires (List.ofFn x)).getD flag.val false = true ↔
          Matrix.rank (gg (raw x) : Matrix (Fin m) (Fin k) F) = g ∧ dataAdmissible h hk site col time own (raw x)) ∧
        ((C.wires (List.ofFn x)).getD flag.val false = true → ∀ o : Fin (k+1),
          (C.wires (List.ofFn x)).getD (out o).val false = (answer hk site col time (raw x)).testBit o.val) := by
  let N := InputN k m t r
  let g0 (x : X N) := gg (raw x)
  let b0 (x : X N) := periodBank hk site col time own (raw x)
  let s0 (x : X N) := selected h (b0 x) (3*h)
  let B (x : X N) := extendRows (g0 x) (s0 x) d
  let A0 := startSet N
  let A1 := A0 ∪ ⋃ q : Fin 3, bankS (fun x => b0 x q)
  let A2 := A1 ∪ bankS s0
  let A3 := A2 ∪ bankS B
  let f := flagSig (m := m) hk site col time own g h
  let A4 := A3 ∪ {f}
  let A5 := A4 ∪ tableS hk site col time own B
  have hA1 : A0 ⊆ A1 := Set.subset_union_left
  have hA2 : A0 ⊆ A2 := hA1.trans Set.subset_union_left
  have hA3 : A0 ⊆ A3 := hA2.trans Set.subset_union_left
  have hA4 : A0 ⊆ A4 := hA3.trans Set.subset_union_left
  have hA5 : A0 ⊆ A5 := hA4.trans Set.subset_union_left
  have Hb := periodBankBuild hk site col time own A0 le_rfl
  have Hs := selectedB A1 (fun b => hA1 (constants0 b)) h b0
    (fun i j p => Or.inr (Set.mem_iUnion.mpr ⟨i, bankS_mem j p⟩)) (3*h) p hq
  have HB := extendRowsB A2 (fun b => hA2 (constants0 b)) s0 g0 Set.subset_union_right
    (fun i j => hA2 (field0 (sGen i j))) d p hg
  have HF := flagSigB hk site col time own g h A3 hA3 (Set.subset_union_right.trans Set.subset_union_left)
  have HT := dataTableB hk site col time own B A4 hA4
    (Set.subset_union_right.trans Set.subset_union_left)
  have hv (q : Fin 3) (p : Ix d) (a b : Ix h) :
      (fun x => dataTable hk site col time own B q x p a b) ∈ A5 :=
    Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨a, ⟨b,rfl⟩⟩⟩⟩)
  let T := triangleCount (dataTable hk site col time own B 0) (dataTable hk site col time own B 1)
    (dataTable hk site col time own B 2)
  have Ht := triangleCountB (A := A5) (k+1) (dataTable hk site col time own B 0)
    (dataTable hk site col time own B 1) (dataTable hk site col time own B 2)
    (hA5 (constants0 false)) (hv 0) (hv 1) (hv 2)
  let read (o : Fin (k+2)) : Sig N := Fin.lastCases f (bitsOf (k+1) T) o
  have Hft := seqB HF (seq2B HT Ht)
  have Hout : Build A0 (Set.range read)
      (periodCost k m t + (3*h*p + (d*p + (flagCost m k h +
        (tableCost k t r d h (3*h+d) + countCost k h d))))) := by
    refine seq2B Hb (seq2B Hs (seq2B HB (relaxB Hft le_rfl ?_ le_rfl)))
    rintro _ ⟨o,rfl⟩
    induction o using Fin.lastCases with
    | last =>
        refine Or.inr (Or.inl (Set.mem_singleton_iff.mpr ?_))
        exact Fin.lastCases_last
    | cast i =>
        refine Or.inr (Or.inr (Set.mem_range.mpr ⟨i, ?_⟩))
        change bitsOf (k+1) T i =
          Fin.lastCases (motive := fun _ => Sig N) f (bitsOf (k+1) T) i.castSucc
        rw [Fin.lastCases_castSucc]
  have Hc := unionB (constB (A := wires0 N) false) (constB (A := wires0 N) true)
  obtain ⟨s, hsize, hcircuit⟩ := (seq2B Hc Hout).run (startSched N) le_rfl
  obtain ⟨C, outs, hfi, hrb, hcs, hval⟩ := finishFinBits hcircuit read (fun o => Or.inr ⟨o, rfl⟩)
  refine ⟨C, outs (Fin.last (k+1)), (fun i => outs i.castSucc), hfi, hrb, ?_, ?_⟩
  · rw [hcs, Nat.zero_add]
    exact hsize.trans hc
  · intro x
    have hf : (C.wires (List.ofFn x)).getD (outs (Fin.last (k+1))).val false = f x := by
      simpa [read] using hval (Fin.last (k+1)) x
    refine ⟨by rw [hf]; exact flagSig_spec hk site col time own g h x, ?_⟩
    rw [hf]
    intro Hx o
    have Hx' := Hx
    simp only [f, flagSig, Bool.and_eq_true, ZB, decide_eq_true_eq] at Hx'
    obtain ⟨hgx, hsx⟩ := Hx'
    have hgx' : 3*h+d = Module.finrank F (wordSpan (g0 x)) := hd.trans hgx.symm
    have hs0 : familySpan (s0 x) ≤ wordSpan (g0 x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨⟨q,a⟩,rfl⟩ := finProdFinEquiv.surjective i
      exact ((periodBank_iff hk site col time own (raw x) q _).mp (selected_period_mem h (b0 x) q a)).1
    have Hrank := extendRows_rank (g0 x) (s0 x) hsx d hgx'.le
    have Hspan : familySpan (B x) = wordSpan (g0 x) :=
      Submodule.eq_of_le_of_finrank_le (extendRows_sub (g0 x) (s0 x) hs0 d) (by rw [Hrank]; exact hgx'.symm.le)
    have HP (q : Fin 3) (a : Fin h) : B x ((periodIdx q a).castAdd d) ∈ wordSpan (b0 x q) := by
      change extendRows (g0 x) (s0 x) d ((periodIdx q a).castAdd d) ∈ wordSpan (b0 x q)
      rw [extendRows_original]
      exact selected_period_mem h (b0 x) q a
    have HTv := dataTable_count hk site col time own B x ((rankOfBank_iff _).mp Hrank) Hspan HP
    have he := hval o.castSucc x
    simpa [read, bitsOf, T, HTv] using he

end BuildAssembly

section PostedBudget

private lemma powMonoOne {s a b : ℕ} (hs : 1 ≤ s) (he : a ≤ b) : s^a ≤ s^b :=
  Nat.pow_le_pow_right (by omega) he

private lemma rankCost_bound {s R C : ℕ} (hs : 1 ≤ s) (hR : R ≤ 5*s) (hC : C ≤ s) :
    rankCost R C ≤ 256*s^3 := by
  have ha : R+4 ≤ 9*s := by omega
  have hb : 1+C*10 ≤ 11*s := by omega
  have hc : R+1 ≤ 6*s := by omega
  unfold rankCost elimCost
  simp only [Nat.add_zero]
  calc
    _ ≤ s * ((5*s)*(9*s) + s*(2*(5*s)) + (5*s)*(11*s)) + (5*s)*((6*s)*4) := by gcongr
    _ = 110*s^3 + 120*s^2 := by ring
    _ ≤ 110*s^3 + 120*s^3 := Nat.add_le_add_left
      (Nat.mul_le_mul_left 120 (powMonoOne hs (show 2 ≤ 3 by decide))) _
    _ ≤ 256*s^3 := by omega

private lemma chooseCosts_bound {s n m k : ℕ} (hs : 1 ≤ s) (hn : n ≤ s) (hm : m ≤ s) (hk : k ≤ s) :
    quotaPickCost n m k ≤ 2^16*s^4 ∧ growPickCost n m k ≤ 2^16*s^4 := by
  have hh := rankCost_bound hs (show n+3*m ≤ 5*s by omega) hk
  have hh' := rankCost_bound hs (show n+3*m+1 ≤ 5*s by omega) hk
  have hh'' := rankCost_bound hs (show n+1 ≤ 5*s by omega) hk
  have hs3 : 1 ≤ s^3 := powMonoOne hs (show 0 ≤ 3 by decide)
  have hQ : quotaEntryCost n m k ≤ 515*s^3 := by unfold quotaEntryCost; omega
  have hC : 8 * quotaEntryCost n m k + 8 ≤ 4128*s^3 := by omega
  have hg : rankCost (n+1) k + 1 ≤ 257*s^3 := by omega
  have hm' : m+2 ≤ 3*s := by omega
  have hgen : genCost k m ≤ 5*s^2 := by
    unfold genCost
    calc
      _ ≤ s*(s+s*4) := by gcongr
      _ = _ := by ring
  have h2 : s^2 ≤ s^4 := powMonoOne hs (by decide)
  constructor
  · unfold quotaPickCost
    calc
      _ ≤ s*(4128*s^3) + (s*(3*s) + 5*s^2) := by gcongr
      _ = 4128*s^4 + 8*s^2 := by ring
      _ ≤ (2:ℕ)^16*s^4 := by norm_num; omega
  · unfold growPickCost
    calc
      _ ≤ s*(257*s^3) + (s*(3*s) + 5*s^2) := by gcongr
      _ = 257*s^4 + 8*s^2 := by ring
      _ ≤ (2:ℕ)^16*s^4 := by norm_num; omega

private lemma periodCost_bound {s k m t : ℕ} (hs : 1 ≤ s) (hk : k ≤ s) (hm : m+3 ≤ s) (ht : t ≤ s)
    (hkm : m+k+1 ≤ s) : periodCost k m t ≤ 1024*s^5 := by
  have hm0 : m ≤ s := by omega
  have hn : rowN k m t ≤ s^2 := by
    change Fintype.card (ConstraintRow k m t) ≤ s^2
    simp only [ConstraintRow, Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    calc
      _ ≤ s*s := by gcongr <;> omega
      _ = s^2 := by ring
  have hs2 : s ≤ s^2 := by simpa using powMonoOne hs (show 1 ≤ 2 by decide)
  have hs3 : s^2 ≤ s^3 := powMonoOne hs (by decide)
  have h1 : 1 ≤ s^2 := le_trans hs hs2
  have hac : rowN k m t + k ≤ 2*s^2 := by omega
  have hbc : 1 + (rowN k m t + k)*10 ≤ 21*s^2 := by omega
  have hmc : m+4 ≤ 5*s := by omega
  have hcost : elimCost m (rowN k m t) k ≤ 30*s^5 := by
    unfold elimCost
    calc
      _ ≤ s^2 * (s*(5*s) + (2*s^2)*(2*s) + s*(21*s^2)) := by gcongr
      _ = 5*s^4 + 25*s^5 := by ring
      _ ≤ 30*s^5 := by have := powMonoOne hs (show 4 ≤ 5 by decide); omega
  have h2 : s^2 ≤ s^5 := powMonoOne hs (by decide)
  have h4 : s^4 ≤ s^5 := powMonoOne hs (by decide)
  unfold periodCost
  calc
    _ ≤ 3*(s*(s^2*(64*s)) + (30*s^5 + s*(s*4))) := by gcongr
    _ = 192*s^4 + 90*s^5 + 12*s^2 := by ring
    _ ≤ 1024*s^5 := by omega

private lemma cellCost_bound {s k t r n : ℕ} (hs : 1 ≤ s) (hk : k ≤ s) (ht : t ≤ s) (hr : r ≤ s) (hn : n ≤ s) :
    cellCost k t r n ≤ 80*s^3 := by
  have hs2 : s ≤ s^2 := by simpa using powMonoOne hs (show 1 ≤ 2 by decide)
  have hs3 : s^2 ≤ s^3 := powMonoOne hs (by decide)
  have hc : probeCost k r ≤ 73*s^2 := by
    unfold probeCost
    calc
      _ ≤ s*4 + ((s*4+s*(s*60))+5) := by gcongr
      _ = 8*s + 60*s^2 + 5 := by ring
      _ ≤ 73*s^2 := by omega
  unfold cellCost genCost
  calc
    _ ≤ s*(s+s*4) + (s*(73*s^2) + s) := by gcongr
    _ = 5*s^2 + 73*s^3 + s := by ring
    _ ≤ 80*s^3 := by omega

set_option maxHeartbeats 1000000 in
private theorem posted_budget (k m t r g h d : ℕ) (hd : 3*h+d = g) (hg : g ≤ k) :
    let s := k+m+t+r+3
    let p := 2^16*s^4
    (∀ i < 3*h, quotaPickCost i m k ≤ p) ∧
    (∀ i < d, growPickCost (3*h+i) m k ≤ p) ∧
    2 + (periodCost k m t + (3*h*p +
      (d*p + (flagCost m k h + (tableCost k t r d h (3*h+d) + countCost k h d))))) ≤
      2^44*s^12*2^d*7^h := by
  intro s p
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hk : k ≤ s := by dsimp [s]; omega
  have hm : m ≤ s := by dsimp [s]; omega
  have ht : t ≤ s := by dsimp [s]; omega
  have hr : r ≤ s := by dsimp [s]; omega
  have hn : 3*h+d ≤ s := by omega
  refine ⟨fun i hi => (chooseCosts_bound hs (show i ≤ s by omega) hm hk).1,
    fun i hi => (chooseCosts_bound hs (show 3*h+i ≤ s by omega) hm hk).2, ?_⟩
  have hb : periodCost k m t ≤ 1024*s^5 := periodCost_bound hs hk (by dsimp [s]; omega) ht (by dsimp [s]; omega)
  have hstep : (3*h+d)*p ≤ 65536*s^5 := by
    calc
      _ ≤ s*p := Nat.mul_le_mul_right _ hn
      _ = _ := by dsimp [p]; ring
  have hf1 := rankCost_bound hs (show m ≤ 5*s by omega) hk
  have hf2 := rankCost_bound hs (show 3*h ≤ 5*s by omega) hk
  have h3 : 1 ≤ s^3 := powMonoOne hs (show 0 ≤ 3 by decide)
  have hf : flagCost m k h ≤ 513*s^3 := by unfold flagCost; omega
  let E := 2^d * 7^h
  have hE : 1 ≤ E := Nat.succ_le_of_lt (by dsimp [E]; positivity)
  have h4 : (2:ℕ)^h * 2^h ≤ 7^h := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) h
  have hT : tableCost k t r d h (3*h+d) ≤ 240*s^3*E := by
    have hcell := cellCost_bound hs hk ht hr hn
    unfold tableCost
    calc
      _ = 3 * cellCost k t r (3*h+d) * (2^d * ((2^h)*(2^h))) := by ring
      _ ≤ 3 * (80*s^3) * E := by dsimp [E]; gcongr
      _ = _ := by ring
  have hCT : countCost k h d ≤ 4096*s^3*E := by
    have hk2 : k+2 ≤ s := by dsimp [s]; omega
    unfold countCost
    calc
      _ ≤ 2^d * 32 * (128*s^3) * 7^h := by gcongr
      _ = _ := by dsimp [E]; ring
  have h35 : s^3 ≤ s^5 := powMonoOne hs (by decide)
  have h1 : 1 ≤ s^5 := h3.trans h35
  calc
    _ = 2 + periodCost k m t + (3*h+d)*p + flagCost m k h + tableCost k t r d h (3*h+d) + countCost k h d := by ring
    _ ≤ 2 + 1024*s^5 + 65536*s^5 + 513*s^3 + 240*s^3*E + 4096*s^3*E := by gcongr
    _ ≤ 70000*s^5 + 5000*s^3*E := by
      rw [Nat.mul_assoc 240, Nat.mul_assoc 4096, Nat.mul_assoc 5000]
      omega
    _ ≤ 70000*s^5*E + 5000*s^5*E := by
      apply Nat.add_le_add
      · simpa using Nat.mul_le_mul_left (70000*s^5) hE
      · gcongr
    _ = 75000*s^5*E := by ring
    _ ≤ 2^44*s^12*E := by
      have h512 : s^5 ≤ s^12 := powMonoOne hs (by decide)
      exact Nat.mul_le_mul_right E (Nat.mul_le_mul (by decide) h512)
    _ = _ := (Nat.mul_assoc (2^44*s^12) (2^d) (7^h)).symm

end PostedBudget

end PEqualNP.Outside.L_meta_115553

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_meta_115553 : ∀ (k m t r g h : ℕ) (hk : 0 < k), 3*h ≤ g → g ≤ min k m →
  let W := Fin k → ZMod 2
  let ix := fun index : ℕ => (⟨index % k, Nat.mod_lt _ hk⟩ : Fin k)
  let shift := fun (inputPos : Fin k) (s : ℕ) => ix (inputPos.val+k-s % k)
  let rot := fun (s : ℕ) (word : W) (pos : Fin k) => word (shift pos s)
  ∀ (site : Fin t → Fin k)
    (column : Fin t → Bool) (time : Fin t → Fin (r+1)) (owner : Fin t → Fin 3),
    let delay := fun (b : Bool) => if b then 2 else 1
    let start := fun (b : Bool) => if b then 3 else 1
    let feed := fun (b : Bool) (i : ℕ) => if b then 3*(i+1)+1 else 2*i
    let deps := fun (b : Bool) (i : Fin r) (old : Fin k → Finset (Fin k)) =>
      let mix := fun mid : Fin k =>
        old mid ∪ old (ix (mid.val+delay b)) ∪ old (shift mid (delay b))
      fun dest : Fin k =>
        insert (shift dest (feed b i.val)) (mix dest ∪ mix (ix (dest.val+1)) ∪ mix (ix (dest.val+2)))
    let scope : Fin t → Finset (Fin k) := fun obs : Fin t =>
      (((List.finRange r).take (time obs).val).foldl
        (fun prior tick => deps (column obs) tick prior)
        (fun rawSite : Fin k => {shift rawSite (start (column obs))})) (site obs)
    let inputs := (m+3+2*r)*k+t
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (flag : Fin (inputs+C.size))
        (out : Fin (k+1) → Fin (inputs+C.size)),
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ 2^44 * (k+m+t+r+3)^12 * 2^(g-3*h) * 7^h ∧
      ∀ (base : W) (gen : Fin m → W) (u v : W) (cr cc : Fin r → W)
        (target : Fin t → ZMod 2),
        let delta := fun coeff : Fin m → ZMod 2 => ∑ gi : Fin m, coeff gi • gen gi
        let key := fun params : Fin m → ZMod 2 => base + delta params
        let M : Matrix (Fin m) (Fin k) (ZMod 2) := gen
        let run := fun (b : Bool) (w : W) (n : ℕ) =>
          ((List.finRange r).take n).foldl (fun z tick =>
            let mix := fun midPos : Fin k =>
              z midPos + z (ix (midPos.val+delay b)) + z (shift midPos (delay b))
            fun j : Fin k =>
              mix j + (1+mix (ix (j.val+1)))*mix (ix (j.val+2)) +
              rot (feed b tick.val) w j + (if b then cc tick else cr tick) j)
            (rot (start b) w + (if b then v else u))
        let pack := fun inputWord : W => List.ofFn (fun bit : Fin k => decide (inputWord bit ≠ 0))
        let bits := pack base ++ (List.ofFn (fun gi => pack (gen gi))).flatten ++
          pack u ++ pack v ++ (List.ofFn (fun ri => pack (cr ri))).flatten ++
          (List.ofFn (fun ci => pack (cc ci))).flatten ++ List.ofFn (fun obsIdx => decide (target obsIdx ≠ 0))
        let probe := fun (word : W) (obsIdx : Fin t) =>
          run (column obsIdx) word (time obsIdx).val (site obsIdx)
        let admissible := ∃ dirs : (Fin 3 × Fin h) → W,
          LinearIndependent (ZMod 2) dirs ∧ (∀ s, dirs s ∈ Set.range delta) ∧
          ∀ (j : Fin t) (s : Fin h),
            if (time j).val ≤ 1 then
              ∀ w ∈ Set.range key, probe (w+dirs (owner j,s)) j = probe w j
            else ∀ pos ∈ scope j, dirs (owner j,s) pos = 0
        let wire := fun address : Fin (inputs+C.size) => (C.wires bits).getD address.val false
        (wire flag = true ↔ M.rank = g ∧ admissible) ∧
        (wire flag = true →
          let count := Nat.card {w : W // w ∈ Set.range key ∧ ∀ j, probe w j = target j}
          ∀ o : Fin (k+1), wire (out o) = count.testBit o.val) := by
  intro k m t r g h hk low high
  dsimp only
  intro site column time owner
  let d := g-3*h
  let s := k+m+t+r+3
  let p := 2^16*s^4
  have hd : 3*h+d = g := by dsimp [d]; omega
  have hg : g ≤ k := high.trans (min_le_left _ _)
  obtain ⟨hquota, hgrow, hbudget⟩ := PEqualNP.Outside.L_meta_115553.posted_budget k m t r g h d hd hg
  obtain ⟨C, flag, out, hf, hr, hc, hval⟩ := PEqualNP.Outside.L_meta_115553.solveRaw (m := m)
    hk site column time owner g h d p _ hd hquota hgrow hbudget
  refine ⟨C, flag, out, hf, hr, hc, ?_⟩
  intro base gen u v cr cc target
  let z := PEqualNP.Outside.L_meta_115553.assignment base gen (fun b => if b then v else u)
    (fun b i => if b then cc i else cr i) target
  have H := hval (PEqualNP.Outside.L_meta_115553.vec z)
  rw [PEqualNP.Outside.L_meta_115553.raw_vec] at H
  rw [PEqualNP.Outside.L_meta_115553.vec_spec base gen (fun b => if b then v else u)
    (fun b i => if b then cc i else cr i) target] at H
  exact H
