import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1964

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

abbrev Sig (N : Nat) := (Fin N → Bool) → Bool

def Scheduled (N k : Nat) (S : Set (Sig N)) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack N ⟨gs, 0⟩ ∧ Monotone2 ⟨gs, 0⟩ ∧
    ∀ f ∈ S, ∃ i : Nat, i < N + k ∧
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = f x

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

def inputSig (N : Nat) (i : Fin N) : Sig N := fun x => x i

theorem start (N : Nat) : Scheduled N 0 (Set.range (inputSig N)) := by
  refine ⟨[], rfl, ?_, ?_, ?_⟩
  · simp [ReadsBack]
  · simp [Monotone2]
  · intro a ha
    obtain ⟨i, rfl⟩ := Set.mem_range.mp ha
    refine ⟨i.val, by simp, fun x => ?_⟩
    change (List.ofFn x).getD i.val false = x i
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem restrict {N k : Nat} {S T : Set (Sig N)}
    (h : Scheduled N k S) (hsub : T ⊆ S) : Scheduled N k T := by
  obtain ⟨gs, hs, hr, hf, hw⟩ := h
  exact ⟨gs, hs, hr, hf, fun a ha => hw a (hsub ha)⟩

theorem realizeDeps {N k : Nat} {S : Set (Sig N)} {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : Nat, i < N + k ∧
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = a x)
    (deps : List (Sig N)) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List Nat, is.length = deps.length ∧ (∀ i ∈ is, i < N + k) ∧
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

theorem push {N k : Nat} {S : Set (Sig N)}
    (h : Scheduled N k S) (op : GateOp) (deps : List (Sig N)) (out : Sig N)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ x, out x = op.eval (deps.map fun a => a x)) :
    Scheduled N (k + 1) (insert out S) := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (x : Fin N → Bool) :
      ((Circuit.mk gs 0).wires (List.ofFn x)).length = N + k := by
    rw [wireLength]
    simpa using congrArg (N + ·) hgs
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
    · have heq : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    change g' ∈ gs ++ [g] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · have heq : g' = g := List.mem_singleton.mp hg'
      subst g'
      refine ⟨hop, ?_⟩
      change is.length ≤ 2
      simpa only [his] using hlen
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨N + k, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append_right _ _ _ _ (by simp [hlength x])]
      simp [hlength x]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append _ _ _ _ (by simpa [hlength x] using hi), hval' x]

variable {N : Nat}

def BuildN (A B : Set (Sig N)) (b : Nat) : Prop :=
  ∀ m S, Scheduled N m S → A ⊆ S → ∃ c ≤ b, Scheduled N (m + c) (S ∪ B)

theorem idle {A B : Set (Sig N)} (h : B ⊆ A) : BuildN A B 0 := by
  intro m S HS hA
  refine ⟨0, Nat.le_refl _, ?_⟩
  simpa [Set.union_eq_left.mpr (h.trans hA)] using HS

theorem relax {A B C D : Set (Sig N)} {b d : Nat}
    (H : BuildN A B b) (hA : A ⊆ C) (hB : D ⊆ B) (h : b ≤ d) : BuildN C D d := by
  intro m S HS hC
  obtain ⟨c, hc, HS'⟩ := H _ _ HS (hA.trans hC)
  exact ⟨c, hc.trans h, restrict HS' (Set.union_subset_union le_rfl hB)⟩

theorem seq {A B C : Set (Sig N)} {b c : Nat}
    (H : BuildN A B b) (J : BuildN (A ∪ B) C c) : BuildN A (B ∪ C) (b + c) := by
  intro m S HS hA
  obtain ⟨d, hd, K⟩ := H _ _ HS hA
  obtain ⟨e, he, K'⟩ := J _ _ K (Set.union_subset_union hA le_rfl)
  exact ⟨d + e, Nat.add_le_add hd he, by simpa [Nat.add_assoc, Set.union_assoc] using K'⟩

theorem one {A : Set (Sig N)} (op : GateOp) (deps : List (Sig N))
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (hlen : deps.length ≤ 2)
    (hd : ∀ g ∈ deps, g ∈ A) (f : Sig N)
    (hv : ∀ x, f x = op.eval (deps.map fun g => g x)) :
    BuildN A {f} 1 := by
  intro m S HS hA
  refine ⟨1, le_rfl, ?_⟩
  have h := push HS op deps f hop hlen (fun g hg => hA (hd g hg)) hv
  rw [Set.insert_eq] at h
  exact restrict h (by intro g hg; exact hg.elim Or.inr Or.inl)

def ban (f g : Sig N) : Sig N := fun x => f x && g x
def bor (f g : Sig N) : Sig N := fun x => f x || g x

theorem andG {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    BuildN A {ban f g} 1 :=
  one .and [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (ban f g)
    (by simp [GateOp.eval, ban])

theorem orG {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    BuildN A {bor f g} 1 :=
  one .or [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (bor f g)
    (by simp [GateOp.eval, bor])

theorem constG {A : Set (Sig N)} (b : Bool) : BuildN A {fun _ => b} 1 := by
  cases b
  · exact one .or [] (by simp) (by simp) (by simp) (fun _ => false) (by intro; rfl)
  · exact one .and [] (by simp) (by simp) (by simp) (fun _ => true) (by intro; rfl)

theorem listBuild {α : Type*} {A : Set (Sig N)} (xs : List α)
    (F : α → Sig N) (c : Nat) (H : ∀ a ∈ xs, BuildN A {F a} c) :
    BuildN A {f | ∃ a ∈ xs, f = F a} (xs.length * c) := by
  induction xs with
  | nil =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp)
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ {F a}) Set.subset_union_left le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_
    · rintro f ⟨b, hb, rfl⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

theorem univBuild {α : Type*} [Fintype α] {A : Set (Sig N)}
    (F : α → Sig N) (c : Nat) (H : ∀ a, BuildN A {F a} c) :
    BuildN A (Set.range F) (Fintype.card α * c) := by
  have h := listBuild (Finset.univ : Finset α).toList F c (fun a _ => H a)
  rw [Finset.length_toList, Finset.card_univ] at h
  refine relax h le_rfl ?_ le_rfl
  rintro _ ⟨a, rfl⟩
  exact ⟨a, by simp, rfl⟩

def allSig (gs : List (Sig N)) : Sig N := fun x => gs.all (fun g => g x)

theorem chainG {A : Set (Sig N)} (hT : (fun _ => true) ∈ A) :
    ∀ gs : List (Sig N), (∀ g ∈ gs, g ∈ A) → BuildN A {allSig gs} gs.length := by
  intro gs
  induction gs with
  | nil =>
    intro _
    refine idle ?_
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact hT
  | cons g gs ih =>
    intro hg
    have h1 := ih (fun h hh => hg h (List.mem_cons_of_mem g hh))
    have h2 := andG (A := A ∪ {allSig gs}) (f := g) (g := allSig gs)
      (Or.inl (hg g List.mem_cons_self)) (Or.inr rfl)
    refine relax (seq h1 h2) le_rfl ?_ (by simp)
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    right
    show allSig (g :: gs) = ban g (allSig gs)
    funext x
    simp [allSig, ban]

open Classical

abbrev Lit (n : Nat) := Fin n × Fin 3 × Bool

def neg {n : Nat} (l : Lit n) : Lit n := (l.1, l.2.1, !l.2.2)

theorem neg_neg {n : Nat} (l : Lit n) : neg (neg l) = l := by
  obtain ⟨v, c, b⟩ := l
  simp [neg]

def third (c d : Fin 3) : Fin 3 := -(c + d)

theorem third_comm (c d : Fin 3) : third c d = third d c := by
  unfold third; rw [add_comm]

variable {n : Nat} (edge : Fin n → Fin n → Prop)

noncomputable def code (p q : Lit n) : Bool × Option (Fin n × Fin 3) :=
  if p = q then (false, none)
  else if p.2.2 = true ∧ q.2.2 = false then
    (if p.1 = q.1 ∧ p.2.1 ≠ q.2.1 then (false, none)
     else if p.2.1 = q.2.1 ∧ (edge p.1 q.1 ∨ edge q.1 p.1) then (false, none)
     else if p.1 = q.1 ∧ p.2.1 = q.2.1 then (true, some (p.1, p.2.1))
     else (true, none))
  else if p.2.2 = false ∧ q.2.2 = true ∧ p.1 = q.1 ∧ p.2.1 ≠ q.2.1 then
    (true, some (p.1, third p.2.1 q.2.1))
  else (true, none)

noncomputable def noArc (A : Fin n → Fin 3 → Bool) (p q : Lit n) : Bool :=
  (code edge p q).2.elim (code edge p q).1 (fun vc => A vc.1 vc.2)

def Arc (A : Fin n → Fin 3 → Bool) (p q : Lit n) : Prop := noArc edge A p q = false

theorem arc_iff (A : Fin n → Fin 3 → Bool) (v w : Fin n) (c d : Fin 3) (b e : Bool) :
    Arc edge A (v, c, b) (w, d, e) ↔ ((v, c, b) = (w, d, e)) ∨
      (b = true ∧ e = false ∧ ((v = w ∧ c ≠ d) ∨ (c = d ∧ (edge v w ∨ edge w v)) ∨
        (v = w ∧ c = d ∧ A v c = false))) ∨
      (b = false ∧ e = true ∧ v = w ∧ c ≠ d ∧ A v (third c d) = false) := by
  simp only [Arc, noArc, code]
  split_ifs <;> simp_all

theorem arc_neg (A : Fin n → Fin 3 → Bool) (p q : Lit n) (h : Arc edge A p q) :
    Arc edge A (neg q) (neg p) := by
  obtain ⟨v, c, b⟩ := p
  obtain ⟨w, d, e⟩ := q
  simp only [neg]
  rw [arc_iff] at h ⊢
  rcases h with h | h | h
  · simp_all
  · obtain ⟨rfl, rfl, h⟩ := h
    right; left
    refine ⟨rfl, rfl, ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
    · exact Or.inl ⟨rfl, Ne.symm h⟩
    · exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, h⟩)
  · obtain ⟨rfl, rfl, rfl, h1, h2⟩ := h
    right; right
    refine ⟨rfl, rfl, rfl, Ne.symm h1, ?_⟩
    rwa [third_comm]

abbrev Reach (A : Fin n → Fin 3 → Bool) := Relation.ReflTransGen (Arc edge A)

theorem reach_neg (A : Fin n → Fin 3 → Bool) {p q : Lit n} (h : Reach edge A p q) :
    Reach edge A (neg q) (neg p) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (arc_neg edge A _ _ hbc) ih

def Fits (A : Fin n → Fin 3 → Bool) (f : Fin n → Fin 3) : Prop :=
  (∀ u v, edge u v → f u ≠ f v) ∧ ∀ v, A v (f v) = true

def Tr (f : Fin n → Fin 3) (l : Lit n) : Prop := decide (f l.1 = l.2.1) = l.2.2

theorem fin3_aux : ∀ x c d : Fin 3, c ≠ d → x ≠ c → x ≠ third c d → x = d := by
  unfold third; decide

theorem arc_sound (A : Fin n → Fin 3 → Bool) (f : Fin n → Fin 3) (hf : Fits edge A f)
    (p q : Lit n) (h : Arc edge A p q) (hp : Tr f p) : Tr f q := by
  obtain ⟨v, c, b⟩ := p
  obtain ⟨w, d, e⟩ := q
  rw [arc_iff] at h
  simp only [Tr] at hp ⊢
  rcases h with h | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h1, h2⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hp
  · simp only [decide_eq_true_eq] at hp
    simp only [decide_eq_false_iff_not]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
    · rw [hp]; exact h
    · intro hw
      rcases h with h | h
      · exact hf.1 v w h (hp.trans hw.symm)
      · exact hf.1 w v h (hw.trans hp.symm)
    · have := hf.2 v
      rw [hp, h] at this
      exact absurd this (by simp)
  · simp only [decide_eq_false_iff_not] at hp
    simp only [decide_eq_true_eq]
    refine fin3_aux _ _ _ h1 hp ?_
    intro hx
    have := hf.2 v
    rw [hx, h2] at this
    exact absurd this (by simp)

theorem reach_sound (A : Fin n → Fin 3 → Bool) (f : Fin n → Fin 3) (hf : Fits edge A f)
    {p q : Lit n} (h : Reach edge A p q) (hp : Tr f p) : Tr f q := by
  induction h with
  | refl => exact hp
  | tail _ hbc ih => exact arc_sound edge A f hf _ _ hbc ih

theorem tr_neg (f : Fin n → Fin 3) (l : Lit n) : Tr f (neg l) ↔ ¬ Tr f l := by
  obtain ⟨v, c, b⟩ := l
  simp only [Tr, neg]
  cases b <;> by_cases h : f v = c <;> simp [h]

def Consistent (A : Fin n → Fin 3 → Bool) : Prop :=
  ∀ l, ¬ (Reach edge A l (neg l) ∧ Reach edge A (neg l) l)

theorem consistent_of_fits (A : Fin n → Fin 3 → Bool) (f : Fin n → Fin 3) (hf : Fits edge A f) :
    Consistent edge A := by
  intro l ⟨h1, h2⟩
  by_cases hl : Tr f l
  · exact (tr_neg f l).mp (reach_sound edge A f hf h1 hl) hl
  · have := reach_sound edge A f hf h2 ((tr_neg f l).mpr hl)
    exact hl this

def Good (A : Fin n → Fin 3 → Bool) (S : Set (Lit n)) : Prop :=
  (∀ p q, p ∈ S → Arc edge A p q → q ∈ S) ∧ ∀ l, ¬ (l ∈ S ∧ neg l ∈ S)

theorem Good.reach {A : Fin n → Fin 3 → Bool} {S : Set (Lit n)} (hS : Good edge A S)
    {p q : Lit n} (hp : p ∈ S) (h : Reach edge A p q) : q ∈ S := by
  induction h with
  | refl => exact hp
  | tail _ hbc ih => exact hS.1 _ _ ih hbc

theorem good_empty (A : Fin n → Fin 3 → Bool) : Good edge A ∅ := by
  simp [Good]

theorem extend (A : Fin n → Fin 3 → Bool) {S : Set (Lit n)} (hS : Good edge A S) (l : Lit n)
    (h1 : ¬ Reach edge A l (neg l)) (h2 : neg l ∉ S) :
    Good edge A (S ∪ {x | Reach edge A l x}) := by
  refine ⟨?_, ?_⟩
  · rintro p q (hp | hp) hpq
    · exact Or.inl (hS.1 p q hp hpq)
    · exact Or.inr (Relation.ReflTransGen.tail hp hpq)
  · rintro x ⟨hx | hx, hnx | hnx⟩
    · exact hS.2 x ⟨hx, hnx⟩
    · have := reach_neg edge A hnx
      rw [neg_neg] at this
      exact h2 (hS.reach edge hx this)
    · have := reach_neg edge A hx
      exact h2 (hS.reach edge hnx this)
    · have := reach_neg edge A hnx
      rw [neg_neg] at this
      exact h1 (hx.trans this)

theorem total (A : Fin n → Fin 3 → Bool) (hc : Consistent edge A) {S0 : Set (Lit n)}
    (h0 : Good edge A S0) : ∀ ls : List (Lit n),
    ∃ S, S0 ⊆ S ∧ Good edge A S ∧ ∀ l ∈ ls, l ∈ S ∨ neg l ∈ S := by
  intro ls
  induction ls with
  | nil => exact ⟨S0, le_rfl, h0, by simp⟩
  | cons l ls ih =>
    obtain ⟨S, hS0, hS, hls⟩ := ih
    by_cases hin : l ∈ S ∨ neg l ∈ S
    · refine ⟨S, hS0, hS, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hin
      · exact hls x hx
    · push Not at hin
      by_cases hr : Reach edge A l (neg l)
      · have hr' : ¬ Reach edge A (neg l) (neg (neg l)) := by
          rw [neg_neg]; exact fun h => hc l ⟨hr, h⟩
        have h2 : neg (neg l) ∉ S := by rw [neg_neg]; exact hin.1
        refine ⟨_, hS0.trans Set.subset_union_left, extend edge A hS (neg l) hr' h2, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr Relation.ReflTransGen.refl)
        · exact (hls x hx).imp Or.inl Or.inl
      · refine ⟨_, hS0.trans Set.subset_union_left, extend edge A hS l hr hin.2, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (Or.inr Relation.ReflTransGen.refl)
        · exact (hls x hx).imp Or.inl Or.inl

theorem fin3_aux2 : ∀ c0 : Fin 3, c0 + 1 ≠ c0 + 2 ∧ third (c0 + 1) (c0 + 2) = c0 := by
  unfold third; decide

theorem coloring (A : Fin n → Fin 3 → Bool) (hA : ∀ v, ∃ c, A v c = false) {S : Set (Lit n)}
    (hS : Good edge A S) (ht : ∀ l, l ∈ S ∨ neg l ∈ S) :
    ∃ f, Fits edge A f ∧ ∀ v c, (v, c, true) ∈ S → f v = c := by
  have hex : ∀ v, ∃ c, (v, c, true) ∈ S := by
    intro v
    by_contra hno
    push Not at hno
    obtain ⟨c0, hc0⟩ := hA v
    have hF : (v, c0 + 1, false) ∈ S := by
      rcases ht (v, c0 + 1, true) with h | h
      · exact absurd h (hno _)
      · exact h
    have harc : Arc edge A (v, c0 + 1, false) (v, c0 + 2, true) := by
      rw [arc_iff]
      right; right
      refine ⟨rfl, rfl, rfl, (fin3_aux2 c0).1, ?_⟩
      rw [(fin3_aux2 c0).2]; exact hc0
    exact hno _ (hS.1 _ _ hF harc)
  have huniq : ∀ v c d, (v, c, true) ∈ S → (v, d, true) ∈ S → c = d := by
    intro v c d hc hd
    by_contra hne
    have harc : Arc edge A (v, c, true) (v, d, false) := by
      rw [arc_iff]; right; left
      exact ⟨rfl, rfl, Or.inl ⟨rfl, hne⟩⟩
    exact hS.2 (v, d, true) ⟨hd, hS.1 _ _ hc harc⟩
  choose f hf using hex
  have hmem : ∀ v c, (v, c, true) ∈ S → f v = c := fun v c h => huniq v _ _ (hf v) h
  refine ⟨f, ⟨?_, ?_⟩, hmem⟩
  · intro u w he hfe
    have harc : Arc edge A (u, f u, true) (w, f u, false) := by
      rw [arc_iff]; right; left
      exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, Or.inl he⟩)⟩
    have h1 := hS.1 _ _ (hf u) harc
    have h2 := hf w
    rw [← hfe] at h2
    exact hS.2 (w, f u, true) ⟨h2, h1⟩
  · intro v
    by_contra hv
    simp only [Bool.not_eq_true] at hv
    have harc : Arc edge A (v, f v, true) (v, f v, false) := by
      rw [arc_iff]; right; left
      exact ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, hv⟩)⟩
    exact hS.2 (v, f v, true) ⟨hf v, hS.1 _ _ (hf v) harc⟩

theorem total_all (A : Fin n → Fin 3 → Bool) (hc : Consistent edge A) {S0 : Set (Lit n)}
    (h0 : Good edge A S0) : ∃ S, S0 ⊆ S ∧ Good edge A S ∧ ∀ l, l ∈ S ∨ neg l ∈ S := by
  obtain ⟨S, h1, h2, h3⟩ := total edge A hc h0 (Finset.univ : Finset (Lit n)).toList
  exact ⟨S, h1, h2, fun l => h3 l (by simp)⟩

theorem sat_iff (A : Fin n → Fin 3 → Bool) (hA : ∀ v, ∃ c, A v c = false) :
    Consistent edge A ↔ ∃ f, Fits edge A f := by
  constructor
  · intro hc
    obtain ⟨S, -, hS, ht⟩ := total_all edge A hc (good_empty edge A)
    obtain ⟨f, hf, -⟩ := coloring edge A hA hS ht
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    exact consistent_of_fits edge A f hf

theorem tap_iff (A : Fin n → Fin 3 → Bool) (hA : ∀ v, ∃ c, A v c = false)
    (u : Fin n) (a : Fin 3) (v : Fin n) (b : Fin 3) :
    (Consistent edge A ∧ ¬ Reach edge A (u, a, true) (neg (u, a, true)) ∧
      ¬ Reach edge A (v, b, true) (neg (v, b, true)) ∧
      ¬ Reach edge A (u, a, true) (neg (v, b, true))) ↔
    ∃ f, Fits edge A f ∧ f u = a ∧ f v = b := by
  constructor
  · rintro ⟨hc, h1, h2, h3⟩
    have g1 := extend edge A (good_empty edge A) (u, a, true) h1 (by simp)
    have g2 := extend edge A g1 (v, b, true) h2 (by
      rintro (h | h)
      · exact h
      · exact h3 h)
    obtain ⟨S, hS0, hS, ht⟩ := total_all edge A hc g2
    obtain ⟨f, hf, hm⟩ := coloring edge A hA hS ht
    refine ⟨f, hf, hm _ _ ?_, hm _ _ ?_⟩
    · exact hS0 (Or.inl (Or.inr Relation.ReflTransGen.refl))
    · exact hS0 (Or.inr Relation.ReflTransGen.refl)
  · rintro ⟨f, hf, rfl, rfl⟩
    have hu : Tr f (u, f u, true) := by simp [Tr]
    have hv : Tr f (v, f v, true) := by simp [Tr]
    refine ⟨consistent_of_fits edge A f hf, ?_, ?_, ?_⟩
    · intro h; exact (tr_neg f _).mp (reach_sound edge A f hf h hu) hu
    · intro h; exact (tr_neg f _).mp (reach_sound edge A f hf h hv) hv
    · intro h; exact (tr_neg f _).mp (reach_sound edge A f hf h hu) hv

noncomputable def fwN (A : Fin n → Fin 3 → Bool) : List (Lit n) → Lit n → Lit n → Bool
  | [], p, q => noArc edge A p q
  | w :: ws, p, q => fwN A ws p q && (fwN A ws p w || fwN A ws w q)

inductive PK (A : Fin n → Fin 3 → Bool) (S : List (Lit n)) : Lit n → Lit n → Prop
  | base {p q} : Arc edge A p q → PK A S p q
  | step {p w q} : w ∈ S → PK A S p w → PK A S w q → PK A S p q

theorem PK.mono {A : Fin n → Fin 3 → Bool} {S T : List (Lit n)} (hST : ∀ x ∈ S, x ∈ T)
    {p q : Lit n} (h : PK edge A S p q) : PK edge A T p q := by
  induction h with
  | base h0 => exact PK.base h0
  | step hw _ _ ih1 ih2 => exact PK.step (hST _ hw) ih1 ih2

theorem PK_cons_elim {A : Fin n → Fin 3 → Bool} {w : Lit n} {ws : List (Lit n)}
    {p q : Lit n} (h : PK edge A (w :: ws) p q) :
    PK edge A ws p q ∨ (PK edge A ws p w ∧ PK edge A ws w q) := by
  induction h with
  | base h0 => exact Or.inl (PK.base h0)
  | @step p x q hx _ _ ih1 ih2 =>
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases ih1 with h1 | ⟨h1a, _⟩ <;> rcases ih2 with h2 | ⟨_, h2b⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2b⟩
      · exact Or.inr ⟨h1a, h2⟩
      · exact Or.inr ⟨h1a, h2b⟩
    · rcases ih1 with h1 | ⟨h1a, h1b⟩ <;> rcases ih2 with h2 | ⟨h2a, h2b⟩
      · exact Or.inl (PK.step hx h1 h2)
      · exact Or.inr ⟨PK.step hx h1 h2a, h2b⟩
      · exact Or.inr ⟨h1a, PK.step hx h1b h2⟩
      · exact Or.inr ⟨h1a, h2b⟩

theorem fwN_false_iff (A : Fin n → Fin 3 → Bool) :
    ∀ (ws : List (Lit n)) (p q : Lit n), fwN edge A ws p q = false ↔ PK edge A ws p q := by
  intro ws
  induction ws with
  | nil =>
    intro p q
    constructor
    · intro h; exact PK.base h
    · intro h
      cases h with
      | base h0 => exact h0
      | step hw _ _ => simp at hw
  | cons w ws ih =>
    intro p q
    simp only [fwN, Bool.and_eq_false_iff, Bool.or_eq_false_iff, ih]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact PK.mono edge (fun x hx => List.mem_cons_of_mem w hx) h
      · exact PK.step List.mem_cons_self
          (PK.mono edge (fun x hx => List.mem_cons_of_mem w hx) h1)
          (PK.mono edge (fun x hx => List.mem_cons_of_mem w hx) h2)
    · exact PK_cons_elim edge

theorem arc_refl (A : Fin n → Fin 3 → Bool) (p : Lit n) : Arc edge A p p := by
  obtain ⟨v, c, b⟩ := p
  rw [arc_iff]; exact Or.inl rfl

noncomputable def allL (n : Nat) : List (Lit n) := (Finset.univ : Finset (Lit n)).toList

theorem mem_allL (l : Lit n) : l ∈ allL n := by simp [allL]

theorem PK_iff_reach (A : Fin n → Fin 3 → Bool) (p q : Lit n) :
    PK edge A (allL n) p q ↔ Reach edge A p q := by
  constructor
  · intro h
    induction h with
    | base h0 => exact Relation.ReflTransGen.single h0
    | step _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | refl => exact PK.base (arc_refl edge A p)
    | @tail b c _ hbc ih => exact PK.step (mem_allL b) ih (PK.base hbc)

theorem fin_true_iff (A : Fin n → Fin 3 → Bool) (p q : Lit n) :
    fwN edge A (allL n) p q = true ↔ ¬ Reach edge A p q := by
  rw [← PK_iff_reach, ← fwN_false_iff]
  simp

def dec (x : Fin (3 * n + 2) → Bool) : Fin n → Fin 3 → Bool :=
  fun v c => x ⟨3 * v.val + c.val, by omega⟩

noncomputable def sigW (ws : List (Lit n)) (p q : Lit n) : Sig (3 * n + 2) :=
  fun x => fwN edge (dec x) ws p q

def A0 (n : Nat) : Set (Sig (3 * n + 2)) :=
  Set.range (inputSig (3 * n + 2)) ∪ ({fun _ => false} ∪ {fun _ => true})

theorem base_mem (p q : Lit n) : sigW edge [] p q ∈ A0 n := by
  unfold sigW fwN noArc
  rcases h : code edge p q with ⟨b, o⟩
  cases o with
  | none =>
    right
    cases b
    · left; rfl
    · right; rfl
  | some vc =>
    left
    refine ⟨⟨3 * vc.1.val + vc.2.val, by omega⟩, ?_⟩
    funext x
    simp [inputSig, dec]

theorem layer_build : ∀ ws : List (Lit n),
    BuildN (A0 n) (Set.range (fun pq : Lit n × Lit n => sigW edge ws pq.1 pq.2))
      (ws.length * (Fintype.card (Lit n × Lit n) * 2)) := by
  intro ws
  induction ws with
  | nil =>
    refine relax (idle (A := A0 n) (B := A0 n) le_rfl) le_rfl ?_ (by simp)
    rintro _ ⟨pq, rfl⟩
    exact base_mem edge pq.1 pq.2
  | cons w ws ih =>
    let R := Set.range (fun pq : Lit n × Lit n => sigW edge ws pq.1 pq.2)
    have hR : ∀ p q, sigW edge ws p q ∈ A0 n ∪ R := fun p q => Or.inr ⟨(p, q), rfl⟩
    have J : BuildN (A0 n ∪ R)
        (Set.range (fun pq : Lit n × Lit n => sigW edge (w :: ws) pq.1 pq.2))
        (Fintype.card (Lit n × Lit n) * 2) := by
      refine univBuild _ 2 ?_
      rintro ⟨p, q⟩
      have h1 := orG (A := A0 n ∪ R) (hR p w) (hR w q)
      have h2 := andG (A := A0 n ∪ R ∪ {bor (sigW edge ws p w) (sigW edge ws w q)})
        (Or.inl (hR p q)) (Or.inr rfl)
      refine relax (seq h1 h2) le_rfl ?_ le_rfl
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      right
      show sigW edge (w :: ws) p q = ban (sigW edge ws p q) (bor (sigW edge ws p w) (sigW edge ws w q))
      rfl
    refine relax (seq ih J) le_rfl Set.subset_union_right ?_
    simp only [List.length_cons]
    rw [Nat.succ_mul]

noncomputable def finS (p q : Lit n) : Sig (3 * n + 2) := sigW edge (allL n) p q

noncomputable def orS (l : Lit n) : Sig (3 * n + 2) := bor (finS edge l (neg l)) (finS edge (neg l) l)

noncomputable def okS : Sig (3 * n + 2) := allSig ((allL n).map (orS edge))

noncomputable def tapS (t : Fin n × Fin 3 × Fin n × Fin 3) : Sig (3 * n + 2) :=
  allSig [okS edge, finS edge (t.1, t.2.1, true) (neg (t.1, t.2.1, true)),
    finS edge (t.2.2.1, t.2.2.2, true) (neg (t.2.2.1, t.2.2.2, true)),
    finS edge (t.1, t.2.1, true) (neg (t.2.2.1, t.2.2.2, true))]

theorem okS_iff (x : Fin (3 * n + 2) → Bool) : okS edge x = true ↔ Consistent edge (dec x) := by
  simp only [okS, allSig, List.all_map, List.all_eq_true, Function.comp, orS, bor, finS, sigW,
    Bool.or_eq_true, fin_true_iff]
  constructor
  · intro h l hl
    rcases h l (mem_allL l) with h1 | h1
    · exact h1 hl.1
    · exact h1 hl.2
  · intro h l _
    by_contra hc
    push Not at hc
    exact h l ⟨hc.1, hc.2⟩

theorem tapS_iff (x : Fin (3 * n + 2) → Bool) (u : Fin n) (a : Fin 3) (v : Fin n) (b : Fin 3) :
    tapS edge (u, a, v, b) x = true ↔
      (Consistent edge (dec x) ∧ ¬ Reach edge (dec x) (u, a, true) (neg (u, a, true)) ∧
      ¬ Reach edge (dec x) (v, b, true) (neg (v, b, true)) ∧
      ¬ Reach edge (dec x) (u, a, true) (neg (v, b, true))) := by
  simp only [tapS, allSig, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    okS_iff]
  simp only [finS, sigW, fin_true_iff]

theorem flat_len : ∀ (n : Nat) (A : Fin n → Fin 3 → Bool),
    ((List.finRange n).flatMap (fun v => List.ofFn (A v))).length = 3 * n := by
  intro n
  induction n with
  | zero => intro A; simp
  | succ n ih =>
    intro A
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append,
      List.length_ofFn]
    have := ih (fun v => A v.succ)
    rw [this]; ring

theorem flat_get : ∀ (n : Nat) (A : Fin n → Fin 3 → Bool) (v : Fin n) (c : Fin 3),
    ((List.finRange n).flatMap (fun v => List.ofFn (A v))).getD (3 * v.val + c.val) false
      = A v c := by
  intro n
  induction n with
  | zero => intro A v; exact v.elim0
  | succ n ih =>
    intro A v c
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ ?_ v
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simp)]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    · intro v'
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_ofFn, Fin.val_succ]
      have h := ih (fun v => A v.succ) v' c
      rw [show 3 * (v'.val + 1) + c.val - 3 = 3 * v'.val + c.val by omega]
      exact h

theorem input_eq (n : Nat) (A : Fin n → Fin 3 → Bool) :
    let L := (List.finRange n).flatMap (fun v => List.ofFn (A v)) ++ [false, true]
    L = List.ofFn (fun i : Fin (3 * n + 2) => L.getD i.val false) ∧
      dec (fun i : Fin (3 * n + 2) => L.getD i.val false) = A := by
  intro L
  have hlen : L.length = 3 * n + 2 := by simp [L, Nat.mul_comm]
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ h1]
  · funext v c
    simp only [dec, L]
    rw [List.getD_append _ _ _ _ (by rw [flat_len]; omega), flat_get]

end PEqualNP.Outside.L_lib_1964

theorem PEqualNP.Outside.L_lib_1964 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n : Nat) (edge : Fin n → Fin n → Prop),
  let I := 3*n+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin n → Fin 3 → Fin n → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧
    C.size ≤ 1000*(n+1)^3 ∧ C.output < I+C.size ∧
    (∀ u a v b, tap u a v b < I+C.size) ∧
    ∀ A : Fin n → Fin 3 → Bool,
      (∀ v, ∃ c, A v c = false) →
      let ws := C.wires (((List.finRange n).flatMap (fun v => List.ofFn (A v))) ++ [false,true])
      let fits := fun (f : Fin n → Fin 3) =>
        (∀ u v, edge u v → f u ≠ f v) ∧ ∀ v, A v (f v) = true
      (ws.getD C.output false = true ↔ ∃ f, fits f) ∧
      ∀ u a v b, (ws.getD (tap u a v b) false = true ↔ ∃ f, fits f ∧ f u = a ∧ f v = b) := by
  open PEqualNP.Outside.L_lib_1964 in
  intro n edge I
  have S0 := start (3 * n + 2)
  have H1 : BuildN (Set.range (inputSig (3 * n + 2)))
      ({fun _ => false} ∪ {fun _ => true}) 2 :=
    relax (seq (constG false) (constG true)) le_rfl le_rfl le_rfl
  obtain ⟨c1, hc1, S1⟩ := H1 _ _ S0 le_rfl
  obtain ⟨c2, hc2, S2⟩ := layer_build edge (allL n) _ _ S1 le_rfl
  let RF := Set.range (fun pq : Lit n × Lit n => sigW edge (allL n) pq.1 pq.2)
  have hT : (fun _ => true) ∈ A0 n ∪ RF := Or.inl (Or.inr (Or.inr rfl))
  have hF : ∀ p q, finS edge p q ∈ A0 n ∪ RF := fun p q => Or.inr ⟨(p, q), rfl⟩
  have H3 : BuildN (A0 n ∪ RF) (Set.range (orS edge)) (Fintype.card (Lit n) * 1) :=
    univBuild _ 1 (fun l => orG (hF l (neg l)) (hF (neg l) l))
  obtain ⟨c3, hc3, S3⟩ := H3 _ _ S2 le_rfl
  have H4 : BuildN (A0 n ∪ RF ∪ Set.range (orS edge)) {okS edge} (Fintype.card (Lit n)) := by
    have := chainG (A := A0 n ∪ RF ∪ Set.range (orS edge)) (Or.inl hT)
      ((allL n).map (orS edge)) (by
        intro g hg
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg
        exact Or.inr ⟨l, rfl⟩)
    refine relax this le_rfl le_rfl ?_
    simp [allL]
  obtain ⟨c4, hc4, S4⟩ := H4 _ _ S3 le_rfl
  have H5 : BuildN (A0 n ∪ RF ∪ Set.range (orS edge) ∪ {okS edge}) (Set.range (tapS edge))
      (Fintype.card (Fin n × Fin 3 × Fin n × Fin 3) * 4) := by
    refine univBuild _ 4 ?_
    intro t
    have := chainG (A := A0 n ∪ RF ∪ Set.range (orS edge) ∪ {okS edge})
      (Or.inl (Or.inl hT)) [okS edge, finS edge (t.1, t.2.1, true) (neg (t.1, t.2.1, true)),
        finS edge (t.2.2.1, t.2.2.2, true) (neg (t.2.2.1, t.2.2.2, true)),
        finS edge (t.1, t.2.1, true) (neg (t.2.2.1, t.2.2.2, true))] (by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact Or.inr rfl
        all_goals exact Or.inl (Or.inl (hF _ _)))
    exact relax this le_rfl le_rfl (by simp)
  obtain ⟨c5, hc5, S5⟩ := H5 _ _ S4 le_rfl
  obtain ⟨gs, hlen, hrb, hmono, hw⟩ := S5
  obtain ⟨i0, hi0, hv0⟩ := hw (okS edge) (Or.inl (Or.inr rfl))
  choose tp htp hvt using fun t => hw (tapS edge t) (Or.inr ⟨t, rfl⟩)
  have hsize : gs.length ≤ 1000 * (n + 1) ^ 3 := by
    rw [hlen]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc2 hc3 hc4 hc5
    simp only [allL, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool] at hc2
    nlinarith
  refine ⟨⟨gs, i0⟩, fun u a v b => tp (u, a, v, b), hmono, hrb, hsize, ?_, ?_, ?_⟩
  · show i0 < 3 * n + 2 + gs.length
    rw [hlen]; exact hi0
  · intro u a v b
    show tp (u, a, v, b) < 3 * n + 2 + gs.length
    rw [hlen]; exact htp _
  · intro A hA
    obtain ⟨hx, hdec⟩ := input_eq n A
    have hwire : ∀ x, (PEqualNP.CircuitLowerBounds.Circuit.mk gs i0).wires x = (PEqualNP.CircuitLowerBounds.Circuit.mk gs 0).wires x := fun x => rfl
    dsimp only
    rw [hx, hwire]
    refine ⟨?_, ?_⟩
    · rw [hv0, okS_iff, hdec, sat_iff edge A hA]
      exact Iff.rfl
    · intro u a v b
      rw [hvt, tapS_iff, hdec, tap_iff edge A hA u a v b]
      exact Iff.rfl
