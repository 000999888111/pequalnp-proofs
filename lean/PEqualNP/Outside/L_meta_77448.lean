import PEqualNP.Defs

open PEqualNP.Library PEqualNP.Search PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_77448
namespace MachineSupport

abbrev PlainCPT := ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

namespace PEqualNP.Library.SearchHelpers
open PEqualNP.Search

theorem bits_injective : Function.Injective Nat.bits := by
  intro n m h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h]

theorem digits_append_inj : ∀ (ds ds' : List Bool) (b b' : Bool) (r r' : List Bool),
    (ds.flatMap fun d => [true, d]) ++ (false :: b :: r) =
      (ds'.flatMap fun d => [true, d]) ++ (false :: b' :: r') →
    ds = ds' ∧ b = b' ∧ r = r' := by
  intro ds
  induction ds with
  | nil =>
    intro ds' b b' r r' h
    cases ds' with
    | nil => simp_all
    | cons d ds' => simp at h
  | cons d ds ih =>
    intro ds' b b' r r' h
    cases ds' with
    | nil => simp at h
    | cons d' ds' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hd, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih ds' b b' r r' h
      exact ⟨by rw [hd, h1], h2, h3⟩
theorem literal_append_inj (l l' : Literal) (r r' : List Bool)
    (h : encodeLiteral l ++ r = encodeLiteral l' ++ r') : l = l' ∧ r = r' := by
  obtain ⟨i, b⟩ := l
  obtain ⟨i', b'⟩ := l'
  simp only [encodeLiteral, List.cons_append, List.nil_append, List.append_assoc,
    List.cons.injEq, true_and] at h
  obtain ⟨hb, h⟩ := h
  obtain ⟨h1, -, h3⟩ := digits_append_inj _ _ true true r r' h
  exact ⟨by rw [bits_injective h1, hb], h3⟩
theorem encodeLiteral_head (l : Literal) (r : List Bool) :
    ∃ t, encodeLiteral l ++ r = true :: t := ⟨_, rfl⟩
theorem clause_append_inj : ∀ (c c' : Clause) (r r' : List Bool),
    encodeClause c ++ r = encodeClause c' ++ r' → c = c' ∧ r = r' := by
  intro c
  induction c with
  | nil =>
    intro c' r r' h
    cases c' with
    | nil => simpa [encodeClause] using h
    | cons l' c' =>
      exfalso
      obtain ⟨t, ht⟩ := encodeLiteral_head l' (c'.flatMap encodeLiteral ++ [false, false] ++ r')
      simp only [encodeClause, List.flatMap_cons, List.append_assoc] at h ht
      rw [ht] at h
      simp at h
  | cons l c ih =>
    intro c' r r' h
    cases c' with
    | nil =>
      exfalso
      obtain ⟨t, ht⟩ := encodeLiteral_head l (c.flatMap encodeLiteral ++ [false, false] ++ r)
      simp only [encodeClause, List.flatMap_cons, List.append_assoc] at h ht
      rw [ht] at h
      simp at h
    | cons l' c' =>
      simp only [encodeClause, List.flatMap_cons, List.append_assoc] at h
      obtain ⟨h1, h2⟩ := literal_append_inj l l' _ _ h
      have := ih c' r r' (by simpa [encodeClause, List.append_assoc] using h2)
      exact ⟨by rw [h1, this.1], this.2⟩
theorem encodeCNF_injective : Function.Injective encodeCNF := by
  intro φ
  induction φ with
  | nil =>
    intro φ' h
    cases φ' with
    | nil => rfl
    | cons c φ' => simp [encodeCNF, encodeClause] at h
  | cons c φ ih =>
    intro φ' h
    cases φ' with
    | nil => simp [encodeCNF, encodeClause] at h
    | cons c' φ' =>
      simp only [encodeCNF, List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := clause_append_inj c c' _ _ h
      rw [h1, ih h2]
end PEqualNP.Library.SearchHelpers

namespace PEqualNP.Library.SearchHelpers.TwoSat
open PEqualNP.Search

def neg (l : Literal) : Literal := (l.1, !l.2)
@[simp] theorem neg_neg (l : Literal) : neg (neg l) = l := by simp [neg]

theorem eval_neg (σ : Assignment) (l : Literal) :
    Literal.eval σ (neg l) = !Literal.eval σ l := by
  obtain ⟨v, b⟩ := l
  simp only [neg, Literal.eval]
  cases σ v <;> cases b <;> rfl

def forced : Clause → List Literal → List Literal
  | [a], L => if neg a ∈ L then [a] else []
  | [a, b], L => (if neg a ∈ L then [b] else []) ++ (if neg b ∈ L then [a] else [])
  | _, _ => []
theorem mem_forced_single (c : Clause) (u x : Literal) :
    x ∈ forced c [u] ↔
      (c = [x] ∧ u = neg x) ∨ ∃ y, (c = [y, x] ∨ c = [x, y]) ∧ u = neg y := by
  match c with
  | [] => simp [forced]
  | [a] =>
    by_cases h : neg a = u
    · subst h
      simp [forced]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, -⟩; rfl
    · have h' : ¬ (u = neg a) := fun e => h e.symm
      simp [forced, h]
      rintro rfl
      exact h'
  | [a, b] =>
    simp only [forced, List.mem_singleton, List.mem_append]
    constructor
    · rintro (h | h)
      · split_ifs at h with h1
        · simp only [List.mem_singleton] at h
          subst h
          exact Or.inr ⟨a, Or.inl rfl, h1.symm⟩
        · simp at h
      · split_ifs at h with h1
        · simp only [List.mem_singleton] at h
          subst h
          exact Or.inr ⟨b, Or.inr rfl, h1.symm⟩
        · simp at h
    · rintro (⟨h, -⟩ | ⟨y, h | h, rfl⟩)
      · simp at h
      · simp only [List.cons.injEq, and_true] at h
        obtain ⟨rfl, rfl⟩ := h
        left; simp
      · simp only [List.cons.injEq, and_true] at h
        obtain ⟨rfl, rfl⟩ := h
        right; simp
  | _ :: _ :: _ :: _ => simp [forced]
theorem mem_forced (c : Clause) (L : List Literal) (x : Literal) :
    x ∈ forced c L ↔ ∃ u ∈ L, x ∈ forced c [u] := by
  match c with
  | [] => simp [forced]
  | [a] =>
    by_cases h : neg a ∈ L
    · simp only [forced, h, ite_true, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨neg x, h, by simp⟩
      · rintro ⟨u, -, hu⟩
        split_ifs at hu
        · simpa using hu
        · simp at hu
    · simp only [forced, h, ite_false, List.mem_singleton, List.not_mem_nil, false_iff]
      rintro ⟨u, hu, hx⟩
      split_ifs at hx with h1
      · exact h (h1 ▸ hu)
      · simp at hx
  | [a, b] =>
    simp only [forced, List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | h)
      · split_ifs at h with h1
        · exact ⟨neg a, h1, Or.inl (by simpa using h)⟩
        · simp at h
      · split_ifs at h with h1
        · exact ⟨neg b, h1, Or.inr (by simpa using h)⟩
        · simp at h
    · rintro ⟨u, hu, h | h⟩
      · split_ifs at h with h1
        · left; rw [ite_eq_left (h1 ▸ hu)]; exact h
        · simp at h
      · split_ifs at h with h1
        · right; rw [ite_eq_left (h1 ▸ hu)]; exact h
        · simp at h
  | _ :: _ :: _ :: _ => simp [forced]
theorem forced_mono (c : Clause) {L L' : List Literal} (h : L ⊆ L') :
    forced c L ⊆ forced c L' := by
  intro x hx
  obtain ⟨u, hu, hx⟩ := (mem_forced c L x).1 hx
  exact (mem_forced c L' x).2 ⟨u, h hu, hx⟩
theorem forced_sub (c : Clause) (L : List Literal) : forced c L ⊆ c := by
  intro x hx
  obtain ⟨u, -, hx⟩ := (mem_forced c L x).1 hx
  rcases (mem_forced_single c u x).1 hx with ⟨rfl, -⟩ | ⟨y, rfl | rfl, -⟩ <;> simp

def Edge (φ : CNF) (u v : Literal) : Prop := ∃ c ∈ φ, v ∈ forced c [u]

abbrev Reach (φ : CNF) : Literal → Literal → Prop := Relation.ReflTransGen (Edge φ)
theorem forced_skew {c : Clause} {u v : Literal} (h : v ∈ forced c [u]) :
    neg u ∈ forced c [neg v] := by
  rcases (mem_forced_single c u v).1 h with ⟨rfl, rfl⟩ | ⟨y, rfl | rfl, rfl⟩ <;>
    simp [forced]
theorem reach_neg {φ : CNF} {u v : Literal} (h : Reach φ u v) : Reach φ (neg v) (neg u) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨c, hc, hv⟩ := hbc
    exact Relation.ReflTransGen.head ⟨c, hc, forced_skew hv⟩ ih
theorem forced_sound {σ : Assignment} {c : Clause} {u v : Literal}
    (hc : Clause.eval σ c = true) (h : v ∈ forced c [u]) (hu : Literal.eval σ u = true) :
    Literal.eval σ v = true := by
  rcases (mem_forced_single c u v).1 h with ⟨rfl, rfl⟩ | ⟨y, rfl | rfl, rfl⟩ <;>
    simp_all [Clause.eval, eval_neg]
theorem reach_sound {σ : Assignment} {φ : CNF} (hσ : CNF.eval σ φ = true) {u v : Literal}
    (h : Reach φ u v) (hu : Literal.eval σ u = true) : Literal.eval σ v = true := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih =>
    obtain ⟨c, hc, hv⟩ := hbc
    exact forced_sound (List.all_eq_true.1 hσ c hc) hv ih
theorem not_both {φ : CNF} (hs : Satisfiable φ) (l : Literal) :
    ¬ (Reach φ l (neg l) ∧ Reach φ (neg l) l) := by
  rintro ⟨h1, h2⟩
  obtain ⟨σ, hσ⟩ := hs
  cases hl : Literal.eval σ l with
  | true =>
    have := reach_sound hσ h1 hl
    rw [eval_neg, hl] at this
    exact absurd this (by simp)
  | false =>
    have h3 : Literal.eval σ (neg l) = true := by rw [eval_neg, hl]; rfl
    have := reach_sound hσ h2 h3
    rw [hl] at this
    exact absurd this (by simp)

structure Good (φ : CNF) (S : Set Literal) : Prop where
  closed : ∀ u v, u ∈ S → Edge φ u v → v ∈ S
  cons : ∀ u, u ∈ S → neg u ∉ S
theorem Good.reach {φ : CNF} {S : Set Literal} (hS : Good φ S) {u v : Literal} (hu : u ∈ S)
    (h : Reach φ u v) : v ∈ S := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hS.closed _ _ ih hbc
theorem extend_core {φ : CNF} {S : Set Literal} (hS : Good φ S) (a : Literal)
    (hna : ¬ Reach φ a (neg a)) (hnS : neg a ∉ S) : Good φ (S ∪ {x | Reach φ a x}) := by
  refine ⟨?_, ?_⟩
  · rintro u v (hu | hu) he
    · exact Or.inl (hS.closed u v hu he)
    · exact Or.inr (Relation.ReflTransGen.tail hu he)
  · rintro u (hu | hu) (hv | hv)
    · exact hS.cons u hu hv
    · have h := reach_neg hv
      rw [neg_neg] at h
      exact hnS (hS.reach hu h)
    · exact hnS (hS.reach hv (reach_neg hu))
    · have h := reach_neg hv
      rw [neg_neg] at h
      exact hna (Relation.ReflTransGen.trans hu h)
theorem extend {φ : CNF} {S : Set Literal} (hS : Good φ S) (l : Literal)
    (hl : ¬ (Reach φ l (neg l) ∧ Reach φ (neg l) l)) :
    ∃ S', S ⊆ S' ∧ Good φ S' ∧ (l ∈ S' ∨ neg l ∈ S') := by
  by_cases h1 : l ∈ S
  · exact ⟨S, subset_rfl, hS, Or.inl h1⟩
  by_cases h2 : neg l ∈ S
  · exact ⟨S, subset_rfl, hS, Or.inr h2⟩
  by_cases hr : Reach φ l (neg l)
  · have hr' : ¬ Reach φ (neg l) (neg (neg l)) := by
      rw [neg_neg]; exact fun h => hl ⟨hr, h⟩
    refine ⟨_, Set.subset_union_left, extend_core hS (neg l) hr' (by rwa [neg_neg]), ?_⟩
    exact Or.inr (Or.inr Relation.ReflTransGen.refl)
  · refine ⟨_, Set.subset_union_left, extend_core hS l hr h2, ?_⟩
    exact Or.inl (Or.inr Relation.ReflTransGen.refl)
theorem exists_good (φ : CNF) : ∀ ls : List Literal,
    (∀ l ∈ ls, ¬ (Reach φ l (neg l) ∧ Reach φ (neg l) l)) →
    ∃ S, Good φ S ∧ ∀ l ∈ ls, l ∈ S ∨ neg l ∈ S := by
  intro ls
  induction ls with
  | nil =>
    intro _
    exact ⟨∅, ⟨fun u v hu _ => absurd hu (Set.notMem_empty u),
      fun u hu => absurd hu (Set.notMem_empty u)⟩, by simp⟩
  | cons l ls ih =>
    intro h
    obtain ⟨S, hS, hls⟩ := ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    obtain ⟨S', hsub, hS', hl⟩ := extend hS l (h l List.mem_cons_self)
    refine ⟨S', hS', ?_⟩
    intro l' hl'
    rcases List.mem_cons.1 hl' with rfl | hl'
    · exact hl
    · rcases hls l' hl' with h | h
      · exact Or.inl (hsub h)
      · exact Or.inr (hsub h)
theorem sat_of_good {φ : CNF} (hw : ∀ c ∈ φ, c.length = 1 ∨ c.length = 2) {S : Set Literal}
    (hS : Good φ S) (hT : ∀ c ∈ φ, ∀ l ∈ c, l ∈ S ∨ neg l ∈ S) : Satisfiable φ := by
  classical
  refine ⟨fun v => decide ((v, true) ∈ S), ?_⟩
  have key : ∀ l ∈ S, Literal.eval (fun v => decide ((v, true) ∈ S)) l = true := by
    rintro ⟨v, b⟩ hl
    cases b with
    | true => simp [Literal.eval, hl]
    | false =>
      have h : (v, true) ∉ S := hS.cons _ hl
      simp [Literal.eval, h]
  refine List.all_eq_true.2 (fun c hc => ?_)
  match c, hw c hc with
  | [a], _ =>
    have ha : a ∈ S := by
      rcases hT _ hc a (by simp) with h | h
      · exact h
      · exact hS.closed _ _ h ⟨_, hc, by simp [forced]⟩
    simp [Clause.eval, key a ha]
  | [a, b], _ =>
    rcases hT _ hc a (by simp) with h | h
    · simp [Clause.eval, key a h]
    · have hb : b ∈ S := hS.closed _ _ h ⟨_, hc, by simp [forced]⟩
      simp [Clause.eval, key b hb]
  | [], h => simp at h
  | _ :: _ :: _ :: _, h => simp at h

def rot : CNF × List Literal → CNF × List Literal
  | ([], L) => ([], L)
  | (c :: F, L) => (F ++ [c], L ++ forced c L)

def sweep : CNF → List Literal → List Literal
  | [], L => L
  | c :: F, L => sweep F (L ++ forced c L)

def clos (N : ℕ) (φ : CNF) (a : Literal) : List Literal := (rot^[N] (φ, [a])).2
theorem rot_iter_append : ∀ (F1 F2 : CNF) (L : List Literal),
    rot^[F1.length] (F1 ++ F2, L) = (F2 ++ F1, sweep F1 L)
  | [], F2, L => by simp [sweep]
  | c :: F1, F2, L => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, rot,
      List.append_assoc, rot_iter_append F1 (F2 ++ [c]) _, sweep]
    simp
theorem rot_sweep_iter (φ : CNF) (k : ℕ) : ∀ L : List Literal,
    rot^[φ.length * k] (φ, L) = (φ, (sweep φ)^[k] L) := by
  induction k with
  | zero => intro L; rfl
  | succ k ih =>
    intro L
    have h := rot_iter_append φ [] L
    simp only [List.append_nil, List.nil_append] at h
    rw [Nat.mul_succ, Function.iterate_add_apply, h, ih, Function.iterate_succ_apply]
theorem rot_mono (s : CNF × List Literal) : s.2 ⊆ (rot s).2 := by
  obtain ⟨F, L⟩ := s
  cases F with
  | nil => exact List.Subset.refl _
  | cons c F => exact List.subset_append_left _ _
theorem rot_iter_mono (r : ℕ) : ∀ s : CNF × List Literal, s.2 ⊆ (rot^[r] s).2 := by
  induction r with
  | zero => intro s; exact List.Subset.refl _
  | succ r ih =>
    intro s
    rw [Function.iterate_succ_apply]
    exact List.Subset.trans (rot_mono s) (ih (rot s))
theorem rot_inv (φ : CNF) (a : Literal) (s : CNF × List Literal)
    (h : (∀ c ∈ s.1, c ∈ φ) ∧ ∀ x ∈ s.2, Reach φ a x) :
    (∀ c ∈ (rot s).1, c ∈ φ) ∧ ∀ x ∈ (rot s).2, Reach φ a x := by
  obtain ⟨F, L⟩ := s
  cases F with
  | nil => exact h
  | cons c F =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · intro c' hc'
      simp only [rot, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hc' | rfl
      · exact h1 c' (List.mem_cons_of_mem _ hc')
      · exact h1 c' List.mem_cons_self
    · intro x hx
      simp only [rot, List.mem_append] at hx
      rcases hx with hx | hx
      · exact h2 x hx
      · obtain ⟨u, hu, hx⟩ := (mem_forced c L x).1 hx
        exact Relation.ReflTransGen.tail (h2 u hu) ⟨c, h1 c List.mem_cons_self, hx⟩
theorem clos_sound {N : ℕ} {φ : CNF} {a x : Literal} (h : x ∈ clos N φ a) : Reach φ a x := by
  have key : ∀ n : ℕ, (∀ c ∈ (rot^[n] (φ, [a])).1, c ∈ φ) ∧
      ∀ x ∈ (rot^[n] (φ, [a])).2, Reach φ a x := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun c hc => hc, fun x hx => ?_⟩
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hx
      subst hx
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact rot_inv φ a _ ih
  exact (key N).2 x h
theorem sweep_sub : ∀ (F : CNF) (L : List Literal), L ⊆ sweep F L
  | [], L => List.Subset.refl _
  | c :: F, L => List.Subset.trans (List.subset_append_left _ _) (sweep_sub F _)
theorem forced_sweep : ∀ (F : CNF) (L : List Literal) (c : Clause), c ∈ F →
    forced c L ⊆ sweep F L
  | [], L, c, h => by simp at h
  | c' :: F, L, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.Subset.trans (List.subset_append_right _ _) (sweep_sub F _)
    · exact List.Subset.trans (forced_mono c (List.subset_append_left _ _)) (forced_sweep F _ c h)
theorem sweep_mem : ∀ (F : CNF) (L : List Literal) (x : Literal), x ∈ sweep F L →
    x ∈ L ∨ x ∈ F.flatMap id
  | [], L, x, h => Or.inl h
  | c :: F, L, x, h => by
    rcases sweep_mem F _ x h with h | h
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [forced_sub c L h])
    · exact Or.inr (by simp at h ⊢; exact Or.inr h)
theorem closed_reach {φ : CNF} {L : List Literal} (hL : ∀ c ∈ φ, forced c L ⊆ L)
    {u v : Literal} (hu : u ∈ L) (h : Reach φ u v) : v ∈ L := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih =>
    obtain ⟨c, hc, hv⟩ := hbc
    exact hL c hc ((mem_forced c L _).2 ⟨_, ih, hv⟩)
theorem sweep_iter_sub (φ : CNF) (a : Literal) (k : ℕ) :
    (sweep φ)^[k] [a] ⊆ a :: φ.flatMap id := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro x hx
    rcases sweep_mem φ _ x hx with h | h
    · exact ih h
    · exact List.mem_cons_of_mem _ h
theorem sweep_grow (φ : CNF) (a : Literal) (k : ℕ) :
    (∃ j < k, sweep φ ((sweep φ)^[j] [a]) ⊆ (sweep φ)^[j] [a]) ∨
      k + 1 ≤ ((sweep φ)^[k] [a]).toFinset.card := by
  induction k with
  | zero => right; simp
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | ih
    · exact Or.inl ⟨j, by omega, h⟩
    by_cases hs : sweep φ ((sweep φ)^[k] [a]) ⊆ (sweep φ)^[k] [a]
    · exact Or.inl ⟨k, by omega, hs⟩
    right
    rw [Function.iterate_succ_apply']
    have hss : ((sweep φ)^[k] [a]).toFinset ⊂ (sweep φ ((sweep φ)^[k] [a])).toFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · obtain ⟨x, hx, hnx⟩ : ∃ x, x ∈ sweep φ ((sweep φ)^[k] [a]) ∧ x ∉ (sweep φ)^[k] [a] := by
          by_contra hc
          push Not at hc
          exact hs (fun x hx => hc x hx)
        exact ⟨x, by simpa using hx, by simpa using hnx⟩
      · intro x hx
        rw [List.mem_toFinset] at hx ⊢
        exact sweep_sub φ _ hx
    have := Finset.card_lt_card hss
    omega
theorem clos_complete {N : ℕ} {φ : CNF} (hN : φ.length * ((φ.flatMap id).length + 1) ≤ N)
    {a x : Literal} (h : Reach φ a x) : x ∈ clos N φ a := by
  rcases sweep_grow φ a ((φ.flatMap id).length + 1) with ⟨j, hj, hst⟩ | hc
  · have hcl : ∀ c ∈ φ, forced c ((sweep φ)^[j] [a]) ⊆ (sweep φ)^[j] [a] :=
      fun c hc => List.Subset.trans (forced_sweep φ _ c hc) hst
    have ha : a ∈ (sweep φ)^[j] [a] := by
      have := rot_iter_mono (φ.length * j) (φ, [a])
      rw [rot_sweep_iter] at this
      exact this (by simp)
    have hx := closed_reach hcl ha h
    have hle : φ.length * j ≤ N := (Nat.mul_le_mul_left _ (by omega)).trans hN
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hle
    rw [clos, Function.iterate_add_apply, rot_sweep_iter]
    exact rot_iter_mono r _ hx
  · exfalso
    have h1 : ((sweep φ)^[(φ.flatMap id).length + 1] [a]).toFinset ⊆
        (a :: φ.flatMap id).toFinset := by
      intro y hy
      rw [List.mem_toFinset] at hy ⊢
      exact sweep_iter_sub φ a _ hy
    have h2 := Finset.card_le_card h1
    have h3 := List.toFinset_card_le (a :: φ.flatMap id)
    simp only [List.length_cons] at h3
    omega

theorem sat_iff {φ : CNF} (hw : ∀ c ∈ φ, c.length = 1 ∨ c.length = 2) {N : ℕ}
    (hN : φ.length * ((φ.flatMap id).length + 1) ≤ N) :
    Satisfiable φ ↔
      ∀ c ∈ φ, ∀ l ∈ c, ¬ (neg l ∈ clos N φ l ∧ l ∈ clos N φ (neg l)) := by
  constructor
  · rintro hs c - l - ⟨h1, h2⟩
    exact not_both hs l ⟨clos_sound h1, clos_sound h2⟩
  · intro h
    have hls : ∀ l ∈ φ.flatMap id, ¬ (Reach φ l (neg l) ∧ Reach φ (neg l) l) := by
      intro l hl
      obtain ⟨c, hc, hlc⟩ := List.mem_flatMap.1 hl
      rintro ⟨h1, h2⟩
      exact h c hc l hlc ⟨clos_complete hN h1, clos_complete hN h2⟩
    obtain ⟨S, hS, hT⟩ := exists_good φ _ hls
    exact sat_of_good hw hS
      (fun c hc l hl => hT l (List.mem_flatMap.2 ⟨c, hc, hl⟩))
end PEqualNP.Library.SearchHelpers.TwoSat

namespace PEqualNP.Library.Universal

def un (n : ℕ) : List Bool := List.replicate n true

def pairB (a b : List Bool) : List Bool := un a.length ++ false :: (a ++ b)

def unpairB (s : List Bool) : List Bool × List Bool :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
   ((s.dropWhile id).tail).drop (s.takeWhile id).length)
theorem unpairB_pairB (a b : List Bool) : unpairB (pairB a b) = (a, b) := by
  have h1 : (pairB a b).takeWhile id = un a.length := by
    simp [pairB, un]
  have h2 : (pairB a b).dropWhile id = false :: (a ++ b) := by
    simp [pairB, un]
  simp [unpairB, h1, h2, un]
end PEqualNP.Library.Universal

namespace PEqualNP.Library.Universal
theorem un_succ (n : ℕ) : un (n + 1) = true :: un n := rfl
@[simp] theorem un_zero : un 0 = [] := rfl
@[simp] theorem un_length (n : ℕ) : (un n).length = n := by simp [un]
theorem un_inj {a b : ℕ} (h : un a = un b) : a = b := by
  have := congrArg List.length h
  simpa using this

def hd (s : List Bool) : List Bool := s.takeWhile id

def dropN (s : List Bool) : List Bool := (s.dropWhile id).tail

def sel (f a b : List Bool) : List Bool := if f = [] then a else b

def mulU (u v : List Bool) : List Bool := un (u.length * v.length)

def blank (s : List Bool) : List Bool := s.map fun _ => false
@[simp] theorem sel_nil (a b : List Bool) : sel [] a b = a := rfl

@[simp] theorem sel_cons (x : Bool) (f a b : List Bool) : sel (x :: f) a b = b := by
  simp [sel]

@[simp] theorem hd_nil : hd [] = [] := rfl

@[simp] theorem dropN_nil : dropN [] = [] := rfl

theorem hd_un (n : ℕ) (r : List Bool) : hd (un n ++ false :: r) = un n := by
  induction n with
  | zero => simp [hd]
  | succ n ih => simpa [hd, un_succ] using ih
theorem dropN_un (n : ℕ) (r : List Bool) : dropN (un n ++ false :: r) = r := by
  induction n with
  | zero => simp [dropN]
  | succ n ih => simpa [dropN, un_succ] using ih
theorem unpairB_length (s : List Bool) :
    2 * (unpairB s).1.length + (unpairB s).2.length ≤ s.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := s))
  simp only [List.length_append] at h
  simp only [unpairB, List.length_take, List.length_drop, List.length_tail]
  omega
theorem pairB_length (a b : List Bool) : (pairB a b).length = 2 * a.length + b.length + 1 := by
  simp [pairB]; omega
end PEqualNP.Library.Universal

namespace PEqualNP.Library.Machines
open Turing
theorem iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem simulate {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h : ∀ c c', f c = some c' → g (emb c) = some (emb c')) :
    ∀ (n : ℕ) (a b : σ), (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (emb a)) = some (emb b) := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; rfl
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    cases hfa : f a with
    | none =>
      have e : flip bind f (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind f (some a) = some c := hfa
      have e' : flip bind g (some (emb a)) = some (emb c) := h a c hfa
      rw [e] at hab
      rw [e']
      exact ih c b hab
section pushes
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0
theorem stepAux_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne h]; omega
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · exact (ih₂ v S).trans (by have := le_max_right (pushes q₁) (pushes q₂); omega)
    · exact (ih₁ v S).trans (by have := le_max_left (pushes q₁) (pushes q₂); omega)
  | goto f => simp [TM2.stepAux, pushes]
  | halt => simp [TM2.stepAux, pushes]
end pushes

noncomputable def maxPush (tm : FinTM2) : ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l => pushes (tm.m l)
theorem step_length (tm : FinTM2) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : TM2.step tm.m c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    refine (stepAux_length _ _ _ _).trans ?_
    have : pushes (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f := fun l => pushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    simpa using this
theorem run_length (tm : FinTM2) (k : tm.K) :
    ∀ (n : ℕ) (a b : TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[n] (some a) = some b →
      (b.stk k).length ≤ (a.stk k).length + maxPush tm * n := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; simp
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab
    cases hfa : TM2.step tm.m a with
    | none =>
      have e : flip bind (TM2.step tm.m) (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step tm.m) (some a) = some c := hfa
      rw [e] at hab
      have h1 := ih c b hab
      have h2 := step_length tm a c hfa k
      rw [Nat.mul_succ]; omega
theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]
theorem haltList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none, tm.initialState, Function.update (fun _ => []) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]
theorem eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]; exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Machines
open Turing

def fstRun {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.toList ++ fstRun δ fin (δ q a).1 l

def fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.1.toList ++ (δ q a).2.2.toList ++ fstRun2 δ fin (δ q a).1 l
theorem fstRun_eq_fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁)
    (q : Q) (l : List Γ₀) :
    fstRun δ fin q l = fstRun2 (fun q a => ((δ q a).1, (δ q a).2, none)) fin q l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [fstRun, fstRun2, ih]

inductive TrK : Type
  | inp | tmp | out
  deriving DecidableEq
instance : Fintype TrK :=
  Fintype.ofList [.inp, .tmp, .out] (fun x => by cases x <;> simp)
variable {Γ₀ Γ₁ Q : Type}

abbrev TrΓ (Γ₀ Γ₁ Q : Type) : TrK → Type
  | .inp => Γ₀
  | .tmp => Q × Option Γ₀
  | .out => Γ₁

abbrev TrS (Γ₀ Q : Type) : Type := Q × Option Γ₀ × Bool

def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.1
  | (q, none) => fin q

def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.2
  | (_, none) => none

def trOut (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁)
    (e : Q × Option Γ₀) : List Γ₁ :=
  (trO1 δ fin e).toList ++ (trO2 δ e).toList

def trTrace (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q → List Γ₀ → List (Q × Option Γ₀)
  | q, [] => [(q, none)]
  | q, a :: l => (q, some a) :: trTrace δ (δ q a).1 l
theorem trTrace_length (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (q : Q) (l : List Γ₀) :
    (trTrace δ q l).length = l.length + 1 := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [trTrace, ih]
theorem trTrace_out (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q : Q)
    (l : List Γ₀) : (trTrace δ q l).flatMap (trOut δ fin) = fstRun2 δ fin q l := by
  induction l generalizing q with
  | nil => simp [trTrace, trOut, trO1, trO2, fstRun2]
  | cons a l ih => simp [trTrace, trOut, trO1, trO2, fstRun2, ih]

def trWrite (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s => (o s).isSome)
    (match d with
      | some dd => .push .out (fun s => (o s).getD dd) next
      | none => next)
    next

def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
    (d : Option Γ₁) : Bool → TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
  | false =>
    .pop .inp (fun s o => (s.1, o, o.isSome))
      (.branch (fun s => s.2.2)
        (.push .tmp (fun s => (s.1, s.2.1))
          (.load (fun s => (match s.2.1 with
              | some a => (δ s.1 a).1
              | none => s.1, none, false))
            (.goto fun _ => false)))
        (.push .tmp (fun s => (s.1, none))
          (.load (fun _ => (q₀, none, false)) (.goto fun _ => true))))
  | true =>
    .pop .tmp (fun _ o => match o with
        | some e => (e.1, e.2, true)
        | none => (q₀, none, false))
      (.branch (fun s => s.2.2)
        (trWrite (fun s => trO2 δ (s.1, s.2.1)) d
          (trWrite (fun s => trO1 δ fin (s.1, s.2.1)) d (.goto fun _ => true)))
        .halt)

def trM [Fintype Γ₀] [Fintype Q] (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁)
    (fin : Q → Option Γ₁) (q₀ : Q) (d : Option Γ₁) : FinTM2 where
  K := TrK
  k₀ := .inp
  k₁ := .out
  Γ := TrΓ Γ₀ Γ₁ Q
  Λ := Bool
  main := false
  σ := TrS Γ₀ Q
  initialState := (q₀, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := trProg δ fin q₀ d

def trSt (l : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)
  | .inp => l
  | .tmp => t
  | .out => u
theorem trSt_set_inp (l l' : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) .inp l' = trSt l' t u := by
  funext k; cases k <;> simp [trSt]
theorem trSt_set_tmp (l : List Γ₀) (t t' : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) .tmp t' = trSt l t' u := by
  funext k; cases k <;> simp [trSt]
theorem trSt_set_out (l : List Γ₀) (t : List (Q × Option Γ₀)) (u u' : List Γ₁) :
    Function.update (trSt l t u) .out u' = trSt l t u' := by
  funext k; cases k <;> simp [trSt]
theorem trSt_start (l : List Γ₀) :
    (trSt l [] [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .inp l := by
  funext k; cases k <;> simp [trSt]
theorem trSt_end (u : List Γ₁) :
    (trSt [] [] u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .out u := by
  funext k; cases k <;> simp [trSt]
abbrev TrCfg (Γ₀ Γ₁ Q : Type) : Type := TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
theorem trWrite_stepAux (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁) (hd : ∀ _ : Γ₁, d ≠ none)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s : TrS Γ₀ Q) (l : List Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.stepAux (trWrite o d next) s (trSt l t u) =
      TM2.stepAux next s (trSt l t ((o s).toList ++ u)) := by
  cases ho : o s with
  | none => cases d <;> simp [trWrite, TM2.stepAux, ho]
  | some y =>
    cases d with
    | none => exact absurd rfl (hd y)
    | some dd => simp [trWrite, TM2.stepAux, ho, trSt, trSt_set_out]
variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
  (d : Option Γ₁)
theorem trA_cons (s : TrS Γ₀ Q) (a : Γ₀) (l : List Γ₀) (t : List (Q × Option Γ₀))
    (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]
theorem trA_nil (s : TrS Γ₀ Q) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (q₀, none, false), trSt [] ((s.1, none) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]
theorem trB_cons (hd : ∀ _ : Γ₁, d ≠ none) (s : TrS Γ₀ Q) (e : Q × Option Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ := by
  simp only [TM2.step, trProg, TM2.stepAux]
  have e1 : (trSt [] (e :: t) u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .tmp = e :: t := rfl
  rw [e1]
  simp only [List.head?_cons, List.tail_cons, Bool.cond_true]
  rw [trSt_set_tmp, trWrite_stepAux _ _ hd, trWrite_stepAux _ _ hd]
  simp [TM2.stepAux, trOut]
theorem trB_nil (s : TrS Γ₀ Q) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] [] u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨none, (q₀, none, false), trSt [] [] u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_tmp]
theorem trLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Q × Option Γ₀)) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
          (some (⟨some false, s, trSt l t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (q₀, none, false), trSt [] ((trTrace δ s.1 l).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t s; exact trA_nil δ fin q₀ d s t u
  | cons a l ih =>
    intro t s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ :=
      trA_cons δ fin q₀ d s a l t u
    rw [e, ih]
    simp [trTrace]
theorem trLoopB (hd : ∀ _ : Γ₁, d ≠ none) :
    ∀ (t : List (Q × Option Γ₀)) (u : List Γ₁) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[t.length + 1]
          (some (⟨some true, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨none, (q₀, none, false), trSt [] [] (t.reverse.flatMap (trOut δ fin) ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact trB_nil δ fin q₀ d s u
  | cons e t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e' : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ :=
      trB_cons δ fin q₀ d hd s e t u
    rw [e', ih]
    simp [List.flatMap_append]
theorem trM_run [Fintype Γ₀] [Fintype Q] (hd : ∀ _ : Γ₁, d ≠ none) (l : List Γ₀) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
        (some (initList (trM δ fin q₀ d) l)) =
      some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ l)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 +
    (l.length + 1)] (some c)) (initList_eq (trM δ fin q₀ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (trM δ fin q₀ d) (fstRun2 δ fin q₀ l))).symm)
  show (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
    (some (⟨some false, (q₀, none, false), Function.update (fun _ => []) .inp l⟩ :
      TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none, (q₀, none, false), Function.update (fun _ => []) .out (fstRun2 δ fin q₀ l)⟩ :
      TrCfg Γ₀ Γ₁ Q)
  have hA : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
      (some (⟨some false, (q₀, none, false), trSt l [] []⟩ : TrCfg Γ₀ Γ₁ Q)) =
      some ⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ := by
    have := trLoopA δ fin q₀ d [] l [] (q₀, none, false)
    rw [List.append_nil] at this
    exact this
  have hB : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1]
      (some (⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ :
        TrCfg Γ₀ Γ₁ Q)) =
      some ⟨none, (q₀, none, false), trSt [] [] (fstRun2 δ fin q₀ l)⟩ := by
    have := trLoopB δ fin q₀ d hd (trTrace δ q₀ l).reverse [] (q₀, none, false)
    rw [List.length_reverse, trTrace_length, List.reverse_reverse, trTrace_out,
      List.append_nil] at this
    exact this
  rw [Function.iterate_add_apply, ← trSt_start, hA, hB, trSt_end]

theorem fst2_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ) (q₀ : Q) (h : ∀ a, eb (f a) = fstRun2 δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ _ : βΓ, d ≠ none := by
    intro y
    have hn : Nonempty βΓ := ⟨y⟩
    simp [d, hn]
  exact ⟨{
    tm := trM δ fin q₀ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := trM_run δ fin q₀ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (trProg δ fin q₀ d)))^[(ea a).length +
            1 + 1 + ((ea a).length + 1)] (some (initList (trM δ fin q₀ d) l)))
            (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (trM δ fin q₀ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

theorem fst_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin : Q → Option βΓ) (q₀ : Q)
    (h : ∀ a, eb (f a) = fstRun δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) :=
  fst2_polyTime ea eb f (fun q a => ((δ q a).1, (δ q a).2, none)) fin q₀
    (fun a => (h a).trans (fstRun_eq_fstRun2 δ fin q₀ (ea a)))
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Universal
open PEqualNP.Library.Machines

def halfD (q : Bool) (_ : Bool) : Bool × Option Bool := (!q, if q then some true else none)

def half (u : List Bool) : List Bool := fstRun halfD (fun _ => none) false u
theorem halfD_run (q : Bool) (u : List Bool) :
    fstRun halfD (fun _ => none) q u = un ((u.length + (if q then 1 else 0)) / 2) := by
  induction u generalizing q with
  | nil => cases q <;> rfl
  | cons b l ih =>
    cases q
    · simp [fstRun, halfD, ih]
    · have e : (l.length + 1 + 1) / 2 = l.length / 2 + 1 := by omega
      simp [fstRun, halfD, ih, e, un_succ]
theorem half_eq (u : List Bool) : half u = un (u.length / 2) := by
  simp [half, halfD_run]

def lgStep (s : List Bool) : List Bool :=
  sel (unpairB s).2 s (pairB (true :: (unpairB s).1) (half (unpairB s).2))

def lgU (u : List Bool) : List Bool := (unpairB (lgStep^[u.length] (pairB [] u))).1
theorem size_half {r : ℕ} (hr : r ≠ 0) : Nat.size r = Nat.size (r / 2) + 1 := by
  apply le_antisymm
  · rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self (r / 2)
    omega
  · rw [Nat.succ_le_iff, Nat.lt_size]
    rcases Nat.eq_zero_or_pos (Nat.size (r / 2)) with h | h
    · rw [h]; simp; omega
    · have h1 : Nat.size (r / 2) - 1 < Nat.size (r / 2) := by omega
      rw [Nat.lt_size] at h1
      have h2 : 2 ^ Nat.size (r / 2) = 2 ^ (Nat.size (r / 2) - 1) * 2 := by
        rw [← pow_succ]; congr 1; omega
      omega
theorem lgStep_zero (c : ℕ) : lgStep (pairB (un c) (un 0)) = pairB (un c) (un 0) := by
  simp [lgStep, unpairB_pairB, sel]
theorem lgStep_pos (c r : ℕ) (hr : r ≠ 0) :
    lgStep (pairB (un c) (un r)) = pairB (un (c + 1)) (un (r / 2)) := by
  have h : un r ≠ [] := by
    intro h
    exact hr (by simpa using congrArg List.length h)
  simp [lgStep, unpairB_pairB, sel, h, half_eq, un_succ]
theorem lgStep_iter (k : ℕ) : ∀ r c : ℕ, r < 2 ^ k →
    lgStep^[k] (pairB (un c) (un r)) = pairB (un (c + Nat.size r)) (un 0) := by
  induction k with
  | zero =>
    intro r c hr
    obtain rfl : r = 0 := by simpa using hr
    simp
  | succ k ih =>
    intro r c hr
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      rw [lgStep_zero]
      exact ih 0 c (Nat.pos_of_ne_zero (by positivity))
    · rw [lgStep_pos c r (by omega), ih (r / 2) (c + 1) (by rw [pow_succ] at hr; omega),
        size_half (by omega : r ≠ 0)]
      congr 2
      omega
theorem lgU_un (n : ℕ) : lgU (un n) = un (Nat.size n) := by
  have h := lgStep_iter n n 0 Nat.lt_two_pow_self
  rw [un_zero] at h
  simp [lgU, h, unpairB_pairB]

def bflag (b : Bool) : List Bool := if b then [true] else []
theorem bflag_eq_nil (b : Bool) : bflag b = [] ↔ b = false := by
  cases b <;> simp [bflag]
end PEqualNP.Library.Universal

namespace PEqualNP.Library.SearchHelpers.SatV
open PEqualNP.Search PEqualNP.Library.Universal

def headI : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | true :: d :: r => true :: d :: headI r
  | false :: d :: _ => [false, d]

def dropI : List Bool → List Bool
  | [] => []
  | [_] => []
  | true :: _ :: r => dropI r
  | false :: _ :: r => r

def polB : List Bool → Bool
  | _ :: b :: _ => b
  | _ => false

def isEnd : List Bool → Bool
  | false :: false :: _ => true
  | _ => false

def vcode (i : ℕ) : List Bool := (i.bits.flatMap fun d => [true, d]) ++ [false, true]

inductive WS : Type
  | a | b | c | d | abT | abF | cT | cF | dead
  deriving DecidableEq
instance : Fintype WS :=
  ⟨{.a, .b, .c, .d, .abT, .abF, .cT, .cF, .dead}, fun q => by cases q <;> simp⟩

def wfD : WS → Bool → WS
  | .a, true => .abT
  | .a, false => .abF
  | .b, true => .abT
  | .b, false => .abF
  | .abT, _ => .c
  | .abF, false => .a
  | .abF, true => .dead
  | .c, true => .cT
  | .c, false => .cF
  | .d, true => .cT
  | .d, false => .dead
  | .cT, true => .c
  | .cT, false => .d
  | .cF, true => .b
  | .cF, false => .dead
  | .dead, _ => .dead

def wfB (x : List Bool) : Bool := decide (x.foldl wfD .a = .a)

def memStep (s : List Bool) : List Bool :=
  pairB (unpairB s).1 (pairB (dropI (unpairB (unpairB s).2).1)
    ((unpairB (unpairB s).2).2 ++
      bflag (decide (headI (unpairB (unpairB s).2).1 = (unpairB s).1))))

def memB (c w : List Bool) : Bool :=
  !(unpairB (unpairB (memStep^[w.length] (pairB c (pairB w [])))).2).2.isEmpty
end PEqualNP.Library.SearchHelpers.SatV

namespace PEqualNP.Library.SearchHelpers.SatV
open PEqualNP.Search PEqualNP.Library.Universal PEqualNP.Library.Machines
theorem headI_dropI : ∀ s : List Bool, headI s ++ dropI s = s
  | [] => rfl
  | [_] => rfl
  | true :: d :: r => by simp [headI, dropI, headI_dropI r]
  | false :: d :: r => by simp [headI, dropI]
theorem dropI_length (s : List Bool) : (dropI s).length ≤ s.length := by
  have h := congrArg List.length (headI_dropI s)
  simp only [List.length_append] at h
  omega
theorem headI_digits (ds : List Bool) (b : Bool) (r : List Bool) :
    headI ((ds.flatMap fun d => [true, d]) ++ false :: b :: r) =
      (ds.flatMap fun d => [true, d]) ++ [false, b] := by
  induction ds with
  | nil => simp [headI]
  | cons d ds ih => simpa [headI] using ih
theorem dropI_digits (ds : List Bool) (b : Bool) (r : List Bool) :
    dropI ((ds.flatMap fun d => [true, d]) ++ false :: b :: r) = r := by
  induction ds with
  | nil => simp [dropI]
  | cons d ds ih => simpa [dropI] using ih
theorem headI_vcode (i : ℕ) (r : List Bool) : headI (vcode i ++ r) = vcode i := by
  simpa [vcode] using headI_digits i.bits true r
theorem dropI_vcode (i : ℕ) (r : List Bool) : dropI (vcode i ++ r) = r := by
  simpa [vcode] using dropI_digits i.bits true r
theorem encodeLiteral_eq (l : Literal) : encodeLiteral l = true :: l.2 :: vcode l.1 := by
  simp [encodeLiteral, vcode]
theorem headI_lit (l : Literal) (r : List Bool) :
    headI (encodeLiteral l ++ r) = encodeLiteral l := by
  simp [encodeLiteral_eq, headI, headI_vcode]
theorem dropI_lit (l : Literal) (r : List Bool) : dropI (encodeLiteral l ++ r) = r := by
  simp [encodeLiteral_eq, dropI, dropI_vcode]
theorem vcode_bit (b : Bool) (n : ℕ) (h : n = 0 → b = true) :
    vcode (Nat.bit b n) = true :: b :: vcode n := by
  simp [vcode, Nat.bits_append_bit n b h]
theorem vcode_zero : vcode 0 = [false, true] := by simp [vcode]
theorem bflag_length (b : Bool) : (bflag b).length ≤ 1 := by cases b <;> simp [bflag]

theorem memStep_length (s : List Bool) : (memStep s).length ≤ s.length + 3 := by
  have h1 := unpairB_length s
  have h2 := unpairB_length (unpairB s).2
  have h3 := dropI_length (unpairB (unpairB s).2).1
  have h4 := bflag_length (decide (headI (unpairB (unpairB s).2).1 = (unpairB s).1))
  simp only [memStep, pairB_length, List.length_append]
  omega
theorem memStep_pair (c r fl : List Bool) :
    memStep (pairB c (pairB r fl)) =
      pairB c (pairB (dropI r) (fl ++ bflag (decide (headI r = c)))) := by
  simp [memStep, unpairB_pairB]
theorem memStep_iter (c : List Bool) (k : ℕ) : ∀ r fl : List Bool, ∃ fl' : List Bool,
    memStep^[k] (pairB c (pairB r fl)) = pairB c (pairB (dropI^[k] r) fl') ∧
      (fl' = [] ↔ fl = [] ∧ ∀ j < k, headI (dropI^[j] r) ≠ c) := by
  induction k with
  | zero => intro r fl; exact ⟨fl, rfl, by simp⟩
  | succ k ih =>
    intro r fl
    obtain ⟨fl', h1, h2⟩ := ih (dropI r) (fl ++ bflag (decide (headI r = c)))
    refine ⟨fl', ?_, ?_⟩
    · rw [Function.iterate_succ_apply, memStep_pair, h1, Function.iterate_succ_apply]
    · rw [h2, List.append_eq_nil_iff, bflag_eq_nil, Nat.forall_lt_succ_left, and_assoc]
      simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply,
        decide_eq_false_iff_not]

theorem memB_iff (c w : List Bool) :
    memB c w = true ↔ ∃ j < w.length, headI (dropI^[j] w) = c := by
  obtain ⟨fl', h1, h2⟩ := memStep_iter c w.length w []
  rw [memB, h1]
  simp only [unpairB_pairB, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, h2, true_and,
    not_forall, not_not, exists_prop]
theorem isEnd_lit (l : Literal) (r : List Bool) : isEnd (encodeLiteral l ++ r) = false := by
  simp [encodeLiteral_eq, isEnd]

def nIt : CNF → ℕ
  | [] => 0
  | c :: φ => nIt φ + (c.length + 1)
theorem length_le_flatMap_lit (c : Clause) : c.length ≤ (c.flatMap encodeLiteral).length := by
  induction c with
  | nil => simp
  | cons l c ih => simp [encodeLiteral_eq]; omega
theorem nIt_le (φ : CNF) : nIt φ ≤ (encodeCNF φ).length := by
  induction φ with
  | nil => simp [nIt]
  | cons c φ ih =>
    have := length_le_flatMap_lit c
    simp only [nIt, encodeCNF, encodeClause, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢
    omega
theorem foldl_dead (s : List Bool) : s.foldl wfD .dead = .dead := by
  induction s with
  | nil => rfl
  | cons x s ih => simpa [wfD] using ih

theorem foldl_vcode (n : ℕ) : ∀ r : List Bool,
    (vcode n ++ r).foldl wfD .c = r.foldl wfD .b ∧
      (n ≠ 0 → (vcode n ++ r).foldl wfD .d = r.foldl wfD .b) := by
  induction n using Nat.binaryRec' with
  | zero => intro r; simp [vcode_zero, wfD]
  | bit b n h ih =>
    intro r
    obtain ⟨ih1, ih2⟩ := ih r
    rw [vcode_bit b n h]
    cases b
    · have hn : n ≠ 0 := fun h0 => by simpa using h h0
      simp [wfD, ih2 hn]
    · simp [wfD, ih1]
theorem foldl_lit (l : Literal) (r : List Bool) :
    (encodeLiteral l ++ r).foldl wfD .a = r.foldl wfD .b ∧
      (encodeLiteral l ++ r).foldl wfD .b = r.foldl wfD .b := by
  simp [encodeLiteral_eq, wfD, (foldl_vcode l.1 r).1]
theorem foldl_clause (c : Clause) (r : List Bool) :
    (encodeClause c ++ r).foldl wfD .a = r.foldl wfD .a ∧
      (encodeClause c ++ r).foldl wfD .b = r.foldl wfD .a := by
  induction c with
  | nil => simp [encodeClause, wfD]
  | cons l c ih =>
    have e : encodeClause (l :: c) ++ r = encodeLiteral l ++ (encodeClause c ++ r) := by
      simp [encodeClause]
    rw [e, (foldl_lit l _).1, (foldl_lit l _).2, ih.2]
    exact ⟨rfl, rfl⟩
theorem foldl_cnf (φ : CNF) : (encodeCNF φ).foldl wfD .a = .a := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    have e : encodeCNF (c :: φ) = encodeClause c ++ encodeCNF φ := by simp [encodeCNF]
    rw [e, (foldl_clause c _).1, ih]

def Good : WS → List Bool → Prop
  | .a, s => ∃ φ : CNF, s = encodeCNF φ
  | .b, s => ∃ (c : Clause) (φ : CNF), s = encodeClause c ++ encodeCNF φ
  | .c, s => ∃ (n : ℕ) (c : Clause) (φ : CNF), s = vcode n ++ (encodeClause c ++ encodeCNF φ)
  | .d, s => ∃ (n : ℕ) (c : Clause) (φ : CNF),
      n ≠ 0 ∧ s = vcode n ++ (encodeClause c ++ encodeCNF φ)
  | _, _ => True
theorem enc_cons_cons (n : ℕ) (p : Bool) (c : Clause) (φ : CNF) :
    true :: p :: (vcode n ++ (encodeClause c ++ encodeCNF φ)) =
      encodeClause ((n, p) :: c) ++ encodeCNF φ := by
  simp [encodeClause, encodeLiteral_eq]
theorem good_of_accept : ∀ (s : List Bool) (q : WS), s.foldl wfD q = .a → Good q s
  | [], q, h => by
    cases q <;> first | trivial | exact ⟨[], rfl⟩
  | [x], q, h => by
    cases q <;> first | trivial | (cases x <;> simp [wfD] at h)
  | x :: y :: r, q, h => by
    have ih := good_of_accept r
    cases q
    case abT | abF | cT | cF | dead => trivial
    case a =>
      cases x
      · cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
        · obtain ⟨φ, rfl⟩ := ih _ h
          exact ⟨[] :: φ, by simp [encodeCNF, encodeClause]⟩
        · exact absurd h (by decide)
      · simp only [List.foldl_cons, wfD] at h
        obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨((n, y) :: c) :: φ, by rw [enc_cons_cons]; simp [encodeCNF]⟩
    case b =>
      cases x
      · cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
        · obtain ⟨φ, rfl⟩ := ih _ h
          exact ⟨[], φ, by simp [encodeClause]⟩
        · exact absurd h (by decide)
      · simp only [List.foldl_cons, wfD] at h
        obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨(n, y) :: c, φ, enc_cons_cons _ _ _ _⟩
    case c =>
      cases x <;> cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
      · exact absurd h (by decide)
      · obtain ⟨c, φ, rfl⟩ := ih _ h
        exact ⟨0, c, φ, by simp [vcode_zero]⟩
      · obtain ⟨n, c, φ, hn, rfl⟩ := ih _ h
        exact ⟨Nat.bit false n, c, φ, by rw [vcode_bit false n (fun h0 => absurd h0 hn)]; rfl⟩
      · obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨Nat.bit true n, c, φ, by rw [vcode_bit true n (fun _ => rfl)]; rfl⟩
    case d =>
      cases x <;> cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · obtain ⟨n, c, φ, hn, rfl⟩ := ih _ h
        exact ⟨Nat.bit false n, c, φ, by simp [hn],
          by rw [vcode_bit false n (fun h0 => absurd h0 hn)]; rfl⟩
      · obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨Nat.bit true n, c, φ, by simp,
          by rw [vcode_bit true n (fun _ => rfl)]; rfl⟩

theorem wfB_iff (x : List Bool) : wfB x = true ↔ ∃ φ : CNF, encodeCNF φ = x := by
  rw [wfB, decide_eq_true_iff]
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := good_of_accept x .a h
    exact ⟨φ, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact foldl_cnf φ

theorem wfB_eq_fstRun (x : List Bool) :
    bflag (wfB x) =
      fstRun (fun (q : WS) (a : Bool) => (wfD q a, (none : Option Bool)))
        (fun q => if q = WS.a then some true else none) WS.a x := by
  have key : ∀ (s : List Bool) (q : WS),
      fstRun (fun (q : WS) (a : Bool) => (wfD q a, (none : Option Bool)))
        (fun q => if q = WS.a then some true else none) q s =
      bflag (decide (s.foldl wfD q = .a)) := by
    intro s
    induction s with
    | nil => intro q; by_cases hq : q = .a <;> simp [fstRun, bflag, hq]
    | cons a s ih =>
      intro q
      simp only [fstRun, Option.toList_none, List.nil_append, List.foldl_cons]
      exact ih _
  rw [key, wfB]
theorem dropI_iter_nil (j : ℕ) : dropI^[j] [] = [] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih
end PEqualNP.Library.SearchHelpers.SatV

namespace PEqualNP.Library.SearchHelpers.TwoSat
open PEqualNP.Search PEqualNP.Library.Universal PEqualNP.Library.SearchHelpers.SatV

def encL (L : List Literal) : List Bool := L.flatMap encodeLiteral
theorem encL_append (L L' : List Literal) : encL (L ++ L') = encL L ++ encL L' := by
  simp [encL]

def negI (it : List Bool) : List Bool :=
  sel (bflag (polB it)) (true :: true :: it.tail.tail) (true :: false :: it.tail.tail)
theorem negI_lit (l : Literal) : negI (encodeLiteral l) = encodeLiteral (neg l) := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [negI, encodeLiteral_eq, polB, bflag, neg]
theorem dropI_iter_encL (j : ℕ) : ∀ L : List Literal,
    dropI^[j] (encL L) = encL (L.drop j) := by
  induction j with
  | zero => intro L; rfl
  | succ j ih =>
    intro L
    cases L with
    | nil => simpa [encL] using dropI_iter_nil (j + 1)
    | cons l L =>
      rw [Function.iterate_succ_apply, encL, List.flatMap_cons, dropI_lit]
      exact ih L
theorem length_le_encL (L : List Literal) : L.length ≤ (encL L).length :=
  length_le_flatMap_lit L
theorem encodeLiteral_injective : Function.Injective encodeLiteral := by
  intro l l' h
  have h' : encodeLiteral l ++ [] = encodeLiteral l' ++ [] := by simpa using h
  exact (literal_append_inj l l' [] [] h').1
theorem encodeLiteral_ne_nil (l : Literal) : encodeLiteral l ≠ [] := by
  simp [encodeLiteral_eq]
theorem memB_encL (l : Literal) (L : List Literal) :
    memB (encodeLiteral l) (encL L) = true ↔ l ∈ L := by
  rw [memB_iff]
  constructor
  · rintro ⟨j, -, h⟩
    rw [dropI_iter_encL] at h
    cases hd : L.drop j with
    | nil =>
      rw [hd] at h
      exact absurd h.symm (encodeLiteral_ne_nil l)
    | cons v t =>
      rw [hd, encL, List.flatMap_cons, headI_lit] at h
      have hv : v ∈ L.drop j := by rw [hd]; exact List.mem_cons_self
      rw [← encodeLiteral_injective h]
      exact List.mem_of_mem_drop hv
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    refine ⟨j, lt_of_lt_of_le hj (length_le_encL L), ?_⟩
    rw [dropI_iter_encL, List.drop_eq_getElem_cons hj, encL, List.flatMap_cons, headI_lit]
theorem memB_encL_eq (l : Literal) (L : List Literal) :
    memB (encodeLiteral l) (encL L) = decide (l ∈ L) := by
  rw [Bool.eq_iff_iff, memB_encL, decide_eq_true_iff]

def fw (h g L : List Bool) : List Bool := sel (bflag (memB (negI h) L)) [] g
theorem fw_lit (a b : Literal) (L : List Literal) :
    fw (encodeLiteral a) (encodeLiteral b) (encL L) = encL (if neg a ∈ L then [b] else []) := by
  rw [fw, negI_lit, memB_encL_eq]
  by_cases h : neg a ∈ L <;> simp [h, bflag, encL]
theorem fw_length (h g L : List Bool) : (fw h g L).length ≤ g.length := by
  unfold fw sel
  split <;> simp

def binP (F L : List Bool) : List Bool :=
  pairB (dropI (dropI (dropI F)) ++ (headI F ++ (headI (dropI F) ++ headI (dropI (dropI F)))))
    (L ++ (fw (headI F) (headI (dropI F)) L ++ fw (headI (dropI F)) (headI F) L))

def unitP (F L : List Bool) : List Bool :=
  pairB (dropI (dropI F) ++ (headI F ++ headI (dropI F))) (L ++ fw (headI F) (headI F) L)

def stepP (F L : List Bool) : List Bool :=
  sel (bflag (isEnd (dropI F))) (binP F L) (unitP F L)

def stepS (s : List Bool) : List Bool := stepP (unpairB s).1 (unpairB s).2
theorem enc_cons (c : Clause) (φ : CNF) :
    encodeCNF (c :: φ) = encodeClause c ++ encodeCNF φ := by
  simp [encodeCNF]
theorem headI_end (r : List Bool) : headI (false :: false :: r) = [false, false] := rfl
theorem dropI_end (r : List Bool) : dropI (false :: false :: r) = r := rfl
theorem stepP_nil (L : List Bool) : stepP [] L = pairB [] L := by
  simp [stepP, binP, dropI, headI, isEnd, bflag, fw, sel]
theorem stepP_unit (a : Literal) (F : CNF) (L : List Literal) :
    stepP (encodeCNF ([a] :: F)) (encL L) =
      pairB (encodeCNF (F ++ [[a]])) (encL (L ++ forced [a] L)) := by
  have e : encodeCNF ([a] :: F) = encodeLiteral a ++ (false :: false :: encodeCNF F) := by
    simp [encodeCNF, encodeClause]
  have e2 : encodeCNF (F ++ [[a]]) = encodeCNF F ++ (encodeLiteral a ++ [false, false]) := by
    simp [encodeCNF, encodeClause]
  rw [stepP, unitP, e, dropI_lit, headI_lit, headI_end, dropI_end, fw_lit, e2, encL_append]
  simp [isEnd, bflag, forced]
theorem stepP_bin (a b : Literal) (F : CNF) (L : List Literal) :
    stepP (encodeCNF ([a, b] :: F)) (encL L) =
      pairB (encodeCNF (F ++ [[a, b]])) (encL (L ++ forced [a, b] L)) := by
  have e : encodeCNF ([a, b] :: F) =
      encodeLiteral a ++ (encodeLiteral b ++ (false :: false :: encodeCNF F)) := by
    simp [encodeCNF, encodeClause]
  have e2 : encodeCNF (F ++ [[a, b]]) =
      encodeCNF F ++ (encodeLiteral a ++ (encodeLiteral b ++ [false, false])) := by
    simp [encodeCNF, encodeClause]
  rw [stepP, binP, e, dropI_lit, headI_lit, isEnd_lit, dropI_lit, headI_lit, headI_end,
    dropI_end, fw_lit, fw_lit, e2, encL_append, forced, encL_append]
  simp [bflag]
theorem stepS_rot (F : CNF) (hw : ∀ c ∈ F, c.length = 1 ∨ c.length = 2) (L : List Literal) :
    stepS (pairB (encodeCNF F) (encL L)) =
      pairB (encodeCNF (rot (F, L)).1) (encL (rot (F, L)).2) := by
  rw [stepS, unpairB_pairB]
  match F, hw with
  | [], _ => exact stepP_nil _
  | [] :: _, h => simpa using h [] List.mem_cons_self
  | [a] :: F, _ => exact stepP_unit a F L
  | [a, b] :: F, _ => exact stepP_bin a b F L
  | (_ :: _ :: _ :: _) :: _, h => simpa using h _ List.mem_cons_self
theorem rot_width (s : CNF × List Literal) (hw : ∀ c ∈ s.1, c.length = 1 ∨ c.length = 2) :
    ∀ c ∈ (rot s).1, c.length = 1 ∨ c.length = 2 := by
  obtain ⟨F, L⟩ := s
  cases F with
  | nil => exact hw
  | cons c F =>
    intro c' hc'
    simp only [rot, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc' | rfl
    · exact hw c' (List.mem_cons_of_mem _ hc')
    · exact hw c' List.mem_cons_self
theorem stepS_iter (N : ℕ) : ∀ (s : CNF × List Literal),
    (∀ c ∈ s.1, c.length = 1 ∨ c.length = 2) →
    stepS^[N] (pairB (encodeCNF s.1) (encL s.2)) =
      pairB (encodeCNF (rot^[N] s).1) (encL (rot^[N] s).2) := by
  induction N with
  | zero => intro s _; rfl
  | succ N ih =>
    intro s hw
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepS_rot s.1 hw s.2]
    exact ih (rot s) (rot_width s hw)

def closS (x a : List Bool) : List Bool :=
  (unpairB (stepS^[(mulU x x).length] (pairB x a))).2
theorem closS_enc (φ : CNF) (hw : ∀ c ∈ φ, c.length = 1 ∨ c.length = 2) (a : Literal) :
    closS (encodeCNF φ) (encodeLiteral a) =
      encL (clos ((encodeCNF φ).length * (encodeCNF φ).length) φ a) := by
  have e : encodeLiteral a = encL [a] := by simp [encL]
  have h := stepS_iter ((encodeCNF φ).length * (encodeCNF φ).length) (φ, [a]) hw
  rw [closS, e]
  simp only [mulU, un_length]
  rw [h, unpairB_pairB]
  rfl

def badI (x it : List Bool) : Bool :=
  memB (negI it) (closS x it) && memB it (closS x (negI it))
theorem badI_enc (φ : CNF) (hw : ∀ c ∈ φ, c.length = 1 ∨ c.length = 2) (l : Literal) :
    badI (encodeCNF φ) (encodeLiteral l) = true ↔
      (neg l ∈ clos ((encodeCNF φ).length * (encodeCNF φ).length) φ l ∧
        l ∈ clos ((encodeCNF φ).length * (encodeCNF φ).length) φ (neg l)) := by
  rw [badI, negI_lit, closS_enc φ hw, closS_enc φ hw, Bool.and_eq_true, memB_encL, memB_encL]

def chkStep (s : List Bool) : List Bool :=
  pairB (unpairB s).1 (pairB (dropI (unpairB (unpairB s).2).1)
    ((unpairB (unpairB s).2).2 ++ sel (unpairB (unpairB s).2).1 []
      (sel (bflag (isEnd (unpairB (unpairB s).2).1))
        (bflag (badI (unpairB s).1 (headI (unpairB (unpairB s).2).1))) [])))
theorem chkStep_lit (x : List Bool) (l : Literal) (r b : List Bool) :
    chkStep (pairB x (pairB (encodeLiteral l ++ r) b)) =
      pairB x (pairB r (b ++ bflag (badI x (encodeLiteral l)))) := by
  have hne : encodeLiteral l ++ r ≠ [] := by simp [encodeLiteral_eq]
  simp only [chkStep, unpairB_pairB, dropI_lit, headI_lit, isEnd_lit]
  simp [sel, bflag, hne]
theorem chkStep_end (x r b : List Bool) :
    chkStep (pairB x (pairB (false :: false :: r) b)) = pairB x (pairB r b) := by
  simp [chkStep, unpairB_pairB, dropI, isEnd, bflag, sel]
theorem chkStep_nil (x b : List Bool) :
    chkStep (pairB x (pairB [] b)) = pairB x (pairB [] b) := by
  simp [chkStep, unpairB_pairB, dropI, sel]
theorem chkStep_nil_iter (x b : List Bool) (k : ℕ) :
    chkStep^[k] (pairB x (pairB [] b)) = pairB x (pairB [] b) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, chkStep_nil, ih]
theorem chkStep_clause (x : List Bool) : ∀ (c : Clause) (r b : List Bool), ∃ b' : List Bool,
    chkStep^[c.length + 1] (pairB x (pairB (encodeClause c ++ r) b)) = pairB x (pairB r b') ∧
      (b' = [] ↔ b = [] ∧ ∀ l ∈ c, badI x (encodeLiteral l) = false) := by
  intro c
  induction c with
  | nil =>
    intro r b
    refine ⟨b, ?_, by simp⟩
    simp [encodeClause, chkStep_end]
  | cons l c ih =>
    intro r b
    obtain ⟨b', h1, h2⟩ := ih r (b ++ bflag (badI x (encodeLiteral l)))
    refine ⟨b', ?_, ?_⟩
    · have e : encodeClause (l :: c) ++ r = encodeLiteral l ++ (encodeClause c ++ r) := by
        simp [encodeClause]
      rw [List.length_cons, Function.iterate_succ_apply, e, chkStep_lit, h1]
    · rw [h2]
      simp only [List.append_eq_nil_iff, bflag_eq_nil, List.mem_cons, forall_eq_or_imp,
        and_assoc]
theorem chkStep_cnf (x : List Bool) : ∀ (ψ : CNF) (b : List Bool), ∃ b' : List Bool,
    chkStep^[nIt ψ] (pairB x (pairB (encodeCNF ψ) b)) = pairB x (pairB [] b') ∧
      (b' = [] ↔ b = [] ∧ ∀ c ∈ ψ, ∀ l ∈ c, badI x (encodeLiteral l) = false) := by
  intro ψ
  induction ψ with
  | nil => intro b; exact ⟨b, rfl, by simp⟩
  | cons c ψ ih =>
    intro b
    obtain ⟨b1, h1, h2⟩ := chkStep_clause x c (encodeCNF ψ) b
    obtain ⟨b', h3, h4⟩ := ih b1
    refine ⟨b', ?_, ?_⟩
    · rw [nIt, Function.iterate_add_apply, enc_cons, h1, h3]
    · rw [h4, h2]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

def chkB (x : List Bool) : Bool :=
  (unpairB (unpairB (chkStep^[x.length] (pairB x (pairB x [])))).2).2.isEmpty
theorem chkB_enc (φ : CNF) :
    chkB (encodeCNF φ) = true ↔
      ∀ c ∈ φ, ∀ l ∈ c, badI (encodeCNF φ) (encodeLiteral l) = false := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' (nIt_le φ)
  obtain ⟨b', h1, h2⟩ := chkStep_cnf (encodeCNF φ) φ []
  rw [chkB, he, Function.iterate_add_apply, h1, chkStep_nil_iter]
  simp only [unpairB_pairB]
  rw [List.isEmpty_iff, h2]
  simp

def w2 : ℕ → List Bool → Bool
  | _, [] => true
  | _, [_] => false
  | n, true :: _ :: r => w2 n r
  | n, false :: false :: r => decide (0 < n) && w2 0 r
  | n, false :: true :: r => decide (n < 2) && w2 (n + 1) r
theorem w2_digits (n : ℕ) (ds r : List Bool) :
    w2 n ((ds.flatMap fun d => [true, d]) ++ r) = w2 n r := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [w2, ih]
theorem w2_literal (n : ℕ) (l : Literal) (r : List Bool) :
    w2 n (encodeLiteral l ++ r) = (decide (n < 2) && w2 (n + 1) r) := by
  have h : encodeLiteral l ++ r =
      true :: l.2 :: ((l.1.bits.flatMap fun d => [true, d]) ++ false :: true :: r) := by
    simp [encodeLiteral]
  rw [h, w2, w2_digits, w2]
theorem w2_clause (r : List Bool) : ∀ (c : Clause) (n : ℕ), n ≤ 2 →
    w2 n (encodeClause c ++ r) =
      (decide (0 < n + c.length ∧ n + c.length ≤ 2) && w2 0 r)
  | [], n, hn => by
    have h : encodeClause [] ++ r = false :: false :: r := by simp [encodeClause]
    rw [h, w2]
    simp [hn]
  | l :: c, n, hn => by
    have h : encodeClause (l :: c) ++ r = encodeLiteral l ++ (encodeClause c ++ r) := by
      simp [encodeClause]
    rw [h, w2_literal]
    by_cases h2 : n < 2
    · rw [w2_clause r c (n + 1) (by omega)]
      have e : (0 < n + 1 + c.length ∧ n + 1 + c.length ≤ 2) ↔
          (0 < n + (l :: c).length ∧ n + (l :: c).length ≤ 2) := by
        simp only [List.length_cons]; omega
      rw [decide_eq_true h2, Bool.true_and, decide_eq_decide.2 e]
    · have e : ¬ (0 < n + (l :: c).length ∧ n + (l :: c).length ≤ 2) := by
        simp only [List.length_cons]; omega
      rw [decide_eq_false h2, decide_eq_false e]
      rfl
theorem w2_cnf : ∀ φ : CNF,
    w2 0 (encodeCNF φ) = true ↔ ∀ c ∈ φ, c.length = 1 ∨ c.length = 2
  | [] => by simp [encodeCNF, w2]
  | c :: φ => by
    rw [enc_cons, w2_clause _ c 0 (by omega)]
    have e : (0 < 0 + c.length ∧ 0 + c.length ≤ 2) ↔ (c.length = 1 ∨ c.length = 2) := by omega
    rw [Bool.and_eq_true, decide_eq_true_iff, w2_cnf φ, e]
    simp
theorem size_le (φ : CNF) :
    (φ.flatMap id).length + 2 * φ.length ≤ (encodeCNF φ).length := by
  induction φ with
  | nil => simp [encodeCNF]
  | cons c φ ih =>
    have := length_le_flatMap_lit c
    simp only [encodeCNF, encodeClause, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil, id_eq] at ih ⊢
    omega
theorem rounds_le (φ : CNF) :
    φ.length * ((φ.flatMap id).length + 1) ≤ (encodeCNF φ).length * (encodeCNF φ).length := by
  have h := size_le φ
  rcases Nat.eq_zero_or_pos φ.length with h0 | h0
  · rw [h0]; simp
  · exact Nat.mul_le_mul (by omega) (by omega)

def dec (x : List Bool) : Bool := wfB x && (w2 0 x && chkB x)
theorem dec_enc (φ : CNF) (hw : ∀ c ∈ φ, c.length = 1 ∨ c.length = 2) :
    chkB (encodeCNF φ) = true ↔ Satisfiable φ := by
  rw [chkB_enc, sat_iff hw (rounds_le φ)]
  refine forall_congr' (fun c => forall_congr' (fun _ => forall_congr' (fun l =>
    forall_congr' (fun _ => ?_))))
  rw [← badI_enc φ hw l]
  simp
theorem dec_iff (x : List Bool) : dec x = true ↔ x ∈ KSAT 2 := by
  simp only [dec, Bool.and_eq_true]
  constructor
  · rintro ⟨hwf, hw, hc⟩
    obtain ⟨φ, rfl⟩ := (wfB_iff x).1 hwf
    have hw' := (w2_cnf φ).1 hw
    refine ⟨φ, fun c hc => ?_, rfl, (dec_enc φ hw').1 hc⟩
    rcases hw' c hc with h | h <;> omega
  · rintro ⟨φ, hk, rfl, hs⟩
    have hw' : ∀ c ∈ φ, c.length = 1 ∨ c.length = 2 := by
      intro c hc
      have h1 := hk c hc
      have h2 : c ≠ [] := by
        rintro rfl
        obtain ⟨σ, hσ⟩ := hs
        have := List.all_eq_true.1 hσ [] hc
        simp [Clause.eval] at this
      have h3 : 0 < c.length := List.length_pos_iff.2 h2
      omega
    exact ⟨(wfB_iff _).2 ⟨φ, rfl⟩, (w2_cnf φ).2 hw', (dec_enc φ hw').2 hs⟩
end PEqualNP.Library.SearchHelpers.TwoSat

namespace PEqualNP.Library.Machines
open Turing
section update
variable {ι : Type} [DecidableEq ι] {β : ι → Type}
theorem update3_fst (E : ∀ i, β i) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (x x' : β a) (y : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) a x' =
      Function.update (Function.update (Function.update E a x') b y) c z := by
  rw [Function.update_comm hac.symm, Function.update_comm hab.symm, Function.update_idem]
theorem update3_snd (E : ∀ i, β i) {a b c : ι} (hbc : b ≠ c)
    (x : β a) (y y' : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) b y' =
      Function.update (Function.update (Function.update E a x) b y') c z := by
  rw [Function.update_comm hbc.symm, Function.update_idem]
end update
variable (M1 M2 : FinTM2)

abbrev CK : Type := Option (M1.K ⊕ M2.K)

abbrev CΓ : CK M1 M2 → Type
  | none => M2.Γ M2.k₀
  | some (Sum.inl k) => M1.Γ k
  | some (Sum.inr k) => M2.Γ k

abbrev CΛ : Type := M1.Λ ⊕ M2.Λ ⊕ Bool

abbrev Cσ : Type := M1.σ × M2.σ × Option (M2.Γ M2.k₀)
variable {M1 M2}

def tr1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (tr1 q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .load a q => .load (fun s => (a s.1, s.2)) (tr1 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr1 q₁) (tr1 q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

def tr2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (tr2 q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (tr2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr2 q₁) (tr2 q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt
variable (M1 M2)

def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) :
    Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop (some (Sum.inl M1.k₁)) (fun s o => (s.1, s.2.1, o.map φ))
      (.branch (fun s => s.2.2.isSome)
        (.push none (fun s => s.2.2.getD d) (.goto fun _ => Sum.inr (Sum.inr false)))
        (.goto fun _ => Sum.inr (Sum.inr true)))

def tB : Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop none (fun s o => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2.isSome)
        (.push (some (Sum.inr M2.k₀)) (fun s => s.2.2.getD d)
          (.goto fun _ => Sum.inr (Sum.inr true)))
        (.goto fun _ => Sum.inr (Sum.inl M2.main)))

def prog (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) :
    CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | Sum.inl l => tr1 (M1.m l)
  | Sum.inr (Sum.inl l) => tr2 (M2.m l)
  | Sum.inr (Sum.inr false) => tA M1 M2 φ d
  | Sum.inr (Sum.inr true) => tB M1 M2 d

def comp (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) : FinTM2 :=
  haveI := M1.kFin
  haveI := M2.kFin
  haveI := M1.ΛFin
  haveI := M2.ΛFin
  haveI := M1.σFin
  haveI := M2.σFin
  haveI := M2.Γk₀Fin
  { K := CK M1 M2
    k₀ := some (Sum.inl M1.k₀)
    k₁ := some (Sum.inr M2.k₁)
    Γ := CΓ M1 M2
    Λ := CΛ M1 M2
    main := Sum.inl M1.main
    σ := Cσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := prog M1 M2 φ d }
variable {M1 M2}

def embStk1 (S : ∀ k, List (M1.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl k) => S k
  | some (Sum.inr _) => []

def embStk2 (S : ∀ k, List (M2.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl _) => []
  | some (Sum.inr k) => S k
theorem embStk1_update (S : ∀ k, List (M1.Γ k)) (k : M1.K) (x : List (M1.Γ k)) :
    (embStk1 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk1 S) (some (Sum.inl k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
theorem embStk2_update (S : ∀ k, List (M2.Γ k)) (k : M2.K) (x : List (M2.Γ k)) :
    (embStk2 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk2 S) (some (Sum.inr k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]
theorem embStk1_nil :
    (embStk1 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl
theorem embStk2_nil :
    (embStk2 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl

def emb1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c : TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, w), embStk1 c.stk⟩

def emb2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (u, c.var, b), embStk2 c.stk⟩
theorem sim1 (w : M2.σ × Option (M2.Γ M2.k₀)) (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ)
    (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (tr1 q) ((v, w) : Cσ M1 M2) (embStk1 S) = emb1 w (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk1_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk1_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr1, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
theorem sim2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ)
    (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (tr2 q) ((u, v, b) : Cσ M1 M2) (embStk2 S) = emb2 u b (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk2_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk2_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr2, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))
theorem step1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M1.Γ M1.Λ M1.σ)
    (h : TM2.step M1.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb1 w c) = some (emb1 w c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim1 w (M1.m l) v S)
theorem step2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M2.Γ M2.Λ M2.σ)
    (h : TM2.step M2.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb2 u b c) = some (emb2 u b c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim2 u b (M2.m l) v S)

def st (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) : ∀ k, List (CΓ M1 M2 k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some (Sum.inl M1.k₁)) l) none t) (some (Sum.inr M2.k₀)) u
theorem st_fst (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) = l := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]
theorem st_snd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) none = t := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_self]
theorem st_thd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) = u := by
  unfold st
  rw [Function.update_self]
theorem st_set_fst (l l' : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l' = st l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _
theorem st_set_snd (l : List (M1.Γ M1.k₁)) (t t' u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) none t' = st l t' u :=
  update3_snd _ (by simp) _ _ _ _
theorem st_set_thd (l : List (M1.Γ M1.k₁)) (t u u' : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u' = st l t u' :=
  Function.update_idem _ _ _
theorem st_start (l : List (M1.Γ M1.k₁)) :
    (st l [] [] : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l := by
  unfold st
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
theorem st_end (u : List (M2.Γ M2.k₀)) :
    (st [] [] u : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u := by
  unfold st
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Machines
open Turing
variable {M1 M2 : FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)
abbrev CCfg (M1 M2 : FinTM2) : Type := TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
theorem stepA_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M1.Γ M1.k₁) (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
    Option.getD_some]
  rw [st_set_fst, st_snd, st_set_snd]
theorem stepA_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] t u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false]
  rw [st_set_fst]
theorem stepB_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M2.Γ M2.k₀) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
  rw [st_set_snd, st_thd, st_set_thd]
theorem stepB_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] [] u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] u⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [st_set_snd]
theorem loopA (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (u : List (M2.Γ M2.k₀)) :
    ∀ (l : List (M1.Γ M1.k₁)) (t : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[l.length + 1]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st l t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] ((l.map φ).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact stepA_nil φ dd v1 v2 b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ :=
      stepA_cons φ dd v1 v2 b x l t u
    rw [e, ih]
    simp
theorem loopB (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) :
    ∀ (t u : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[t.length + 1]
          (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] (t.reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact stepB_nil φ dd v1 v2 b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ :=
      stepB_cons φ dd v1 v2 b x t u
    rw [e, ih]
    simp

theorem transfer (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (v1 : M1.σ) (v2 : M2.σ) (o : List (M1.Γ M1.k₁)) :
    ∃ n, n ≤ 2 * o.length + 2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, none),
            Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
            CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none),
          Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))
            (o.map φ)⟩ := by
  cases d with
  | none =>
    have := hd rfl
    have ho : o = [] := by
      cases o with
      | nil => rfl
      | cons x _ => exact (IsEmpty.false (φ x)).elim
    subst ho
    refine ⟨1, by omega, ?_⟩
    show some _ = some _
    simp only [prog, tA, TM2.stepAux, List.map_nil]
    rw [Function.update_eq_self_iff.mpr rfl, Function.update_eq_self_iff.mpr rfl]
  | some dd =>
    refine ⟨((o.map φ).reverse ++ []).length + 1 + (o.length + 1), by simp; omega, ?_⟩
    rw [Function.iterate_add_apply, ← st_start, loopA, loopB, ← st_end]
    simp
theorem emb1_init (d : Option (M2.Γ M2.k₀)) (i : List (M1.Γ M1.k₀)) :
    emb1 (M2.initialState, none) (initList M1 i) = initList (comp M1 M2 φ d) i := by
  rw [initList_eq]
  refine Eq.trans ?_ (initList_eq (comp M1 M2 φ d) i).symm
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl
theorem emb1_halt (w : M2.σ × Option (M2.Γ M2.k₀)) (o : List (M1.Γ M1.k₁)) :
    emb1 w (haltList M1 o) =
      (⟨some (Sum.inr (Sum.inr false)), (M1.initialState, w),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
        CCfg M1 M2) := by
  rw [haltList_eq]
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl
theorem emb2_init (u : M1.σ) (i : List (M2.Γ M2.k₀)) :
    emb2 u none (initList M2 i) =
      (⟨some (Sum.inr (Sum.inl M2.main)), (u, M2.initialState, none),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) i⟩ :
        CCfg M1 M2) := by
  rw [initList_eq]
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl
theorem emb2_halt (d : Option (M2.Γ M2.k₀)) (o : List (M2.Γ M2.k₁)) :
    emb2 M1.initialState none (haltList M2 o) = haltList (comp M1 M2 φ d) o := by
  rw [haltList_eq]
  refine Eq.trans ?_ (haltList_eq (comp M1 M2 φ d) o).symm
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl

theorem comp_run (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (i : List (M1.Γ M1.k₀)) (o1 : List (M1.Γ M1.k₁)) (o2 : List (M2.Γ M2.k₁)) (s1 s2 : ℕ)
    (h1 : (flip bind (TM2.step M1.m))^[s1] (some (initList M1 i)) = some (haltList M1 o1))
    (h2 : (flip bind (TM2.step M2.m))^[s2] (some (initList M2 (o1.map φ))) =
      some (haltList M2 o2)) :
    ∃ n, n ≤ s1 + (2 * o1.length + 2) + s2 ∧ o1.length ≤ i.length + maxPush M1 * s1 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n] (some (initList (comp M1 M2 φ d) i)) =
        some (haltList (comp M1 M2 φ d) o2) := by
  have p1 := simulate (TM2.step M1.m) (TM2.step (prog M1 M2 φ d))
    (emb1 (M2.initialState, none)) (step1 φ d _) s1 _ _ h1
  rw [emb1_init φ d, emb1_halt] at p1
  obtain ⟨nt, hnt, pt⟩ := transfer φ d hd M1.initialState M2.initialState o1
  have p2 := simulate (TM2.step M2.m) (TM2.step (prog M1 M2 φ d))
    (emb2 M1.initialState none) (step2 φ d _ _) s2 _ _ h2
  rw [emb2_init, emb2_halt φ d] at p2
  refine ⟨s2 + (nt + s1), by omega, ?_, ?_⟩
  · have := run_length M1 M1.k₁ s1 _ _ h1
    rw [haltList_eq, initList_eq] at this
    simp only [Function.update_self] at this
    refine this.trans (Nat.add_le_add_right ?_ _)
    by_cases h : M1.k₁ = M1.k₀
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]; simp
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, p1, pt, p2]
    rfl

theorem comp_polyTime {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (c1 : TM2ComputableInPolyTime ea eb f)
    (c2 : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun a => g (f a))) := by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let T : Polynomial ℕ :=
    c1.time + (Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time) +
      Polynomial.C 2) +
      c2.time.comp (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time)
  have key : ∀ a, ∃ n, n ≤ T.eval (ea a).length ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    have r1 := c1.outputsFun a
    have r2 := c2.outputsFun (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2 : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]; exact r2.evals_in_steps
    obtain ⟨n, hn, hlen, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 := r1.steps_le_m
    have b2 := r2.steps_le_m
    simp only [List.length_map] at hlen
    have hmul : maxPush c1.tm * r1.steps ≤
        maxPush c1.tm * Polynomial.eval (ea a).length c1.time := Nat.mul_le_mul_left _ b1
    have b3 : Polynomial.eval (eb (f a)).length c2.time ≤
        Polynomial.eval ((ea a).length + maxPush c1.tm * Polynomial.eval (ea a).length c1.time)
          c2.time := eval_mono _ (by omega)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, List.length_map]
    omega
  exact ⟨{
    tm := comp c1.tm c2.tm φ d
    inputAlphabet := c1.inputAlphabet
    outputAlphabet := c2.outputAlphabet
    time := T
    outputsFun := fun a =>
      ⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }⟩
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Machines
open Turing
variable {Γ₀ Γ₁ : Type}

abbrev FΓ (Γ₀ Γ₁ : Type) : Option Bool → Type
  | some false => Γ₀
  | none => Option Γ₀
  | some true => Γ₁

def fmProg (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) : Bool → TM2.Stmt (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
  | false =>
    .pop (some false) (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push none (fun s => s) (.goto fun _ => false))
        (.goto fun _ => true))
  | true =>
    .pop none (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.branch (fun s => (s.bind φ).isSome)
          (match d with
            | some dd => .push (some true) (fun s => (s.bind φ).getD dd) (.goto fun _ => true)
            | none => .goto fun _ => true)
          (.goto fun _ => true))
        .halt)

def fm [Fintype Γ₀] (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := Option Bool
  k₀ := some false
  k₁ := some true
  Γ := FΓ Γ₀ Γ₁
  Λ := Bool
  main := false
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := fmProg φ d

def fst3 (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (FΓ Γ₀ Γ₁ k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some false) l) none t) (some true) u
theorem fst3_fst (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u (some false) = l := by
  unfold fst3
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]
theorem fst3_snd (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u none = t := by
  unfold fst3
  rw [Function.update_of_ne (by simp), Function.update_self]
theorem fst3_thd (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u (some true) = u := by
  unfold fst3
  rw [Function.update_self]
theorem fst3_set_fst (l l' : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (fst3 l t u) (some false) l' = fst3 l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _
theorem fst3_set_snd (l : List Γ₀) (t t' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (fst3 l t u) none t' = fst3 l t' u :=
  update3_snd _ (by simp) _ _ _ _
theorem fst3_set_thd (l : List Γ₀) (t : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (fst3 l t u) (some true) u' = fst3 l t u' :=
  Function.update_idem _ _ _
theorem fst3_start (l : List Γ₀) :
    (fst3 l [] [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) (some false) l := by
  unfold fst3
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
theorem fst3_end (u : List Γ₁) :
    (fst3 [] [] u : ∀ k, List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) (some true) u := by
  unfold fst3
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
abbrev FCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
variable (φ : Γ₀ → Option Γ₁) (d : Option Γ₁)
theorem fmA_cons (b : Option Γ₀) (x : Γ₀) (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false, b, fst3 (x :: l) t u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some false, some x, fst3 l (some x :: t) u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_fst]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
  rw [fst3_set_fst, fst3_snd, fst3_set_snd]
theorem fmA_nil (b : Option Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false, b, fst3 [] t u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some true, none, fst3 [] t u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_fst]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [fst3_set_fst]
theorem fmB_cons (hd : d = none → ∀ x, φ x = none) (b : Option Γ₀) (x : Γ₀)
    (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true, b, fst3 [] (some x :: t) u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some true, some x, fst3 [] t ((φ x).toList ++ u)⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_snd]
  simp only [List.head?_cons, List.tail_cons, Option.join_some, Option.isSome_some,
    Bool.cond_true, Option.bind_some]
  rw [fst3_set_snd]
  cases hφ : φ x with
  | none => simp
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp only [Option.isSome_some, Bool.cond_true, TM2.stepAux,
        Option.toList_some, List.singleton_append]
      rw [fst3_thd, fst3_set_thd]
      simp [hφ]
theorem fmB_nil (b : Option Γ₀) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true, b, fst3 [] [] u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨none, none, fst3 [] [] u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_snd]
  simp only [List.head?_nil, List.tail_nil, Option.join_none, Option.isSome_none,
    Bool.cond_false]
  rw [fst3_set_snd]
theorem fmLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Option Γ₀)) (b : Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[l.length + 1]
          (some (⟨some false, b, fst3 l t u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some true, none, fst3 [] (l.reverse.map some ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact fmA_nil φ d b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (fmProg φ d))
        (some (⟨some false, b, fst3 (x :: l) t u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some false, some x, fst3 l (some x :: t) u⟩ := fmA_cons φ d b x l t u
    rw [e, ih]
    simp
theorem fmLoopB (hd : d = none → ∀ x, φ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (b : Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[t.length + 1]
          (some (⟨some true, b, fst3 [] (t.map some) u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨none, none, fst3 [] [] ((t.filterMap φ).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact fmB_nil φ d b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (fmProg φ d))
        (some (⟨some true, b, fst3 [] ((x :: t).map some) u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some true, some x, fst3 [] (t.map some) ((φ x).toList ++ u)⟩ :=
      fmB_cons φ d hd b x (t.map some) u
    rw [e, ih]
    cases hφ : φ x <;> simp [hφ]
theorem fm_run [Fintype Γ₀] (hd : d = none → ∀ x, φ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
        (some (initList (fm φ d) l)) = some (haltList (fm φ d) (l.filterMap φ)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
    (some c)) (initList_eq (fm φ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (fm φ d) (l.filterMap φ))).symm)
  show (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
    (some (⟨some false, none, Function.update (fun _ => []) (some false) l⟩ : FCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) (some true) (l.filterMap φ)⟩ : FCfg Γ₀ Γ₁)
  rw [Function.iterate_add_apply, ← fst3_start, fmLoopA, ← fst3_end]
  have := fmLoopB φ d hd l.reverse [] none
  rw [List.length_reverse] at this
  simpa [List.filterMap_reverse] using this

theorem filterMap_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : d = none → ∀ x, φ x = none := by
    intro hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := fm φ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := fm_run φ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (fmProg φ d)))^[(ea a).length + 1 +
            ((ea a).length + 1)] (some (initList (fm φ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (fm φ d) l)) ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Machines
open Turing

inductive TPK : Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq
instance : Fintype TPK :=
  Fintype.ofList [.inp, .t1, .t2, .t3, .out] (fun x => by cases x <;> simp)

inductive TPL : Type
  | a | b | c | e
  deriving DecidableEq
instance : Fintype TPL :=
  Fintype.ofList [.a, .b, .c, .e] (fun x => by cases x <;> simp)
variable {Γ₀ Γ₁ : Type}

abbrev TPΓ (Γ₀ Γ₁ : Type) : TPK → Type
  | .inp => Γ₀
  | .t1 => Option Γ₀
  | .t2 => Option Γ₀
  | .t3 => Option Γ₀
  | .out => Γ₁

def tpWrite (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) (lbl : TPL) :
    TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀) :=
  .branch (fun s => (s.bind φ).isSome)
    (match d with
      | some dd => .push .out (fun s => (s.bind φ).getD dd) (.goto fun _ => lbl)
      | none => .goto fun _ => lbl)
    (.goto fun _ => lbl)

def tpProg (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) :
    TPL → TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
  | .a =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .t1 (fun s => s) (.goto fun _ => .a))
        (.goto fun _ => .b))
  | .b =>
    .pop .t1 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push .t2 (fun s => s) (tpWrite φ₂ d .b))
        (.goto fun _ => .c))
  | .c =>
    .pop .t2 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push .t3 (fun s => s) (.goto fun _ => .c))
        (.goto fun _ => .e))
  | .e =>
    .pop .t3 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (tpWrite φ₁ d .e)
        .halt)

def tp [Fintype Γ₀] (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := TPK
  k₀ := .inp
  k₁ := .out
  Γ := TPΓ Γ₀ Γ₁
  Λ := TPL
  main := .a
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := tpProg φ₁ φ₂ d

def st5 (l : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (TPΓ Γ₀ Γ₁ k)
  | .inp => l
  | .t1 => a
  | .t2 => b
  | .t3 => c
  | .out => u
theorem st5_set_inp (l l' : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .inp l' = st5 l' a b c u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_t1 (l : List Γ₀) (a a' b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t1 a' = st5 l a' b c u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_t2 (l : List Γ₀) (a b b' c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t2 b' = st5 l a b' c u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_t3 (l : List Γ₀) (a b c c' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t3 c' = st5 l a b c' u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_out (l : List Γ₀) (a b c : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (st5 l a b c u) .out u' = st5 l a b c u' := by
  funext k; cases k <;> simp [st5]
theorem st5_start (l : List Γ₀) :
    (st5 l [] [] [] [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) .inp l := by
  funext k; cases k <;> simp [st5]
theorem st5_end (u : List Γ₁) :
    (st5 [] [] [] [] u : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) .out u := by
  funext k; cases k <;> simp [st5]
abbrev TPCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
variable (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁)
theorem tpA_cons (s : Option Γ₀) (x : Γ₀) (l : List Γ₀) (a b c : List (Option Γ₀))
    (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp, st5_set_t1]
theorem tpA_nil (s : Option Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 [] a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, none, st5 [] a b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp]
theorem tpB_cons (hd : d = none → ∀ x, φ₂ x = none) (s : Option Γ₀) (x : Γ₀)
    (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b, s, st5 [] (some x :: a) b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, some x, st5 [] a (some x :: b) c ((φ₂ x).toList ++ u)⟩ := by
  cases hφ : φ₂ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2,
        st5_set_out, hφ]
theorem tpB_nil (s : Option Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b, s, st5 [] [] b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .c, none, st5 [] [] b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t1]
theorem tpC_cons (s : Option Γ₀) (x : Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c, s, st5 [] [] (some x :: b) c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .c, some x, st5 [] [] b (some x :: c) u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2, st5_set_t3]
theorem tpC_nil (s : Option Γ₀) (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c, s, st5 [] [] [] c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .e, none, st5 [] [] [] c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2]
theorem tpE_cons (hd : d = none → ∀ x, φ₁ x = none) (s : Option Γ₀) (x : Γ₀)
    (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e, s, st5 [] [] [] (some x :: c) u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .e, some x, st5 [] [] [] c ((φ₁ x).toList ++ u)⟩ := by
  cases hφ : φ₁ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, st5_set_out, hφ]
theorem tpE_nil (s : Option Γ₀) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e, s, st5 [] [] [] [] u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨none, none, st5 [] [] [] [] u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t3]
theorem tpLoopA (b c : List (Option Γ₀)) (u : List Γ₁) :
    ∀ (l : List Γ₀) (a : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
          (some (⟨some .a, s, st5 l a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, none, st5 [] (l.reverse.map some ++ a) b c u⟩ := by
  intro l
  induction l with
  | nil => intro a s; exact tpA_nil φ₁ φ₂ d s a b c u
  | cons x l ih =>
    intro a s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := tpA_cons φ₁ φ₂ d s x l a b c u
    rw [e, ih]
    simp
theorem tpLoopB (hd : d = none → ∀ x, φ₂ x = none) (c : List (Option Γ₀)) :
    ∀ (t : List Γ₀) (b : List (Option Γ₀)) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .b, s, st5 [] (t.map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .c, none,
          st5 [] [] (t.reverse.map some ++ b) c ((t.filterMap φ₂).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro b u s; exact tpB_nil φ₁ φ₂ d s b c u
  | cons x t ih =>
    intro b u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .b, s, st5 [] ((x :: t).map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, some x, st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList ++ u)⟩ :=
      tpB_cons φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e, ih]
    cases hφ : φ₂ x <;> simp [hφ]
theorem tpLoopC (u : List Γ₁) :
    ∀ (t : List Γ₀) (c : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .c, s, st5 [] [] (t.map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .e, none, st5 [] [] [] (t.reverse.map some ++ c) u⟩ := by
  intro t
  induction t with
  | nil => intro c s; exact tpC_nil φ₁ φ₂ d s c u
  | cons x t ih =>
    intro c s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .c, s, st5 [] [] ((x :: t).map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .c, some x, st5 [] [] (t.map some) (some x :: c) u⟩ :=
      tpC_cons φ₁ φ₂ d s x (t.map some) c u
    rw [e, ih]
    simp
theorem tpLoopE (hd : d = none → ∀ x, φ₁ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .e, s, st5 [] [] [] (t.map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨none, none, st5 [] [] [] [] ((t.filterMap φ₁).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact tpE_nil φ₁ φ₂ d s u
  | cons x t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .e, s, st5 [] [] [] ((x :: t).map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .e, some x, st5 [] [] [] (t.map some) ((φ₁ x).toList ++ u)⟩ :=
      tpE_cons φ₁ φ₂ d hd s x (t.map some) u
    rw [e, ih]
    cases hφ : φ₁ x <;> simp [hφ]
theorem tp_run [Fintype Γ₀] (hd₁ : d = none → ∀ x, φ₁ x = none)
    (hd₂ : d = none → ∀ x, φ₂ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
        (l.length + 1)]
        (some (initList (tp φ₁ φ₂ d) l)) =
      some (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 +
    (l.length + 1) + (l.length + 1) + (l.length + 1)]
    (some c)) (initList_eq (tp φ₁ φ₂ d) l)).trans
    (Eq.trans ?_ (congrArg some
      (haltList_eq (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂))).symm)
  show (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
      (l.length + 1)]
    (some (⟨some .a, none, Function.update (fun _ => []) .inp l⟩ : TPCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) .out
      (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)
  have hA : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .a, none, st5 l [] [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .b, none, st5 [] (l.reverse.map some) [] [] []⟩ := by
    simpa using tpLoopA φ₁ φ₂ d [] [] [] l [] none
  have hB : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .b, none, st5 [] (l.reverse.map some) [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .c, none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ := by
    have := tpLoopB φ₁ φ₂ d hd₂ [] l.reverse [] [] none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  have hC : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .c, none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .e, none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ := by
    simpa using tpLoopC φ₁ φ₂ d (l.filterMap φ₂) l [] none
  have hE : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .e, none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ :
        TPCfg Γ₀ Γ₁)) =
      some ⟨none, none, st5 [] [] [] [] (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ := by
    have := tpLoopE φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    ← st5_start, hA, hB, hC, hE, st5_end]

theorem twoPass_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ₁ φ₂ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ₁ ++ (ea a).filterMap φ₂) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ φ : αΓ → Option βΓ, d = none → ∀ x, φ x = none := by
    intro φ hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := tp φ₁ φ₂ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1) + ((ea a).length + 1) +
          ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[(ea a).length + 1 +
            ((ea a).length + 1) + ((ea a).length + 1) + ((ea a).length + 1)]
            (some (initList (tp φ₁ φ₂ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (tp φ₁ φ₂ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Machines
open Turing

inductive FX
  | I | W | T | O
  deriving DecidableEq
instance : Fintype FX :=
  Fintype.ofList [FX.I, FX.W, FX.T, FX.O] (fun x => by cases x <;> simp)

inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq
instance : Fintype FL :=
  Fintype.ofList [FL.l1, FL.l2, FL.l3, FL.l4, FL.l5] (fun x => by cases x <;> simp)
variable (M : FinTM2)

abbrev FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr FX.I => Bool ⊕ Bool
  | Sum.inr FX.W => Bool
  | Sum.inr FX.T => Bool
  | Sum.inr FX.O => Bool ⊕ Bool

abbrev FstΛ : Type := M.Λ ⊕ FL

abbrev Fstσ : Type := M.σ × Option (Bool ⊕ Bool)

def bit : Option (Bool ⊕ Bool) → Bool
  | none => false
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b

def isFst : Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _) => true
  | _ => false
variable {M}

def trF : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr FL.l3)
variable (M)

def firstProg (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) :
    FstΛ M → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | Sum.inl l => trF (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr FX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l1)))
        (.goto fun _ => Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr FL.l2))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inr (bit s.2)) (.goto fun _ => Sum.inr FL.l3))
        (.goto fun _ => Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l4))
        (.goto fun _ => Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inl (bit s.2)) (.goto fun _ => Sum.inr FL.l5))
        .halt)

def firstM (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX
    k₀ := Sum.inr FX.I
    k₁ := Sum.inr FX.O
    Γ := FstΓ M
    Λ := FstΛ M
    main := Sum.inr FL.l1
    σ := Fstσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := firstProg M e₀ e₁ }
variable {M}

def fstk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) : ∀ k, List (FstΓ M k)
  | Sum.inl k => S k
  | Sum.inr FX.I => i
  | Sum.inr FX.W => w
  | Sum.inr FX.T => t
  | Sum.inr FX.O => o
section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))
theorem fstk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (fstk S i w t o) (Sum.inl k) x = fstk (Function.update S k x) i w t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl
theorem fstk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.I) i' = fstk S i' w t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_W (w' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.W) w' = fstk S i w' t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_T (t' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.T) t' = fstk S i w t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_O (o' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.O) o' = fstk S i w t o' := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
end fstk

abbrev FCfg1 (M : FinTM2) : Type := TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)

def embF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (c : TM2.Cfg M.Γ M.Λ M.σ) : FCfg1 M :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl), (c.var, b), fstk c.stk i w t o⟩
theorem simF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trF q) ((v, b) : Fstσ M) (fstk S i w t o) =
      embF b i w t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← fstk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← fstk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
theorem stepF (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) (b : Option (Bool ⊕ Bool))
    (i : List (Bool ⊕ Bool)) (w t : List Bool) (o : List (Bool ⊕ Bool))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (firstProg M e₀ e₁) (embF b i w t o c) = some (embF b i w t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w t o (M.m l) v S)
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Machines
open Turing
theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)
section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))
@[simp] theorem fstk_M (k : M.K) : fstk S i w t o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w t o (Sum.inr FX.I) = i := rfl
@[simp] theorem fstk_W : fstk S i w t o (Sum.inr FX.W) = w := rfl
@[simp] theorem fstk_T : fstk S i w t o (Sum.inr FX.T) = t := rfl
@[simp] theorem fstk_O : fstk S i w t o (Sum.inr FX.O) = o := rfl
end fstk
variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List Bool) (o : List (Bool ⊕ Bool))
theorem f1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_T, isFst, bit]
theorem f1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isFst, bit]
theorem f1_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S [] w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, none), fstk S [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]
theorem loop1 : ∀ (i : List (Bool ⊕ Bool)) (w t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[i.length + 1]
        (some (⟨some (Sum.inr FL.l1), (v, b), fstk S i w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr FL.l2), (v, none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse ++ w)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro w t b; exact f1_nil e₀ e₁ v S w o b t
  | cons x i ih =>
    intro w t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]
theorem f2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]
theorem f2_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inl M.main), (v, none), fstk S [] w [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]
theorem loop2 : ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inl M.main), (v, none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) [] w [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := f2_cons e₀ e₁ v S w o b a t
    rw [e, ih]; simp
theorem f3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (w : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l3), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W, fstk_set_O, bit]
theorem f3_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]
theorem loop3 : ∀ (w : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[w.length + 1]
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] w [] o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] (w.reverse.map Sum.inr ++ o)⟩ := by
  intro w
  induction w with
  | nil => intro o b; exact f3_nil e₀ e₁ v S o b
  | cons a w ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l3), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ :=
      f3_cons e₀ e₁ v S o b a w
    rw [e, ih]; simp
theorem f4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M) =
      some ⟨some (Sum.inr FL.l4), (v, some (Sum.inl (e₁ y))),
        fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]
theorem f4_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ []) [] [] t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l5), (v, none), fstk (Function.update S M.k₁ []) [] [] t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]
theorem loop4 : ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ m) [] [] t o⟩ :
          FCfg1 M)) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact f4_nil e₀ e₁ v S o b t
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M)) =
        some ⟨some (Sum.inr FL.l4), (v, some (Sum.inl (e₁ y))),
          fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := f4_cons e₀ e₁ v S o b y m t
    rw [e, ih]; simp
theorem f5_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l5), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_O, bit]
theorem f5_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨none, (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]
theorem loop5 : ∀ (t : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] t o⟩ : FCfg1 M)) =
      some ⟨none, (v, none), fstk S [] [] [] (t.reverse.map Sum.inl ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact f5_nil e₀ e₁ v S o b
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l5), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ :=
      f5_cons e₀ e₁ v S o b a t
    rw [e, ih]; simp
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Machines
open Turing PEqualNP.Library
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)
theorem fstk_nil : (fstk (fun _ => []) [] [] [] [] : ∀ k, List (FstΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _) <;> rfl
theorem fstk_nil_I (i : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) i [] [] [] : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr FX.I) i :=
  (fstk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [fstk_nil])
theorem fstk_nil_O (o : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) [] [] [] o : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr FX.O) o :=
  (fstk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [fstk_nil])
theorem embF_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (l : List (M.Γ M.k₀)) :
    embF b i w t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₀ l) i w t o⟩ : FCfg1 M) := by
  rw [initList_eq]; rfl
theorem embF_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (m : List (M.Γ M.k₁)) :
    embF b i w t o (haltList M m) =
      (⟨some (Sum.inr FL.l3), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₁ m) i w t o⟩ : FCfg1 M) := by
  rw [haltList_eq]; rfl
theorem filterMap_const_none {γ δ : Type} (l : List γ) :
    l.filterMap (fun _ => (none : Option δ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp
theorem encodePair_left (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getLeft? = x := by
  have h1 : (Sum.getLeft? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  have h2 : (Sum.getLeft? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.append_nil]
theorem encodePair_right (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getRight? = w := by
  have h1 : (Sum.getRight? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  have h2 : (Sum.getRight? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.nil_append]
theorem encodePair_length (x w : List Bool) :
    (encodePair (x, w)).length = x.length + w.length := by
  simp [encodePair]

theorem first_run (x w0 : List Bool) (m : List (M.Γ M.k₁)) (s : ℕ)
    (h : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m)) :
    ∃ n, n ≤ s + 2 * x.length + 2 * w0.length + 2 * m.length + 5 ∧
      (flip bind (TM2.step (firstProg M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
  have q1 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(encodePair (x, w0)).length + 1]
      (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
      some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M) := by
    have := loop1 e₀ e₁ M.initialState (fun _ => []) [] (encodePair (x, w0)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, fstk_nil_I] at this
    exact (congrArg (fun c => (flip bind (TM2.step (firstProg M e₀ e₁)))^[
      (encodePair (x, w0)).length + 1] (some c))
      (initList_eq (firstM M e₀ e₁) (encodePair (x, w0)))).trans this
  have q2 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[x.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M)) =
      some (embF none [] w0.reverse [] [] (initList M (x.map e₀))) := by
    have := loop2 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _ => []) none
    rw [embF_init]
    simpa using this
  have q3 := simulate (TM2.step M.m) (TM2.step (firstProg M e₀ e₁))
    (embF none [] w0.reverse [] []) (stepF e₀ e₁ none [] w0.reverse [] []) s _ _ h
  rw [embF_halt] at q3
  have q4 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[w0.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l3), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] w0.reverse [] []⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop3 e₀ e₁ M.initialState (Function.update (fun _ => []) M.k₁ m) w0.reverse [] none
    simpa using this
  have q5 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
      (some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop4 e₀ e₁ M.initialState (fun _ => []) (w0.map Sum.inr) m [] none
    simpa using this
  have q6 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(m.reverse.map e₁).length + 1]
      (some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
    have := loop5 e₀ e₁ M.initialState (fun _ => []) (m.reverse.map e₁) (w0.map Sum.inr) none
    rw [fstk_nil_O] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (haltList_eq (firstM M e₀ e₁) (encodePair (m.map e₁, w0)))).symm)
    simp [encodePair]
    rfl
  refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [encodePair_length, List.length_reverse, List.length_map]
  omega

theorem first_polyTime (f : List Bool → List Bool)
    (c : TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    Nonempty (TM2ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (f p.1, p.2))) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let T : Polynomial ℕ :=
    c.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  have key : ∀ p : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair p).length ∧
      (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[n]
          (some (initList (firstM c.tm e₀ e₁) (encodePair p))) =
        some (haltList (firstM c.tm e₀ e₁) (encodePair (f p.1, p.2))) := by
    rintro ⟨x, w⟩
    have hs : ∃ s, s ≤ Polynomial.eval x.length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (x.map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (f x))) :=
      ⟨(c.outputsFun x).steps, (c.outputsFun x).steps_le_m, (c.outputsFun x).evals_in_steps⟩
    obtain ⟨s, b1, h⟩ := hs
    obtain ⟨n, hn, hrun⟩ := first_run e₀ e₁ x w _ s h
    have hm : (List.map c.outputAlphabet.invFun (f x)).map e₁ = f x := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (f x)]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n, hn.trans ?_, hrun⟩
    have h' := h
    rw [haltList_eq, initList_eq] at h'
    have hlen := run_length c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self, List.length_map] at hlen
    have hin : ((Function.update (fun _ => [] : ∀ k, List (c.tm.Γ k)) c.tm.k₀ (x.map e₀))
        c.tm.k₁).length ≤ x.length := by
      by_cases hk : c.tm.k₁ = c.tm.k₀
      · rw [hk, Function.update_self, List.length_map]
      · rw [Function.update_of_ne hk]; simp
    have b2 : Polynomial.eval x.length c.time ≤ Polynomial.eval (x.length + w.length) c.time :=
      eval_mono _ (by omega)
    have hmul : maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval (x.length + w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, encodePair_length, List.length_map]
    omega
  exact ⟨{
    tm := firstM c.tm e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun p =>
      { steps := Classical.choose (key p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm e₀ e₁) l)))
            (hm _ (encodePair p))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l => some (haltList (firstM c.tm e₀ e₁) l))
              (hm _ (encodePair (f p.1, p.2))).symm))
        steps_le_m := (Classical.choose_spec (key p)).1 } }⟩
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Machines
open PEqualNP.Library
private theorem filterMap_map_some {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]
private theorem filterMap_map_none {α β γ : Type} (h : α → β) (φ : β → Option γ)
    (hφ : ∀ a, φ (h a) = none) (l : List α) : (l.map h).filterMap φ = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : PEqualNP.Library.ComputableInPolyTime ea eb f)
    (hg : PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a => g (f a)) := by
  obtain ⟨c1⟩ := hf
  obtain ⟨c2⟩ := hg
  exact comp_polyTime ea eb ec f g c1 c2

theorem cpt_swap :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.2, p.1)) := by
  refine twoPass_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some (Sum.inl b)) s)
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some (Sum.inr b)) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ Sum.inl (fun _ => rfl) w,
    filterMap_map_some Sum.inl _ Sum.inr (fun _ => rfl) x,
    filterMap_map_none Sum.inr _ (fun _ => rfl) w]
  simp

theorem cpt_dup :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (x, x)) := by
  refine twoPass_polyTime _ _ _
    (fun b : Bool => some (Sum.inl b)) (fun b : Bool => some (Sum.inr b)) ?_
  intro x
  have h1 := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some (Sum.inl (β := Bool) b))
    Sum.inl (fun _ => rfl) x
  have h2 := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some (Sum.inr (α := Bool) b))
    Sum.inr (fun _ => rfl) x
  simp only [List.map_id'] at h1 h2
  simp only [encodePair, h1, h2]

theorem cpt_fst :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_none Sum.inr _ (fun _ => rfl) w]
  simp

theorem cpt_snd :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp

theorem cpt_append :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp

theorem cpt_first {f : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (f p.1, p.2)) := by
  obtain ⟨c⟩ := hf
  exact first_polyTime f c

theorem cpt_second {g : List Bool → List Bool}
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.1, g p.2)) :=
  cpt_comp (cpt_comp cpt_swap (cpt_first hg)) cpt_swap

theorem cpt_pair {f g : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f)
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (f x, g x)) :=
  cpt_comp (cpt_comp cpt_dup (cpt_second hg)) (cpt_first hf)

theorem cpt_id :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun x : List Bool => x) := by
  refine filterMap_polyTime _ _ _ (fun b : Bool => some b) ?_
  intro x
  have h := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some b) (fun b => b)
    (fun _ => rfl) x
  simp only [List.map_id'] at h
  exact h.symm
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Machines
open Turing

def pushList : List Bool → TM2.Stmt (fun _ : Unit => Bool) Unit Bool
  | [] => .halt
  | a :: l => .push () (fun _ => a) (pushList l)

def constListProg (l : List Bool) : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit Bool :=
  fun _ => .pop () (fun _ o => o.isSome)
    (.branch (fun s => s)
      (.load (fun _ => false) (.goto fun _ => ()))
      (pushList l.reverse))

def constList (l : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := constListProg l
abbrev CLCfg : Type := TM2.Cfg (fun _ : Unit => Bool) Unit Bool
theorem update_unit (S T : List Bool) :
    Function.update (fun _ : Unit => S) () T = fun _ => T := by
  funext k
  simp
theorem pushList_stepAux (l : List Bool) (v : Bool) (S : List Bool) :
    TM2.stepAux (pushList l) v (fun _ : Unit => S) =
      (⟨none, v, fun _ => l.reverse ++ S⟩ : CLCfg) := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [pushList, TM2.stepAux]
    rw [update_unit, ih]
    simp
theorem constList_cons (l : List Bool) (x : Bool) (a : List Bool) :
    TM2.step (constListProg l) (⟨some (), false, fun _ => x :: a⟩ : CLCfg) =
      some ⟨some (), false, fun _ => a⟩ := by
  simp only [TM2.step, constListProg, TM2.stepAux]
  rw [update_unit]
  simp
theorem constList_nil (l : List Bool) :
    TM2.step (constListProg l) (⟨some (), false, fun _ => []⟩ : CLCfg) =
      some ⟨none, false, fun _ => l⟩ := by
  simp only [TM2.step, constListProg, TM2.stepAux]
  rw [update_unit]
  simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
  rw [pushList_stepAux]
  simp
theorem constList_loop (l : List Bool) (a : List Bool) :
    (flip bind (TM2.step (constListProg l)))^[a.length + 1]
        (some (⟨some (), false, fun _ => a⟩ : CLCfg)) =
      some ⟨none, false, fun _ => l⟩ := by
  induction a with
  | nil => exact constList_nil l
  | cons x a ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (constListProg l))
        (some (⟨some (), false, fun _ => x :: a⟩ : CLCfg)) =
        some ⟨some (), false, fun _ => a⟩ := constList_cons l x a
    rw [e, ih]
theorem constList_run (l : List Bool) (a : List Bool) :
    (flip bind (TM2.step (constListProg l)))^[a.length + 1]
        (some (initList (constList l) a)) = some (haltList (constList l) l) := by
  refine (congrArg (fun c => (flip bind (TM2.step (constListProg l)))^[a.length + 1]
    (some c)) (initList_eq (constList l) a)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (constList l) l)).symm)
  show (flip bind (TM2.step (constListProg l)))^[a.length + 1]
    (some (⟨some (), false, Function.update (fun _ => []) () a⟩ : CLCfg)) =
    some (⟨none, false, Function.update (fun _ => []) () l⟩ : CLCfg)
  rw [update_unit, update_unit]
  exact constList_loop l a

theorem constList_polyTime (l : List Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun _ : List Bool => l)) :=
  ⟨{
    tm := constList l
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun := fun a =>
      { steps := a.length + 1
        evals_in_steps := by
          have hm : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by simp
          exact (congrArg (fun x => (flip bind (TM2.step (constListProg l)))^[a.length + 1]
            (some (initList (constList l) x))) (hm a)).trans
            ((constList_run l a).trans
              (congrArg (fun x => some (haltList (constList l) x)) (hm l).symm))
        steps_le_m := by simp } }⟩
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Machines.Iter
open Turing

inductive IX
  | I | C | T | O
  deriving DecidableEq
instance : Fintype IX :=
  Fintype.ofList [IX.I, IX.C, IX.T, IX.O] (fun x => by cases x <;> simp)

inductive IL
  | l1 | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq
instance : Fintype IL :=
  Fintype.ofList [IL.l1, IL.l2, IL.l3, IL.l4, IL.l5, IL.l6] (fun x => by cases x <;> simp)
variable (M : FinTM2)

abbrev ItΓ : M.K ⊕ IX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr IX.I => Bool ⊕ Bool
  | Sum.inr IX.C => Bool
  | Sum.inr IX.T => Bool
  | Sum.inr IX.O => Bool

abbrev ItΛ : Type := M.Λ ⊕ IL

abbrev Itσ : Type := M.σ × Option (Bool ⊕ Bool)
variable {M}

def trI : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trI q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trI q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trI q₁) (trI q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr IL.l4)
variable (M)

def iterProg (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) :
    ItΛ M → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | Sum.inl l => trI (M.m l)
  | Sum.inr IL.l1 =>
    .pop (Sum.inr IX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l1))
          (.push (Sum.inr IX.C) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l1)))
        (.goto fun _ => Sum.inr IL.l2))
  | Sum.inr IL.l2 =>
    .pop (Sum.inr IX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr IL.l2))
        (.goto fun _ => Sum.inr IL.l3))
  | Sum.inr IL.l3 =>
    .pop (Sum.inr IX.C) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.goto fun _ => Sum.inl M.main)
        (.goto fun _ => Sum.inr IL.l5))
  | Sum.inr IL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l4))
        (.goto fun _ => Sum.inr IL.l2))
  | Sum.inr IL.l5 =>
    .pop (Sum.inl M.k₀) (fun s o => (s.1, o.map fun y => Sum.inl (d₀ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l5))
        (.goto fun _ => Sum.inr IL.l6))
  | Sum.inr IL.l6 =>
    .pop (Sum.inr IX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.O) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l6))
        .halt)

def iterM (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ IX
    k₀ := Sum.inr IX.I
    k₁ := Sum.inr IX.O
    Γ := ItΓ M
    Λ := ItΛ M
    main := Sum.inr IL.l1
    σ := Itσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := iterProg M e₀ d₀ e₁ }
variable {M}

def istk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    ∀ k, List (ItΓ M k)
  | Sum.inl k => S k
  | Sum.inr IX.I => i
  | Sum.inr IX.C => cn
  | Sum.inr IX.T => t
  | Sum.inr IX.O => o
section istk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
@[simp] theorem istk_M (k : M.K) : istk S i cn t o (Sum.inl k) = S k := rfl
@[simp] theorem istk_I : istk S i cn t o (Sum.inr IX.I) = i := rfl
@[simp] theorem istk_C : istk S i cn t o (Sum.inr IX.C) = cn := rfl
@[simp] theorem istk_T : istk S i cn t o (Sum.inr IX.T) = t := rfl
@[simp] theorem istk_O : istk S i cn t o (Sum.inr IX.O) = o := rfl

theorem istk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (istk S i cn t o) (Sum.inl k) x = istk (Function.update S k x) i cn t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl
theorem istk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (istk S i cn t o) (Sum.inr IX.I) i' = istk S i' cn t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem istk_set_C (cn' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.C) cn' = istk S i cn' t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem istk_set_T (t' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.T) t' = istk S i cn t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem istk_set_O (o' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.O) o' = istk S i cn t o' := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
end istk

abbrev ICfg (M : FinTM2) : Type := TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)

def embI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c : TM2.Cfg M.Γ M.Λ M.σ) : ICfg M :=
  ⟨some (c.l.elim (Sum.inr IL.l4) Sum.inl), (c.var, b), istk c.stk i cn t o⟩
theorem simI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trI q) ((v, b) : Itσ M) (istk S i cn t o) =
      embI b i cn t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← istk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← istk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trI, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
theorem stepI (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
    (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (iterProg M e₀ d₀ e₁) (embI b i cn t o c) = some (embI b i cn t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simI b i cn t o (M.m l) v S)
theorem embI_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (l : List (M.Γ M.k₀)) :
    embI b i cn t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₀ l) i cn t o⟩ : ICfg M) := by
  rw [initList_eq]; rfl
theorem embI_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (m : List (M.Γ M.k₁)) :
    embI b i cn t o (haltList M m) =
      (⟨some (Sum.inr IL.l4), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₁ m) i cn t o⟩ : ICfg M) := by
  rw [haltList_eq]; rfl
theorem istk_nil : (istk (fun _ => []) [] [] [] [] : ∀ k, List (ItΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _) <;> rfl
theorem istk_nil_I (i : List (Bool ⊕ Bool)) :
    (istk (fun _ => []) i [] [] [] : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr IX.I) i :=
  (istk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [istk_nil])
theorem istk_nil_O (o : List Bool) :
    (istk (fun _ => []) [] [] [] o : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr IX.O) o :=
  (istk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [istk_nil])
end PEqualNP.Library.Machines.Iter

namespace PEqualNP.Library.Machines.Iter
open Turing PEqualNP.Library
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
variable (v : M.σ) (S : ∀ k, List (M.Γ k))
theorem i1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l1), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_T, isFst, bit]
theorem i1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l1), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_C, isFst, bit]
theorem i1_nil (b : Option (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S [] cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, none), istk S [] cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I]
theorem iloop1 (o : List Bool) :
    ∀ (i : List (Bool ⊕ Bool)) (cn t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[i.length + 1]
        (some (⟨some (Sum.inr IL.l1), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr IL.l2), (v, none),
        istk S [] ((i.filterMap Sum.getRight?).reverse ++ cn)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro cn t b; exact i1_nil e₀ d₀ e₁ v S b cn t o
  | cons x i ih =>
    intro cn t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr IL.l1), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ :=
        i1_inl e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr IL.l1), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ :=
        i1_inr e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]
theorem i2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, some (Sum.inl a)),
        istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]
theorem i2_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l3), (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]
theorem iloop2 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[t.length + 1]
        (some (⟨some (Sum.inr IL.l2), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr IL.l3), (v, none),
        istk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) i cn [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact i2_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l2), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l2), (v, some (Sum.inl a)),
          istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      i2_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp
theorem i3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3), (v, b), istk S i (a :: cn) t o⟩ : ICfg M) =
      some ⟨some (Sum.inl M.main), (v, some (Sum.inl a)), istk S i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]
theorem i3_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3), (v, b), istk S i [] t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l5), (v, none), istk S i [] t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]
theorem i4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l4), (v, some (Sum.inl (e₁ y))),
        istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]
theorem i4_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, none), istk (Function.update S M.k₁ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]
theorem iloop4 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[m.length + 1]
        (some (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l2), (v, none),
        istk (Function.update S M.k₁ []) i cn (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i4_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l4), (v, b),
          istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l4), (v, some (Sum.inl (e₁ y))),
          istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ :=
      i4_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp
theorem i5_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₀) (m : List (M.Γ M.k₀))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l5), (v, some (Sum.inl (d₀ y))),
        istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]
theorem i5_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l6), (v, none), istk (Function.update S M.k₀ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]
theorem iloop5 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₀)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[m.length + 1]
        (some (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l6), (v, none),
        istk (Function.update S M.k₀ []) i cn (m.reverse.map d₀ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i5_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l5), (v, b),
          istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (v, some (Sum.inl (d₀ y))),
          istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ :=
      i5_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp
theorem i6_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l6), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_O, bit]
theorem i6_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨none, (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]
theorem iloop6 (i : List (Bool ⊕ Bool)) (cn : List Bool) :
    ∀ (t o : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[t.length + 1]
        (some (⟨some (Sum.inr IL.l6), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨none, (v, none), istk S i cn [] (t.reverse ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact i6_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l6), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l6), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ :=
      i6_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp
theorem update_nil_nil (k : M.K) :
    Function.update (fun _ => [] : ∀ k, List (M.Γ k)) k [] = fun _ => [] :=
  Function.update_eq_self k (fun _ => [] : ∀ k, List (M.Γ k))

theorem main_loop (g : List Bool → List Bool) (k : ℕ) (p : Polynomial ℕ)
    (hk : ∀ y : List Bool, (g y).length ≤ y.length + k)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z) :
    ∀ (cn z : List Bool) (L : ℕ) (b : Option (Bool ⊕ Bool)), z.length + k * cn.length ≤ L →
      ∃ n, n ≤ cn.length * (p.eval L + 2 * L + 3) + 2 * L + 3 ∧
        ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
              istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] []⟩ : ICfg M)) =
          some ⟨none, (M.initialState, none),
            istk (fun _ => []) [] [] [] (g^[cn.length] z)⟩ := by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz : ((z.map e₀).reverse.map d₀).reverse = z := by
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      conv_rhs => rw [← List.map_id z]
      exact List.map_congr_left fun a _ => hd a
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (M.initialState, none),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2 := iloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] (z.map e₀) [] none
    rw [update_nil_nil, List.append_nil] at q2
    have q3 := iloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil, hz] at q3
    refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3⟩
    simp only [List.length_reverse, List.length_map, List.length_nil] at hL ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s, m, hs, hm, hmg⟩ := hrun z
    rw [List.length_cons] at hL
    have hgz : (g z).length ≤ z.length + k := hk z
    have hkk : k * (cn.length + 1) = k * cn.length + k := Nat.mul_succ _ _
    have hml : m.length = (g z).length := by rw [← hmg, List.length_map]
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩ : ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))) := by
      rw [embI_init]
      exact i3_cons e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2 := simulate (TM2.step M.m) (TM2.step (iterProg M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [embI_halt] at q2
    have q3 := iloop4 e₀ d₀ e₁ M.initialState (fun _ => []) [] cn [] m [] (some (Sum.inl a))
    rw [update_nil_nil, List.append_nil, List.map_reverse, hmg] at q3
    have q4 := iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _ => []) none
    rw [List.append_nil, List.reverse_reverse] at q4
    obtain ⟨n, hn, q5⟩ := ih (g z) L none (by omega)
    have e : g^[(a :: cn).length] z = g^[cn.length] (g z) := Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4) q5⟩
    have hp : p.eval z.length ≤ p.eval L := eval_mono p (by omega)
    rw [List.length_reverse, List.length_cons, Nat.succ_mul]
    generalize cn.length * (p.eval L + 2 * L + 3) = A at hn ⊢
    omega

theorem iter_run (g : List Bool → List Bool) (k : ℕ) (p : Polynomial ℕ)
    (hk : ∀ y : List Bool, (g y).length ≤ y.length + k)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (y u : List Bool) (L : ℕ) (hL : y.length + k * u.length ≤ L) :
    ∃ n, n ≤ u.length * (p.eval L + 2 * L + 3) + 2 * L + 2 * y.length + u.length + 5 ∧
      ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) := by
  have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
      some (⟨some (Sum.inr IL.l2), (M.initialState, none),
        istk (fun _ => []) [] u.reverse y.reverse []⟩ : ICfg M) := by
    have := iloop1 e₀ d₀ e₁ M.initialState (fun _ => []) [] (encodePair (y, u)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, istk_nil_I] at this
    exact (congrArg (fun c => ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1] (some c))
      (initList_eq (iterM M e₀ d₀ e₁) (encodePair (y, u)))).trans this
  have q2 := iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _ => []) none
  rw [List.append_nil, List.reverse_reverse] at q2
  obtain ⟨n, hn, q3⟩ := main_loop e₀ d₀ e₁ g k p hk hd hrun u.reverse y L none
    (by rw [List.length_reverse]; exact hL)
  rw [List.length_reverse] at hn q3
  rw [istk_nil_O] at q3
  have q3' : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr IL.l3), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega

theorem iter_polyTime (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (k : ℕ) (hk : ∀ y : List Bool, (g y).length ≤ y.length + k) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1)) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let W : Polynomial ℕ := Polynomial.X + Polynomial.C k * Polynomial.X
  let T : Polynomial ℕ :=
    Polynomial.X * (c.time.comp W + Polynomial.C 2 * W + Polynomial.C 3) +
      Polynomial.C 2 * W + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = g z := by
    intro z
    refine ⟨(c.outputsFun z).steps, List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m, (c.outputsFun z).evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key : ∀ q : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)) := by
    rintro ⟨y, u⟩
    have hku : k * u.length ≤ k * (y.length + u.length) := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨n, hn, hr⟩ := iter_run e₀ d₀ e₁ g k c.time hk hd hrun y u
      (y.length + u.length + k * (y.length + u.length)) (by omega)
    refine ⟨n, hn.trans ?_, hr⟩
    simp only [T, W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, encodePair_length]
    have hmul : u.length * (Polynomial.eval (y.length + u.length + k * (y.length + u.length))
          c.time + 2 * (y.length + u.length + k * (y.length + u.length)) + 3) ≤
        (y.length + u.length) * (Polynomial.eval
          (y.length + u.length + k * (y.length + u.length)) c.time +
            2 * (y.length + u.length + k * (y.length + u.length)) + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    generalize k * (y.length + u.length) = B at hmul ⊢
    omega
  exact ⟨{
    tm := iterM c.tm e₀ d₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun q =>
      { steps := Classical.choose (key q)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l => some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m := (Classical.choose_spec (key q)).1 } }⟩
end PEqualNP.Library.Machines.Iter

namespace PEqualNP.Library.Machines.Iter
open Turing PEqualNP.Library
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)

theorem main_loop_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z) :
    ∀ (cn z : List Bool) (L : ℕ) (b : Option (Bool ⊕ Bool)),
      (∀ j ≤ cn.length, (g^[j] z).length ≤ L) →
      ∃ n, n ≤ cn.length * (p.eval L + 2 * L + 3) + 2 * L + 3 ∧
        ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
              istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] []⟩ : ICfg M)) =
          some ⟨none, (M.initialState, none),
            istk (fun _ => []) [] [] [] (g^[cn.length] z)⟩ := by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz : ((z.map e₀).reverse.map d₀).reverse = z := by
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      conv_rhs => rw [← List.map_id z]
      exact List.map_congr_left fun a _ => hd a
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (M.initialState, none),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2 := iloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] (z.map e₀) [] none
    rw [update_nil_nil, List.append_nil] at q2
    have q3 := iloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil, hz] at q3
    refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3⟩
    have hz0 : z.length ≤ L := hL 0 (Nat.zero_le _)
    simp only [List.length_reverse, List.length_map, List.length_nil] at hz0 ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s, m, hs, hm, hmg⟩ := hrun z
    rw [List.length_cons] at hL
    have hz0 : z.length ≤ L := hL 0 (Nat.zero_le _)
    have hgz : (g z).length ≤ L := hL 1 (by omega)
    have hml : m.length = (g z).length := by rw [← hmg, List.length_map]
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩ : ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))) := by
      rw [embI_init]
      exact i3_cons e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2 := simulate (TM2.step M.m) (TM2.step (iterProg M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [embI_halt] at q2
    have q3 := iloop4 e₀ d₀ e₁ M.initialState (fun _ => []) [] cn [] m [] (some (Sum.inl a))
    rw [update_nil_nil, List.append_nil, List.map_reverse, hmg] at q3
    have q4 := iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _ => []) none
    rw [List.append_nil, List.reverse_reverse] at q4
    obtain ⟨n, hn, q5⟩ := ih (g z) L none (fun j hj => by
      have := hL (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e : g^[(a :: cn).length] z = g^[cn.length] (g z) := Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4) q5⟩
    have hp : p.eval z.length ≤ p.eval L := eval_mono p (by omega)
    rw [List.length_reverse, List.length_cons, Nat.succ_mul]
    generalize cn.length * (p.eval L + 2 * L + 3) = A at hn ⊢
    omega

theorem iter_run_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (y u : List Bool) (L : ℕ) (hL : ∀ j ≤ u.length, (g^[j] y).length ≤ L) :
    ∃ n, n ≤ u.length * (p.eval L + 2 * L + 3) + 2 * L + 2 * y.length + u.length + 5 ∧
      ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) := by
  have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
      some (⟨some (Sum.inr IL.l2), (M.initialState, none),
        istk (fun _ => []) [] u.reverse y.reverse []⟩ : ICfg M) := by
    have := iloop1 e₀ d₀ e₁ M.initialState (fun _ => []) [] (encodePair (y, u)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, istk_nil_I] at this
    exact (congrArg (fun c => ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1] (some c))
      (initList_eq (iterM M e₀ d₀ e₁) (encodePair (y, u)))).trans this
  have q2 := iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _ => []) none
  rw [List.append_nil, List.reverse_reverse] at q2
  obtain ⟨n, hn, q3⟩ := main_loop_bdd e₀ d₀ e₁ g p hd hrun u.reverse y L none
    (by rw [List.length_reverse]; exact hL)
  rw [List.length_reverse] at hn q3
  rw [istk_nil_O] at q3
  have q3' : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr IL.l3), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega

theorem iterate_length_measure (g : List Bool → List Bool) (m : List Bool → ℕ)
    (hm : ∀ y : List Bool, m (g y) ≤ m y)
    (hg : ∀ y : List Bool, (g y).length ≤ y.length + m y) (y : List Bool) :
    ∀ j : ℕ, m (g^[j] y) ≤ m y ∧ (g^[j] y).length ≤ y.length + j * m y := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    have h1 := hm (g^[j] y)
    have h2 := hg (g^[j] y)
    obtain ⟨i1, i2⟩ := ih
    generalize j * m y = A at i2 ⊢
    exact ⟨by omega, by omega⟩
theorem measure_arith (A B L V y u : ℕ) (hLV : L ≤ V) (hAB : A ≤ B) :
    A + 2 * L + 2 * y + u + 5 ≤ B + 2 * V + 3 * (y + u) + 5 := by
  omega

theorem iter_polyTime_measure (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (m : List Bool → ℕ) (a : ℕ)
    (hm : ∀ y : List Bool, m (g y) ≤ m y)
    (hg : ∀ y : List Bool, (g y).length ≤ y.length + m y)
    (ha : ∀ y : List Bool, m y ≤ a * y.length + a) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => g^[p.2.length] p.1)) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let W : Polynomial ℕ :=
    Polynomial.X + Polynomial.X * (Polynomial.C a * Polynomial.X + Polynomial.C a)
  let T : Polynomial ℕ :=
    Polynomial.X * (c.time.comp W + Polynomial.C 2 * W + Polynomial.C 3) +
      Polynomial.C 2 * W + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = g z := by
    intro z
    refine ⟨(c.outputsFun z).steps, List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m, (c.outputsFun z).evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key : ∀ q : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)) := by
    rintro ⟨y, u⟩
    have hL : ∀ j ≤ u.length,
        (g^[j] y).length ≤ y.length + u.length * (a * y.length + a) := by
      intro j hj
      have h1 := (iterate_length_measure g m hm hg y j).2
      have h2 : j * m y ≤ u.length * (a * y.length + a) := Nat.mul_le_mul hj (ha y)
      omega
    obtain ⟨n, hn, hr⟩ := iter_run_bdd e₀ d₀ e₁ g c.time hd hrun y u
      (y.length + u.length * (a * y.length + a)) hL
    have hLV : y.length + u.length * (a * y.length + a) ≤
        (y.length + u.length) + (y.length + u.length) * (a * (y.length + u.length) + a) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
    have hp := eval_mono c.time hLV
    have hmul : u.length * (Polynomial.eval (y.length + u.length * (a * y.length + a)) c.time +
          2 * (y.length + u.length * (a * y.length + a)) + 3) ≤
        (y.length + u.length) * (Polynomial.eval
          ((y.length + u.length) + (y.length + u.length) * (a * (y.length + u.length) + a))
            c.time +
            2 * ((y.length + u.length) +
              (y.length + u.length) * (a * (y.length + u.length) + a)) + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨n, hn.trans ?_, hr⟩
    simp only [T, W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, encodePair_length]
    exact measure_arith _ _ _ _ _ _ hLV hmul
  exact ⟨{
    tm := iterM c.tm e₀ d₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun q =>
      { steps := Classical.choose (key q)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l => some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m := (Classical.choose_spec (key q)).1 } }⟩
end PEqualNP.Library.Machines.Iter

namespace PEqualNP.Library.Machines.Gen
open Turing PEqualNP.Library.Machines

def gpair {A C : Type} (p : List A × List C) : List (A ⊕ C) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr
section fstk
end fstk
end PEqualNP.Library.Machines.Gen

namespace PEqualNP.Library.Machines.Gen
open Turing PEqualNP.Library.Machines
variable {M : FinTM2} {A B C : Type} [Inhabited A] [Inhabited B] [Inhabited C]
  (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B)
variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List C) (o : List (B ⊕ C))
omit [Inhabited A] [Inhabited B] [Inhabited C] in
omit [Inhabited A] [Inhabited B] [Inhabited C] in
omit [Inhabited A] [Inhabited B] [Inhabited C] in
omit [Inhabited A] [Inhabited B] [Inhabited C] in
omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem filterMap_const_none {γ δ : Type} (l : List γ) :
    l.filterMap (fun _ => (none : Option δ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp
theorem gpair_left {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).filterMap Sum.getLeft? = x := by
  have h1 : (Sum.getLeft? ∘ (Sum.inl : A → A ⊕ C) : A → Option A) = some := rfl
  have h2 : (Sum.getLeft? ∘ (Sum.inr : C → A ⊕ C) : C → Option A) = fun _ => none := rfl
  simp only [gpair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.append_nil]
theorem gpair_right {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).filterMap Sum.getRight? = w := by
  have h1 : (Sum.getRight? ∘ (Sum.inl : A → A ⊕ C) : A → Option C) = fun _ => none := rfl
  have h2 : (Sum.getRight? ∘ (Sum.inr : C → A ⊕ C) : C → Option C) = some := rfl
  simp only [gpair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.nil_append]
theorem gpair_length {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).length = x.length + w.length := by
  simp [gpair]
end PEqualNP.Library.Machines.Gen

namespace PEqualNP.Library.Universal
open PEqualNP.Library PEqualNP.Library.Machines
private theorem cpt_congr {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h
private theorem fm_elim {A B C : Type} (φl : A → Option C) (φr : B → Option C) (x : List A)
    (w : List B) :
    (x.map Sum.inl ++ w.map Sum.inr).filterMap (Sum.elim φl φr) =
      x.filterMap φl ++ w.filterMap φr := by
  have h1 : ∀ x : List A, (x.map Sum.inl).filterMap (Sum.elim φl φr) = x.filterMap φl := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => simp [List.filterMap_cons, ih]
  have h2 : ∀ w : List B, (w.map Sum.inr).filterMap (Sum.elim φl φr) = w.filterMap φr := by
    intro w; induction w with
    | nil => rfl
    | cons a l ih => simp [List.filterMap_cons, ih]
  rw [List.filterMap_append, h1, h2]
private theorem fm_some {A C : Type} (g : A → C) (l : List A) :
    l.filterMap (fun a => some (g a)) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
private theorem fm_none {A C : Type} (l : List A) :
    l.filterMap (fun _ : A => (none : Option C)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

theorem cpt_pairB :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => pairB p.1 p.2) := by
  have hA : ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (p.1, p.1 ++ p.2)) := by
    refine twoPass_polyTime _ _ _
      (Sum.elim (fun b : Bool => some (Sum.inl b)) (fun _ : Bool => none))
      (Sum.elim (fun b : Bool => some (Sum.inr b)) (fun b : Bool => some (Sum.inr b))) ?_
    rintro ⟨x, w⟩
    simp only [encodePair]
    rw [fm_elim, fm_elim, fm_some, fm_some, fm_some, fm_none]
    simp
  have hU : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun a : List Bool => a.map (fun _ => true) ++ [false]) := by
    refine fst_polyTime _ _ _ (fun (_ : Unit) (_ : Bool) => ((), some true))
      (fun _ => some false) () ?_
    intro a
    induction a with
    | nil => rfl
    | cons b l ih =>
      simp only [fstRun, List.map_cons, List.cons_append, Option.toList_some] at ih ⊢
      rw [← ih]; rfl
  refine cpt_congr (cpt_comp (cpt_comp hA (cpt_first hU)) cpt_append) ?_
  rintro ⟨x, w⟩
  simp [pairB, un]

theorem cpt_ifEmpty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then p.2 else []) := by
  obtain ⟨c⟩ := constList_polyTime []
  have hI := Iter.iter_polyTime (fun _ : List Bool => ([] : List Bool)) c 0 (by simp)
  refine cpt_congr (cpt_comp cpt_swap hI) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp [Function.iterate_succ_apply']

theorem cpt_ifNonempty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then [] else p.2) := by
  have hneg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => if x = [] then [true] else []) :=
    cpt_comp (cpt_pair cpt_id (constList_polyTime [true])) cpt_ifEmpty
  refine cpt_congr (cpt_comp (cpt_first hneg) cpt_ifEmpty) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp

theorem cpt_bitFlag {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea Computability.encodeBool f) :
    ComputableInPolyTime ea (fun x : List Bool => x) (fun a => if f a then [true] else []) := by
  have h : ComputableInPolyTime Computability.encodeBool (fun x : List Bool => x)
      (fun b : Bool => if b then [true] else []) := by
    refine filterMap_polyTime _ _ _ (fun b : Bool => if b then some true else none) ?_
    intro b
    cases b <;> simp [Computability.encodeBool]
  exact cpt_comp hf h

private def encT (u : List Bool) : List Bool := u.flatMap (fun b => [true, b])

private def encF (v : List Bool) : List Bool := v.flatMap (fun b => [false, b])

private def twD : Bool → Bool → Bool × Option Bool
  | true, true => (true, some true)
  | _, _ => (false, none)
private theorem twD_run (l : List Bool) :
    fstRun twD (fun _ => none) false l = [] ∧
      fstRun twD (fun _ => none) true l = l.takeWhile id := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => cases b <;> simp [fstRun, twD, ih.1, ih.2]

private def e0D : Bool → Bool → Bool × Option Bool × Option Bool
  | false, true => (false, none, none)
  | false, false => (true, none, none)
  | true, b => (true, some false, some b)
private theorem e0D_run_true (l : List Bool) :
    fstRun2 e0D (fun _ => none) true l = encF l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun2, e0D, encF, ih]
private theorem e0D_run_false (l : List Bool) :
    fstRun2 e0D (fun _ => none) false l = encF (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun2, e0D, ih, e0D_run_true]

private def mkD : Bool × Bool → Bool → (Bool × Bool) × Option Bool
  | (d, false), t => ((d || !t, true), some (t || !d))
  | (d, true), b => ((d, false), some b)

private def mk (l : List Bool) : List Bool := fstRun mkD (fun _ => none) (false, false) l
private theorem mkD_length (q : Bool × Bool) (l : List Bool) :
    (fstRun mkD (fun _ => none) q l).length = l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => obtain ⟨d, ph⟩ := q; cases ph <;> simp [fstRun, mkD, ih]
private theorem mkD_done (v : List Bool) :
    fstRun mkD (fun _ => none) (true, false) (encF v) = encF v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [fstRun, mkD, encF] at ih ⊢; exact ih
private theorem mkD_marked (u r : List Bool) :
    fstRun mkD (fun _ => none) (false, false) (encT u ++ r) =
      encT u ++ fstRun mkD (fun _ => none) (false, false) r := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [fstRun, mkD, encT] at ih ⊢; exact ih
private theorem mk_nil (u : List Bool) : mk (encT u ++ encF []) = encT u ++ encF [] := by
  unfold mk; rw [mkD_marked]; rfl
private theorem mk_cons (u : List Bool) (b : Bool) (v : List Bool) :
    mk (encT u ++ encF (b :: v)) = encT (u ++ [b]) ++ encF v := by
  unfold mk
  rw [mkD_marked]
  have h : fstRun mkD (fun _ => none) (false, false) (encF (b :: v)) =
      true :: b :: encF v := by
    have h' := mkD_done v
    simp [fstRun, mkD, encF] at h' ⊢
    exact h'
  rw [h]
  simp [encT]
private theorem mk_iter (k : ℕ) : ∀ u t : List Bool,
    mk^[k] (encT u ++ encF t) = encT (u ++ t.take k) ++ encF (t.drop k) := by
  induction k with
  | zero => intro u t; simp
  | succ k ih =>
    intro u t
    rw [Function.iterate_succ_apply]
    cases t with
    | nil => rw [mk_nil, ih]; simp
    | cons b t => rw [mk_cons, ih]; simp

private def dcD : Option Bool → Bool → Option Bool × Option (Bool ⊕ Bool)
  | none, t => (some t, none)
  | some t, b => (none, some (if t then Sum.inl b else Sum.inr b))
private theorem dcD_F (v : List Bool) :
    fstRun dcD (fun _ => none) none (encF v) = v.map Sum.inr := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [fstRun, dcD, encF] at ih ⊢; exact ih
private theorem dcD_T (u r : List Bool) :
    fstRun dcD (fun _ => none) none (encT u ++ r) =
      u.map Sum.inl ++ fstRun dcD (fun _ => none) none r := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [fstRun, dcD, encT] at ih ⊢; exact ih

private def rawDec (l : List (Bool ⊕ Bool)) : List Bool × List Bool :=
  (l.filterMap Sum.getLeft?, l.filterMap Sum.getRight?)
private theorem rawDec_tagged (u v : List Bool) :
    rawDec (u.map Sum.inl ++ v.map Sum.inr) = (u, v) := by
  have h1 : ∀ x : List Bool, (x.map (Sum.inl (β := Bool))).filterMap Sum.getLeft? = x := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  have h2 : ∀ x : List Bool, (x.map (Sum.inr (α := Bool))).filterMap Sum.getLeft? = [] := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact ih
  have h3 : ∀ x : List Bool, (x.map (Sum.inl (β := Bool))).filterMap Sum.getRight? = [] := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact ih
  have h4 : ∀ x : List Bool, (x.map (Sum.inr (α := Bool))).filterMap Sum.getRight? = x := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  simp only [rawDec, List.filterMap_append, h1, h2, h3, h4, List.append_nil, List.nil_append]

theorem cpt_unpairB :
    ComputableInPolyTime (fun x : List Bool => x) encodePair unpairB := by
  have hTw : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => s.takeWhile id) :=
    fst_polyTime _ _ _ twD (fun _ => none) true (fun s => (twD_run s).2.symm)
  have hE0 : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => encF (s.dropWhile id).tail) :=
    fst2_polyTime _ _ _ e0D (fun _ => none) false (fun s => (e0D_run_false s).symm)
  have hMk : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) mk :=
    fst_polyTime _ _ _ mkD (fun _ => none) (false, false) (fun _ => rfl)
  obtain ⟨cMk⟩ := hMk
  have hIt := Iter.iter_polyTime mk cMk 0 (fun y => by simp [mk, mkD_length])
  have hDc : ComputableInPolyTime (fun x : List Bool => x) (fun l : List (Bool ⊕ Bool) => l)
      (fun l : List Bool => fstRun dcD (fun _ => none) none l) :=
    fst_polyTime _ _ _ dcD (fun _ => none) none (fun _ => rfl)
  have hRaw : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) encodePair rawDec := by
    refine twoPass_polyTime _ _ _
      (fun s : Bool ⊕ Bool => (Sum.getLeft? s).map Sum.inl)
      (fun s : Bool ⊕ Bool => (Sum.getRight? s).map Sum.inr) ?_
    intro l
    simp only [rawDec, encodePair, List.map_filterMap]
  refine cpt_congr (cpt_comp (cpt_comp (cpt_comp (cpt_pair hE0 hTw) hIt) hDc) hRaw) ?_
  intro s
  have h := mk_iter (s.takeWhile id).length [] (s.dropWhile id).tail
  have e : encT [] ++ encF (s.dropWhile id).tail = encF (s.dropWhile id).tail := rfl
  rw [e] at h
  simp only [h, List.nil_append]
  rw [dcD_T, dcD_F, rawDec_tagged]
  rfl
end PEqualNP.Library.Universal

namespace PEqualNP.Library.Machines
open Turing

inductive MulK
  | I | A | B | C | O
  deriving DecidableEq
instance : Fintype MulK :=
  Fintype.ofList [.I, .A, .B, .C, .O] (fun x => by cases x <;> simp)

inductive MulL
  | split | outer | copy | back | clean
  deriving DecidableEq
instance : Fintype MulL :=
  Fintype.ofList [.split, .outer, .copy, .back, .clean] (fun x => by cases x <;> simp)

abbrev MulΓ : MulK → Type
  | .I => Bool ⊕ Bool
  | .A => Bool
  | .B => Bool
  | .C => Bool
  | .O => Bool

def mulProg : MulL → TM2.Stmt MulΓ MulL (Option Bool)
  | .split =>
    .pop .I (fun _ o => o.map Sum.isLeft)
      (.branch (fun s => s.isSome)
        (.branch (fun s => s == some true)
          (.push .A (fun _ => true) (.goto fun _ => .split))
          (.push .B (fun _ => true) (.goto fun _ => .split)))
        (.goto fun _ => .outer))
  | .outer =>
    .pop .A (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .copy)
        (.goto fun _ => .clean))
  | .copy =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .C (fun _ => true) (.push .O (fun _ => true) (.goto fun _ => .copy)))
        (.goto fun _ => .back))
  | .back =>
    .pop .C (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .B (fun _ => true) (.goto fun _ => .back))
        (.goto fun _ => .outer))
  | .clean =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .clean)
        .halt)

def mulTM : FinTM2 where
  K := MulK
  k₀ := .I
  k₁ := .O
  Γ := MulΓ
  Λ := MulL
  main := .split
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := mulProg

def mstk (i : List (Bool ⊕ Bool)) (a b c o : List Bool) : ∀ k, List (MulΓ k)
  | .I => i
  | .A => a
  | .B => b
  | .C => c
  | .O => o
@[simp] theorem mstk_I (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .I = i := rfl
@[simp] theorem mstk_A (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .A = a := rfl
@[simp] theorem mstk_B (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .B = b := rfl
@[simp] theorem mstk_C (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .C = c := rfl
@[simp] theorem mstk_O (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .O = o := rfl

@[simp] theorem mstk_set_I (i i' : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    Function.update (mstk i a b c o) .I i' = mstk i' a b c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_A (i : List (Bool ⊕ Bool)) (a a' b c o : List Bool) :
    Function.update (mstk i a b c o) .A a' = mstk i a' b c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_B (i : List (Bool ⊕ Bool)) (a b b' c o : List Bool) :
    Function.update (mstk i a b c o) .B b' = mstk i a b' c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_C (i : List (Bool ⊕ Bool)) (a b c c' o : List Bool) :
    Function.update (mstk i a b c o) .C c' = mstk i a b c' o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_O (i : List (Bool ⊕ Bool)) (a b c o o' : List Bool) :
    Function.update (mstk i a b c o) .O o' = mstk i a b c o' := by
  funext k; cases k <;> simp [mstk]

theorem mstk_start (i : List (Bool ⊕ Bool)) :
    mstk i [] [] [] [] = Function.update (fun _ => [] : ∀ k, List (MulΓ k)) .I i := by
  funext k; cases k <;> simp [mstk]
theorem mstk_end (o : List Bool) :
    mstk [] [] [] [] o = Function.update (fun _ => [] : ∀ k, List (MulΓ k)) .O o := by
  funext k; cases k <;> simp [mstk]

abbrev MulCfg : Type := TM2.Cfg MulΓ MulL (Option Bool)

abbrev mulStep : Option MulCfg → Option MulCfg := flip bind (TM2.step mulProg)
theorem split_inl (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inl y :: i) a b c o⟩) =
      some ⟨some .split, some true, mstk i (true :: a) b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem split_inr (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inr y :: i) a b c o⟩) =
      some ⟨some .split, some false, mstk i a (true :: b) c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem split_nil (s : Option Bool) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk [] a b c o⟩) =
      some ⟨some .outer, none, mstk [] a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem outer_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .outer, s, mstk i (y :: a) b c o⟩) =
      some ⟨some .copy, some y, mstk i a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem outer_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (b c o : List Bool) :
    mulStep (some ⟨some .outer, s, mstk i [] b c o⟩) =
      some ⟨some .clean, none, mstk i [] b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem copy_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .copy, s, mstk i a (y :: b) c o⟩) =
      some ⟨some .copy, some y, mstk i a b (true :: c) (true :: o)⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem copy_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a c o : List Bool) :
    mulStep (some ⟨some .copy, s, mstk i a [] c o⟩) =
      some ⟨some .back, none, mstk i a [] c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem back_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .back, s, mstk i a b (y :: c) o⟩) =
      some ⟨some .back, some y, mstk i a (true :: b) c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem back_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a b o : List Bool) :
    mulStep (some ⟨some .back, s, mstk i a b [] o⟩) =
      some ⟨some .outer, none, mstk i a b [] o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem clean_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .clean, s, mstk i a (y :: b) c o⟩) =
      some ⟨some .clean, some y, mstk i a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem clean_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a c o : List Bool) :
    mulStep (some ⟨some .clean, s, mstk i a [] c o⟩) =
      some ⟨none, none, mstk i a [] c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

abbrev rep (n : ℕ) : List Bool := List.replicate n true
theorem rep_succ (n : ℕ) : true :: rep n = rep (n + 1) := rfl
theorem splitLoopW (a : List Bool) :
    ∀ (w : List Bool) (b : ℕ) (s : Option Bool),
      mulStep^[w.length + 1] (some ⟨some .split, s, mstk (w.map Sum.inr) a (rep b) [] []⟩) =
        some ⟨some .outer, none, mstk [] a (rep (w.length + b)) [] []⟩ := by
  intro w
  induction w with
  | nil => intro b s; simpa using split_nil s a (rep b) [] []
  | cons y w ih =>
    intro b s
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, split_inr, rep_succ, ih]
    rw [show w.length + (b + 1) = w.length + 1 + b from by omega]
theorem splitLoopX (w : List Bool) :
    ∀ (x : List Bool) (a : ℕ) (s : Option Bool),
      mulStep^[x.length + (w.length + 1)]
          (some ⟨some .split, s, mstk (x.map Sum.inl ++ w.map Sum.inr) (rep a) [] [] []⟩) =
        some ⟨some .outer, none, mstk [] (rep (x.length + a)) (rep w.length) [] []⟩ := by
  intro x
  induction x with
  | nil =>
    intro a s
    simpa using splitLoopW (rep a) w 0 s
  | cons y x ih =>
    intro a s
    rw [List.length_cons, show x.length + 1 + (w.length + 1) = (x.length + (w.length + 1)) + 1
      from by omega, Function.iterate_succ_apply, List.map_cons, List.cons_append, split_inl,
      rep_succ, ih]
    rw [show x.length + (a + 1) = x.length + 1 + a from by omega]
theorem copyLoop (a : List Bool) :
    ∀ (b c o : ℕ) (s : Option Bool),
      mulStep^[b + 1] (some ⟨some .copy, s, mstk [] a (rep b) (rep c) (rep o)⟩) =
        some ⟨some .back, none, mstk [] a [] (rep (b + c)) (rep (b + o))⟩ := by
  intro b
  induction b with
  | zero => intro c o s; simpa using copy_nil s [] a (rep c) (rep o)
  | succ b ih =>
    intro c o s
    rw [Function.iterate_succ_apply, ← rep_succ b, copy_cons, rep_succ, rep_succ, ih]
    rw [show b + (c + 1) = b + 1 + c from by omega, show b + (o + 1) = b + 1 + o from by omega]
theorem backLoop (a o : List Bool) :
    ∀ (c b : ℕ) (s : Option Bool),
      mulStep^[c + 1] (some ⟨some .back, s, mstk [] a (rep b) (rep c) o⟩) =
        some ⟨some .outer, none, mstk [] a (rep (c + b)) [] o⟩ := by
  intro c
  induction c with
  | zero => intro b s; simpa using back_nil s [] a (rep b) o
  | succ c ih =>
    intro b s
    rw [Function.iterate_succ_apply, ← rep_succ c, back_cons, rep_succ, ih]
    rw [show c + (b + 1) = c + 1 + b from by omega]
theorem outerLoop (b : ℕ) :
    ∀ (a o : ℕ) (s : Option Bool),
      mulStep^[a * (2 * b + 3) + 1] (some ⟨some .outer, s, mstk [] (rep a) (rep b) [] (rep o)⟩) =
        some ⟨some .clean, none, mstk [] [] (rep b) [] (rep (a * b + o))⟩ := by
  intro a
  induction a with
  | zero => intro o s; simpa using outer_nil s [] (rep b) [] (rep o)
  | succ a ih =>
    intro o s
    rw [show (a + 1) * (2 * b + 3) + 1 = (a * (2 * b + 3) + 1) + ((b + 1) + ((b + 1) + 1))
      from by ring, Function.iterate_add_apply mulStep (a * (2 * b + 3) + 1),
      Function.iterate_add_apply mulStep (b + 1) ((b + 1) + 1),
      Function.iterate_succ_apply mulStep (b + 1), ← rep_succ a, outer_cons]
    have h1 : mulStep^[b + 1]
        (some ⟨some .copy, some true, mstk [] (rep a) (rep b) [] (rep o)⟩) =
        some ⟨some .back, none, mstk [] (rep a) [] (rep b) (rep (b + o))⟩ :=
      copyLoop (rep a) b 0 o (some true)
    rw [h1]
    have h2 : mulStep^[b + 1]
        (some ⟨some .back, none, mstk [] (rep a) [] (rep b) (rep (b + o))⟩) =
        some ⟨some .outer, none, mstk [] (rep a) (rep b) [] (rep (b + o))⟩ :=
      backLoop (rep a) (rep (b + o)) b 0 none
    rw [h2, ih]
    rw [show a * b + (b + o) = (a + 1) * b + o from by ring]
theorem cleanLoop (o : List Bool) :
    ∀ (b : ℕ) (s : Option Bool),
      mulStep^[b + 1] (some ⟨some .clean, s, mstk [] [] (rep b) [] o⟩) =
        some ⟨none, none, mstk [] [] [] [] o⟩ := by
  intro b
  induction b with
  | zero => intro s; simpa using clean_nil s [] [] [] o
  | succ b ih =>
    intro s
    rw [Function.iterate_succ_apply, ← rep_succ b, clean_cons, ih]

def mulSteps (x w : ℕ) : ℕ := (w + 1) + ((x * (2 * w + 3) + 1) + (x + (w + 1)))
theorem mul_run (x w : List Bool) :
    (flip bind (TM2.step mulProg))^[mulSteps x.length w.length]
        (some (initList mulTM (x.map Sum.inl ++ w.map Sum.inr))) =
      some (haltList mulTM (rep (x.length * w.length))) := by
  refine (congrArg (fun c => (flip bind (TM2.step mulProg))^[mulSteps x.length w.length]
    (some c)) (initList_eq mulTM _)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq mulTM _)).symm)
  show mulStep^[mulSteps x.length w.length]
    (some (⟨some .split, none, Function.update (fun _ => []) .I
      (x.map Sum.inl ++ w.map Sum.inr)⟩ : MulCfg)) =
    some (⟨none, none, Function.update (fun _ => []) .O (rep (x.length * w.length))⟩ : MulCfg)
  rw [← mstk_start, ← mstk_end, mulSteps, Function.iterate_add_apply mulStep (w.length + 1),
    Function.iterate_add_apply mulStep (x.length * (2 * w.length + 3) + 1)]
  have h1 : mulStep^[x.length + (w.length + 1)]
      (some ⟨some .split, none, mstk (x.map Sum.inl ++ w.map Sum.inr) [] [] [] []⟩) =
      some ⟨some .outer, none, mstk [] (rep x.length) (rep w.length) [] []⟩ :=
    splitLoopX w x 0 none
  rw [h1]
  have h2 : mulStep^[x.length * (2 * w.length + 3) + 1]
      (some ⟨some .outer, none, mstk [] (rep x.length) (rep w.length) [] []⟩) =
      some ⟨some .clean, none, mstk [] [] (rep w.length) [] (rep (x.length * w.length))⟩ :=
    outerLoop w.length x.length 0 none
  rw [h2, cleanLoop]

theorem mul_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => List.replicate (p.1.length * p.2.length) true)) := by
  exact ⟨{
    tm := mulTM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p =>
      { steps := mulSteps p.1.length p.2.length
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := mul_run p.1 p.2
          exact (congrArg (fun l => (flip bind (TM2.step mulProg))^[mulSteps p.1.length
            p.2.length] (some (initList mulTM l))) (hm _ (encodePair p))).trans
            (this.trans (congrArg (fun l => some (haltList mulTM l)) (hm Bool _).symm))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_pow, encodePair, List.length_append,
            List.length_map, mulSteps]
          nlinarith [Nat.zero_le (p.1.length * p.1.length),
            Nat.zero_le (p.2.length * p.2.length), Nat.zero_le (p.1.length * p.2.length)] } }⟩
end PEqualNP.Library.Machines

namespace PEqualNP.Library.Universal
open PEqualNP.Library PEqualNP.Library.Machines
private theorem cptc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h
private def hdD : Bool → Bool → Bool × Option Bool
  | true, true => (true, some true)
  | _, _ => (false, none)
private theorem hdD_run (l : List Bool) :
    fstRun hdD (fun _ => none) false l = [] ∧
      fstRun hdD (fun _ => none) true l = l.takeWhile id := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => cases b <;> simp [fstRun, hdD, ih.1, ih.2]

theorem cpt_hd :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) hd :=
  fst_polyTime _ _ _ hdD (fun _ => none) true (fun s => (hdD_run s).2.symm)
private def dnD : Bool → Bool → Bool × Option Bool
  | false, true => (false, none)
  | false, false => (true, none)
  | true, b => (true, some b)
private theorem dnD_true (l : List Bool) : fstRun dnD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, dnD, ih]
private theorem dnD_false (l : List Bool) :
    fstRun dnD (fun _ => none) false l = (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun, dnD, ih, dnD_true]

theorem cpt_dropN :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) dropN :=
  fst_polyTime _ _ _ dnD (fun _ => none) false (fun s => (dnD_false s).symm)
private def tlD : Bool → Bool → Bool × Option Bool
  | false, _ => (true, none)
  | true, b => (true, some b)
private theorem tlD_true (l : List Bool) : fstRun tlD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, tlD, ih]
private theorem tlD_false (l : List Bool) : fstRun tlD (fun _ => none) false l = l.tail := by
  cases l with
  | nil => rfl
  | cons b l => simp [fstRun, tlD, tlD_true]

theorem cpt_tail :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => s.tail) :=
  fst_polyTime _ _ _ tlD (fun _ => none) false (fun s => (tlD_false s).symm)
private theorem blank_run (l : List Bool) :
    fstRun (fun (_ : Unit) (_ : Bool) => ((), some false)) (fun _ => none) () l = blank l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, blank] at ih ⊢; exact ih

theorem cpt_blank :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) blank :=
  fst_polyTime _ _ _ (fun (_ : Unit) (_ : Bool) => ((), some false)) (fun _ => none) ()
    (fun s => (blank_run s).symm)

theorem cpt_const (l : List Bool) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun _ : List Bool => l) :=
  constList_polyTime l

theorem cpt_mulU :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => mulU p.1 p.2) :=
  cptc mul_polyTime (fun _ => rfl)

theorem cpt_unpairB1 :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => (unpairB s).1) :=
  cptc (cpt_comp cpt_unpairB cpt_fst) (fun _ => rfl)

theorem cpt_unpairB2 :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => (unpairB s).2) :=
  cptc (cpt_comp cpt_unpairB cpt_snd) (fun _ => rfl)

theorem cpt_app2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => u s ++ v s) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_append) (fun _ => rfl)

theorem cpt_pairB2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => pairB (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_pairB) (fun _ => rfl)

theorem cpt_mulU2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => mulU (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_mulU) (fun _ => rfl)

theorem cpt_sel {f a b : List Bool → List Bool}
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f)
    (ha : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) a)
    (hb : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) b) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => sel (f s) (a s) (b s)) := by
  have h1 := cpt_comp (cpt_pair hf ha) cpt_ifEmpty
  have h2 := cpt_comp (cpt_pair hf hb) cpt_ifNonempty
  refine cptc (cpt_app2 h1 h2) ?_
  intro s
  by_cases h : f s = [] <;> simp [sel, h]

theorem cpt_iterLen {g cnt arg : List Bool → List Bool}
    (hg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (hgl : ∀ s, (g s).length ≤ s.length)
    (hcnt : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) cnt)
    (harg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) arg) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  have hI : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c 0 (fun y => by simpa using hgl y)
  exact cptc (cpt_comp (cpt_pair harg hcnt) hI) (fun _ => rfl)
end PEqualNP.Library.Universal

namespace PEqualNP.Library.Universal
open PEqualNP.Library PEqualNP.Library.Machines
private theorem cptE {f f' : List Bool → List Bool} (h : PlainCPT f) (e : ∀ a, f a = f' a) :
    PlainCPT f' := by
  obtain rfl : f = f' := funext e
  exact h
theorem cpt_tail1 {f : List Bool → List Bool} (hf : PlainCPT f) : PlainCPT (fun y => (f y).tail) :=
  cpt_comp hf cpt_tail
theorem cpt_unpairB1_1 {f : List Bool → List Bool} (hf : PlainCPT f) :
    PlainCPT (fun y => (unpairB (f y)).1) :=
  cptE (cpt_comp hf cpt_unpairB1) (fun _ => rfl)
theorem cpt_unpairB2_1 {f : List Bool → List Bool} (hf : PlainCPT f) :
    PlainCPT (fun y => (unpairB (f y)).2) :=
  cptE (cpt_comp hf cpt_unpairB2) (fun _ => rfl)

theorem cpt_cons1 (b : Bool) {f : List Bool → List Bool} (hf : PlainCPT f) :
    PlainCPT (fun y => b :: f y) :=
  cptE (cpt_app2 (cpt_const [b]) hf) (fun _ => rfl)

theorem cpt_iterGrow {g cnt arg : List Bool → List Bool} (hg : PlainCPT g) (k : ℕ)
    (hgl : ∀ s, (g s).length ≤ s.length + k) (hcnt : PlainCPT cnt) (harg : PlainCPT arg) :
    PlainCPT (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  have hI : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c k hgl
  exact cptE (cpt_comp (cpt_pair harg hcnt) hI) (fun _ => rfl)
end PEqualNP.Library.Universal

namespace PEqualNP.Library.SearchHelpers.Tab.StepW
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
theorem cptE {f f' : List Bool → List Bool} (h : PlainCPT f) (e : ∀ a, f a = f' a) :
    PlainCPT f' := by
  obtain rfl : f = f' := funext e
  exact h

theorem cpt_iterMeasure {g cnt arg : List Bool → List Bool} (hg : PlainCPT g)
    (m : List Bool → ℕ) (a : ℕ) (hm : ∀ y, m (g y) ≤ m y)
    (hgl : ∀ y, (g y).length ≤ y.length + m y) (ha : ∀ y, m y ≤ a * y.length + a)
    (hcnt : PlainCPT cnt) (harg : PlainCPT arg) :
    PlainCPT (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  exact cptE (cpt_comp (cpt_pair harg hcnt) (Iter.iter_polyTime_measure g c m a hm hgl ha))
    (fun _ => rfl)
end PEqualNP.Library.SearchHelpers.Tab.StepW

namespace PEqualNP.Library.SearchHelpers.KSat.Hard
open PEqualNP.Search PEqualNP.Library PEqualNP.Library.Universal PEqualNP.Library.Machines
  PEqualNP.Library.SearchHelpers.SatV PEqualNP.Library.SearchHelpers.Tab.StepW

inductive IS : Type
  | b | t | f | e
  deriving DecidableEq
instance : Fintype IS :=
  ⟨{.b, .t, .f, .e}, fun q => by cases q <;> simp⟩
def hiD : IS → Bool → IS × Option Bool
  | .b, true => (.t, some true)
  | .b, false => (.f, some false)
  | .t, d => (.b, some d)
  | .f, d => (.e, some d)
  | .e, _ => (.e, none)
theorem hiD_e (l : List Bool) : fstRun hiD (fun _ => none) IS.e l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, hiD, ih]
theorem hiD_run : ∀ s : List Bool, fstRun hiD (fun _ => none) IS.b s = headI s
  | [] => rfl
  | [a] => by cases a <;> rfl
  | true :: d :: r => by simp [fstRun, hiD, headI, hiD_run r]
  | false :: d :: r => by simp [fstRun, hiD, headI, hiD_e]
theorem cpt_headI : PlainCPT headI :=
  fst_polyTime _ _ _ hiD (fun _ => none) IS.b (fun s => (hiD_run s).symm)
def diD : IS → Bool → IS × Option Bool
  | .b, true => (.t, none)
  | .b, false => (.f, none)
  | .t, _ => (.b, none)
  | .f, _ => (.e, none)
  | .e, a => (.e, some a)
theorem diD_e (l : List Bool) : fstRun diD (fun _ => none) IS.e l = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, diD, ih]
theorem diD_run : ∀ s : List Bool, fstRun diD (fun _ => none) IS.b s = dropI s
  | [] => rfl
  | [a] => by cases a <;> rfl
  | true :: d :: r => by simp [fstRun, diD, dropI, diD_run r]
  | false :: d :: r => by simp [fstRun, diD, dropI, diD_e]
theorem cpt_dropI : PlainCPT dropI :=
  fst_polyTime _ _ _ diD (fun _ => none) IS.b (fun s => (diD_run s).symm)
def ieD : IS → Bool → IS × Option Bool
  | .b, false => (.f, none)
  | .f, false => (.t, none)
  | .t, _ => (.t, none)
  | _, _ => (.e, none)
def ieF : IS → Option Bool
  | .t => some true
  | _ => none
theorem ieD_e (l : List Bool) : fstRun ieD ieF IS.e l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, ieD, ih]
theorem ieD_t (l : List Bool) : fstRun ieD ieF IS.t l = [true] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, ieD, ih]
theorem ieD_run (s : List Bool) : fstRun ieD ieF IS.b s = bflag (isEnd s) := by
  rcases s with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> cases b <;> simp [fstRun, ieD, ieD_e, ieD_t, isEnd, bflag]
theorem cpt_isEndF : PlainCPT (fun s => bflag (isEnd s)) :=
  fst_polyTime _ _ _ ieD ieF IS.b (fun s => (ieD_run s).symm)
theorem cpt_wfF : PlainCPT (fun s => bflag (wfB s)) :=
  fst_polyTime _ _ _ (fun (q : WS) (a : Bool) => (wfD q a, (none : Option Bool)))
    (fun q => if q = WS.a then some true else none) WS.a (fun s => wfB_eq_fstRun s)
end PEqualNP.Library.SearchHelpers.KSat.Hard
namespace PEqualNP.Library.SearchHelpers.KSat
open PEqualNP.Search PEqualNP.Library.SearchHelpers.SatV Hard
end PEqualNP.Library.SearchHelpers.KSat

namespace PEqualNP.MetaComplexity.Helpers.Machines
open Turing PEqualNP.Library.Machines
namespace StrEq

abbrev SΓ (A : Type) : Bool × Bool → Type
  | (false, false) => A ⊕ A
  | (false, true) => Option A
  | (true, false) => Option A
  | (true, true) => Bool

inductive SL : Type
  | split
  | cmp
  deriving DecidableEq
instance : Fintype SL :=
  Fintype.ofList [SL.split, SL.cmp] (fun x => by cases x <;> simp)

abbrev Sσ (A : Type) : Type := Option A × Option A × Bool
variable {A : Type}

def eqProg [DecidableEq A] : SL → TM2.Stmt (SΓ A) SL (Sσ A)
  | .split =>
    .pop (false, false)
      (fun _ (o : Option (A ⊕ A)) => (o.bind Sum.getLeft?, o.bind Sum.getRight?, true))
      (.branch (fun s => s.1.isSome)
        (.push (false, true) (fun s => s.1) (.goto fun _ => .split))
        (.branch (fun s => s.2.1.isSome)
          (.push (true, false) (fun s => s.2.1) (.goto fun _ => .split))
          (.goto fun _ => .cmp)))
  | .cmp =>
    .pop (false, true) (fun s (o : Option (Option A)) => (o.join, s.2.1, s.2.2))
      (.pop (true, false) (fun s (o : Option (Option A)) => (s.1, o.join, s.2.2))
        (.branch (fun s => s.1.isSome || s.2.1.isSome)
          (.load (fun s => (none, none, s.2.2 && decide (s.1 = s.2.1))) (.goto fun _ => .cmp))
          (.push (true, true) (fun s => s.2.2) (.load (fun _ => (none, none, false)) .halt))))

def eqM (A : Type) [Fintype A] [DecidableEq A] : FinTM2 where
  K := Bool × Bool
  k₀ := (false, false)
  k₁ := (true, true)
  Γ := SΓ A
  Λ := SL
  main := .split
  σ := Sσ A
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype (A ⊕ A))
  m := eqProg

def lst (l : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) : ∀ k, List (SΓ A k)
  | (false, false) => l
  | (false, true) => u
  | (true, false) => v
  | (true, true) => o
theorem lst_in (l : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) :
    lst l u v o (false, false) = l := rfl
theorem lst_a (l : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) :
    lst l u v o (false, true) = u := rfl
theorem lst_b (l : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) :
    lst l u v o (true, false) = v := rfl
theorem lst_out (l : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) :
    lst l u v o (true, true) = o := rfl
theorem lst_set_in (l l' : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) :
    Function.update (lst l u v o) (false, false) l' = lst l' u v o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_set_a (l : List (A ⊕ A)) (u u' v : List (Option A)) (o : List Bool) :
    Function.update (lst l u v o) (false, true) u' = lst l u' v o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_set_b (l : List (A ⊕ A)) (u v v' : List (Option A)) (o : List Bool) :
    Function.update (lst l u v o) (true, false) v' = lst l u v' o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_set_out (l : List (A ⊕ A)) (u v : List (Option A)) (o o' : List Bool) :
    Function.update (lst l u v o) (true, true) o' = lst l u v o' := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_start (l : List (A ⊕ A)) :
    lst l [] [] [] = Function.update (fun _ => [] : ∀ k, List (SΓ A k)) (false, false) l := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_end (o : List Bool) :
    lst ([] : List (A ⊕ A)) [] [] o =
      Function.update (fun _ => [] : ∀ k, List (SΓ A k)) (true, true) o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]

abbrev SCfg (A : Type) : Type := TM2.Cfg (SΓ A) SL (Sσ A)
variable [DecidableEq A]

abbrev eqStep : Option (SCfg A) → Option (SCfg A) := flip bind (TM2.step eqProg)
theorem split_inl (s : Sσ A) (a : A) (l : List (A ⊕ A)) (u v : List (Option A))
    (o : List Bool) :
    TM2.step eqProg (⟨some .split, s, lst (Sum.inl a :: l) u v o⟩ : SCfg A) =
      some ⟨some .split, (some a, none, true), lst l (some a :: u) v o⟩ := by
  simp only [TM2.step, eqProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_cons, List.tail_cons, Option.bind_some, Sum.getLeft?_inl,
    Sum.getRight?_inl, Option.isSome_some, Bool.cond_true]
  rw [lst_set_in, lst_a, lst_set_a]
theorem split_inr (s : Sσ A) (a : A) (l : List (A ⊕ A)) (u v : List (Option A))
    (o : List Bool) :
    TM2.step eqProg (⟨some .split, s, lst (Sum.inr a :: l) u v o⟩ : SCfg A) =
      some ⟨some .split, (none, some a, true), lst l u (some a :: v) o⟩ := by
  simp only [TM2.step, eqProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_cons, List.tail_cons, Option.bind_some, Sum.getLeft?_inr,
    Sum.getRight?_inr, Option.isSome_some, Option.isSome_none, Bool.cond_true, Bool.cond_false]
  rw [lst_set_in, lst_b, lst_set_b]
theorem split_nil (s : Sσ A) (u v : List (Option A)) (o : List Bool) :
    TM2.step eqProg (⟨some .split, s, lst [] u v o⟩ : SCfg A) =
      some ⟨some .cmp, (none, none, true), lst [] u v o⟩ := by
  simp only [TM2.step, eqProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_nil, List.tail_nil, Option.bind_none, Option.isSome_none, Bool.cond_false]
  rw [lst_set_in]
theorem cmp_step (s : Sσ A) (x y : List A) (o : List Bool) (h : x ≠ [] ∨ y ≠ []) :
    TM2.step eqProg (⟨some .cmp, s, lst [] (x.map some) (y.map some) o⟩ : SCfg A) =
      some ⟨some .cmp, (none, none, s.2.2 && decide (x.head? = y.head?)),
        lst [] (x.tail.map some) (y.tail.map some) o⟩ := by
  simp only [TM2.step, eqProg, TM2.stepAux]
  rw [lst_a, lst_set_a, lst_b, lst_set_b]
  rcases x with _ | ⟨a, x⟩ <;> rcases y with _ | ⟨b, y⟩ <;> simp at h ⊢
theorem cmp_nil (s : Sσ A) (o : List Bool) :
    TM2.step eqProg (⟨some .cmp, s, lst [] [] [] o⟩ : SCfg A) =
      some ⟨none, (none, none, false), lst [] [] [] (s.2.2 :: o)⟩ := by
  simp only [TM2.step, eqProg, TM2.stepAux]
  rw [lst_a, lst_set_a, lst_b, lst_set_b]
  simp only [List.head?_nil, List.tail_nil, Option.join_none, Option.isSome_none, Bool.or_self,
    Bool.cond_false]
  rw [lst_out, lst_set_out]
theorem splitLoop :
    ∀ (l : List (A ⊕ A)) (u v : List (Option A)) (s : Sσ A),
      eqStep^[l.length + 1] (some (⟨some .split, s, lst l u v []⟩ : SCfg A)) =
        some ⟨some .cmp, (none, none, true),
          lst [] ((l.filterMap Sum.getLeft?).reverse.map some ++ u)
            ((l.filterMap Sum.getRight?).reverse.map some ++ v) []⟩ := by
  intro l
  induction l with
  | nil => intro u v s; exact split_nil s u v []
  | cons x l ih =>
    intro u v s
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : eqStep (some (⟨some .split, s, lst (Sum.inl a :: l) u v []⟩ : SCfg A)) =
          some ⟨some .split, (some a, none, true), lst l (some a :: u) v []⟩ :=
        split_inl s a l u v []
      rw [e, ih]
      simp [List.filterMap_cons]
    | inr a =>
      have e : eqStep (some (⟨some .split, s, lst (Sum.inr a :: l) u v []⟩ : SCfg A)) =
          some ⟨some .split, (none, some a, true), lst l u (some a :: v) []⟩ :=
        split_inr s a l u v []
      rw [e, ih]
      simp [List.filterMap_cons]
theorem flag_step (f : Bool) (x y : List A) :
    (f && decide (x.head? = y.head?) && decide (x.tail = y.tail)) = (f && decide (x = y)) := by
  rw [Bool.eq_iff_iff]
  rcases x with _ | ⟨a, x⟩ <;> rcases y with _ | ⟨b, y⟩ <;> simp [and_assoc]
  intro _ _
  exact decide_eq_true_iff
theorem cmpLoop :
    ∀ (n : ℕ) (x y : List A) (s : Sσ A), max x.length y.length = n →
      eqStep^[n + 1] (some (⟨some .cmp, s, lst [] (x.map some) (y.map some) []⟩ : SCfg A)) =
        some ⟨none, (none, none, false), lst [] [] [] [s.2.2 && decide (x = y)]⟩ := by
  intro n
  induction n with
  | zero =>
    intro x y s h
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst hx hy
    rw [show (s.2.2 && decide (([] : List A) = [])) = s.2.2 by simp]
    exact cmp_nil s []
  | succ n ih =>
    intro x y s h
    rw [Function.iterate_succ_apply]
    have hne : x ≠ [] ∨ y ≠ [] := by
      by_contra hc
      simp only [not_or, not_not] at hc
      rw [hc.1, hc.2] at h
      simp at h
    have e : eqStep (some (⟨some .cmp, s, lst [] (x.map some) (y.map some) []⟩ : SCfg A)) =
        some ⟨some .cmp, (none, none, s.2.2 && decide (x.head? = y.head?)),
          lst [] (x.tail.map some) (y.tail.map some) []⟩ := cmp_step s x y [] hne
    rw [e, ih x.tail y.tail _ (by simp only [List.length_tail]; omega)]
    exact congrArg (fun b => some (⟨none, (none, none, false), lst [] [] [] [b]⟩ : SCfg A))
      (flag_step s.2.2 x y)
theorem eq_run [Fintype A] (p : List A × List A) :
    ∃ n, n ≤ 2 * (Gen.gpair (p.1, p.2)).length + 2 ∧
      eqStep^[n] (some (initList (eqM A) (Gen.gpair (p.1, p.2)))) =
        some (haltList (eqM A) [decide (p.1 = p.2)]) := by
  have hs := splitLoop (Gen.gpair (p.1, p.2)) [] [] (none, none, false)
  rw [Gen.gpair_left, Gen.gpair_right, List.append_nil, List.append_nil] at hs
  have hc := cmpLoop (max p.1.reverse.length p.2.reverse.length) p.1.reverse p.2.reverse
    (none, none, true) rfl
  have hd : (true && decide (p.1.reverse = p.2.reverse)) = decide (p.1 = p.2) := by simp
  rw [hd] at hc
  refine ⟨(max p.1.reverse.length p.2.reverse.length + 1) +
    ((Gen.gpair (p.1, p.2)).length + 1), ?_, ?_⟩
  · rw [Gen.gpair_length, List.length_reverse, List.length_reverse]
    omega
  · refine (congrArg (fun c => eqStep^[_] (some c)) (initList_eq (eqM A) _)).trans
      (Eq.trans ?_ (congrArg some (haltList_eq (eqM A) [decide (p.1 = p.2)])).symm)
    show eqStep^[_]
      (some (⟨some .split, (none, none, false),
        Function.update (fun _ => []) (false, false) (Gen.gpair (p.1, p.2))⟩ : SCfg A)) =
      some (⟨none, (none, none, false),
        Function.update (fun _ => []) (true, true) [decide (p.1 = p.2)]⟩ : SCfg A)
    rw [← lst_start, ← lst_end, Function.iterate_add_apply, hs, hc]
end StrEq
open StrEq in

theorem strEq_polyTime {A : Type} [Fintype A] [DecidableEq A] :
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun p : List A × List A => PEqualNP.Library.Machines.Gen.gpair (p.1, p.2))
      Computability.encodeBool (fun p : List A × List A => decide (p.1 = p.2))) :=
  ⟨{
    tm := eqM A
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun p =>
      { steps := Classical.choose (eq_run p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have hout : [decide (p.1 = p.2)] =
              List.map (Equiv.refl Bool).invFun
                (Computability.encodeBool (decide (p.1 = p.2))) := by
            rw [hm]
            rfl
          exact (congrArg (fun x => eqStep^[Classical.choose (eq_run p)]
            (some (initList (eqM A) x))) (hm _ (Gen.gpair (p.1, p.2)))).trans
            ((Classical.choose_spec (eq_run p)).2.trans
              (congrArg (fun x => some (haltList (eqM A) x)) hout))
        steps_le_m := by
          have h := (Classical.choose_spec (eq_run p)).1
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          exact h } }⟩
end PEqualNP.MetaComplexity.Helpers.Machines

namespace PEqualNP.Library.SearchHelpers.TwoSat
open PEqualNP.Search PEqualNP.Library PEqualNP.Library.Universal PEqualNP.Library.Machines
  PEqualNP.Library.SearchHelpers.SatV PEqualNP.Library.SearchHelpers.Tab.StepW
theorem cptG {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h

def poD : KSat.Hard.IS → Bool → KSat.Hard.IS × Option Bool
  | .b, _ => (.t, none)
  | .t, true => (.e, some true)
  | _, _ => (.e, none)
theorem poD_e (l : List Bool) : fstRun poD (fun _ => none) KSat.Hard.IS.e l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, poD, ih]
theorem poD_run (s : List Bool) :
    fstRun poD (fun _ => none) KSat.Hard.IS.b s = bflag (polB s) := by
  rcases s with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · rfl
  · cases b <;> simp [fstRun, poD, poD_e, polB, bflag]
theorem cpt_polF : PlainCPT (fun s => bflag (polB s)) :=
  fst_polyTime _ _ _ poD (fun _ => none) KSat.Hard.IS.b (fun s => (poD_run s).symm)

inductive Ph : Type
  | b | t | f
  deriving DecidableEq
instance : Fintype Ph :=
  ⟨{.b, .t, .f}, fun q => by cases q <;> simp⟩

def wD : Option (Fin 3 × Ph) → Bool → Option (Fin 3 × Ph) × Option Bool
  | none, _ => (none, none)
  | some (n, .b), true => (some (n, .t), none)
  | some (n, .b), false => (some (n, .f), none)
  | some (n, .t), _ => (some (n, .b), none)
  | some (n, .f), false => (if 0 < n.val then some (⟨0, by omega⟩, .b) else none, none)
  | some (n, .f), true =>
    (if h : n.val < 2 then some (⟨n.val + 1, by omega⟩, .b) else none, none)

def wF : Option (Fin 3 × Ph) → Option Bool
  | some (_, .b) => some true
  | _ => none
theorem wD_none (l : List Bool) : fstRun wD wF none l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, wD, ih]
theorem wD_run : ∀ (x : List Bool) (n : ℕ) (h : n < 3),
    fstRun wD wF (some (⟨n, h⟩, Ph.b)) x = bflag (w2 n x)
  | [], n, h => by simp [fstRun, wF, w2, bflag]
  | [a], n, h => by cases a <;> simp [fstRun, wD, wF, w2, bflag]
  | true :: d :: r, n, h => by simp [fstRun, wD, w2, wD_run r n h]
  | false :: false :: r, n, h => by
    by_cases h0 : 0 < n
    · simp only [fstRun, wD, w2, h0, ite_true, Option.toList_none, List.nil_append,
        decide_true, Bool.true_and]
      exact wD_run r 0 (by omega)
    · simp [fstRun, wD, w2, h0, wD_none, bflag]
  | false :: true :: r, n, h => by
    by_cases h2 : n < 2
    · simp [fstRun, wD, w2, h2, wD_run r (n + 1) (by omega)]
    · simp [fstRun, wD, w2, h2, wD_none, bflag]
theorem cpt_w2F : PlainCPT (fun x => bflag (w2 0 x)) :=
  fst_polyTime _ _ _ wD wF (some (⟨0, by omega⟩, Ph.b))
    (fun x => (wD_run x 0 (by omega)).symm)
theorem neS_true (l : List Bool) :
    fstRun (fun (_ : Bool) (_ : Bool) => (true, (none : Option Bool))) (fun q => some q) true l =
      [true] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, ih]
theorem cpt_neS :
    ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun l : List Bool => !l.isEmpty) :=
  fst_polyTime _ _ _ (fun (_ : Bool) (_ : Bool) => (true, (none : Option Bool)))
    (fun q => some q) false (fun l => by
      cases l with
      | nil => rfl
      | cons b l => simp [fstRun, neS_true, Computability.encodeBool])
theorem flag_ne (F : List Bool) : sel F [] [true] = bflag (!F.isEmpty) := by
  cases F <;> simp [sel, bflag]
theorem flag_and (m p : Bool) : sel (bflag m) [] (bflag p) = bflag (m && p) := by
  cases m <;> cases p <;> simp [sel, bflag]
theorem flag_fin (a b : Bool) (B : List Bool) :
    (!(sel (bflag a) [] (sel (bflag b) [] (sel B [true] []))).isEmpty) =
      (a && (b && B.isEmpty)) := by
  cases a <;> cases b <;> cases B <;> simp [sel, bflag]
theorem cpt_eqF {u v : List Bool → List Bool} (hu : PlainCPT u) (hv : PlainCPT v) :
    PlainCPT (fun s => bflag (decide (u s = v s))) := by
  have s : ComputableInPolyTime encodePair Computability.encodeBool
      (fun p : List Bool × List Bool => decide (p.1 = p.2)) :=
    PEqualNP.MetaComplexity.Helpers.Machines.strEq_polyTime (A := Bool)
  exact cptG (cpt_bitFlag (cpt_comp (cpt_pair hu hv) s)) (fun _ => rfl)
theorem cpt_memStep : PlainCPT memStep := by
  have hc : PlainCPT (fun s => (unpairB s).1) := cpt_unpairB1
  have h2 : PlainCPT (fun s => (unpairB s).2) := cpt_unpairB2
  have hr : PlainCPT (fun s => (unpairB (unpairB s).2).1) := cpt_unpairB1_1 h2
  have hfl : PlainCPT (fun s => (unpairB (unpairB s).2).2) := cpt_unpairB2_1 h2
  have hd : PlainCPT (fun s => dropI (unpairB (unpairB s).2).1) := cpt_comp hr KSat.Hard.cpt_dropI
  have hh : PlainCPT (fun s => headI (unpairB (unpairB s).2).1) := cpt_comp hr KSat.Hard.cpt_headI
  have he : PlainCPT (fun s => bflag (decide (headI (unpairB (unpairB s).2).1 = (unpairB s).1))) :=
    cpt_eqF hh hc
  exact cptG (cpt_pairB2 hc (cpt_pairB2 hd (cpt_app2 hfl he))) (fun _ => rfl)
theorem cpt_memB {C W : List Bool → List Bool} (hC : PlainCPT C) (hW : PlainCPT W) :
    PlainCPT (fun s => bflag (memB (C s) (W s))) := by
  have hit : PlainCPT (fun s => memStep^[(W s).length] (pairB (C s) (pairB (W s) []))) :=
    cpt_iterGrow cpt_memStep 3 memStep_length hW (cpt_pairB2 hC (cpt_pairB2 hW (cpt_const [])))
  have hF : PlainCPT (fun s =>
      (unpairB (unpairB (memStep^[(W s).length] (pairB (C s) (pairB (W s) [])))).2).2) :=
    cpt_unpairB2_1 (cpt_unpairB2_1 hit)
  exact cptG (cpt_sel hF (cpt_const []) (cpt_const [true])) (fun s => flag_ne _)
theorem cpt_negI {I : List Bool → List Bool} (hI : PlainCPT I) : PlainCPT (fun s => negI (I s)) := by
  have hP : PlainCPT (fun s => bflag (polB (I s))) := cptG (cpt_comp hI cpt_polF) (fun _ => rfl)
  have hT : PlainCPT (fun s => (I s).tail.tail) := cpt_tail1 (cpt_tail1 hI)
  exact cptG (cpt_sel hP (cpt_cons1 true (cpt_cons1 true hT)) (cpt_cons1 true (cpt_cons1 false hT)))
    (fun _ => rfl)
theorem cpt_fw {H G L : List Bool → List Bool} (hH : PlainCPT H) (hG : PlainCPT G) (hL : PlainCPT L) :
    PlainCPT (fun s => fw (H s) (G s) (L s)) :=
  cptG (cpt_sel (cpt_memB (cpt_negI hH) hL) (cpt_const []) hG) (fun _ => rfl)
theorem cpt_stepS : PlainCPT stepS := by
  have hF : PlainCPT (fun s => (unpairB s).1) := cpt_unpairB1
  have hL : PlainCPT (fun s => (unpairB s).2) := cpt_unpairB2
  have h1 := cpt_comp hF KSat.Hard.cpt_headI
  have d1 := cpt_comp hF KSat.Hard.cpt_dropI
  have h2 := cpt_comp d1 KSat.Hard.cpt_headI
  have d2 := cpt_comp d1 KSat.Hard.cpt_dropI
  have h3 := cpt_comp d2 KSat.Hard.cpt_headI
  have d3 := cpt_comp d2 KSat.Hard.cpt_dropI
  have hEnd : PlainCPT (fun s => bflag (isEnd (dropI (unpairB s).1))) :=
    cptG (cpt_comp d1 KSat.Hard.cpt_isEndF) (fun _ => rfl)
  have hbin := cpt_pairB2 (cpt_app2 d3 (cpt_app2 h1 (cpt_app2 h2 h3)))
    (cpt_app2 hL (cpt_app2 (cpt_fw h1 h2 hL) (cpt_fw h2 h1 hL)))
  have hunit := cpt_pairB2 (cpt_app2 d2 (cpt_app2 h1 h2)) (cpt_app2 hL (cpt_fw h1 h1 hL))
  exact cptG (cpt_sel hEnd hbin hunit) (fun _ => rfl)
theorem hd_len (s : List Bool) : (headI s).length + (dropI s).length = s.length := by
  have h := congrArg List.length (headI_dropI s)
  simpa using h
theorem stepP_shape (F L : List Bool) : ∃ F' L' : List Bool,
    stepP F L = pairB F' L' ∧ F'.length = F.length ∧ L'.length ≤ L.length + F.length := by
  have a1 := hd_len F
  have a2 := hd_len (dropI F)
  have a3 := hd_len (dropI (dropI F))
  have f1 := fw_length (headI F) (headI (dropI F)) L
  have f2 := fw_length (headI (dropI F)) (headI F) L
  have f3 := fw_length (headI F) (headI F) L
  unfold stepP sel
  split
  · refine ⟨_, _, rfl, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
  · refine ⟨_, _, rfl, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
theorem stepS_measure (y : List Bool) :
    (unpairB (stepS y)).1.length + 1 ≤ (unpairB y).1.length + 1 := by
  obtain ⟨F', L', h, hF, -⟩ := stepP_shape (unpairB y).1 (unpairB y).2
  rw [stepS, h, unpairB_pairB]
  exact Nat.succ_le_succ (le_of_eq hF)
theorem stepS_length (y : List Bool) :
    (stepS y).length ≤ y.length + ((unpairB y).1.length + 1) := by
  obtain ⟨F', L', h, hF, hL⟩ := stepP_shape (unpairB y).1 (unpairB y).2
  have h1 := unpairB_length y
  rw [stepS, h, pairB_length]
  omega
theorem cpt_closS {X A : List Bool → List Bool} (hX : PlainCPT X) (hA : PlainCPT A) :
    PlainCPT (fun s => closS (X s) (A s)) :=
  cpt_unpairB2_1 (cpt_iterMeasure cpt_stepS (fun y => (unpairB y).1.length + 1) 1
    stepS_measure stepS_length (fun y => by have := unpairB_length y; omega)
    (cpt_mulU2 hX hX) (cpt_pairB2 hX hA))
theorem cpt_badI {X I : List Bool → List Bool} (hX : PlainCPT X) (hI : PlainCPT I) :
    PlainCPT (fun s => bflag (badI (X s) (I s))) := by
  have hN := cpt_negI hI
  have m1 := cpt_memB hN (cpt_closS hX hI)
  have m2 := cpt_memB hI (cpt_closS hX hN)
  exact cptG (cpt_sel m1 (cpt_const []) m2) (fun s => flag_and _ _)
theorem cpt_chkStep : PlainCPT chkStep := by
  have hX : PlainCPT (fun s => (unpairB s).1) := cpt_unpairB1
  have h2 : PlainCPT (fun s => (unpairB s).2) := cpt_unpairB2
  have hR : PlainCPT (fun s => (unpairB (unpairB s).2).1) := cpt_unpairB1_1 h2
  have hB : PlainCPT (fun s => (unpairB (unpairB s).2).2) := cpt_unpairB2_1 h2
  have hD := cpt_comp hR KSat.Hard.cpt_dropI
  have hH := cpt_comp hR KSat.Hard.cpt_headI
  have hEnd : PlainCPT (fun s => bflag (isEnd (unpairB (unpairB s).2).1)) :=
    cptG (cpt_comp hR KSat.Hard.cpt_isEndF) (fun _ => rfl)
  have hbad := cpt_badI hX hH
  exact cptG (cpt_pairB2 hX (cpt_pairB2 hD (cpt_app2 hB
    (cpt_sel hR (cpt_const []) (cpt_sel hEnd hbad (cpt_const [])))))) (fun _ => rfl)
theorem selflag_length (r e : List Bool) (b : Bool) :
    (sel r [] (sel e (bflag b) [])).length ≤ 1 := by
  have := bflag_length b
  unfold sel
  split
  · simp
  · split
    · exact this
    · simp
theorem chkStep_length (s : List Bool) : (chkStep s).length ≤ s.length + 3 := by
  have h1 := unpairB_length s
  have h2 := unpairB_length (unpairB s).2
  have h3 := dropI_length (unpairB (unpairB s).2).1
  have h4 := selflag_length (unpairB (unpairB s).2).1 (bflag (isEnd (unpairB (unpairB s).2).1))
    (badI (unpairB s).1 (headI (unpairB (unpairB s).2).1))
  simp only [chkStep, pairB_length, List.length_append]
  omega

theorem cpt_dec :
    ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool dec := by
  have hit : PlainCPT (fun x => chkStep^[x.length] (pairB x (pairB x []))) :=
    cpt_iterGrow cpt_chkStep 3 chkStep_length cpt_id
      (cpt_pairB2 cpt_id (cpt_pairB2 cpt_id (cpt_const [])))
  have hB := cpt_unpairB2_1 (cpt_unpairB2_1 hit)
  have all := cpt_sel KSat.Hard.cpt_wfF (cpt_const [])
    (cpt_sel cpt_w2F (cpt_const []) (cpt_sel hB (cpt_const [true]) (cpt_const [])))
  exact cptG (cpt_comp all cpt_neS) (fun x => flag_fin _ _ _)
end PEqualNP.Library.SearchHelpers.TwoSat

namespace PEqualNP.CircuitLowerBounds.Helpers
open PEqualNP.CircuitLowerBounds

def PF {α : Type} (e : α → List Bool) : Prop :=
  ∀ a b s t, e a ++ s = e b ++ t → a = b ∧ s = t
theorem bits_pf (l₁ l₂ : List Bool) (s t : List Bool)
    (h : (l₁.flatMap (fun b => [true, b]) ++ [false]) ++ s =
      (l₂.flatMap (fun b => [true, b]) ++ [false]) ++ t) : l₁ = l₂ ∧ s = t := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simpa using h
    | cons b l => simp at h
  | cons a l ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hab, h⟩ := h
      obtain ⟨hl, hst⟩ := ih l' (by simpa using h)
      exact ⟨by rw [hab, hl], hst⟩
theorem foldr_bits (n : ℕ) : (Nat.bits n).foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]
theorem bits_injective : Function.Injective Nat.bits :=
  Function.LeftInverse.injective foldr_bits
theorem encodeNat_pf : PF encodeNat := by
  intro a b s t h
  obtain ⟨hb, hst⟩ := bits_pf _ _ s t h
  exact ⟨bits_injective hb, hst⟩
end PEqualNP.CircuitLowerBounds.Helpers

namespace PEqualNP.Library.Machines.Rev
open Turing

def prog : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | () =>
    .pop false (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push true (fun s => s.getD false) (.load (fun _ => none) (.goto fun _ => ())))
        .halt)

def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := prog
abbrev RCfg : Type := TM2.Cfg (fun _ : Bool => Bool) Unit (Option Bool)

def st (l u : List Bool) : Bool → List Bool := fun k => cond k u l
theorem st_start (l : List Bool) :
    st l [] = Function.update (fun _ => ([] : List Bool)) false l := by
  funext k; cases k <;> simp [st]
theorem st_end (u : List Bool) :
    st [] u = Function.update (fun _ => ([] : List Bool)) true u := by
  funext k; cases k <;> simp [st]
theorem step_cons (x : Bool) (l u : List Bool) :
    TM2.step prog (⟨some (), none, st (x :: l) u⟩ : RCfg) =
      some ⟨some (), none, st l (x :: u)⟩ := by
  simp only [TM2.step, prog, TM2.stepAux]
  simp only [st, Bool.cond_false, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
    Option.getD_some, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
  funext k; cases k <;> simp [st]
theorem step_nil (u : List Bool) :
    TM2.step prog (⟨some (), none, st [] u⟩ : RCfg) = some ⟨none, none, st [] u⟩ := by
  simp only [TM2.step, prog, TM2.stepAux]
  simp only [st, Bool.cond_false, List.head?_nil, List.tail_nil, Option.isSome_none,
    Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
  funext k; cases k <;> simp [st]
theorem loop : ∀ (l u : List Bool),
    (flip bind (TM2.step prog))^[l.length + 1] (some (⟨some (), none, st l u⟩ : RCfg)) =
      some ⟨none, none, st [] (l.reverse ++ u)⟩ := by
  intro l
  induction l with
  | nil => intro u; exact step_nil u
  | cons x l ih =>
    intro u
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step prog) (some (⟨some (), none, st (x :: l) u⟩ : RCfg)) =
        some ⟨some (), none, st l (x :: u)⟩ := step_cons x l u
    rw [e, ih]
    simp
theorem run (l : List Bool) :
    (flip bind (TM2.step prog))^[l.length + 1] (some (initList tm l)) =
      some (haltList tm l.reverse) := by
  refine (congrArg (fun c => (flip bind (TM2.step prog))^[l.length + 1] (some c))
    (initList_eq tm l)).trans (Eq.trans ?_ (congrArg some (haltList_eq tm l.reverse)).symm)
  show (flip bind (TM2.step prog))^[l.length + 1]
    (some (⟨some (), none, Function.update (fun _ => []) false l⟩ : RCfg)) =
    some (⟨none, none, Function.update (fun _ => []) true l.reverse⟩ : RCfg)
  rw [← st_start, loop, ← st_end]
  simp

noncomputable def reverseComputable :
    TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => x.reverse) where
  tm := tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun a :=
    { steps := a.length + 1
      evals_in_steps := by
        have hm : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by simp
        exact (congrArg (fun l => (flip bind (TM2.step prog))^[a.length + 1]
          (some (initList tm l))) (hm a)).trans
          ((run a).trans (congrArg (fun l => some (haltList tm l)) (hm a.reverse).symm))
      steps_le_m := by simp }
end PEqualNP.Library.Machines.Rev

namespace PEqualNP.MetaComplexity.Helpers.MachinePrint
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.CircuitLowerBounds

def incBits : List Bool → List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: incBits l
theorem bits_succ (m : ℕ) : Nat.bits (m + 1) = incBits (Nat.bits m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [incBits]
      · have h1 : 2 * k = Nat.bit false k := by simp [Nat.bit]
        have h2 : 2 * k + 1 = Nat.bit true k := by simp [Nat.bit]
        rw [h2, h1, Nat.bits_append_bit _ _ (by intro h; first | rfl | omega),
          Nat.bits_append_bit _ _ (by intro h; first | rfl | omega)]
        rfl
    · have h1 : 2 * k + 1 = Nat.bit true k := by simp [Nat.bit]
      have h2 : 2 * k + 1 + 1 = Nat.bit false (k + 1) := by simp [Nat.bit]; ring
      rw [h2, h1, Nat.bits_append_bit _ _ (by intro h; first | rfl | omega),
        Nat.bits_append_bit _ _ (by intro h; first | rfl | omega), ih (k) (by omega)]
      rfl

inductive IncQ : Type
  | carry | carryBit | copy | done
  deriving DecidableEq
instance : Fintype IncQ :=
  Fintype.ofList [.carry, .carryBit, .copy, .done] (fun x => by cases x <;> simp)
def δinc : IncQ → Bool → IncQ × Option Bool × Option Bool
  | .carry, true => (.carryBit, some true, none)
  | .carry, false => (.done, some true, some true)
  | .carryBit, true => (.carry, some false, none)
  | .carryBit, false => (.copy, some true, none)
  | .copy, b => (.copy, some b, none)
  | .done, b => (.done, some b, none)
def finInc : IncQ → Option Bool
  | .done => some false
  | _ => none

def incT (w : List Bool) : List Bool := fstRun2 δinc finInc .carry w
theorem copy_run (l : List Bool) : fstRun2 δinc finInc .copy l = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun2, δinc, ih]
theorem inc_run (l : List Bool) :
    fstRun2 δinc finInc .carry (l.flatMap (fun b => [true, b]) ++ [false]) =
      (incBits l).flatMap (fun b => [true, b]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a
    · simp [fstRun2, δinc, incBits, copy_run]
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
      simp only [fstRun2, δinc, incBits, List.flatMap_cons, Option.toList_some,
        Option.toList_none, List.append_nil, List.cons_append, List.nil_append]
      rw [ih]
theorem incT_encodeNat (m : ℕ) : incT (encodeNat m) = encodeNat (m + 1) := by
  unfold incT encodeNat
  rw [inc_run, bits_succ]
theorem incT_iter (m : ℕ) : incT^[m] [false] = encodeNat m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, incT_encodeNat]
theorem incRun_length : ∀ (q : IncQ) (l : List Bool),
    (fstRun2 δinc finInc q l).length ≤ l.length + 2
  | .copy, l => by rw [copy_run]; omega
  | .done, [] => by simp [fstRun2, finInc]
  | .done, a :: l => by
    have := incRun_length .done l
    have e : fstRun2 δinc finInc .done (a :: l) = a :: fstRun2 δinc finInc .done l := by
      simp [fstRun2, δinc]
    rw [e]; simp only [List.length_cons]

    have h2 : ∀ l : List Bool, (fstRun2 δinc finInc .done l).length = l.length + 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => simp [fstRun2, δinc, ih]
    rw [h2]; omega
  | .carry, [] => by simp [fstRun2, finInc]
  | .carryBit, [] => by simp [fstRun2, finInc]
  | .carry, true :: l => by
    have := incRun_length .carryBit l
    simp only [fstRun2, δinc, Option.toList_some, Option.toList_none, List.append_nil,
      List.cons_append, List.nil_append, List.length_cons]
    omega
  | .carry, false :: l => by
    have h2 : ∀ l : List Bool, (fstRun2 δinc finInc .done l).length = l.length + 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => simp [fstRun2, δinc, ih]
    simp only [fstRun2, δinc, Option.toList_some, List.cons_append, List.nil_append,
      List.length_cons, h2]
    omega
  | .carryBit, true :: l => by
    have := incRun_length .carry l
    simp only [fstRun2, δinc, Option.toList_some, Option.toList_none, List.append_nil,
      List.cons_append, List.nil_append, List.length_cons]
    omega
  | .carryBit, false :: l => by
    simp only [fstRun2, δinc, Option.toList_some, Option.toList_none, List.append_nil,
      List.cons_append, List.nil_append, List.length_cons, copy_run]
    omega
def δstart : Bool → Bool → Bool × Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool)
  | false, b => (true, some (Sum.inl false), some (Sum.inr b))
  | true, b => (true, some (Sum.inr b), none)
def finStart : Bool → Option (Bool ⊕ Bool)
  | false => some (Sum.inl false)
  | true => none
theorem start_run_true (l : List Bool) : fstRun2 δstart finStart true l = l.map Sum.inr := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun2, δstart, ih]
theorem cpt_start : ComputableInPolyTime (fun x : List Bool => x) encodePair
    (fun x : List Bool => ([false], x)) := by
  refine fst2_polyTime _ _ _ δstart finStart false ?_
  intro x
  cases x with
  | nil => rfl
  | cons a l => simp [fstRun2, δstart, start_run_true, encodePair]

theorem cpt_encodeNat_length : ComputableInPolyTime (fun x : List Bool => x)
    (fun x : List Bool => x) (fun x : List Bool => encodeNat x.length) := by
  obtain ⟨c⟩ := fst2_polyTime (fun l : List Bool => l) (fun l : List Bool => l) incT δinc finInc
    .carry (fun _ => rfl)
  have hit := Iter.iter_polyTime incT c 2 (fun y => incRun_length .carry y)
  have h := cpt_comp cpt_start hit
  have e : (fun x : List Bool => incT^[([false], x).2.length] ([false], x).1) =
      (fun x : List Bool => encodeNat x.length) := by
    funext x; exact incT_iter x.length
  rw [e] at h
  exact h
end PEqualNP.MetaComplexity.Helpers.MachinePrint

abbrev ScratchBits := List Bool

namespace Machine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.Library.SearchHelpers.TwoSat (cptG)
abbrev Bits := List Bool
abbrev Plain := ComputableInPolyTime (fun x : Bits => x) (fun x : Bits => x)
def fits (cap data : Bits) : Bits := if data.length ≤ cap.length then [true] else []
theorem cpt_fits {C D : Bits → Bits} (hC : Plain C) (hD : Plain D) :
    Plain (fun y => fits (C y) (D y)) := by
  have remainder : Plain (fun y => (D y).drop (C y).length) :=
    cptG (cpt_iterLen cpt_tail (fun s => by simp) hC hD)
      (fun y => List.tail_iterate (D y) (C y).length)
  refine cptG (cpt_sel remainder (cpt_const [true]) (cpt_const [])) ?_
  intro y
  by_cases fits' : (D y).length ≤ (C y).length
  · simp [fits, fits', List.drop_eq_nil_of_le fits']
  · have remains : (D y).drop (C y).length ≠ [] := by simpa [List.drop_eq_nil_iff] using fits'
    simp [fits, fits', sel, remains]

def cutStep (step : Bits → Bits) (y : Bits) : Bits :=
  let C := (unpairB y).1
  let data := (unpairB y).2
  pairB C (sel (fits C (step data)) data (step data))
theorem cpt_cutStep {step : Bits → Bits} (hStep : Plain step) : Plain (cutStep step) := by
  have next := cpt_comp cpt_unpairB2 hStep
  exact cpt_pairB2 cpt_unpairB1 (cpt_sel (cpt_fits cpt_unpairB1 next) cpt_unpairB2 next)
theorem cutStep_of_fits (step : Bits → Bits) (cap data : Bits)
    (fits' : (step data).length ≤ cap.length) :
    cutStep step (pairB cap data) = pairB cap (step data) := by
  simp [cutStep, unpairB_pairB, fits, fits']
theorem cutStep_measure (step : Bits → Bits) (hStep : Plain step) :
    ComputableInPolyTime encodePair (fun x : Bits => x)
      (fun (p : Bits × Bits) => (cutStep step)^[p.2.length] p.1) := by
  obtain ⟨machine⟩ := cpt_cutStep hStep
  let size (y : Bits) := (unpairB y).1.length + 1
  apply Iter.iter_polyTime_measure (cutStep step) machine size 1
  · intro y
    simp only [size, cutStep, unpairB_pairB, le_refl]
  · intro y
    have lengths := unpairB_length y
    dsimp only [cutStep, size]
    rw [pairB_length]
    by_cases h : (step (unpairB y).2).length ≤ (unpairB y).1.length
    · simp only [fits, h, if_true, sel_cons]
      omega
    · simp only [fits, h, if_false, sel_nil]
      omega
  · intro y
    have lengths := unpairB_length y
    dsimp only [size]
    omega
def bounded (step : Bits → Bits) (cap data fuel : Bits) : Bits :=
  (unpairB ((cutStep step)^[fuel.length] (pairB cap data))).2
theorem cpt_bounded {step C D K : Bits → Bits} (hStep : Plain step)
    (hC : Plain C) (hD : Plain D) (hK : Plain K) :
    Plain (fun y => bounded step (C y) (D y) (K y)) :=
  cpt_unpairB2_1 (cpt_comp (cpt_pair (cpt_pairB2 hC hD) hK) (cutStep_measure step hStep))
theorem bounded_of_fits (step : Bits → Bits) (cap data fuel : Bits)
    (valid : ∀ j, 0 < j → j ≤ fuel.length → (step^[j] data).length ≤ cap.length) :
    bounded step cap data fuel = step^[fuel.length] data := by
  have loop (j : ℕ) (hj : j ≤ fuel.length) :
      (cutStep step)^[j] (pairB cap data) = pairB cap (step^[j] data) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega), cutStep_of_fits]
      · rw [Function.iterate_succ_apply']
      · simpa only [Function.iterate_succ_apply'] using valid (j + 1) (by omega) hj
  rw [bounded, loop _ le_rfl, unpairB_pairB]
end Machine

namespace Theory
variable {V : Type}
def cover (adj : V → V → Prop) [DecidableRel adj] (U : Finset V) (a : V) : ℕ :=
  (U.filter (fun v => adj v a)).card
theorem average_bound (adj : V → V → Prop) [DecidableRel adj]
    (A R : Finset V) (hA : A.Nonempty) (M : ℕ)
    (large : ∀ v ∈ R, A.card ≤ 2 * (A.filter (fun a => adj v a)).card)
    (upper : ∀ a ∈ A, cover adj R a ≤ M) : R.card ≤ 2 * M := by
  have count : (∑ v ∈ R, (A.filter (fun a => adj v a)).card) = ∑ a ∈ A, cover adj R a := by
    simpa only [cover, Finset.sum_boole, Nat.cast_id] using
      (Finset.sum_comm (s := R) (t := A) (f := fun v a => if adj v a then (1 : ℕ) else 0))
  have low : R.card * A.card ≤ 2 * ∑ v ∈ R, (A.filter (fun a => adj v a)).card := by
    calc
      R.card * A.card = ∑ _v ∈ R, A.card := (Finset.sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ v ∈ R, 2 * (A.filter (fun a => adj v a)).card := Finset.sum_le_sum large
      _ = _ := (Finset.mul_sum ..).symm
  have high : (∑ a ∈ A, cover adj R a) ≤ A.card * M := by
    exact (Finset.sum_le_sum upper).trans_eq (Finset.sum_const_nat (fun _ _ => rfl))
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr hA)
  calc
    R.card * A.card ≤ 2 * ∑ a ∈ A, cover adj R a := count ▸ low
    _ ≤ 2 * (A.card * M) := Nat.mul_le_mul_left 2 high
    _ = (2 * M) * A.card := by ac_rfl
theorem coverage_subset (adj : V → V → Prop) [DecidableRel adj]
    {R U : Finset V} (sub : R ⊆ U) (a : V) : cover adj R a ≤ cover adj U a := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ sub)
def bucket (W : Finset V) (z : V → Fin 3) (i : Fin 3) := W.filter (fun v => z v = i)
def outside (W : Finset V) (z : V → Fin 3) (i : Fin 3) := W.filter (fun v => z v ≠ i)
theorem twice_card_outside (W : Finset V) (z : V → Fin 3) :
    (∑ i : Fin 3, (outside W z i).card) = 2 * W.card := by
  calc
    (∑ i : Fin 3, (outside W z i).card) = ∑ i : Fin 3, ∑ v ∈ W, if z v ≠ i then (1 : ℕ) else 0 := by
      simp only [outside, Finset.sum_boole, Nat.cast_id]
    _ = ∑ v ∈ W, ∑ i : Fin 3, if z v ≠ i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ _v ∈ W, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Fin.sum_univ_three]
      generalize z v = i
      fin_cases i <;> decide
    _ = 2 * W.card := (Finset.sum_const_nat (fun _ _ => rfl)).trans (Nat.mul_comm ..)
theorem enough_in_bucket (adj : V → V → Prop) [DecidableRel adj]
    (W : Finset V) (z : V → Fin 3) (h : ℕ)
    (large : ∀ i, 2 * h ≤ (bucket W z i).card)
    (spare : ∀ v ∈ W, (W.filter (fun u => z u ≠ z v ∧ ¬ adj v u)).card ≤ h)
    (i : Fin 3) (v : V) (hv : v ∈ W) (different : z v ≠ i) :
    (bucket W z i).card ≤ 2 * ((bucket W z i).filter (fun a => adj v a)).card := by
  let A := bucket W z i
  have sub : A.filter (fun a => ¬ adj v a) ⊆ W.filter (fun u => z u ≠ z v ∧ ¬ adj v u) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha, na⟩
    rcases Finset.mem_filter.mp ha with ⟨ha, col⟩
    exact Finset.mem_filter.mpr ⟨ha, fun eq => different (eq.symm.trans col), na⟩
  have cap := (Finset.card_le_card sub).trans (spare v hv)
  have total := Finset.card_filter_add_card_filter_not (s := A) (fun a => adj v a)
  have big : 2 * h ≤ A.card := large i
  change A.card ≤ 2 * (A.filter (fun a => adj v a)).card
  omega
theorem best_covers [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (T W U : Finset V) (wSub : W ⊆ T) (z : V → Fin 3) (h : ℕ)
    (large : ∀ i, max 1 (2 * h) ≤ (bucket W z i).card)
    (spare : ∀ v ∈ W, (W.filter (fun u => z u ≠ z v ∧ ¬ adj v u)).card ≤ h)
    (a : V) (best : ∀ a' ∈ T, cover adj U a' ≤ cover adj U a) :
    (U ∩ W).card ≤ 3 * cover adj U a := by
  let R := U ∩ W
  let m := cover adj U a
  have bound : ∀ i, (outside R z i).card ≤ 2 * m := by
    intro i
    refine average_bound adj (bucket W z i) (outside R z i) ?_ m ?_ ?_
    · exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) (large i))
    · intro v hv
      have hmem := Finset.mem_filter.mp hv
      exact enough_in_bucket adj W z h (fun j => (le_max_right 1 (2 * h)).trans (large j))
        spare i v (Finset.mem_inter.mp hmem.1).2 hmem.2
    · intro a' ha'
      have inc : outside R z i ⊆ U :=
        (Finset.filter_subset _ _).trans Finset.inter_subset_left
      exact (coverage_subset adj inc a').trans (best a' (wSub (Finset.mem_filter.mp ha').1))
  have sum : (∑ i : Fin 3, (outside R z i).card) ≤ 6 * m := by
    calc
      _ ≤ ∑ _i : Fin 3, 2 * m := Finset.sum_le_sum (fun i _ => bound i)
      _ = _ := by rw [Fin.sum_univ_three]; omega
  rw [twice_card_outside] at sum
  change R.card ≤ 3 * m
  omega
theorem remove_best [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (T W U : Finset V) (wSub : W ⊆ T) (uSub : U ⊆ T) (z : V → Fin 3) (h k : ℕ)
    (kcap : (T \ W).card ≤ k)
    (large : ∀ i, max 1 (2 * h) ≤ (bucket W z i).card)
    (spare : ∀ v ∈ W, (W.filter (fun u => z u ≠ z v ∧ ¬ adj v u)).card ≤ h)
    (a : V) (best : ∀ a' ∈ T, cover adj U a' ≤ cover adj U a) :
    3 * ((U.filter (fun v => ¬ adj v a)).erase a).card ≤ 2 * U.card + k := by
  have good := best_covers adj T W U wSub z h large spare a best
  have exceptions : (U \ W).card ≤ k :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff uSub (fun _ hmem => hmem))).trans kcap
  have split := Finset.card_sdiff_add_card_eq_card (show U ∩ W ⊆ U from Finset.inter_subset_left)
  rw [show U \ (U ∩ W) = U \ W by ext v; simp] at split
  have total := Finset.card_filter_add_card_filter_not (s := U) (fun v => adj v a)
  have erase := Finset.card_le_card (Finset.erase_subset a (U.filter (fun v => ¬ adj v a)))
  unfold cover at good
  omega
theorem halve_excess {u v w k : ℕ}
    (hu : 3 * v ≤ 2 * u + k) (hv : 3 * w ≤ 2 * v + k) :
    2 * (w - k) ≤ u - k := by omega
theorem log_rounds {a : ℕ → ℕ} {n k : ℕ}
    (initial : a 0 ≤ n) (step : ∀ j, 3 * a (j + 1) ≤ 2 * a j + k) :
    a (2 * (n.log2 + 1)) ≤ k := by
  have powers : ∀ j, 2 ^ j * (a (2 * j) - k) ≤ n := by
    intro j
    induction j with
    | zero => simpa using (Nat.sub_le (a 0) k).trans initial
    | succ j ih =>
      have shrinks : 2 * (a (2 * (j + 1)) - k) ≤ a (2 * j) - k := by
        have step1 := step (2 * j)
        have step2 := step (2 * j + 1)
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
        exact halve_excess step1 step2
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ shrinks).trans ih
  have cap := powers (n.log2 + 1)
  have lt : n < 2 ^ (n.log2 + 1) := by
    by_cases zero : n = 0
    · subst n; decide
    · exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
  by_contra tooLarge
  have pos : 1 ≤ a (2 * (n.log2 + 1)) - k := by omega
  have bad := (Nat.mul_le_mul_left (2 ^ (n.log2 + 1)) pos).trans cap
  omega
def improve (weight : V → ℕ) (a b : V) : V :=
  if weight a < weight b then b else a
theorem fold_improve_ge (weight : V → ℕ) (l : List V) (a x : V)
    (present : x = a ∨ x ∈ l) : weight x ≤ weight (l.foldl (improve weight) a) := by
  induction l generalizing a x with
  | nil =>
    rcases present with rfl | h
    · rfl
    · exact (List.not_mem_nil h).elim
  | cons b l ih =>
    rw [List.foldl_cons]
    rcases present with rfl | h
    · apply le_trans ?_ (ih _ _ (Or.inl rfl))
      unfold improve
      split <;> omega
    · rcases List.mem_cons.mp h with rfl | h
      · apply le_trans ?_ (ih _ _ (Or.inl rfl))
        unfold improve
        split <;> omega
      · exact ih _ _ (Or.inr h)
section Sequence
variable {n : ℕ} [NeZero n] (adj : Fin n → Fin n → Prop) [DecidableRel adj]
def bestAnchor (U : Finset (Fin n)) : Fin n :=
  (List.finRange n).foldl (improve (cover adj U)) 0
theorem bestAnchor_best (U : Finset (Fin n)) (a : Fin n) :
    cover adj U a ≤ cover adj U (bestAnchor adj U) :=
  fold_improve_ge _ _ _ _ (Or.inr (List.mem_finRange a))
def anchors : ℕ → Finset (Fin n) × Finset (Fin n)
  | 0 => (∅, Finset.univ)
  | j + 1 =>
    let s := anchors j
    let a := bestAnchor adj s.2
    (insert a s.1, (s.2.filter (fun v => ¬ adj v a)).erase a)
theorem anchors_cover (j : ℕ) (v : Fin n) (hv : v ∉ (anchors adj j).2) :
    v ∈ (anchors adj j).1 ∨ ∃ a ∈ (anchors adj j).1, adj v a := by
  induction j with
  | zero => exact (hv (Finset.mem_univ v)).elim
  | succ j ih =>
    let s := anchors adj j
    let a := bestAnchor adj s.2
    change v ∉ (s.2.filter (fun v => ¬ adj v a)).erase a at hv
    change v ∈ insert a s.1 ∨ ∃ b ∈ insert a s.1, adj v b
    by_cases hvA : v = a
    · exact Or.inl (Finset.mem_insert.mpr (Or.inl hvA))
    by_cases edge : adj v a
    · exact Or.inr ⟨a, Finset.mem_insert_self a s.1, edge⟩
    have old : v ∉ s.2 := fun h => hv (Finset.mem_erase.mpr ⟨hvA, Finset.mem_filter.mpr ⟨h, edge⟩⟩)
    rcases ih old with h | ⟨b, hb, edge⟩
    · exact Or.inl (Finset.mem_insert.mpr (Or.inr h))
    · exact Or.inr ⟨b, Finset.mem_insert.mpr (Or.inr hb), edge⟩
theorem anchors_card (j : ℕ) : (anchors adj j).1.card ≤ j := by
  induction j with
  | zero => simp [anchors]
  | succ j ih =>
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
theorem few_uncovered (W : Finset (Fin n)) (z : Fin n → Fin 3) (h k : ℕ)
    (kcap : ((Finset.univ : Finset (Fin n)) \ W).card ≤ k)
    (large : ∀ i, max 1 (2 * h) ≤ (bucket W z i).card)
    (spare : ∀ v ∈ W, (W.filter (fun u => z u ≠ z v ∧ ¬ adj v u)).card ≤ h) :
    (anchors adj (2 * (n.log2 + 1))).2.card ≤ k := by
  apply log_rounds (a := fun j => (anchors adj j).2.card)
  · simp [anchors]
  · intro j
    exact remove_best adj Finset.univ W (anchors adj j).2
      (Finset.subset_univ _) (Finset.subset_univ _) z h k kcap large spare
      (bestAnchor adj _) (fun a _ => bestAnchor_best adj _ a)
end Sequence
theorem anchor_branches {n : ℕ} (positive : 0 < n) :
    3 ^ (2 * (n.log2 + 1)) ≤ (2 * n) ^ 4 := by
  have powBound : 2 ^ n.log2 ≤ n := (Nat.le_log2 (Nat.ne_of_gt positive)).mp (le_refl _)
  calc
    3 ^ (2 * (n.log2 + 1)) = (3 ^ 2 : ℕ) ^ (n.log2 + 1) := pow_mul ..
    _ ≤ (2 ^ 4 : ℕ) ^ (n.log2 + 1) := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ (n.log2 + 1) : ℕ) ^ 4 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2 * n) ^ 4 := by
      apply Nat.pow_le_pow_left
      rw [pow_succ, Nat.mul_comm (2 ^ n.log2)]
      exact Nat.mul_le_mul_left 2 powBound
end Theory

namespace Theory
open PEqualNP.Search
abbrev Shade := Fin 3
variable {n : ℕ}
def proper (adj : Fin n → Fin n → Prop) (f : Fin n → Shade) : Prop :=
  ∀ u v, adj u v → f u ≠ f v
def available (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (fixed : Fin n → Option Shade) (v : Fin n) : Finset Shade :=
  Finset.univ.filter (fun c => (∀ a, fixed v = some a → c = a) ∧
    ∀ a, adj v a → fixed a ≠ some c)
theorem mem_available {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    {fixed : Fin n → Option Shade} {v : Fin n} {c : Shade} :
    c ∈ available adj fixed v ↔ (∀ a, fixed v = some a → c = a) ∧
      ∀ a, adj v a → fixed a ≠ some c := by
  simp [available]
theorem available_small (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (fixed : Fin n → Option Shade)
    (cover : ∀ v, fixed v = none → ∃ a c, adj v a ∧ fixed a = some c) (v : Fin n) :
    (available adj fixed v).card ≤ 2 := by
  cases hv : fixed v with
  | none =>
    obtain ⟨a, c, edge, shade⟩ := cover v hv
    have sub : available adj fixed v ⊆ (Finset.univ : Finset Shade).erase c := by
      intro b hb
      have different : b ≠ c := by
        rintro rfl
        exact (mem_available.mp hb).2 a edge shade
      exact Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩
    exact (Finset.card_le_card sub).trans (by simp)
  | some c =>
    have sub : available adj fixed v ⊆ {c} := by
      intro b hb
      exact Finset.mem_singleton.mpr ((mem_available.mp hb).1 c hv)
    exact (Finset.card_le_card sub).trans (by simp)
theorem proper_available (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (fixed : Fin n → Option Shade) (f : Fin n → Shade) (hp : proper adj f) :
    (∀ v, f v ∈ available adj fixed v) ↔ ∀ v c, fixed v = some c → f v = c := by
  constructor
  · intro allowed v c fix
    exact (mem_available.mp (allowed v)).1 c fix
  · intro agrees v
    apply mem_available.mpr
    refine ⟨agrees v, ?_⟩
    intro a edge avoid
    exact hp v a edge (agrees a (f v) avoid).symm
def pairOptions (s : Finset Shade) : Option (Shade × Shade) :=
  match (List.finRange 3).filter (fun c => decide (c ∈ s)) with
  | [a] => some (a, a)
  | [a, b] => some (a, b)
  | _ => none
theorem pairOptions_spec (s : Finset Shade) (small : s.card ≤ 2) :
    (pairOptions s = none ↔ s = ∅) ∧
    ∀ a b, pairOptions s = some (a, b) → ∀ c, c ∈ s ↔ c = a ∨ c = b := by
  set l := (List.finRange 3).filter (fun c => decide (c ∈ s)) with hl
  have hs : ∀ c, c ∈ l ↔ c ∈ s := by intro c; simp [hl]
  have distinct : l.Nodup := (List.nodup_finRange 3).filter _
  have length : l.length = s.card := by
    rw [← List.toFinset_card_of_nodup distinct]
    congr 1
    ext c
    simpa using hs c
  unfold pairOptions
  rw [← hl]
  generalize e : l = t at hs length ⊢
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · constructor
    · have empty : s = ∅ := by ext c; simpa using (hs c).symm
      simp [empty]
    · simp
  · constructor
    · have present : a ∈ s := (hs a).mp (by simp)
      have ne : s ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a, present⟩
      simp [ne]
    · intro x y eq c
      simpa [← hs c] using show c ∈ [a] ↔ c = x ∨ c = y from by
        have pair : (a, a) = (x, y) := Option.some.inj eq
        rcases Prod.mk.inj pair with ⟨rfl, rfl⟩
        simp
  · constructor
    · have present : a ∈ s := (hs a).mp (by simp)
      have ne : s ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a, present⟩
      simp [ne]
    · intro x y eq c
      rw [← hs c]
      have pair : (a, b) = (x, y) := Option.some.inj eq
      rcases Prod.mk.inj pair with ⟨rfl, rfl⟩
      simp
  · simp only [List.length_cons] at length
    omega
def pick (choice : Shade × Shade) (b : Bool) : Shade :=
  if b then choice.2 else choice.1
def choose (choices : Fin n → Shade × Shade) (σ : Assignment) (v : Fin n) : Shade :=
  pick (choices v) (σ v.val)
def coverAssignment (choices : Fin n → Shade × Shade) (f : Fin n → Shade) : Assignment :=
  fun i => if hi : i < n then decide (f ⟨i, hi⟩ = (choices ⟨i, hi⟩).2) else false
theorem choose_coverAssignment (choices : Fin n → Shade × Shade) (f : Fin n → Shade)
    (allowed : ∀ v, f v = (choices v).1 ∨ f v = (choices v).2) :
    choose choices (coverAssignment choices f) = f := by
  funext v
  have hv := v.isLt
  unfold choose coverAssignment pick
  simp only [hv, dite_true, decide_eq_true_eq]
  rcases allowed v with h | h
  · by_cases eq : f v = (choices v).2
    · rw [ite_eq_left eq, eq]
    · rw [ite_eq_right eq, h]
  · simp [h]
def choicePairs (n : ℕ) : List (Fin n × Fin n × Bool × Bool) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).flatMap fun v =>
      [false, true].flatMap fun a => [false, true].map fun b => (u, v, a, b)
theorem in_choicePairs (u v : Fin n) (a b : Bool) : (u, v, a, b) ∈ choicePairs n := by
  apply List.mem_flatMap.mpr
  refine ⟨u, List.mem_finRange u, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨v, List.mem_finRange v, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, by cases a <;> simp, List.mem_map.mpr ⟨b, by cases b <;> simp, rfl⟩⟩
def block (t : Fin n × Fin n × Bool × Bool) : Clause :=
  [(t.1.val, !t.2.2.1), (t.2.1.val, !t.2.2.2)]
def clauses (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (choices : Fin n → Shade × Shade) : CNF :=
  ((choicePairs n).filter fun t => decide (adj t.1 t.2.1 ∧
      pick (choices t.1) t.2.2.1 = pick (choices t.2.1) t.2.2.2)).map block
theorem clauses_width (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (choices : Fin n → Shade × Shade) : IsKCNF 2 (clauses adj choices) := by
  intro c hc
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
  simp [block]
theorem block_correct (σ : Assignment) (u v : Fin n) (a b : Bool) :
    Clause.eval σ (block (u, v, a, b)) = true ↔ ¬ (σ u.val = a ∧ σ v.val = b) := by
  cases a <;> cases b <;> cases hu : σ u.val <;> cases hv : σ v.val <;>
    simp [Clause.eval, Literal.eval, block, hu, hv]
theorem clauses_correct (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (choices : Fin n → Shade × Shade) (σ : Assignment) :
    CNF.eval σ (clauses adj choices) = true ↔ proper adj (choose choices σ) := by
  rw [CNF.eval, List.all_eq_true]
  constructor
  · intro valid u v edge hue
    let t := (u, v, σ u.val, σ v.val)
    have member : t ∈ (choicePairs n).filter (fun t => decide (adj t.1 t.2.1 ∧
        pick (choices t.1) t.2.2.1 = pick (choices t.2.1) t.2.2.2)) := by
      exact List.mem_filter.mpr ⟨in_choicePairs _ _ _ _, decide_eq_true ⟨edge, hue⟩⟩
    have active := valid _ (List.mem_map.mpr ⟨t, member, rfl⟩)
    exact (block_correct σ u v _ _).mp active ⟨rfl, rfl⟩
  · intro valid c hc
    obtain ⟨⟨u, v, a, b⟩, pair, rfl⟩ := List.mem_map.mp hc
    have conflict := of_decide_eq_true (List.mem_filter.mp pair).2
    apply (block_correct σ u v a b).mpr
    rintro ⟨hu, hv⟩
    apply valid u v conflict.1
    simpa only [choose, hu, hv] using conflict.2
theorem clauses_satisfiable (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (choices : Fin n → Shade × Shade) :
    Satisfiable (clauses adj choices) ↔
      ∃ f, proper adj f ∧ ∀ v, f v = (choices v).1 ∨ f v = (choices v).2 := by
  constructor
  · rintro ⟨σ, valid⟩
    refine ⟨choose choices σ, (clauses_correct adj choices σ).mp valid, ?_⟩
    intro v
    unfold choose pick
    split <;> simp
  · rintro ⟨f, valid, domain⟩
    refine ⟨coverAssignment choices f, (clauses_correct adj choices _).mpr ?_⟩
    rwa [choose_coverAssignment choices f domain]
def allOptions (L : Fin n → Finset Shade) : Option (Fin n → Shade × Shade) :=
  if h : ∀ v, (pairOptions (L v)).isSome then
    some (fun v => (pairOptions (L v)).get (h v))
  else none
theorem allOptions_none (L : Fin n → Finset Shade) (small : ∀ v, (L v).card ≤ 2) :
    allOptions L = none ↔ ∃ v, L v = ∅ := by
  unfold allOptions
  by_cases h : ∀ v, (pairOptions (L v)).isSome
  · simp only [dite_eq_left h, reduceCtorEq, false_iff]
    rintro ⟨v, empty⟩
    exact (Option.isSome_iff_ne_none.mp (h v)) ((pairOptions_spec _ (small v)).1.mpr empty)
  · rw [dite_eq_right h]
    constructor
    · intro _
      obtain ⟨v, empty⟩ := not_forall.mp h
      exact ⟨v, (pairOptions_spec _ (small v)).1.mp (Option.not_isSome_iff_eq_none.mp empty)⟩
    · intro _; rfl
theorem allOptions_exact (L : Fin n → Finset Shade) (small : ∀ v, (L v).card ≤ 2)
    (choices : Fin n → Shade × Shade) (eq : allOptions L = some choices) (v : Fin n) (c : Shade) :
    c ∈ L v ↔ c = (choices v).1 ∨ c = (choices v).2 := by
  unfold allOptions at eq
  split at eq
  next h =>
    have atV := congrFun (Option.some.inj eq) v
    have pair : pairOptions (L v) = some (choices v) :=
      (Option.eq_some_iff_get_eq).mpr ⟨h v, atV⟩
    exact (pairOptions_spec _ (small v)).2 _ _ pair c
  next => cases eq
def compilePrefix (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (fixed : Fin n → Option Shade) : Option CNF :=
  (allOptions (available adj fixed)).map (clauses adj)
theorem compilePrefix_width (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (fixed : Fin n → Option Shade) (φ : CNF) (eq : compilePrefix adj fixed = some φ) :
    IsKCNF 2 φ := by
  obtain ⟨choices, _, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact clauses_width adj choices
theorem compilePrefix_correct (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (fixed : Fin n → Option Shade)
    (cover : ∀ v, fixed v = none → ∃ a c, adj v a ∧ fixed a = some c) :
    (∃ φ, compilePrefix adj fixed = some φ ∧ Satisfiable φ) ↔
      ∃ f, proper adj f ∧ ∀ v c, fixed v = some c → f v = c := by
  have small := available_small adj fixed cover
  unfold compilePrefix
  cases e : allOptions (available adj fixed) with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_and, exists_const, false_iff]
    rintro ⟨f, valid, agrees⟩
    obtain ⟨v, empty⟩ := (allOptions_none _ small).mp e
    have mem := (proper_available adj fixed f valid).mpr agrees v
    simp only [empty, Finset.notMem_empty] at mem
  | some choices =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    rw [clauses_satisfiable]
    constructor
    · rintro ⟨f, valid, domain⟩
      exact ⟨f, valid, (proper_available adj fixed f valid).mp (fun v =>
        (allOptions_exact _ small choices e v (f v)).mpr (domain v))⟩
    · rintro ⟨f, valid, agrees⟩
      exact ⟨f, valid, fun v => (allOptions_exact _ small choices e v (f v)).mp
        ((proper_available adj fixed f valid).mpr agrees v)⟩
end Theory

namespace Theory
theorem viable_count {A B : Type} [DecidableEq A] [DecidableEq B]
    (prefixes : List A) (complete : Finset B) (restrict : B → A)
    (distinct : prefixes.Nodup)
    (viable : ∀ a ∈ prefixes, ∃ b ∈ complete, restrict b = a) :
    prefixes.length ≤ complete.card := by
  have incl : prefixes.toFinset ⊆ complete.image restrict := by
    intro a ha
    exact Finset.mem_image.mpr (viable a (List.mem_toFinset.mp ha))
  calc
    prefixes.length = prefixes.toFinset.card := (List.toFinset_card_of_nodup distinct).symm
    _ ≤ (complete.image restrict).card := Finset.card_le_card incl
    _ ≤ complete.card := Finset.card_image_le
theorem no_viable_truncation {A B : Type} [DecidableEq A] [DecidableEq B]
    (prefixes : List A) (complete : Finset B) (restrict : B → A) (cap : ℕ)
    (distinct : prefixes.Nodup)
    (viable : ∀ a ∈ prefixes, ∃ b ∈ complete, restrict b = a)
    (fits : complete.card ≤ cap) : prefixes.take cap = prefixes :=
  List.take_of_length_le ((viable_count prefixes complete restrict distinct viable).trans fits)
theorem extend_count {V : Type} [Fintype V] [DecidableEq V]
    (W : Finset V) (F : Finset (V → Fin 3)) (C k : ℕ)
    (bound : (F.image (fun f (v : W) => f v.val)).card ≤ C)
    (outside : ((Finset.univ : Finset V) \ W).card ≤ k) :
    F.card ≤ C * 3 ^ k := by
  let D := (Finset.univ : Finset V) \ W
  let rest : (V → Fin 3) → (W → Fin 3) × (D → Fin 3) :=
    fun f => (fun v => f v.val, fun v => f v.val)
  have inj : Function.Injective rest := by
    intro f g eq
    funext v
    by_cases hv : v ∈ W
    · exact congrFun (congrArg Prod.fst eq) (⟨v, hv⟩ : W)
    · have hd : v ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      exact congrFun (congrArg Prod.snd eq) (⟨v, hd⟩ : D)
  let inW := F.image (fun f (v : W) => f v.val)
  have incl : F.image rest ⊆ inW ×ˢ (Finset.univ : Finset (D → Fin 3)) := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨f, hf, rfl⟩, Finset.mem_univ _⟩
  calc
    F.card = (F.image rest).card := (Finset.card_image_of_injective _ inj).symm
    _ ≤ (inW ×ˢ (Finset.univ : Finset (D → Fin 3))).card := Finset.card_le_card incl
    _ = inW.card * 3 ^ D.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    _ ≤ C * 3 ^ k := Nat.mul_le_mul bound (Nat.pow_le_pow_right (by decide) outside)
theorem adjacency_length_guard {n L : ℕ} (valid : L = n.choose 2) : n ≤ L + 1 := by
  by_cases small : n < 2
  · omega
  rw [valid, Nat.choose_two_right]
  have mul := Nat.mul_le_mul_right (n - 1) (show 2 ≤ n by omega)
  omega
theorem unary_weaker {r k b : ℕ} (h : 3 ^ k * 2 ^ (3 * k / (2 ^ r - 1)) ≤ b) :
    3 ^ k ≤ b := by
  have positive : 1 ≤ 2 ^ (3 * k / (2 ^ r - 1)) := Nat.one_le_pow _ _ (by decide)
  exact (by simpa using Nat.mul_le_mul_left (3 ^ k) positive :
    3 ^ k ≤ 3 ^ k * 2 ^ (3 * k / (2 ^ r - 1))).trans h
end Theory

namespace Theory
section Frontier
variable {A B : Type} [DecidableEq A] [DecidableEq B]
def prune (keep : A → Bool) (cap : ℕ) (l : List A) : List A :=
  ((l.filter keep).dedup).take cap
theorem prune_subset (keep : A → Bool) (cap : ℕ) (l : List A) {a : A}
    (inside : a ∈ prune keep cap l) : a ∈ l ∧ keep a = true := by
  unfold prune at inside
  exact List.mem_filter.mp (List.mem_dedup.mp (List.mem_of_mem_take inside))
theorem prune_mem (keep : A → Bool) (cap : ℕ) (l : List A) (complete : Finset B)
    (restrict : B → A) (exactKeep : ∀ a, keep a = true ↔ ∃ b ∈ complete, restrict b = a)
    (fits : complete.card ≤ cap) (a : A) : a ∈ prune keep cap l ↔ a ∈ l ∧ keep a = true := by
  have viable : ∀ x ∈ (l.filter keep).dedup, ∃ b ∈ complete, restrict b = x := by
    intro x hx
    exact (exactKeep x).mp (List.mem_filter.mp (List.mem_dedup.mp hx)).2
  unfold prune
  rw [no_viable_truncation _ complete restrict cap (List.nodup_dedup _) viable fits]
  rw [List.mem_dedup, List.mem_filter]
def frontier (expand : ℕ → A → List A) (keep : ℕ → A → Bool) (cap : ℕ) (seed : List A) : ℕ → List A
  | 0 => prune (keep 0) cap seed
  | i + 1 => prune (keep (i + 1)) cap ((frontier expand keep cap seed i).flatMap (expand i))
theorem frontier_length (expand : ℕ → A → List A) (keep : ℕ → A → Bool) (cap : ℕ) (seed : List A)
    (i : ℕ) : (frontier expand keep cap seed i).length ≤ cap := by
  cases i <;> exact List.length_take_le _ _
theorem frontier_sound (expand : ℕ → A → List A) (keep : ℕ → A → Bool) (cap : ℕ) (seed : List A)
    (i : ℕ) (a : A) (inside : a ∈ frontier expand keep cap seed i) : keep i a = true := by
  cases i <;> exact (prune_subset _ _ _ inside).2
theorem frontier_complete (expand : ℕ → A → List A) (keep : ℕ → A → Bool) (cap : ℕ) (seed : List A)
    (Bdone : Finset B) (view : ℕ → B → A)
    (exactKeep : ∀ i a, keep i a = true ↔ ∃ b ∈ Bdone, view i b = a)
    (fits : Bdone.card ≤ cap) (seed_ok : ∀ b ∈ Bdone, view 0 b ∈ seed)
    (step_ok : ∀ i b, b ∈ Bdone → view (i + 1) b ∈ expand i (view i b))
    (i : ℕ) : ∀ b ∈ Bdone, view i b ∈ frontier expand keep cap seed i := by
  induction i with
  | zero =>
    intro b hb
    apply (prune_mem (keep 0) cap seed Bdone (view 0) (exactKeep 0) fits (view 0 b)).mpr
    exact ⟨seed_ok b hb, (exactKeep 0 _).mpr ⟨b, hb, rfl⟩⟩
  | succ i ih =>
    intro b hb
    apply (prune_mem (keep (i + 1)) cap _ Bdone (view (i + 1)) (exactKeep (i + 1)) fits (view (i + 1) b)).mpr
    exact ⟨List.mem_flatMap.mpr ⟨view i b, ih b hb, step_ok i b hb⟩,
      (exactKeep (i + 1) _).mpr ⟨b, hb, rfl⟩⟩
end Frontier
end Theory

namespace Theory
open PEqualNP.Search
variable {n : ℕ}
abbrev Prefix (n : ℕ) := Fin n → Option Shade
def project (S : Finset (Fin n)) (j : ℕ) (f : Fin n → Shade) : Prefix n :=
  fun v => if v ∈ S ∨ v.val < j then some (f v) else none
def shape (S : Finset (Fin n)) (j : ℕ) (p : Prefix n) : Prop :=
  ∀ v, (p v).isSome ↔ v ∈ S ∨ v.val < j
instance shapeDecidable (S : Finset (Fin n)) (j : ℕ) (p : Prefix n) : Decidable (shape S j p) :=
  inferInstanceAs (Decidable (∀ v, (p v).isSome ↔ v ∈ S ∨ v.val < j))
def agrees (p : Prefix n) (f : Fin n → Shade) : Prop :=
  ∀ v c, p v = some c → f v = c
theorem project_characterize (S : Finset (Fin n)) (j : ℕ) (p : Prefix n) (f : Fin n → Shade) :
    shape S j p ∧ agrees p f ↔ project S j f = p := by
  constructor
  · rintro ⟨sh, matching⟩
    funext v
    by_cases present : v ∈ S ∨ v.val < j
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((sh v).mpr present)
      simp [project, present, hc, matching v c hc]
    · have absent : p v = none := Option.not_isSome_iff_eq_none.mp (fun h => present ((sh v).mp h))
      simp [project, present, absent]
  · rintro rfl
    constructor
    · intro v
      by_cases hv : v ∈ S ∨ v.val < j <;> simp [project, hv]
    · intro v c hc
      by_cases hv : v ∈ S ∨ v.val < j
      · simpa [project, hv] using hc
      · simp [project, hv] at hc
def keepPrefix (sat : CNF → Bool) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (S : Finset (Fin n)) (j : ℕ) (p : Prefix n) : Bool :=
  if shape S j p then
    (compilePrefix adj p).elim false sat
  else false
def full (adj : Fin n → Fin n → Prop) [DecidableRel adj] : Finset (Fin n → Shade) :=
  @Finset.filter _ (proper adj) (fun f => inferInstanceAs
    (Decidable (∀ u v, adj u v → f u ≠ f v))) Finset.univ
theorem mem_full {adj : Fin n → Fin n → Prop} [DecidableRel adj] {f : Fin n → Shade} :
    f ∈ full adj ↔ proper adj f := by simp [full]
theorem keepPrefix_exact (sat : CNF → Bool)
    (decides : ∀ φ, IsKCNF 2 φ → (sat φ = true ↔ Satisfiable φ))
    (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (S : Finset (Fin n)) (covered : ∀ v ∉ S, ∃ a ∈ S, adj v a)
    (j : ℕ) (p : Prefix n) :
    keepPrefix sat adj S j p = true ↔ ∃ f ∈ full adj, project S j f = p := by
  unfold keepPrefix
  by_cases sh : shape S j p
  · have dom : ∀ v, p v = none → ∃ a c, adj v a ∧ p a = some c := by
      intro v hv
      have vnot : v ∉ S := fun hvS => (Option.isSome_iff_ne_none.mp ((sh v).mpr (Or.inl hvS))) hv
      obtain ⟨a, ha, edge⟩ := covered v vnot
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((sh a).mpr (Or.inl ha))
      exact ⟨a, c, edge, hc⟩
    have satRule : (compilePrefix adj p).elim false sat = true ↔
        ∃ φ, compilePrefix adj p = some φ ∧ Satisfiable φ := by
      cases hφ : compilePrefix adj p with
      | none => simp
      | some φ => simpa using decides φ (compilePrefix_width adj p φ hφ)
    rw [ite_eq_left sh]
    rw [satRule, compilePrefix_correct adj p dom]
    constructor
    · rintro ⟨f, good, fixed⟩
      exact ⟨f, mem_full.mpr good, (project_characterize S j p f).mp ⟨sh, fixed⟩⟩
    · rintro ⟨f, good, fixed⟩
      exact ⟨f, mem_full.mp good, ((project_characterize S j p f).mpr fixed).2⟩
  · simp only [ite_eq_right sh, Bool.false_eq_true, false_iff]
    rintro ⟨f, _, same⟩
    exact sh ((project_characterize S j p f).mpr same).1
def assign (p : Prefix n) (v : Fin n) (c : Shade) : Prefix n :=
  fun u => if u = v then some c else p u
def seedPrefixes : List (Fin n) → List (Prefix n)
  | [] => [fun _ => none]
  | v :: l => (seedPrefixes l).flatMap (fun p => (List.finRange 3).map (assign p v))
theorem seedPrefixes_length (l : List (Fin n)) : (seedPrefixes l).length = 3 ^ l.length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp [seedPrefixes, List.length_flatMap, List.map_const', ih, pow_succ]
theorem seed_complete (l : List (Fin n)) (f : Fin n → Shade) :
    project l.toFinset 0 f ∈ seedPrefixes l := by
  induction l with
  | nil =>
    simp only [List.toFinset_nil, seedPrefixes, List.mem_singleton]
    funext v
    simp [project]
  | cons v l ih =>
    apply List.mem_flatMap.mpr
    refine ⟨project l.toFinset 0 f, ih, List.mem_map.mpr ⟨f v, List.mem_finRange _, ?_⟩⟩
    funext u
    by_cases h : u = v
    · subst u
      simp [assign, project]
    · simp [assign, project, h]
def extendPrefix (j : ℕ) (p : Prefix n) : List (Prefix n) :=
  if h : j < n then
    let v : Fin n := ⟨j, h⟩
    if (p v).isSome then [p] else (List.finRange 3).map (assign p v)
  else [p]
theorem step_complete (S : Finset (Fin n)) (j : ℕ) (f : Fin n → Shade) :
    project S (j + 1) f ∈ extendPrefix j (project S j f) := by
  by_cases hj : j < n
  · let v : Fin n := ⟨j, hj⟩
    by_cases hv : v ∈ S
    · have equal : project S (j + 1) f = project S j f := by
        funext u
        by_cases q : u.val = j
        · have eq : u = v := Fin.ext q
          subst u
          simp [project, hv]
        · have same : u.val < j + 1 ↔ u.val < j := by omega
          simp [project, same]
      simp [extendPrefix, hj, project, hv, equal, v]
    · have selected : project S j f v = none := by simp [project, hv, v]
      have mem : project S (j + 1) f ∈ (List.finRange 3).map (assign (project S j f) v) := by
        apply List.mem_map.mpr
        refine ⟨f v, List.mem_finRange _, ?_⟩
        funext u
        by_cases q : u = v
        · subst u
          simp [assign, project, v]
        · have diff : u.val ≠ j := fun h => q (Fin.ext h)
          have same : u.val < j + 1 ↔ u.val < j := by omega
          simp [assign, q, project, same]
      rw [extendPrefix, dite_eq_left hj]
      change project S (j + 1) f ∈ (if (project S j f v).isSome then [project S j f]
        else (List.finRange 3).map (assign (project S j f) v))
      simpa only [selected, Option.isSome_none, Bool.false_eq_true, ite_false] using mem
  · have equal : project S (j + 1) f = project S j f := by
      funext v
      have lt : v.val < j := by have := v.isLt; omega
      simp [project, lt, Nat.lt_succ_of_lt lt]
    simp [extendPrefix, hj, equal]
def finish (p : Prefix n) : Fin n → Shade := fun v => (p v).getD 0
theorem finish_project (S : Finset (Fin n)) (f : Fin n → Shade) : finish (project S n f) = f := by
  funext v
  simp [finish, project, v.isLt]
def prefixesFor (S : Finset (Fin n)) : List (Prefix n) :=
  seedPrefixes ((List.finRange n).filter (fun v => decide (v ∈ S)))
theorem prefixesFor_length (S : Finset (Fin n)) : (prefixesFor S).length = 3 ^ S.card := by
  let l := (List.finRange n).filter (fun v => decide (v ∈ S))
  have distinct : l.Nodup := (List.nodup_finRange n).filter _
  have eq : l.toFinset = S := by ext v; simp [l]
  have card : S.card = l.length := eq ▸ List.toFinset_card_of_nodup distinct
  change (seedPrefixes l).length = _
  rw [seedPrefixes_length, card]
theorem prefixesFor_complete (S : Finset (Fin n)) (f : Fin n → Shade) :
    project S 0 f ∈ prefixesFor S := by
  have eq : ((List.finRange n).filter (fun v => decide (v ∈ S))).toFinset = S := by ext v; simp
  unfold prefixesFor
  simpa only [eq] using seed_complete ((List.finRange n).filter (fun v => decide (v ∈ S))) f
def word (f : Fin n → Shade) : ℕ := ∑ v : Fin n, (f v).val * 3 ^ v.val
def enumerate (sat : CNF → Bool) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (S : Finset (Fin n)) (cap : ℕ) : List ℕ :=
  ((frontier extendPrefix (keepPrefix sat adj S) cap (prefixesFor S) n).map
    (fun p => word (finish p))).dedup
theorem enumerate_nodup (sat : CNF → Bool) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (S : Finset (Fin n)) (cap : ℕ) : (enumerate sat adj S cap).Nodup := List.nodup_dedup _
theorem enumerate_sound (sat : CNF → Bool)
    (decides : ∀ φ, IsKCNF 2 φ → (sat φ = true ↔ Satisfiable φ))
    (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (S : Finset (Fin n)) (covered : ∀ v ∉ S, ∃ a ∈ S, adj v a) (cap : ℕ) :
    (enumerate sat adj S cap).toFinset ⊆ (full adj).image word := by
  intro w hw
  obtain ⟨p, present, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw))
  obtain ⟨f, good, rfl⟩ := (keepPrefix_exact sat decides adj S covered n p).mp
    (frontier_sound _ _ _ _ _ _ present)
  rw [finish_project]
  exact Finset.mem_image.mpr ⟨f, good, rfl⟩
theorem enumerate_complete (sat : CNF → Bool)
    (decides : ∀ φ, IsKCNF 2 φ → (sat φ = true ↔ Satisfiable φ))
    (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (S : Finset (Fin n)) (covered : ∀ v ∉ S, ∃ a ∈ S, adj v a) (cap : ℕ)
    (fits : (full adj).card ≤ cap) :
    (enumerate sat adj S cap).toFinset = (full adj).image word := by
  apply Finset.Subset.antisymm (enumerate_sound sat decides adj S covered cap)
  intro w hw
  obtain ⟨f, good, rfl⟩ := Finset.mem_image.mp hw
  have found := frontier_complete extendPrefix (keepPrefix sat adj S) cap (prefixesFor S)
    (full adj) (project S) (keepPrefix_exact sat decides adj S covered) fits
    (fun f _ => prefixesFor_complete S f) (fun j f _ => step_complete S j f) n f good
  apply List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, found, ?_⟩))
  rw [finish_project]
end Theory

namespace Theory
open PEqualNP.Search
def inputAdj (n : ℕ) (x : List Bool) (u v : Fin n) : Prop :=
  let a := min u.val v.val
  let j := max u.val v.val
  u ≠ v ∧ x.getD (a * (2 * n - a - 1) / 2 + (j - a - 1)) false = true
instance inputAdjDecidable (n : ℕ) (x : List Bool) : DecidableRel (inputAdj n x) := by
  intro u v
  unfold inputAdj
  infer_instance
abbrev goodVertices {n : ℕ} (D : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ D
theorem anchored_outside {n : ℕ} [NeZero n] (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (rounds : ℕ) (v : Fin n) (outside : v ∉ (anchors adj rounds).1 ∪ (anchors adj rounds).2) :
    ∃ a ∈ (anchors adj rounds).1 ∪ (anchors adj rounds).2, adj v a := by
  have notA : v ∉ (anchors adj rounds).1 := fun h => outside (Finset.mem_union.mpr (Or.inl h))
  have notU : v ∉ (anchors adj rounds).2 := fun h => outside (Finset.mem_union.mpr (Or.inr h))
  rcases anchors_cover adj rounds v notU with ha | ⟨a, ha, edge⟩
  · exact (notA ha).elim
  · exact ⟨a, Finset.mem_union.mpr (Or.inl ha), edge⟩
theorem guarded_seed_count {n : ℕ} [NeZero n] (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (b : ℕ) (active : 3 ^ (anchors adj (2 * (n.log2 + 1))).2.card ≤ b) :
    let parts := anchors adj (2 * (n.log2 + 1))
    (prefixesFor (parts.1 ∪ parts.2)).length ≤ (2 * n) ^ 4 * b := by
  let j := 2 * (n.log2 + 1)
  let parts := anchors adj j
  change (prefixesFor (parts.1 ∪ parts.2)).length ≤ (2 * n) ^ 4 * b
  rw [prefixesFor_length]
  have aBound : 3 ^ parts.1.card ≤ (2 * n) ^ 4 :=
    (Nat.pow_le_pow_right (by decide) (anchors_card adj j)).trans
      (anchor_branches (Nat.pos_of_ne_zero (NeZero.ne n)))
  calc
    _ ≤ 3 ^ (parts.1.card + parts.2.card) := Nat.pow_le_pow_right (by decide) (Finset.card_union_le ..)
    _ = 3 ^ parts.1.card * 3 ^ parts.2.card := pow_add ..
    _ ≤ _ := Nat.mul_le_mul aBound active
def solveWith (sat : CNF → Bool) (C : ℕ) : ℕ × ℕ × List Bool → List ℕ
  | (b, n, x) =>
    if valid : n ≠ 0 ∧ n ≤ x.length + 1 then
      letI : NeZero n := ⟨valid.1⟩
      let parts := anchors (inputAdj n x) (2 * (n.log2 + 1))
      if 3 ^ parts.2.card ≤ b then enumerate sat (inputAdj n x) (parts.1 ∪ parts.2) (C * b)
      else []
    else []
theorem solveWith_nodup (sat : CNF → Bool) (C b n : ℕ) (x : List Bool) :
    (solveWith sat C (b, n, x)).Nodup := by
  unfold solveWith
  dsimp only
  split
  · split
    · apply enumerate_nodup
    · simp
  · simp
theorem solveWith_sound (sat : CNF → Bool)
    (decides : ∀ φ, IsKCNF 2 φ → (sat φ = true ↔ Satisfiable φ))
    (C b n : ℕ) (x : List Bool) :
    (solveWith sat C (b, n, x)).toFinset ⊆ (full (inputAdj n x)).image word := by
  unfold solveWith
  dsimp only
  split
  next guard =>
    let : NeZero n := ⟨guard.1⟩
    split
    · exact enumerate_sound sat decides (inputAdj n x) _ (anchored_outside (inputAdj n x) _) _
    · simp
  next => simp
theorem solveWith_complete (sat : CNF → Bool)
    (decides : ∀ φ, IsKCNF 2 φ → (sat φ = true ↔ Satisfiable φ))
    (C b n : ℕ) (x : List Bool) (valid : x.length = n.choose 2)
    (r k h : ℕ) (D : Finset (Fin n)) (z : Fin n → Shade)
    (exceptionCap : D.card ≤ k)
    (large : ∀ i, max 1 (2 * h) ≤ (bucket (goodVertices D) z i).card)
    (spare : ∀ v ∈ goodVertices D,
      ((goodVertices D).filter (fun u => z u ≠ z v ∧ ¬ inputAdj n x v u)).card ≤ h)
    (budget : 3 ^ k * 2 ^ (3 * k / (2 ^ r - 1)) ≤ b)
    (coreCap : ((full (inputAdj n x)).image (fun f (v : goodVertices D) => f v.val)).card ≤ C) :
    (solveWith sat C (b, n, x)).toFinset = (full (inputAdj n x)).image word := by
  have positive : n ≠ 0 := by
    rintro rfl
    have place := large (0 : Fin 3)
    have empty : bucket (goodVertices D) z (0 : Fin 3) = ∅ := by ext v; exact v.elim0
    rw [empty, Finset.card_empty] at place
    omega
  let : NeZero n := ⟨positive⟩
  have guard : n ≠ 0 ∧ n ≤ x.length + 1 := ⟨positive, adjacency_length_guard valid⟩
  have complement : Finset.univ \ goodVertices D = D := by ext v; simp
  have outside : (Finset.univ \ goodVertices D).card ≤ k := by rwa [complement]
  have small := few_uncovered (inputAdj n x) (goodVertices D) z h k outside large spare
  have cap : 3 ^ k ≤ b := unary_weaker budget
  have branch : 3 ^ (anchors (inputAdj n x) (2 * (n.log2 + 1))).2.card ≤ b :=
    (Nat.pow_le_pow_right (by decide) small).trans cap
  have span : (full (inputAdj n x)).card ≤ C * b :=
    (extend_count (goodVertices D) (full (inputAdj n x)) C k coreCap outside).trans
      (Nat.mul_le_mul_left C cap)
  unfold solveWith
  dsimp only
  rw [dite_eq_left guard]
  rw [ite_eq_left branch]
  exact enumerate_complete sat decides _ _ (anchored_outside _ _) _ span
end Theory

namespace InputMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.Helpers.MachinePrint
inductive Phase where
  | marker
  | bit
  | suffix
  deriving DecidableEq
instance : Fintype Phase :=
  Fintype.ofList [.marker, .bit, .suffix] (fun q => by cases q <;> simp)
def nextPhase : Phase → Bool → Phase
  | .marker, true => .bit
  | .marker, false => .suffix
  | .bit, _ => .marker
  | .suffix, _ => .suffix
def takeTransition (q : Phase) (b : Bool) : Phase × Option Bool :=
  (nextPhase q b, if q = .suffix then none else some b)
def dropTransition (q : Phase) (b : Bool) : Phase × Option Bool :=
  (nextPhase q b, if q = .suffix then some b else none)
def takeCode (w : ScratchBits) : ScratchBits := fstRun takeTransition (fun _ => none) .marker w
def dropCode (w : ScratchBits) : ScratchBits := fstRun dropTransition (fun _ => none) .marker w
theorem cpt_takeCode : PlainCPT takeCode :=
  fst_polyTime _ _ _ takeTransition (fun _ => none) .marker (fun _ => rfl)
theorem cpt_dropCode : PlainCPT dropCode :=
  fst_polyTime _ _ _ dropTransition (fun _ => none) .marker (fun _ => rfl)
private theorem take_suffix (w : ScratchBits) : fstRun takeTransition (fun _ => none) .suffix w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [fstRun, takeTransition, nextPhase, ih]
private theorem drop_suffix (w : ScratchBits) : fstRun dropTransition (fun _ => none) .suffix w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [fstRun, dropTransition, nextPhase, ih]
def delimited (bits : ScratchBits) : ScratchBits := bits.flatMap (fun b => [true, b]) ++ [false]
theorem split_delimited (bits x : ScratchBits) :
    takeCode (delimited bits ++ x) = delimited bits ∧ dropCode (delimited bits ++ x) = x := by
  induction bits with
  | nil =>
    simp [delimited, takeCode, dropCode, fstRun, takeTransition, dropTransition,
      nextPhase, take_suffix, drop_suffix]
  | cons b bits ih =>
    simpa [delimited, takeCode, dropCode, fstRun, takeTransition, dropTransition, nextPhase] using ih
theorem split_encodeNat (n : ℕ) (x : ScratchBits) :
    takeCode (encodeNat n ++ x) = encodeNat n ∧ dropCode (encodeNat n ++ x) = x :=
  split_delimited (Nat.bits n) x
theorem encodeNat_injective : Function.Injective encodeNat := by
  intro n m same
  exact (PEqualNP.CircuitLowerBounds.Helpers.encodeNat_pf n m [] [] (by simpa using same)).1
def state (target trial count : ScratchBits) : ScratchBits := pairB target (pairB trial count)
def targetOf (y : ScratchBits) : ScratchBits := (unpairB y).1
def trialOf (y : ScratchBits) : ScratchBits := (unpairB (unpairB y).2).1
def countOf (y : ScratchBits) : ScratchBits := (unpairB (unpairB y).2).2
theorem fields (target trial count : ScratchBits) :
    targetOf (state target trial count) = target ∧ trialOf (state target trial count) = trial ∧
      countOf (state target trial count) = count := by
  simp [targetOf, trialOf, countOf, state, unpairB_pairB]
private theorem cpt_target : PlainCPT targetOf := cpt_unpairB1
private theorem cpt_trial : PlainCPT trialOf := cpt_unpairB1_1 cpt_unpairB2
private theorem cpt_count : PlainCPT countOf := cpt_unpairB2_1 cpt_unpairB2
def advance (y : ScratchBits) : ScratchBits :=
  sel (bflag (decide (targetOf y = trialOf y)))
    (state (targetOf y) (incT (trialOf y)) (true :: countOf y)) y
theorem cpt_advance : PlainCPT advance := by
  have inc : PlainCPT incT := fst2_polyTime _ _ _ δinc finInc .carry (fun _ => rfl)
  have cmp := PEqualNP.Library.SearchHelpers.TwoSat.cpt_eqF cpt_target cpt_trial
  exact cpt_sel cmp (cpt_pairB2 cpt_target (cpt_pairB2 (cpt_comp cpt_trial inc)
    (cpt_cons1 true cpt_count))) cpt_id
theorem repack_length (y : ScratchBits) :
    (pairB (unpairB y).1 (unpairB y).2).length ≤ y.length + 1 := by
  have whole : (y.takeWhile id).length + (y.dropWhile id).length = y.length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  let payload := (y.dropWhile id).tail
  let width := (y.takeWhile id).length
  have split : (payload.take width).length + (payload.drop width).length = payload.length := by
    rw [← List.length_append, List.take_append_drop]
  have take : (payload.take width).length ≤ width := List.length_take_le _ _
  have tail : payload.length ≤ (y.dropWhile id).length := by simp [payload]
  rw [pairB_length]
  change 2 * (payload.take width).length + (payload.drop width).length + 1 ≤ y.length + 1
  omega
theorem grow_advance (y : ScratchBits) : (advance y).length ≤ y.length + 7 := by
  have outer := repack_length y
  have inner := repack_length (unpairB y).2
  rw [pairB_length] at outer inner
  have inc := incRun_length .carry (trialOf y)
  change (incT (trialOf y)).length ≤ (trialOf y).length + 2 at inc
  unfold advance sel
  split
  · simp only [state, pairB_length, List.length_cons, targetOf, trialOf, countOf] at *
    omega
  · omega
def finish (y : ScratchBits) : ScratchBits := sel (bflag (decide (targetOf y = trialOf y))) [] (countOf y)
theorem cpt_finish : PlainCPT finish :=
  cpt_sel (PEqualNP.Library.SearchHelpers.TwoSat.cpt_eqF cpt_target cpt_trial) (cpt_const []) cpt_count
def initial (target : ScratchBits) : ScratchBits := state target (encodeNat 0) []
def candidate (target i : ℕ) : ScratchBits := state (encodeNat target) (encodeNat i) (un i)
theorem advance_candidate (target i : ℕ) :
    advance (candidate target i) = candidate target (if target = i then i else i + 1) := by
  obtain ⟨ht, hc, hu⟩ := fields (encodeNat target) (encodeNat i) (un i)
  unfold advance candidate
  rw [ht, hc, hu]
  by_cases matchCode : target = i
  · subst i
    simp [bflag, sel]
  · have codes : encodeNat target ≠ encodeNat i := fun h => matchCode (encodeNat_injective h)
    simp [matchCode, codes, bflag, sel, incT_encodeNat, un_succ]
theorem advance_iter (target j : ℕ) :
    advance^[j] (initial (encodeNat target)) = candidate target (min target j) := by
  induction j with
  | zero => simp [initial, candidate, un]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, advance_candidate]
    by_cases stop : target ≤ j
    · simp [Nat.min_eq_left stop, Nat.min_eq_left (stop.trans (Nat.le_succ j))]
    · have prev : j ≤ target := by omega
      have next : j + 1 ≤ target := by omega
      have ne : target ≠ j := by omega
      simp [Nat.min_eq_right prev, Nat.min_eq_right next, ne]
def boundedUnary (code limit : ScratchBits) : ScratchBits := finish (advance^[limit.length] (initial code))
theorem cpt_boundedUnary {codes limits : ScratchBits → ScratchBits} (hc : PlainCPT codes) (hl : PlainCPT limits) :
    PlainCPT (fun w => boundedUnary (codes w) (limits w)) := by
  unfold boundedUnary initial state
  exact cpt_comp (cpt_iterGrow cpt_advance 7 grow_advance hl
    (cpt_pairB2 hc (cpt_pairB2 (cpt_const (encodeNat 0)) (cpt_const [])))) cpt_finish
theorem boundedUnary_encodeNat (n : ℕ) (limit : ScratchBits) :
    boundedUnary (encodeNat n) limit = if n ≤ limit.length then un n else [] := by
  unfold boundedUnary
  rw [advance_iter]
  obtain ⟨ht, hc, hu⟩ := fields (encodeNat n) (encodeNat (min n limit.length)) (un (min n limit.length))
  unfold candidate finish
  rw [ht, hc, hu]
  by_cases h : n ≤ limit.length
  · simp [h, bflag, sel]
  · have hle : limit.length ≤ n := by omega
    have hne : encodeNat n ≠ encodeNat limit.length := by
      intro eq
      have := encodeNat_injective eq
      omega
    simp [h, Nat.min_eq_right hle, hne, bflag, sel]
def inputCode (p : ℕ × ℕ × ScratchBits) : ScratchBits := un p.1 ++ [false] ++ encodeNat p.2.1 ++ p.2.2
def initialGraph (b n : ℕ) (x : ScratchBits) : ScratchBits := pairB (un b) (pairB (un n) x)
def prepared (p : ℕ × ℕ × ScratchBits) : ScratchBits :=
  if p.2.1 ≠ 0 ∧ p.2.1 ≤ p.2.2.length + 1 then initialGraph p.1 p.2.1 p.2.2 else []
def edgeSuffix (raw : ScratchBits) : ScratchBits := dropCode (dropN raw)
def readVertexCount (raw : ScratchBits) : ScratchBits := boundedUnary (takeCode (dropN raw)) (true :: edgeSuffix raw)
def prepare (raw : ScratchBits) : ScratchBits :=
  sel (readVertexCount raw) [] (pairB (hd raw) (pairB (readVertexCount raw) (edgeSuffix raw)))
theorem cpt_edgeSuffix : PlainCPT edgeSuffix := by
  unfold edgeSuffix
  exact cpt_comp cpt_dropN cpt_dropCode
theorem cpt_readVertexCount : PlainCPT readVertexCount :=
  cpt_boundedUnary (cpt_comp cpt_dropN cpt_takeCode) (cpt_cons1 true cpt_edgeSuffix)
theorem cpt_prepare : PlainCPT prepare :=
  cpt_sel cpt_readVertexCount (cpt_const []) (cpt_pairB2 cpt_hd
    (cpt_pairB2 cpt_readVertexCount cpt_edgeSuffix))
theorem prepare_input (p : ℕ × ℕ × ScratchBits) : prepare (inputCode p) = prepared p := by
  rcases p with ⟨b, n, x⟩
  have packed : inputCode (b, n, x) = un b ++ false :: (encodeNat n ++ x) := by
    simp [inputCode, List.append_assoc]
  change prepare (inputCode (b, n, x)) = (if n ≠ 0 ∧ n ≤ x.length + 1 then initialGraph b n x else [])
  rw [packed]
  unfold prepare readVertexCount edgeSuffix
  rw [hd_un, dropN_un, (split_encodeNat n x).1, (split_encodeNat n x).2, boundedUnary_encodeNat]
  simp only [List.length_cons]
  by_cases h : n ≤ x.length + 1
  · by_cases hn : n = 0
    · subst n; simp [un]
    · simp [h, hn, initialGraph, sel, un]
  · simp [h]
theorem cpt_onInput : ComputableInPolyTime inputCode (fun x : ScratchBits => x) prepared := by
  obtain ⟨machine⟩ := cpt_prepare
  refine ⟨⟨machine.toTM2ComputableAux, machine.time, ?_⟩⟩
  intro p
  simpa only [prepare_input] using machine.outputsFun (inputCode p)
theorem cpt_after_prepare {f : ScratchBits → ScratchBits} (hf : PlainCPT f) :
    ComputableInPolyTime inputCode (fun x : ScratchBits => x) (fun p => f (prepared p)) :=
  cpt_comp cpt_onInput hf
end InputMachine

namespace EdgeMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
private theorem cptEq {f g : ScratchBits → ScratchBits} (hf : PlainCPT f) (h : ∀ x, f x = g x) : PlainCPT g := by
  obtain rfl : f = g := funext h
  exact hf
theorem cpt_drop {f index : ScratchBits → ScratchBits} (hf : PlainCPT f) (hi : PlainCPT index) :
    PlainCPT (fun w => (f w).drop (index w).length) :=
  cptEq (cpt_iterLen PEqualNP.Library.Universal.cpt_tail (fun w => by simp) hi hf)
    (fun w => List.tail_iterate (f w) (index w).length)
theorem cpt_half : PlainCPT half := fst_polyTime _ _ _ halfD (fun _ => none) false (fun _ => rfl)
def firstD : Bool → Bool → Bool × Option Bool
  | true, true => (false, some true)
  | _, _ => (false, none)
def firstFlag (x : ScratchBits) : ScratchBits := fstRun firstD (fun _ => none) true x
private theorem firstD_done (x : ScratchBits) : fstRun firstD (fun _ => none) false x = [] := by
  induction x with
  | nil => rfl
  | cons a l ih => cases a <;> simp [fstRun, firstD, ih]
theorem firstFlag_eq (x : ScratchBits) : firstFlag x = bflag (x.headD false) := by
  cases x with
  | nil => rfl
  | cons a l => cases a <;> simp [firstFlag, fstRun, firstD, firstD_done, bflag]
theorem firstFlag_drop (x : ScratchBits) (i : ℕ) : firstFlag (x.drop i) = bflag (x.getD i false) := by
  simp [firstFlag_eq, List.getD]
theorem cpt_firstFlag : PlainCPT firstFlag := fst_polyTime _ _ _ firstD (fun _ => none) true (fun _ => rfl)
def unMin (a b : ScratchBits) : ScratchBits := sel (a.drop b.length) a b
def unMax (a b : ScratchBits) : ScratchBits := sel (a.drop b.length) b a
theorem cpt_unMin {a b : ScratchBits → ScratchBits} (ha : PlainCPT a) (hb : PlainCPT b) : PlainCPT (fun w => unMin (a w) (b w)) :=
  cpt_sel (cpt_drop ha hb) ha hb
theorem cpt_unMax {a b : ScratchBits → ScratchBits} (ha : PlainCPT a) (hb : PlainCPT b) : PlainCPT (fun w => unMax (a w) (b w)) :=
  cpt_sel (cpt_drop ha hb) hb ha
theorem unMin_un (a b : ℕ) : unMin (un a) (un b) = un (min a b) := by
  by_cases h : a ≤ b
  · simp [unMin, sel, un, h]
  · have hb : b ≤ a := by omega
    have nonzero : a - b ≠ 0 := by omega
    simp [unMin, sel, un, nonzero, Nat.min_eq_right hb]
theorem unMax_un (a b : ℕ) : unMax (un a) (un b) = un (max a b) := by
  by_cases h : a ≤ b
  · simp [unMax, sel, un, h]
  · have hb : b ≤ a := by omega
    have nonzero : a - b ≠ 0 := by omega
    simp [unMax, sel, un, nonzero, Nat.max_eq_left hb]
def indexU (n u v : ScratchBits) : ScratchBits :=
  let a := unMin u v
  let j := unMax u v
  half (mulU a (((n ++ n).drop a.length).tail)) ++ (j.drop a.length).tail
theorem cpt_indexU {n u v : ScratchBits → ScratchBits} (hn : PlainCPT n) (hu : PlainCPT u) (hv : PlainCPT v) :
    PlainCPT (fun w => indexU (n w) (u w) (v w)) := by
  have ha := cpt_unMin hu hv
  have hj := cpt_unMax hu hv
  have first := cpt_tail1 (cpt_drop (cpt_app2 hn hn) ha)
  have second := cpt_tail1 (cpt_drop hj ha)
  have mult := cpt_mulU2 ha first
  exact cpt_app2 (cpt_comp mult cpt_half) second
private theorem un_append (a b : ℕ) : un a ++ un b = un (a + b) := by simp only [un, List.replicate_add]
private theorem un_drop (a b : ℕ) : (un a).drop b = un (a - b) := List.drop_replicate
private theorem un_tail (a : ℕ) : (un a).tail = un (a - 1) := by cases a <;> rfl
theorem indexU_un (n u v : ℕ) :
    indexU (un n) (un u) (un v) =
      un (min u v * (2 * n - min u v - 1) / 2 + (max u v - min u v - 1)) := by
  dsimp only [indexU]
  rw [unMin_un, unMax_un, un_append, half_eq]
  simp only [mulU, un_length, un_drop, un_tail, un_append, two_mul]
def edgeAt (x n u v : ScratchBits) : ScratchBits :=
  sel (bflag (decide (u = v))) (firstFlag (x.drop (indexU n u v).length)) []
theorem cpt_edgeAt {x n u v : ScratchBits → ScratchBits} (hx : PlainCPT x) (hn : PlainCPT n) (hu : PlainCPT u) (hv : PlainCPT v) :
    PlainCPT (fun w => edgeAt (x w) (n w) (u w) (v w)) :=
  cpt_sel (PEqualNP.Library.SearchHelpers.TwoSat.cpt_eqF hu hv)
    (cpt_comp (cpt_drop hx (cpt_indexU hn hu hv)) cpt_firstFlag) (cpt_const [])
def edgeVal (n : ℕ) (x : ScratchBits) (u v : ℕ) : Bool :=
  let a := min u v
  let j := max u v
  decide (u ≠ v ∧ x.getD (a * (2 * n - a - 1) / 2 + (j - a - 1)) false = true)
theorem edgeAt_un (n : ℕ) (x : ScratchBits) (u v : ℕ) :
    edgeAt x (un n) (un u) (un v) = bflag (edgeVal n x u v) := by
  have same : un u = un v ↔ u = v := ⟨un_inj, fun h => congrArg un h⟩
  unfold edgeAt edgeVal
  rw [indexU_un, un_length, firstFlag_drop]
  by_cases h : u = v
  · simp [h, bflag, sel]
  · simp [h, same, bflag, sel]
theorem edgeVal_inputAdj (n : ℕ) (x : ScratchBits) (u v : Fin n) :
    edgeVal n x u.val v.val = decide (Theory.inputAdj n x u v) := by
  simp [edgeVal, Theory.inputAdj, Fin.ext_iff]
end EdgeMachine
namespace InputMachine
end InputMachine

namespace MaskMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
private theorem cptEq {f g : ScratchBits → ScratchBits} (hf : PlainCPT f) (e : ∀ w, f w = g w) : PlainCPT g := by
  obtain rfl : f = g := funext e
  exact hf
theorem cpt_unaryLength : PlainCPT (fun x => un x.length) := by
  refine filterMap_polyTime _ _ _ (fun _ : Bool => some true) ?_
  intro x
  induction x with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, un_succ, List.filterMap_cons, ih]
theorem split_at (x : ScratchBits) (i : ℕ) : unpairB (un i ++ false :: x) = (x.take i, x.drop i) := by
  change ((dropN (un i ++ false :: x)).take (hd (un i ++ false :: x)).length,
    (dropN (un i ++ false :: x)).drop (hd (un i ++ false :: x)).length) = _
  rw [hd_un, dropN_un, un_length]
theorem cpt_take {f index : ScratchBits → ScratchBits} (hf : PlainCPT f) (hi : PlainCPT index) :
    PlainCPT (fun y => (f y).take (index y).length) := by
  have state := cpt_app2 (cpt_comp hi cpt_unaryLength) (cpt_cons1 false hf)
  exact cptEq (cpt_unpairB1_1 state) (fun y => congrArg Prod.fst (split_at (f y) (index y).length))
def readFlag (x index : ScratchBits) : ScratchBits := EdgeMachine.firstFlag (x.drop index.length)
theorem readFlag_eq (x index : ScratchBits) : readFlag x index = bflag (x.getD index.length false) :=
  EdgeMachine.firstFlag_drop x index.length
theorem cpt_readFlag {f index : ScratchBits → ScratchBits} (hf : PlainCPT f) (hi : PlainCPT index) :
    PlainCPT (fun y => readFlag (f y) (index y)) :=
  cpt_comp (EdgeMachine.cpt_drop hf hi) EdgeMachine.cpt_firstFlag
def writeFlag (x index value : ScratchBits) : ScratchBits :=
  let tail := x.drop index.length
  sel tail x (x.take index.length ++ sel value [false] [true] ++ tail.tail)
private theorem select_bit (value : ScratchBits) : sel value [false] [true] = [!value.isEmpty] := by
  cases value <;> rfl
theorem writeFlag_eq (x index value : ScratchBits) : writeFlag x index value = x.set index.length (!value.isEmpty) := by
  dsimp only [writeFlag]
  rw [List.set_eq_take_append_cons_drop, select_bit, List.tail_drop]
  by_cases h : index.length < x.length
  · have present : x.drop index.length ≠ [] := by simp [List.drop_eq_nil_iff]; omega
    simp [sel, present, h]
  · have empty : x.drop index.length = [] := List.drop_eq_nil_of_le (by omega)
    simp [sel, empty, h]
theorem writeFlag_length (x index value : ScratchBits) : (writeFlag x index value).length = x.length := by
  simp [writeFlag_eq]
theorem cpt_writeFlag {f index value : ScratchBits → ScratchBits} (hf : PlainCPT f) (hi : PlainCPT index) (hv : PlainCPT value) :
    PlainCPT (fun y => writeFlag (f y) (index y) (value y)) := by
  have tail := EdgeMachine.cpt_drop hf hi
  have bit := cpt_sel hv (cpt_const [false]) (cpt_const [true])
  exact cpt_sel tail hf (cpt_app2 (cpt_app2 (cpt_take hf hi) bit) (cpt_tail1 tail))
def countTrue (x : ScratchBits) : ScratchBits := x.filter id
theorem countTrue_un (x : ScratchBits) : countTrue x = un (x.count true) := by
  induction x with
  | nil => rfl
  | cons a l ih => cases a <;> simp [countTrue, un_succ] at ih ⊢ <;> rw [ih]
theorem cpt_countTrue : PlainCPT countTrue := by
  refine filterMap_polyTime _ _ _ (fun b : Bool => if b then some b else none) ?_
  intro x
  induction x with
  | nil => rfl
  | cons a l ih => cases a <;> simp [countTrue] at ih ⊢ <;> rw [ih]
def writePair (x index low high : ScratchBits) : ScratchBits :=
  let first := index ++ index
  writeFlag (writeFlag x first low) (true :: first) high
theorem writePair_eq (x index low high : ScratchBits) :
    writePair x index low high =
      (x.set (2 * index.length) (!low.isEmpty)).set (2 * index.length + 1) (!high.isEmpty) := by
  simp [writePair, writeFlag_eq, two_mul]
theorem writePair_length (x index low high : ScratchBits) : (writePair x index low high).length = x.length := by
  simp [writePair_eq]
theorem cpt_writePair {f i l h : ScratchBits → ScratchBits} (hf : PlainCPT f) (hi : PlainCPT i) (hl : PlainCPT l) (hh : PlainCPT h) :
    PlainCPT (fun y => writePair (f y) (i y) (l y) (h y)) := by
  have index := cpt_app2 hi hi
  exact cpt_writeFlag (cpt_writeFlag hf index hl) (cpt_cons1 true index) hh
end MaskMachine

namespace ClauseMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
abbrev CodecBits := List Bool
abbrev CodecCPT := ComputableInPolyTime (fun x : CodecBits => x) (fun x : CodecBits => x)
def colourCode (c : Theory.Shade) : CodecBits := [decide (c ≠ 1), decide (c ≠ 0)]
theorem colourCode_injective : Function.Injective colourCode := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel
def colourTable {n : ℕ} (f : Fin n → Theory.Shade) : CodecBits :=
  (List.finRange n).flatMap (fun v => colourCode (f v))
def colourAt (l index : CodecBits) : CodecBits := (l.drop (2 * index.length)).take 2
theorem cpt_colourAt {f i : CodecBits → CodecBits} (hf : CodecCPT f) (hi : CodecCPT i) :
    CodecCPT (fun y => colourAt (f y) (i y)) := by
  have code := MaskMachine.cpt_take (EdgeMachine.cpt_drop hf (cpt_app2 hi hi))
    (cpt_const [true, true])
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG code (fun y => by simp [colourAt, two_mul])
theorem read_fixed_pairs {A : Type} (f : A → CodecBits) (len : ∀ a, (f a).length = 2)
    (l : List A) (j : Fin l.length) :
    ((l.flatMap f).drop (2 * j.val)).take 2 = f l[j.val] := by
  induction l with
  | nil => exact j.elim0
  | cons a l ih =>
    obtain ⟨k, hk⟩ := j
    cases k with
    | zero =>
      simp only [List.flatMap_cons, Fin.val_zero, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      simpa [len a] using (@List.take_append_length Bool (f a) (l.flatMap f))
    | succ k =>
      have h : k < l.length := by simpa using hk
      have offset : 2 * (k + 1) = (f a).length + 2 * k := by simp [len a, Nat.mul_succ, Nat.add_comm]
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show 2 * (⟨k + 1, hk⟩ : Fin (a :: l).length).val = _ from offset,
        List.drop_length_add_append]
      exact ih ⟨k, h⟩
theorem colourAt_table {n : ℕ} (f : Fin n → Theory.Shade) (p : Fin n) :
    colourAt (colourTable f) (un p.val) = colourCode (f p) := by
  unfold colourAt colourTable
  rw [un_length]
  have h : p.val < (List.finRange n).length := by simpa using p.isLt
  rw [read_fixed_pairs (fun v => colourCode (f v)) (fun _ => rfl) _ ⟨p.val, h⟩]
  simp
end ClauseMachine

namespace ClauseMachine

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.Library.SearchHelpers.TwoSat (cpt_eqF)
open PEqualNP.MetaComplexity.Helpers.MachinePrint (cpt_encodeNat_length incT incT_encodeNat
  incRun_length IncQ)
open PEqualNP.Search
open Machine (Bits Plain)
def codeReverse (l : Bits) : Bits := l.reverse
theorem cpt_reverse : Plain codeReverse := ⟨Rev.reverseComputable⟩
def literal (p : Bool) (i : Bits) : Bits :=
  [true, p] ++ (codeReverse (codeReverse (encodeNat i.length)).tail) ++ [false, true]
theorem literal_exact (p : Bool) (i : Bits) : literal p i = encodeLiteral (i.length, p) := by
  simp [literal, codeReverse, encodeNat, encodeLiteral, List.reverse_append]
theorem cpt_literal (p : Bool) {i : Bits → Bits} (hi : Plain i) : Plain (fun y => literal p (i y)) := by
  have nat := cpt_comp hi cpt_encodeNat_length
  have bits := cpt_comp (cpt_tail1 (cpt_comp nat cpt_reverse)) cpt_reverse
  exact cpt_app2 (cpt_app2 (cpt_const [true, p]) bits) (cpt_const [false, true])
def blockBits (a b : Bool) (i j : Bits) : Bits := literal (!a) i ++ literal (!b) j ++ [false, false]
theorem blockBits_exact (a b : Bool) (i j : Bits) :
    blockBits a b i j = encodeClause [(i.length, !a), (j.length, !b)] := by
  simp [blockBits, literal_exact, encodeClause, List.append_assoc]
theorem cpt_blockBits (a b : Bool) {i j : Bits → Bits} (hi : Plain i) (hj : Plain j) :
    Plain (fun y => blockBits a b (i y) (j y)) :=
  cpt_app2 (cpt_app2 (cpt_literal (!a) hi) (cpt_literal (!b) hj)) (cpt_const [false, false])
theorem encodeNat_length_le (i : ℕ) : (encodeNat i).length ≤ 2 * i + 1 := by
  induction i with
  | zero => decide +kernel
  | succ n ih =>
    have bound := incRun_length IncQ.carry (encodeNat n)
    change (incT (encodeNat n)).length ≤ (encodeNat n).length + 2 at bound
    rw [incT_encodeNat] at bound
    omega
theorem blockBits_length_le (a b : Bool) (i j : Bits) :
    (blockBits a b i j).length ≤ 2 * i.length + 2 * j.length + 12 := by
  have x := encodeNat_length_le i.length
  have y := encodeNat_length_le j.length
  simp only [blockBits, literal, codeReverse, List.length_append, List.length_cons,
    List.length_nil, List.length_reverse, List.length_tail]
  omega
def clauseCandidate (a b : Bool) (n grid left right i j : Bits) : Bits :=
  let first := colourAt (if a then right else left) i
  let second := colourAt (if b then right else left) j
  let edge := MaskMachine.readFlag grid (mulU i n ++ j)
  sel edge [] (sel (bflag (decide (first = second))) [] (blockBits a b i j))
theorem cpt_clauseCandidate (a b : Bool) {n grid left right i j : Bits → Bits}
    (hn : Plain n) (hg : Plain grid) (hl : Plain left) (hr : Plain right)
    (hi : Plain i) (hj : Plain j) :
    Plain (fun y => clauseCandidate a b (n y) (grid y) (left y) (right y) (i y) (j y)) := by
  have hEdge := MaskMachine.cpt_readFlag hg (cpt_app2 (cpt_mulU2 hi hn) hj)
  have f (q : Bool) : Plain (fun y => if q then right y else left y) := by
    cases q <;> assumption
  have hEq := cpt_eqF (cpt_colourAt (f a) hi) (cpt_colourAt (f b) hj)
  exact cpt_sel hEdge (cpt_const []) (cpt_sel hEq (cpt_const []) (cpt_blockBits a b hi hj))
theorem clauseCandidate_length (a b : Bool) (n grid left right i j : Bits) :
    (clauseCandidate a b n grid left right i j).length ≤ 2 * i.length + 2 * j.length + 12 := by
  unfold clauseCandidate sel
  dsimp only
  split_ifs <;> first | exact blockBits_length_le a b i j | simp
end ClauseMachine

namespace Machine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
def indexedState (payload index output : Bits) : Bits := pairB payload (pairB index output)
def indexedPayload (s : Bits) : Bits := (unpairB s).1
def indexedPosition (s : Bits) : Bits := (unpairB (unpairB s).2).1
def indexedOutput (s : Bits) : Bits := (unpairB (unpairB s).2).2
def indexedStep (emit : Bits → Bits) (s : Bits) : Bits :=
  let payload := indexedPayload s
  let index := indexedPosition s
  indexedState payload (true :: index) (indexedOutput s ++ emit (pairB payload index))
theorem cpt_indexedStep {emit : Bits → Bits} (he : Plain emit) : Plain (indexedStep emit) := by
  have payload : Plain indexedPayload := cpt_unpairB1
  have index : Plain indexedPosition := cpt_unpairB1_1 cpt_unpairB2
  have out : Plain indexedOutput := cpt_unpairB2_1 cpt_unpairB2
  exact cpt_pairB2 payload (cpt_pairB2 (cpt_cons1 true index)
    (cpt_app2 out (cpt_comp (cpt_pairB2 payload index) he)))
def indexedCap (payload fuel width : Bits) : Bits :=
  payload ++ payload ++ fuel ++ fuel ++ [true, true] ++ mulU fuel width
theorem cpt_indexedCap {p f w : Bits → Bits} (hp : Plain p) (hf : Plain f) (hw : Plain w) :
    Plain (fun s => indexedCap (p s) (f s) (w s)) :=
  cpt_app2 (cpt_app2 (cpt_app2 (cpt_app2 (cpt_app2 hp hp) hf) hf) (cpt_const [true, true]))
    (cpt_mulU2 hf hw)
def indexedMap (emit : Bits → Bits) (payload fuel width : Bits) : Bits :=
  indexedOutput (bounded (indexedStep emit) (indexedCap payload fuel width)
    (indexedState payload [] []) fuel)
theorem cpt_indexedMap {emit p f w : Bits → Bits} (he : Plain emit)
    (hp : Plain p) (hf : Plain f) (hw : Plain w) :
    Plain (fun s => indexedMap emit (p s) (f s) (w s)) := by
  have init : Plain (fun s => indexedState (p s) [] []) :=
    cpt_pairB2 hp (cpt_const (pairB [] []))
  have out : Plain indexedOutput := cpt_unpairB2_1 cpt_unpairB2
  exact cpt_comp (cpt_bounded (cpt_indexedStep he) (cpt_indexedCap hp hf hw) init hf) out
def indexResult (emit : Bits → Bits) (payload : Bits) (j : ℕ) : Bits :=
  (List.range j).flatMap (fun i => emit (pairB payload (un i)))
theorem indexResult_succ (emit : Bits → Bits) (payload : Bits) (j : ℕ) :
    indexResult emit payload (j + 1) = indexResult emit payload j ++ emit (pairB payload (un j)) := by
  simp [indexResult, List.range_succ]
theorem indexedStep_iter (emit : Bits → Bits) (payload : Bits) (j : ℕ) :
    (indexedStep emit)^[j] (indexedState payload [] []) =
      indexedState payload (un j) (indexResult emit payload j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, indexResult_succ]
    simp [indexedStep, indexedState, indexedPayload, indexedPosition, indexedOutput,
      unpairB_pairB, un_succ]
private theorem indexResult_length (emit : Bits → Bits) (payload : Bits) (j limit : ℕ)
    (size : ∀ i < j, (emit (pairB payload (un i))).length ≤ limit) :
    (indexResult emit payload j).length ≤ j * limit := by
  induction j with
  | zero => simp [indexResult]
  | succ j ih =>
    have old := ih (fun i hij => size i (by omega))
    have new := size j (by omega)
    rw [indexResult_succ, List.length_append, Nat.succ_mul]
    omega
theorem indexedMap_exact (emit : Bits → Bits) (payload fuel width : Bits)
    (size : ∀ i < fuel.length, (emit (pairB payload (un i))).length ≤ width.length) :
    indexedMap emit payload fuel width = indexResult emit payload fuel.length := by
  have fits : ∀ j, 0 < j → j ≤ fuel.length →
      ((indexedStep emit)^[j] (indexedState payload [] [])).length ≤
        (indexedCap payload fuel width).length := by
    intro j _ hj
    have bound := indexResult_length emit payload j width.length (fun i hi => size i (hi.trans_le hj))
    have mono := Nat.mul_le_mul_right width.length hj
    rw [indexedStep_iter]
    simp only [indexedState, indexedCap, pairB_length, List.length_append,
      List.length_cons, List.length_nil, un_length, mulU]
    omega
  rw [indexedMap, bounded_of_fits _ _ _ _ fits, indexedStep_iter]
  simp [indexedOutput, indexedState, unpairB_pairB]
theorem indexedMap_size (emit : Bits → Bits) (payload fuel width : Bits)
    (size : ∀ i < fuel.length, (emit (pairB payload (un i))).length ≤ width.length) :
    (indexedMap emit payload fuel width).length ≤ fuel.length * width.length := by
  rw [indexedMap_exact _ _ _ _ size]
  exact indexResult_length emit payload fuel.length width.length size
end Machine

namespace DenseInput
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open EdgeMachine
def pack (graph row col out : ScratchBits) : ScratchBits := pairB graph (pairB row (pairB col out))
def graphOf (s : ScratchBits) : ScratchBits := (unpairB s).1
def rowOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).1
def colOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB (unpairB s).2).2).1
def outOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB (unpairB s).2).2).2
def nextBit (graph row col : ScratchBits) : ScratchBits :=
  sel (edgeAt (unpairB graph).2 (unpairB graph).1 row col) [false] [true]
theorem nextBit_length (graph row col : ScratchBits) : (nextBit graph row col).length = 1 := by
  unfold nextBit sel
  split <;> rfl
theorem nextBit_un (n : ℕ) (x : ScratchBits) (row col : ℕ) :
    nextBit (pairB (un n) x) (un row) (un col) = [edgeVal n x row col] := by
  rw [nextBit, unpairB_pairB, edgeAt_un]
  cases edgeVal n x row col <;> rfl
def step (s : ScratchBits) : ScratchBits :=
  let graph := graphOf s
  let row := rowOf s
  let col := colOf s
  let rest := outOf s ++ nextBit graph row col
  let newCol := true :: col
  sel (bflag (decide (newCol = (unpairB graph).1)))
    (pack graph row newCol rest) (pack graph (true :: row) [] rest)
private theorem graphCPT : PlainCPT graphOf := cpt_unpairB1
private theorem rowCPT : PlainCPT rowOf := cpt_unpairB1_1 cpt_unpairB2
private theorem colCPT : PlainCPT colOf := cpt_unpairB1_1 (cpt_unpairB2_1 cpt_unpairB2)
private theorem outCPT : PlainCPT outOf := cpt_unpairB2_1 (cpt_unpairB2_1 cpt_unpairB2)
theorem cpt_step : PlainCPT step := by
  have w := cpt_unpairB1_1 graphCPT
  have x := cpt_unpairB2_1 graphCPT
  have nextCol := cpt_cons1 true colCPT
  have chosen := cpt_sel (cpt_edgeAt x w rowCPT colCPT) (cpt_const [false]) (cpt_const [true])
  have out := cpt_app2 outCPT chosen
  have wrap := PEqualNP.Library.SearchHelpers.TwoSat.cpt_eqF nextCol w
  exact cpt_sel wrap (cpt_pairB2 graphCPT (cpt_pairB2 rowCPT (cpt_pairB2 nextCol out)))
    (cpt_pairB2 graphCPT (cpt_pairB2 (cpt_cons1 true rowCPT) (cpt_pairB2 (cpt_const []) out)))
theorem step_grow (s : ScratchBits) : (step s).length ≤ s.length + 6 := by
  have h0 := InputMachine.repack_length s
  have h1 := InputMachine.repack_length (unpairB s).2
  have h2 := InputMachine.repack_length (unpairB (unpairB s).2).2
  dsimp only [step]
  unfold sel
  split
  · simp only [pack, pairB_length, List.length_cons, List.length_append, nextBit_length,
      graphOf, rowOf, colOf, outOf] at *
    omega
  · simp only [pack, pairB_length, List.length_cons, List.length_nil, List.length_append, nextBit_length,
      graphOf, rowOf, colOf, outOf] at *
    omega
theorem step_pack (n : ℕ) (x : ScratchBits) (row col : ℕ) (out : ScratchBits) :
    let graph := pairB (un n) x
    let next := out ++ [edgeVal n x row col]
    step (pack graph (un row) (un col) out) =
      if col + 1 = n then pack graph (un (row + 1)) [] next else pack graph (un row) (un (col + 1)) next := by
  have eq : true :: un col = un n ↔ col + 1 = n := by
    rw [← un_succ]
    exact ⟨un_inj, congrArg un⟩
  dsimp only [step]
  simp only [pack, graphOf, rowOf, colOf, outOf, unpairB_pairB, nextBit_un]
  by_cases h : col + 1 = n
  · simp [h, eq.mpr h, bflag, sel, un_succ]
  · have ne : true :: un col ≠ un n := fun e => h (eq.mp e)
    simp [h, ne, bflag, sel, un_succ]
def edgesBefore (n : ℕ) (x : ScratchBits) (j : ℕ) : ScratchBits :=
  (List.range j).map (fun i => edgeVal n x (i / n) (i % n))
theorem iter_state (n : ℕ) (x : ScratchBits) (hn : 0 < n) (j : ℕ) :
    step^[j] (pack (pairB (un n) x) [] [] []) =
      pack (pairB (un n) x) (un (j / n)) (un (j % n)) (edgesBefore n x j) := by
  induction j with
  | zero => simp [edgesBefore]
  | succ j ih =>
    have repr : j + 1 = n * (j / n) + (j % n + 1) := by rw [← Nat.add_assoc, Nat.div_add_mod]
    have quo : (j + 1) / n = j / n + (j % n + 1) / n := by
      conv_lhs => rw [repr, Nat.mul_add_div hn]
    have rem : (j + 1) % n = (j % n + 1) % n := by
      conv_lhs => rw [repr, Nat.mul_add_mod]
    rw [Function.iterate_succ_apply', ih, step_pack]
    rw [quo, rem]
    have less := Nat.mod_lt j hn
    by_cases wrap : j % n + 1 = n
    · simp [wrap, Nat.div_self hn, edgesBefore, List.range_succ]
    · have stays : j % n + 1 < n := by omega
      simp [wrap, Nat.div_eq_of_lt stays, Nat.mod_eq_of_lt stays, edgesBefore, List.range_succ]
def matrix (n x : ScratchBits) : ScratchBits := outOf (step^[(mulU n n).length] (pack (pairB n x) [] [] []))
theorem cpt_matrix {n x : ScratchBits → ScratchBits} (hn : PlainCPT n) (hx : PlainCPT x) : PlainCPT (fun s => matrix (n s) (x s)) := by
  unfold matrix pack
  exact cpt_comp (cpt_iterGrow cpt_step 6 step_grow (cpt_mulU2 hn hn)
    (cpt_pairB2 (cpt_pairB2 hn hx) (cpt_const (pairB [] (pairB [] []))))) outCPT
theorem matrix_un (n : ℕ) (x : ScratchBits) (hn : 0 < n) : matrix (un n) x = edgesBefore n x (n * n) := by
  have l : (mulU (un n) (un n)).length = n * n := by simp [mulU]
  rw [matrix, l, iter_state n x hn]
  simp [outOf, pack, unpairB_pairB]
theorem matrix_lookup (n : ℕ) (x : ScratchBits) (u v : Fin n) :
    (matrix (un n) x).getD (u.val * n + v.val) false = decide (Theory.inputAdj n x u v) := by
  have hn : 0 < n := (Nat.zero_le u.val).trans_lt u.isLt
  have cap : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt u.isLt)
  rw [Nat.succ_mul] at cap
  have index : u.val * n + v.val < n * n := by have := v.isLt; omega
  have quo : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm u.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have rem : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_add_mod' u.val n v.val, Nat.mod_eq_of_lt v.isLt]
  rw [matrix_un n x hn, ← edgeVal_inputAdj]
  simp [edgesBefore, List.getD, index, quo, rem]
def convert (raw : ScratchBits) : ScratchBits :=
  let h := (unpairB raw).2
  let n := (unpairB h).1
  let x := (unpairB h).2
  sel raw [] (pairB (unpairB raw).1 (pairB n (matrix n x)))
theorem cpt_convert : PlainCPT convert := by
  have n := cpt_unpairB1_1 cpt_unpairB2
  have x := cpt_unpairB2_1 cpt_unpairB2
  exact cpt_sel cpt_id (cpt_const []) (cpt_pairB2 cpt_unpairB1 (cpt_pairB2 n (cpt_matrix n x)))
def prepare (p : ℕ × ℕ × ScratchBits) : ScratchBits := convert (InputMachine.prepared p)
theorem cpt_prepare : ComputableInPolyTime InputMachine.inputCode (fun x : ScratchBits => x) prepare :=
  InputMachine.cpt_after_prepare cpt_convert
theorem convert_graph (b n : ℕ) (x : ScratchBits) :
    convert (InputMachine.initialGraph b n x) = pairB (un b) (pairB (un n) (matrix (un n) x)) := by
  have nonempty : InputMachine.initialGraph b n x ≠ [] := by simp [InputMachine.initialGraph, pairB]
  dsimp only [convert, sel]
  rw [ite_eq_right nonempty]
  simp [InputMachine.initialGraph, unpairB_pairB]
theorem prepare_layout (b n : ℕ) (x : ScratchBits) :
    prepare (b, n, x) =
      if n ≠ 0 ∧ n ≤ x.length + 1 then pairB (un b) (pairB (un n) (edgesBefore n x (n * n))) else [] := by
  by_cases valid : n ≠ 0 ∧ n ≤ x.length + 1
  · simp [prepare, InputMachine.prepared, valid, convert_graph, matrix_un n x (Nat.pos_of_ne_zero valid.1)]
  · simp [prepare, InputMachine.prepared, valid, convert]
end DenseInput

namespace ClauseMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.Search
open Machine
def tablePayload (n grid low high : Bits) : Bits := pairB n (pairB grid (pairB low high))
def tableWidth (p : Bits) : Bits := (unpairB p).1
def tableGraph (p : Bits) : Bits := (unpairB (unpairB p).2).1
def tableLow (p : Bits) : Bits := (unpairB (unpairB (unpairB p).2).2).1
def tableHigh (p : Bits) : Bits := (unpairB (unpairB (unpairB p).2).2).2
private theorem cpt_tableWidth : Plain tableWidth := cpt_unpairB1
private theorem cpt_tableGraph : Plain tableGraph := cpt_unpairB1_1 cpt_unpairB2
private theorem cpt_tableLow : Plain tableLow := cpt_unpairB1_1 (cpt_unpairB2_1 cpt_unpairB2)
private theorem cpt_tableHigh : Plain tableHigh := cpt_unpairB2_1 (cpt_unpairB2_1 cpt_unpairB2)
def quartet (n grid low high u v : Bits) : Bits :=
  clauseCandidate false false n grid low high u v ++
  clauseCandidate false true n grid low high u v ++
  clauseCandidate true false n grid low high u v ++
  clauseCandidate true true n grid low high u v
theorem cpt_quartet {n g l h i j : Bits → Bits} (hn : Plain n) (hg : Plain g)
    (hl : Plain l) (hh : Plain h) (hi : Plain i) (hj : Plain j) :
    Plain (fun q => quartet (n q) (g q) (l q) (h q) (i q) (j q)) := by
  have one a b := cpt_clauseCandidate a b hn hg hl hh hi hj
  exact cpt_app2 (cpt_app2 (cpt_app2 (one false false) (one false true)) (one true false))
    (one true true)
def quartetCap (n : Bits) : Bits := mulU (true :: n) (un 64)
private theorem cpt_quartetCap : Plain quartetCap := cpt_mulU2 (cpt_cons1 true cpt_id) (cpt_const _)
theorem quartet_len (n grid low high u v : Bits) (hu : u.length ≤ n.length) (hv : v.length ≤ n.length) :
    (quartet n grid low high u v).length ≤ (quartetCap n).length := by
  have h0 := clauseCandidate_length false false n grid low high u v
  have h1 := clauseCandidate_length false true n grid low high u v
  have h2 := clauseCandidate_length true false n grid low high u v
  have h3 := clauseCandidate_length true true n grid low high u v
  simp only [quartet, quartetCap, mulU, un_length, List.length_append, List.length_cons]
  omega
def emitCell (s : Bits) : Bits :=
  let row := (unpairB s).1
  let p := (unpairB row).1
  quartet (tableWidth p) (tableGraph p) (tableLow p) (tableHigh p) (unpairB row).2 (unpairB s).2
theorem cpt_emitCell : Plain emitCell := by
  have p := cpt_unpairB1_1 cpt_unpairB1
  exact cpt_quartet (cpt_comp p cpt_tableWidth) (cpt_comp p cpt_tableGraph)
    (cpt_comp p cpt_tableLow) (cpt_comp p cpt_tableHigh)
    (cpt_unpairB2_1 cpt_unpairB1) cpt_unpairB2
def emitRow (s : Bits) : Bits :=
  let n := tableWidth (unpairB s).1
  indexedMap emitCell s n (quartetCap n)
theorem cpt_emitRow : Plain emitRow := by
  have n := cpt_comp cpt_unpairB1 cpt_tableWidth
  exact cpt_indexedMap cpt_emitCell cpt_id n (cpt_comp n cpt_quartetCap)
def codeGrid (p : Bits) : Bits :=
  let n := tableWidth p
  indexedMap emitRow p n (mulU n (quartetCap n))
theorem cpt_codeGrid : Plain codeGrid :=
  cpt_indexedMap cpt_emitRow cpt_id cpt_tableWidth
    (cpt_mulU2 cpt_tableWidth (cpt_comp cpt_tableWidth cpt_quartetCap))
theorem candidate_exact {n : ℕ} (x : Bits) (choices : Fin n → Theory.Shade × Theory.Shade)
    (u v : Fin n) (a b : Bool) :
    clauseCandidate a b (un n) (DenseInput.matrix (un n) x)
      (colourTable (fun w => (choices w).1)) (colourTable (fun w => (choices w).2))
      (un u.val) (un v.val) =
    if Theory.inputAdj n x u v ∧ Theory.pick (choices u) a = Theory.pick (choices v) b
      then encodeClause (Theory.block (u, v, a, b)) else [] := by
  have index : (mulU (un u.val) (un n) ++ un v.val).length = u.val * n + v.val := by
    simp [mulU]
  have masks : MaskMachine.readFlag (DenseInput.matrix (un n) x)
      (mulU (un u.val) (un n) ++ un v.val) = bflag (decide (Theory.inputAdj n x u v)) := by
    rw [MaskMachine.readFlag_eq, index, DenseInput.matrix_lookup]
  have code (w : Fin n) (q : Bool) :
      colourAt (if q then colourTable (fun a => (choices a).2) else colourTable (fun a => (choices a).1))
          (un w.val) = colourCode (Theory.pick (choices w) q) := by
    cases q <;> simp [Theory.pick, colourAt_table]
  unfold clauseCandidate
  dsimp only
  rw [masks, code, code, blockBits_exact]
  simp only [colourCode_injective.eq_iff, un_length, Theory.block]
  by_cases e : Theory.inputAdj n x u v <;>
    by_cases h : Theory.pick (choices u) a = Theory.pick (choices v) b <;> simp [e, h, bflag, sel]
def cellSpecification {n : ℕ} (x : Bits) (choices : Fin n → Theory.Shade × Theory.Shade)
    (u v : Fin n) : Bits :=
  ([false, true].flatMap (fun a => [false, true].map (fun b => (a,b)))).flatMap fun (a,b) =>
    if Theory.inputAdj n x u v ∧ Theory.pick (choices u) a = Theory.pick (choices v) b
      then encodeClause (Theory.block (u, v, a, b)) else []
theorem quartet_exact {n : ℕ} (x : Bits) (choices : Fin n → Theory.Shade × Theory.Shade) (u v : Fin n) :
    quartet (un n) (DenseInput.matrix (un n) x)
      (colourTable (fun w => (choices w).1)) (colourTable (fun w => (choices w).2))
      (un u.val) (un v.val) = cellSpecification x choices u v := by
  simp [quartet, cellSpecification, candidate_exact, List.append_assoc]
def choicePayload {n : ℕ} (x : Bits) (choices : Fin n → Theory.Shade × Theory.Shade) : Bits :=
  tablePayload (un n) (DenseInput.matrix (un n) x)
    (colourTable (fun w => (choices w).1)) (colourTable (fun w => (choices w).2))
private theorem scanWidth {n : ℕ} (x : Bits) (choices : Fin n → Theory.Shade × Theory.Shade) :
    tableWidth (choicePayload x choices) = un n := by simp [tableWidth, choicePayload, tablePayload, unpairB_pairB]
private theorem emitCell_parts {n : ℕ} (x : Bits) (choices : Fin n → Theory.Shade × Theory.Shade)
    (i j : ℕ) :
    emitCell (pairB (pairB (choicePayload x choices) (un i)) (un j)) =
      quartet (un n) (DenseInput.matrix (un n) x)
        (colourTable (fun w => (choices w).1)) (colourTable (fun w => (choices w).2)) (un i) (un j) := by
  simp [emitCell, choicePayload, tablePayload, tableWidth, tableGraph, tableLow, tableHigh, unpairB_pairB]
private theorem cell_size {n : ℕ} (x : Bits) (choices : Fin n → Theory.Shade × Theory.Shade) (u : Fin n) :
    ∀ j < (un n).length,
      (emitCell (pairB (pairB (choicePayload x choices) (un u.val)) (un j))).length ≤
        (quartetCap (un n)).length := by
  intro j hj
  rw [emitCell_parts]
  apply quartet_len
  · simpa using u.isLt.le
  · simpa using hj.le
private theorem finRange_flatMap {A : Type} {n : ℕ} (f : ℕ → List A) (g : Fin n → List A)
    (agree : ∀ i, f i.val = g i) :
    (List.range n).flatMap f = (List.finRange n).flatMap g := by
  have positions : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [← positions, List.flatMap_map]
  exact List.flatMap_congr (fun i _ => agree i)
private theorem emitRow_exact {n : ℕ} (x : Bits) (choices : Fin n → Theory.Shade × Theory.Shade) (u : Fin n) :
    emitRow (pairB (choicePayload x choices) (un u.val)) =
      (List.finRange n).flatMap (cellSpecification x choices u) := by
  simp only [emitRow, unpairB_pairB, scanWidth]
  rw [indexedMap_exact _ _ _ _ (cell_size x choices u)]
  simp only [indexResult, un_length]
  apply finRange_flatMap
  intro v
  rw [emitCell_parts, quartet_exact]
private theorem emitRow_size {n : ℕ} (x : Bits) (choices : Fin n → Theory.Shade × Theory.Shade) :
    ∀ i < (un n).length, (emitRow (pairB (choicePayload x choices) (un i))).length ≤
      (mulU (un n) (quartetCap (un n))).length := by
  intro i hi
  let u : Fin n := ⟨i, by simpa using hi⟩
  simp only [emitRow, unpairB_pairB, scanWidth, mulU, un_length]
  simpa only [un_length, u] using indexedMap_size _ _ _ _ (cell_size x choices u)
private theorem encode_filtered {A : Type} (L : List A) (ok : A → Bool) (f : A → Clause) :
    encodeCNF ((L.filter ok).map f) = L.flatMap (fun a => if ok a then encodeClause (f a) else []) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases h : ok a <;> simp [List.filter_cons, h, encodeCNF] at ih ⊢ <;> rw [ih]
set_option maxHeartbeats 1200000 in
theorem codeGrid_exact {n : ℕ} (x : Bits) (choices : Fin n → Theory.Shade × Theory.Shade) :
    codeGrid (choicePayload x choices) = encodeCNF (Theory.clauses (Theory.inputAdj n x) choices) := by
  simp only [codeGrid, scanWidth, indexedMap_exact _ _ _ _ (emitRow_size x choices)]
  simp only [indexResult, un_length]
  calc
    _ = (List.finRange n).flatMap (fun u => (List.finRange n).flatMap
        (cellSpecification x choices u)) :=
      finRange_flatMap (fun i => emitRow (pairB (choicePayload x choices) (un i)))
        (fun u => (List.finRange n).flatMap (cellSpecification x choices u)) (emitRow_exact x choices)
    _ = _ := by
      unfold Theory.clauses Theory.choicePairs
      rw [encode_filtered]
      simp only [List.flatMap_assoc, List.flatMap_map, decide_eq_true_eq]
      apply List.flatMap_congr
      intro u _
      apply List.flatMap_congr
      intro v _
      simp only [cellSpecification, List.flatMap_assoc, List.flatMap_map]
end ClauseMachine

namespace MaskMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
def bitLut (f : Bool → Bool → Bool) (x y : ScratchBits) : ScratchBits :=
  sel x (sel y [f false false] [f false true]) (sel y [f true false] [f true true])
theorem bitLut_exact (f : Bool → Bool → Bool) (x y : Bool) : bitLut f (bflag x) (bflag y) = [f x y] := by
  cases x <;> cases y <;> rfl
theorem bitLut_length (f : Bool → Bool → Bool) (x y : ScratchBits) : (bitLut f x y).length = 1 := by
  cases x <;> cases y <;> rfl
theorem cpt_bitLut (f : Bool → Bool → Bool) {x y : ScratchBits → ScratchBits} (hx : PlainCPT x) (hy : PlainCPT y) :
    PlainCPT (fun b => bitLut f (x b) (y b)) :=
  cpt_sel hx (cpt_sel hy (cpt_const [f false false]) (cpt_const [f false true]))
    (cpt_sel hy (cpt_const [f true false]) (cpt_const [f true true]))
def zipState (a b acc : ScratchBits) : ScratchBits := pairB a (pairB b acc)
def zipFirst (s : ScratchBits) : ScratchBits := (unpairB s).1
def zipSecond (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).1
def zipOut (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).2
def zipStep (f : Bool → Bool → Bool) (s : ScratchBits) : ScratchBits :=
  let a := zipFirst s
  let b := zipSecond s
  sel a s (sel b s (zipState a.tail b.tail
    (zipOut s ++ bitLut f (EdgeMachine.firstFlag a) (EdgeMachine.firstFlag b))))
private theorem cpt_zipOut : PlainCPT zipOut := cpt_unpairB2_1 cpt_unpairB2
theorem cpt_zipStep (f : Bool → Bool → Bool) : PlainCPT (zipStep f) := by
  have a : PlainCPT zipFirst := cpt_unpairB1
  have b : PlainCPT zipSecond := cpt_unpairB1_1 cpt_unpairB2
  have ab := cpt_bitLut f (cpt_comp a EdgeMachine.cpt_firstFlag) (cpt_comp b EdgeMachine.cpt_firstFlag)
  exact cpt_sel a cpt_id (cpt_sel b cpt_id (cpt_pairB2 (cpt_tail1 a)
    (cpt_pairB2 (cpt_tail1 b) (cpt_app2 cpt_zipOut ab))))
theorem zipStep_grow (f : Bool → Bool → Bool) (s : ScratchBits) : (zipStep f s).length ≤ s.length + 3 := by
  have h0 := InputMachine.repack_length s
  have h1 := InputMachine.repack_length (unpairB s).2
  dsimp only [zipStep, sel]
  split
  · omega
  · split
    · omega
    · simp only [zipState, zipFirst, zipSecond, zipOut, pairB_length, List.length_append, bitLut_length,
        List.length_tail] at *
      omega
theorem zipStep_cons (f : Bool → Bool → Bool) (a b : Bool) (x y acc : ScratchBits) :
    zipStep f (zipState (a :: x) (b :: y) acc) = zipState x y (acc ++ [f a b]) := by
  simp [zipStep, zipState, zipFirst, zipSecond, zipOut, unpairB_pairB, EdgeMachine.firstFlag_eq, bitLut_exact]
theorem zipStep_right_empty (f : Bool → Bool → Bool) (x acc : ScratchBits) :
    zipStep f (zipState x [] acc) = zipState x [] acc := by
  cases x <;> simp [zipStep, zipState, zipFirst, zipSecond, unpairB_pairB]
theorem zip_iter_exact (f : Bool → Bool → Bool) (a b acc : ScratchBits) :
    zipOut ((zipStep f)^[a.length] (zipState a b acc)) = acc ++ List.zipWith f a b := by
  induction a generalizing b acc with
  | nil => simp [zipOut, zipState, unpairB_pairB]
  | cons x l ih =>
    cases b with
    | nil =>
      rw [Function.iterate_fixed (zipStep_right_empty f (x :: l) acc)]
      simp [zipOut, zipState, unpairB_pairB]
    | cons y r =>
      rw [List.length_cons, Function.iterate_succ_apply, zipStep_cons, ih]
      simp [List.zipWith, List.append_assoc]
theorem cpt_zipWith (f : Bool → Bool → Bool) {a b : ScratchBits → ScratchBits} (ha : PlainCPT a) (hb : PlainCPT b) :
    PlainCPT (fun x => List.zipWith f (a x) (b x)) := by
  have init := cpt_pairB2 ha (cpt_pairB2 hb (cpt_const []))
  have call := cpt_comp (cpt_iterGrow (cpt_zipStep f) 3 (zipStep_grow f) ha init) cpt_zipOut
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG call
    (fun x => by simpa only [zipState, List.nil_append] using zip_iter_exact f (a x) (b x) [])
def rowAt (grid width row : ScratchBits) : ScratchBits := (grid.drop (mulU row width).length).take width.length
theorem cpt_rowAt {grid width row : ScratchBits → ScratchBits} (hg : PlainCPT grid) (hw : PlainCPT width) (hr : PlainCPT row) :
    PlainCPT (fun x => rowAt (grid x) (width x) (row x)) :=
  cpt_take (EdgeMachine.cpt_drop hg (cpt_mulU2 hr hw)) hw
theorem rowAt_length (n : ℕ) (x : ScratchBits) (u : Fin n) :
    (rowAt (DenseInput.matrix (un n) x) (un n) (un u.val)).length = n := by
  have hn : 0 < n := (Nat.zero_le u.val).trans_lt u.isLt
  have cap : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt u.isLt)
  rw [Nat.succ_mul] at cap
  rw [DenseInput.matrix_un n x hn]
  simp [rowAt, mulU, DenseInput.edgesBefore, Nat.min_eq_left (show n ≤ n * n - u.val * n by omega)]
theorem rowAt_lookup (n : ℕ) (x : ScratchBits) (u v : Fin n) :
    (rowAt (DenseInput.matrix (un n) x) (un n) (un u.val)).getD v.val false =
      decide (Theory.inputAdj n x u v) := by
  unfold rowAt
  simp only [mulU, un_length, List.getD, List.getElem?_take_of_lt v.isLt, List.getElem?_drop]
  exact DenseInput.matrix_lookup n x u v
end MaskMachine

namespace DomainMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.Library.SearchHelpers.TwoSat (cpt_eqF)
open MaskMachine ClauseMachine
def absent : ScratchBits := [false, false]
def code (shade : Option Theory.Shade) : ScratchBits := shade.elim absent colourCode
def prefixTable {n : ℕ} (p : Theory.Prefix n) : ScratchBits := (List.finRange n).flatMap (fun v => code (p v))
def shadeD (shade : Theory.Shade) : Option Bool → Bool → Option Bool × Option Bool
  | none, b => (some b, none)
  | some a, b => (none, some (decide ([a, b] = colourCode shade)))
def shadeMask (shade : Theory.Shade) (fixed : ScratchBits) : ScratchBits := fstRun (shadeD shade) (fun _ => none) none fixed
theorem cpt_shadeMask (shade : Theory.Shade) : PlainCPT (shadeMask shade) :=
  fst_polyTime _ _ _ (shadeD shade) (fun _ => none) none (fun _ => rfl)
def allowedFlag (shade : Theory.Shade) (width grid fixed index : ScratchBits) : ScratchBits :=
  let home := colourAt fixed index
  let rightHome := sel (bflag (decide (home = absent))) (bflag (decide (home = colourCode shade))) [true]
  let conflicts := countTrue (List.zipWith (· && ·) (rowAt grid width index) (shadeMask shade fixed))
  sel rightHome [] (sel conflicts [true] [])
theorem cpt_allowedFlag (shade : Theory.Shade) {w g f i : ScratchBits → ScratchBits}
    (hw : PlainCPT w) (hg : PlainCPT g) (hf : PlainCPT f) (hi : PlainCPT i) :
    PlainCPT (fun s => allowedFlag shade (w s) (g s) (f s) (i s)) := by
  have home := cpt_colourAt hf hi
  have h0 := cpt_eqF home (cpt_const absent)
  have hs := cpt_eqF home (cpt_const (colourCode shade))
  have localOK := cpt_sel h0 hs (cpt_const [true])
  have conflict := cpt_comp (cpt_zipWith (· && ·) (cpt_rowAt hg hw hi)
    (cpt_comp hf (cpt_shadeMask shade))) cpt_countTrue
  exact cpt_sel localOK (cpt_const []) (cpt_sel conflict (cpt_const [true]) (cpt_const []))
def chooseThree : Bool → Bool → Bool → Option (Theory.Shade × Theory.Shade)
  | true, false, false => some (0, 0)
  | false, true, false => some (1, 1)
  | false, false, true => some (2, 2)
  | true, true, false => some (0, 1)
  | true, false, true => some (0, 2)
  | false, true, true => some (1, 2)
  | _, _, _ => none
def encodePairChoice (p : Option (Theory.Shade × Theory.Shade)) : ScratchBits :=
  p.elim [] (fun (a, b) => colourCode a ++ colourCode b)
def chooseFrom (a b c : ScratchBits) : ScratchBits :=
  sel a (sel b (sel c (encodePairChoice (chooseThree false false false))
    (encodePairChoice (chooseThree false false true)))
    (sel c (encodePairChoice (chooseThree false true false)) (encodePairChoice (chooseThree false true true))))
  (sel b (sel c (encodePairChoice (chooseThree true false false)) (encodePairChoice (chooseThree true false true)))
    (sel c (encodePairChoice (chooseThree true true false)) (encodePairChoice (chooseThree true true true))))
theorem chooseFrom_exact (a b c : Bool) :
    chooseFrom (bflag a) (bflag b) (bflag c) = encodePairChoice (chooseThree a b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem chooseFrom_length (a b c : ScratchBits) : (chooseFrom a b c).length ≤ 4 := by
  cases a <;> cases b <;> cases c <;> simp [chooseFrom, encodePairChoice, chooseThree, colourCode, sel]
theorem cpt_chooseFrom {a b c : ScratchBits → ScratchBits} (ha : PlainCPT a) (hb : PlainCPT b) (hc : PlainCPT c) :
    PlainCPT (fun s => chooseFrom (a s) (b s) (c s)) := by
  have leaf (a' b' : Bool) := cpt_sel hc (cpt_const (encodePairChoice (chooseThree a' b' false)))
    (cpt_const (encodePairChoice (chooseThree a' b' true)))
  exact cpt_sel ha (cpt_sel hb (leaf false false) (leaf false true))
    (cpt_sel hb (leaf true false) (leaf true true))
def localChoices (w g f i : ScratchBits) : ScratchBits :=
  chooseFrom (allowedFlag 0 w g f i) (allowedFlag 1 w g f i) (allowedFlag 2 w g f i)
theorem localChoices_length (w g f i : ScratchBits) : (localChoices w g f i).length ≤ 4 :=
  chooseFrom_length _ _ _
theorem cpt_localChoices {w g f i : ScratchBits → ScratchBits} (hw : PlainCPT w) (hg : PlainCPT g) (hf : PlainCPT f) (hi : PlainCPT i) :
    PlainCPT (fun s => localChoices (w s) (g s) (f s) (i s)) :=
  cpt_chooseFrom (cpt_allowedFlag 0 hw hg hf hi) (cpt_allowedFlag 1 hw hg hf hi)
    (cpt_allowedFlag 2 hw hg hf hi)
def appendChoices (old current : ScratchBits) : ScratchBits :=
  sel old [] (sel current [] (pairB ((unpairB old).1 ++ current.take 2) ((unpairB old).2 ++ current.drop 2)))
theorem cpt_appendChoices {a b : ScratchBits → ScratchBits} (ha : PlainCPT a) (hb : PlainCPT b) : PlainCPT (fun s => appendChoices (a s) (b s)) := by
  have two := cpt_const [true, true]
  have left := cpt_app2 (cpt_unpairB1_1 ha) (cpt_take hb two)
  have right := cpt_app2 (cpt_unpairB2_1 ha) (EdgeMachine.cpt_drop hb two)
  exact cpt_sel ha (cpt_const []) (cpt_sel hb (cpt_const []) (cpt_pairB2 left right))
theorem appendChoices_growth (a b : ScratchBits) (len : b.length ≤ 4) : (appendChoices a b).length ≤ a.length + 7 := by
  have repack := InputMachine.repack_length a
  rw [pairB_length] at repack
  have take : (b.take 2).length ≤ 2 := List.length_take_le _ _
  have drop : (b.drop 2).length ≤ 2 := by simp; omega
  unfold appendChoices sel
  split
  · simp
  · split
    · simp
    · rw [pairB_length, List.length_append, List.length_append]
      omega
def environment (w g f : ScratchBits) : ScratchBits := pairB w (pairB g f)
def state (e i out : ScratchBits) : ScratchBits := pairB e (pairB i out)
def envOf (s : ScratchBits) : ScratchBits := (unpairB s).1
def indexOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).1
def resultOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).2
def widthOf (s : ScratchBits) : ScratchBits := (unpairB (envOf s)).1
def gridOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB (envOf s)).2).1
def fixedOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB (envOf s)).2).2
def advance (s : ScratchBits) : ScratchBits :=
  state (envOf s) (true :: indexOf s)
    (appendChoices (resultOf s) (localChoices (widthOf s) (gridOf s) (fixedOf s) (indexOf s)))
private theorem cpt_result : PlainCPT resultOf := cpt_unpairB2_1 cpt_unpairB2
theorem cpt_advance : PlainCPT advance := by
  have env : PlainCPT envOf := cpt_unpairB1
  have index : PlainCPT indexOf := cpt_unpairB1_1 cpt_unpairB2
  have w : PlainCPT widthOf := cpt_unpairB1_1 env
  have rest := cpt_unpairB2_1 env
  have g : PlainCPT gridOf := cpt_unpairB1_1 rest
  have f : PlainCPT fixedOf := cpt_unpairB2_1 rest
  exact cpt_pairB2 env (cpt_pairB2 (cpt_cons1 true index)
    (cpt_appendChoices cpt_result (cpt_localChoices w g f index)))
theorem advance_growth (s : ScratchBits) : (advance s).length ≤ s.length + 11 := by
  have ht := InputMachine.repack_length s
  have hi := InputMachine.repack_length (unpairB s).2
  rw [pairB_length] at ht hi
  have h := appendChoices_growth (resultOf s) _ (localChoices_length (widthOf s) (gridOf s) (fixedOf s) (indexOf s))
  simp only [advance, state, pairB_length, List.length_cons, envOf, indexOf, resultOf] at *
  omega
def domains (width grid fixed : ScratchBits) : ScratchBits :=
  resultOf (advance^[width.length] (state (environment width grid fixed) [] (pairB [] [])))
theorem cpt_domains {w g f : ScratchBits → ScratchBits} (hw : PlainCPT w) (hg : PlainCPT g) (hf : PlainCPT f) :
    PlainCPT (fun s => domains (w s) (g s) (f s)) := by
  have init := cpt_pairB2 (cpt_pairB2 hw (cpt_pairB2 hg hf)) (cpt_const (pairB [] (pairB [] [])))
  exact cpt_comp (g := resultOf) (cpt_iterGrow cpt_advance 11 advance_growth hw init) cpt_result
end DomainMachine

namespace AnchorMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open MaskMachine
def pack (graph anchors uncovered : ScratchBits) : ScratchBits := pairB graph (pairB anchors uncovered)
def graphOf (s : ScratchBits) : ScratchBits := (unpairB s).1
def anchorsOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).1
def uncoveredOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).2
def widthOf (s : ScratchBits) : ScratchBits := (unpairB (graphOf s)).1
def denseOf (s : ScratchBits) : ScratchBits := (unpairB (graphOf s)).2
private theorem cpt_graph : PlainCPT graphOf := cpt_unpairB1
private theorem cpt_anchors : PlainCPT anchorsOf := cpt_unpairB1_1 cpt_unpairB2
private theorem cpt_uncovered : PlainCPT uncoveredOf := cpt_unpairB2_1 cpt_unpairB2
private theorem cpt_width : PlainCPT widthOf := cpt_unpairB1_1 cpt_graph
private theorem cpt_dense : PlainCPT denseOf := cpt_unpairB2_1 cpt_graph
def row (s index : ScratchBits) : ScratchBits := rowAt (denseOf s) (widthOf s) index
theorem cpt_row {s i : ScratchBits → ScratchBits} (hs : PlainCPT s) (hi : PlainCPT i) : PlainCPT (fun y => row (s y) (i y)) :=
  cpt_rowAt (cpt_comp hs cpt_dense) (cpt_comp hs cpt_width) hi
def score (s index : ScratchBits) : ScratchBits := countTrue (List.zipWith (· && ·) (uncoveredOf s) (row s index))
theorem cpt_score {s i : ScratchBits → ScratchBits} (hs : PlainCPT s) (hi : PlainCPT i) : PlainCPT (fun y => score (s y) (i y)) :=
  cpt_comp (cpt_zipWith (· && ·) (cpt_comp hs cpt_uncovered) (cpt_row hs hi)) cpt_countTrue
def rankState (s trial best : ScratchBits) : ScratchBits := pairB s (pairB trial best)
def rankEnv (y : ScratchBits) : ScratchBits := (unpairB y).1
def rankTrial (y : ScratchBits) : ScratchBits := (unpairB (unpairB y).2).1
def rankBest (y : ScratchBits) : ScratchBits := (unpairB (unpairB y).2).2
def rankStep (y : ScratchBits) : ScratchBits :=
  let s := rankEnv y
  let i := rankTrial y
  let best := rankBest y
  let better := (score s i).drop (score s best).length
  rankState s (true :: i) (sel better best i)
private theorem cpt_rankBest : PlainCPT rankBest := cpt_unpairB2_1 cpt_unpairB2
theorem cpt_rankStep : PlainCPT rankStep := by
  have env : PlainCPT rankEnv := cpt_unpairB1
  have i : PlainCPT rankTrial := cpt_unpairB1_1 cpt_unpairB2
  have better := EdgeMachine.cpt_drop (cpt_score env i) (cpt_score env cpt_rankBest)
  exact cpt_pairB2 env (cpt_pairB2 (cpt_cons1 true i) (cpt_sel better cpt_rankBest i))
def rankCap (s : ScratchBits) : ScratchBits := s ++ s ++ widthOf s ++ widthOf s ++ widthOf s ++ [true, true]
theorem cpt_rankCap : PlainCPT rankCap :=
  cpt_app2 (cpt_app2 (cpt_app2 (cpt_app2 (cpt_app2 cpt_id cpt_id) cpt_width) cpt_width) cpt_width)
    (cpt_const [true, true])
def bestIndex (s : ScratchBits) : ScratchBits :=
  rankBest (Machine.bounded rankStep (rankCap s) (rankState s [] []) (widthOf s))
set_option maxHeartbeats 1500000 in
theorem cpt_bestIndex : PlainCPT bestIndex := by
  unfold bestIndex rankState
  have init : PlainCPT (fun s => pairB s (pairB [] [])) :=
    cpt_pairB2 cpt_id (cpt_const (pairB [] []))
  have ranked := Machine.cpt_bounded cpt_rankStep cpt_rankCap init cpt_width
  exact cpt_comp (g := rankBest) ranked cpt_rankBest
def removeCovered (s a : ScratchBits) : ScratchBits :=
  writeFlag (List.zipWith (fun keep edge => keep && !edge) (uncoveredOf s) (row s a)) a []
theorem cpt_removeCovered {s a : ScratchBits → ScratchBits} (hs : PlainCPT s) (ha : PlainCPT a) :
    PlainCPT (fun y => removeCovered (s y) (a y)) :=
  cpt_writeFlag (cpt_zipWith (fun keep edge => keep && !edge)
    (cpt_comp hs cpt_uncovered) (cpt_row hs ha)) ha (cpt_const [])
def anchorStep (s : ScratchBits) : ScratchBits :=
  let a := bestIndex s
  pack (graphOf s) (writeFlag (anchorsOf s) a [true]) (removeCovered s a)
theorem cpt_anchorStep : PlainCPT anchorStep :=
  cpt_pairB2 cpt_graph (cpt_pairB2 (cpt_writeFlag cpt_anchors cpt_bestIndex (cpt_const [true]))
    (cpt_removeCovered cpt_id cpt_bestIndex))
theorem anchorStep_grow (s : ScratchBits) : (anchorStep s).length ≤ s.length + 2 := by
  have outer := InputMachine.repack_length s
  have inner := InputMachine.repack_length (unpairB s).2
  rw [pairB_length] at outer inner
  have unlen : (removeCovered s (bestIndex s)).length ≤ (uncoveredOf s).length := by
    simp [removeCovered, writeFlag_length]
  dsimp only [anchorStep, pack]
  simp only [pairB_length, writeFlag_length, graphOf, anchorsOf, uncoveredOf] at *
  omega
private theorem cpt_lgStep : PlainCPT lgStep :=
  cpt_sel cpt_unpairB2 cpt_id
    (cpt_pairB2 (cpt_cons1 true cpt_unpairB1) (cpt_comp cpt_unpairB2 EdgeMachine.cpt_half))
private theorem lgStep_grow (s : ScratchBits) : (lgStep s).length ≤ s.length + 3 := by
  have cap := InputMachine.repack_length s
  rw [pairB_length] at cap
  unfold lgStep sel
  split
  · omega
  · rw [pairB_length, half_eq, un_length, List.length_cons]
    omega
theorem cpt_lgU {f : ScratchBits → ScratchBits} (hf : PlainCPT f) : PlainCPT (fun s => lgU (f s)) :=
  cpt_unpairB1_1 (cpt_iterGrow cpt_lgStep 3 lgStep_grow hf (cpt_pairB2 (cpt_const []) hf))
def rounds (w : ScratchBits) : ScratchBits := lgU w ++ lgU w
theorem cpt_rounds {w : ScratchBits → ScratchBits} (hw : PlainCPT w) : PlainCPT (fun s => rounds (w s)) :=
  cpt_app2 (cpt_lgU hw) (cpt_lgU hw)
theorem rounds_un (n : ℕ) (positive : 0 < n) : (rounds (un n)).length = 2 * (n.log2 + 1) := by
  have bound : Nat.size n = n.log2 + 1 := by
    apply Nat.le_antisymm
    · rw [Nat.size_le]
      exact (Nat.log2_lt (Nat.ne_of_gt positive)).mp (Nat.lt_succ_self _)
    · rw [Nat.succ_le_iff, Nat.lt_size]
      exact (Nat.le_log2 (Nat.ne_of_gt positive)).mp (Nat.le_refl _)
  simp [rounds, lgU_un, bound, two_mul]
def initial (graph : ScratchBits) : ScratchBits :=
  let width := (unpairB graph).1
  pack graph (blank width) width
theorem cpt_initial : PlainCPT initial :=
  cpt_pairB2 cpt_id (cpt_pairB2 (cpt_comp cpt_unpairB1 cpt_blank) cpt_unpairB1)
def run (graph : ScratchBits) : ScratchBits := anchorStep^[(rounds (unpairB graph).1).length] (initial graph)
theorem cpt_run : PlainCPT run := cpt_iterGrow cpt_anchorStep 2 anchorStep_grow (cpt_rounds cpt_unpairB1) cpt_initial
def runPacked (s : ScratchBits) : ScratchBits := sel s [] (pairB (unpairB s).1 (run (unpairB s).2))
theorem cpt_runPacked : PlainCPT runPacked :=
  cpt_sel cpt_id (cpt_const []) (cpt_pairB2 cpt_unpairB1 (cpt_comp cpt_unpairB2 cpt_run))
def fromInput (p : ℕ × ℕ × ScratchBits) : ScratchBits := runPacked (DenseInput.prepare p)
theorem cpt_fromInput : ComputableInPolyTime InputMachine.inputCode (fun x : ScratchBits => x) fromInput := by
  unfold fromInput
  exact cpt_comp DenseInput.cpt_prepare cpt_runPacked
end AnchorMachine

namespace AnchorMachine
open PEqualNP.Library.Universal MaskMachine
def ranking (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Theory.improve w (ranking w j) j
theorem ranking_le (w : ℕ → ℕ) (j : ℕ) : ranking w j ≤ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold ranking Theory.improve
    split <;> omega
theorem ranking_range (w : ℕ → ℕ) (j : ℕ) : ranking w j = (List.range j).foldl (Theory.improve w) 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [ranking, List.range_succ, ih]
def weight (s : ScratchBits) (i : ℕ) : ℕ := (score s (un i)).length
theorem rankStep_encoded (s : ScratchBits) (i b : ℕ) :
    rankStep (rankState s (un i) (un b)) = rankState s (un (i + 1)) (un (Theory.improve (weight s) b i)) := by
  dsimp only [rankStep, rankEnv, rankTrial, rankBest, rankState]
  simp only [unpairB_pairB]
  by_cases h : weight s b < weight s i
  · have present : (score s (un i)).drop (score s (un b)).length ≠ [] := by
      simpa [List.drop_eq_nil_iff, weight] using Nat.not_le_of_gt h
    simp [h, Theory.improve, sel, present, un_succ]
  · have empty : (score s (un i)).drop (score s (un b)).length = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_not_gt h)
    simp [h, Theory.improve, empty, un_succ]
theorem rank_iter (s : ScratchBits) (j : ℕ) :
    rankStep^[j] (rankState s [] []) = rankState s (un j) (un (ranking (weight s) j)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, rankStep_encoded, ranking]
theorem bestIndex_rank (s : ScratchBits) : bestIndex s = un (ranking (weight s) (widthOf s).length) := by
  have valid (j : ℕ) (_ : 0 < j) (hj : j ≤ (widthOf s).length) :
      (rankStep^[j] (rankState s [] [])).length ≤ (rankCap s).length := by
    rw [rank_iter]
    simp only [rankState, rankCap, pairB_length, List.length_append, un_length, List.length_cons, List.length_nil]
    have le := ranking_le (weight s) j
    omega
  unfold bestIndex
  rw [Machine.bounded_of_fits _ _ _ _ valid, rank_iter]
  simp [rankBest, rankState, unpairB_pairB]
def maskOf {n : ℕ} (U : Finset (Fin n)) : ScratchBits := (List.finRange n).map (fun v => decide (v ∈ U))
@[simp] theorem maskOf_length {n : ℕ} (U : Finset (Fin n)) : (maskOf U).length = n := by simp [maskOf]

theorem maskOf_read {n : ℕ} (U : Finset (Fin n)) (v : Fin n) :
    (maskOf U).getD v.val false = decide (v ∈ U) := by
  simp [maskOf, List.getD, v.isLt]
theorem maskOf_count {n : ℕ} (U : Finset (Fin n)) : countTrue (maskOf U) = un U.card := by
  have len : (countTrue (maskOf U)).length = U.card := by
    unfold countTrue maskOf
    rw [List.filter_map, List.length_map]
    change ((List.finRange n).filter (fun v => decide (v ∈ U))).length = U.card
    have distinct : ((List.finRange n).filter (fun v => decide (v ∈ U))).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup distinct]
    congr 1
    ext v
    simp
  rw [countTrue_un] at len ⊢
  simp only [un_length] at len
  rw [len]
theorem extMask {n : ℕ} {a b : ScratchBits} (ha : a.length = n) (hb : b.length = n)
    (h : ∀ v : Fin n, a.getD v.val false = b.getD v.val false) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro i li ri
  have hi : i < n := by omega
  simpa only [List.getD, List.getElem?_eq_getElem li, List.getElem?_eq_getElem ri, Option.getD_some] using h ⟨i, hi⟩
theorem zipRead (f : Bool → Bool → Bool) (bitsA bitsB : ScratchBits) (i : ℕ)
    (ha : i < bitsA.length) (hb : i < bitsB.length) :
    (List.zipWith f bitsA bitsB).getD i false = f (bitsA.getD i false) (bitsB.getD i false) := by
  simp [List.getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
theorem symmetric_input (n : ℕ) (x : ScratchBits) (u v : Fin n) : Theory.inputAdj n x u v ↔ Theory.inputAdj n x v u := by
  simp [Theory.inputAdj, min_comm, max_comm, ne_comm]
def packedTheory {n : ℕ} (x : ScratchBits) (S : Finset (Fin n) × Finset (Fin n)) : ScratchBits :=
  pack (pairB (un n) (DenseInput.matrix (un n) x)) (maskOf S.1) (maskOf S.2)
theorem row_packed {n : ℕ} (x : ScratchBits) (S : Finset (Fin n) × Finset (Fin n)) (a : Fin n) :
    row (packedTheory x S) (un a.val) = rowAt (DenseInput.matrix (un n) x) (un n) (un a.val) := by
  simp [row, packedTheory, widthOf, denseOf, graphOf, pack, unpairB_pairB]
theorem maskRow {n : ℕ} (x : ScratchBits) (U : Finset (Fin n)) (a : Fin n) (keep : Bool → Bool) :
    List.zipWith (fun old edge => old && keep edge) (maskOf U)
      (rowAt (DenseInput.matrix (un n) x) (un n) (un a.val)) =
    maskOf (U.filter (fun v => keep (decide (Theory.inputAdj n x v a)) = true)) := by
  apply extMask (n := n)
  · simp [List.length_zipWith, rowAt_length]
  · simp
  · intro v
    have ha : v.val < (maskOf U).length := by simp
    have hb : v.val < (rowAt (DenseInput.matrix (un n) x) (un n) (un a.val)).length := by
      simpa only [rowAt_length] using v.isLt
    rw [zipRead _ _ _ _ ha hb, maskOf_read, rowAt_lookup, maskOf_read]
    have eq : decide (Theory.inputAdj n x a v) = decide (Theory.inputAdj n x v a) := by
      by_cases ha : Theory.inputAdj n x a v
      · simp [ha, (symmetric_input n x a v).mp ha]
      · have hb : ¬ Theory.inputAdj n x v a := fun h => ha ((symmetric_input n x a v).mpr h)
        simp [ha, hb]
    rw [eq]
    simp [Finset.mem_filter]
theorem score_theory {n : ℕ} (x : ScratchBits) (S : Finset (Fin n) × Finset (Fin n)) (a : Fin n) :
    score (packedTheory x S) (un a.val) = un (Theory.cover (Theory.inputAdj n x) S.2 a) := by
  unfold score
  rw [row_packed]
  have unCov : uncoveredOf (packedTheory x S) = maskOf S.2 := by
    simp [uncoveredOf, packedTheory, pack, unpairB_pairB]
  rw [unCov]
  have eq := maskRow x S.2 a id
  simp only [id_eq, decide_eq_true_eq] at eq
  rw [eq, maskOf_count]
  rfl
private theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp
theorem bestIndex_theory {n : ℕ} [NeZero n] (x : ScratchBits) (S : Finset (Fin n) × Finset (Fin n)) :
    bestIndex (packedTheory x S) = un (Theory.bestAnchor (Theory.inputAdj n x) S.2).val := by
  have width : (widthOf (packedTheory x S)).length = n := by
    simp [widthOf, packedTheory, graphOf, pack, unpairB_pairB]
  rw [bestIndex_rank, width, ranking_range, ← finRange_values]
  unfold Theory.bestAnchor
  congr 1
  have hom := List.foldl_map_hom (g := @Fin.val n)
    (f := Theory.improve (Theory.cover (Theory.inputAdj n x) S.2))
    (f' := Theory.improve (weight (packedTheory x S))) (a := (0 : Fin n)) (l := List.finRange n) (by
      intro a b
      unfold Theory.improve weight
      simp only [score_theory, un_length]
      split <;> rfl)
  simpa using hom
theorem mask_write {n : ℕ} (U : Finset (Fin n)) (a : Fin n) (truth : Bool) :
    writeFlag (maskOf U) (un a.val) (bflag truth) = maskOf (if truth then insert a U else U.erase a) := by
  apply extMask (n := n)
  · simp [writeFlag_length]
  · simp
  · intro v
    rw [maskOf_read, writeFlag_eq, un_length]
    by_cases same : v = a
    · subst v
      cases truth <;> simp [bflag, List.getD]
    · have different : a.val ≠ v.val := fun eq => same (Fin.ext eq.symm)
      rw [show ((maskOf U).set a.val (!((bflag truth).isEmpty))).getD v.val false = (maskOf U).getD v.val false by
        simp only [List.getD, List.getElem?_set_ne different]]
      rw [maskOf_read]
      cases truth <;> simp [same]
theorem anchorStep_theory {n : ℕ} [NeZero n] (x : ScratchBits)
    (S : Finset (Fin n) × Finset (Fin n)) :
    let a := Theory.bestAnchor (Theory.inputAdj n x) S.2
    anchorStep (packedTheory x S) = packedTheory x
      (insert a S.1, (S.2.filter (fun v => ¬ Theory.inputAdj n x v a)).erase a) := by
  let a := Theory.bestAnchor (Theory.inputAdj n x) S.2
  have hA : anchorsOf (packedTheory x S) = maskOf S.1 := by simp [anchorsOf, packedTheory, pack, unpairB_pairB]
  have hU : uncoveredOf (packedTheory x S) = maskOf S.2 := by simp [uncoveredOf, packedTheory, pack, unpairB_pairB]
  have hg : graphOf (packedTheory x S) = pairB (un n) (DenseInput.matrix (un n) x) := by
    simp [graphOf, packedTheory, pack, unpairB_pairB]
  have hRow := maskRow x S.2 a Bool.not
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hRow
  dsimp only [anchorStep]
  rw [bestIndex_theory, hA, hg]
  change pack _ (writeFlag (maskOf S.1) (un a.val) [true]) (removeCovered (packedTheory x S) (un a.val)) = _
  unfold removeCovered
  rw [hU, row_packed, hRow]
  rw [show [true] = bflag true from rfl, show [] = bflag false from rfl, mask_write, mask_write]
  rfl
theorem mask_initial {n : ℕ} (x : ScratchBits) :
    initial (pairB (un n) (DenseInput.matrix (un n) x)) = packedTheory (n := n) x (∅, Finset.univ) := by
  have e0 : blank (un n) = maskOf (∅ : Finset (Fin n)) := by simp [maskOf, blank, un, List.map_const']
  have e1 : un n = maskOf (Finset.univ : Finset (Fin n)) := by simp [maskOf, un, List.map_const']
  simp only [initial, packedTheory, unpairB_pairB]
  exact congrArg₂ (pack _) e0 e1
theorem iterate_theory {n : ℕ} [NeZero n] (x : ScratchBits) (j : ℕ) :
    anchorStep^[j] (initial (pairB (un n) (DenseInput.matrix (un n) x))) =
      packedTheory x (Theory.anchors (Theory.inputAdj n x) j) := by
  induction j with
  | zero => exact mask_initial x
  | succ j ih => rw [Function.iterate_succ_apply', ih, anchorStep_theory, Theory.anchors]
theorem run_theory {n : ℕ} [NeZero n] (x : ScratchBits) :
    run (pairB (un n) (DenseInput.matrix (un n) x)) =
      packedTheory x (Theory.anchors (Theory.inputAdj n x) (2 * (n.log2 + 1))) := by
  simp only [run, unpairB_pairB, rounds_un n (Nat.pos_of_ne_zero (NeZero.ne n))]
  exact iterate_theory _ _
theorem fromInput_theory {n : ℕ} [NeZero n] (b : ℕ) (x : ScratchBits) (fits : n ≤ x.length + 1) :
    fromInput (b, n, x) = pairB (un b)
      (packedTheory x (Theory.anchors (Theory.inputAdj n x) (2 * (n.log2 + 1)))) := by
  have hn := NeZero.ne n
  have valid : n ≠ 0 ∧ n ≤ x.length + 1 := ⟨hn, fits⟩
  have ne : pairB (un b) (pairB (un n) (DenseInput.matrix (un n) x)) ≠ [] := by simp [pairB]
  rw [fromInput, DenseInput.prepare_layout, ite_eq_left valid, ← DenseInput.matrix_un n x (Nat.pos_of_ne_zero hn)]
  unfold runPacked sel
  rw [ite_eq_right ne]
  simp [unpairB_pairB, run_theory]
theorem fromInput_rejects (b n : ℕ) (x : ScratchBits) (invalid : ¬ (n ≠ 0 ∧ n ≤ x.length + 1)) :
    fromInput (b, n, x) = [] := by
  simp [fromInput, DenseInput.prepare_layout, invalid, runPacked]
end AnchorMachine

namespace DomainMachine
open PEqualNP.Library.Machines PEqualNP.Library.Universal
open MaskMachine ClauseMachine
theorem code_two (p : Option Theory.Shade) : ∃ a b : Bool, code p = [a, b] := by
  cases p with
  | none => exact ⟨false, false, rfl⟩
  | some c => exact ⟨decide (c ≠ 1), decide (c ≠ 0), rfl⟩
@[simp] theorem code_length (p : Option Theory.Shade) : (code p).length = 2 := by cases p <;> rfl

theorem code_eq_absent (p : Option Theory.Shade) : code p = absent ↔ p = none := by
  cases p with
  | none => simp [code, absent]
  | some d => fin_cases d <;> decide +kernel
theorem code_eq_colour (p : Option Theory.Shade) (d : Theory.Shade) : code p = colourCode d ↔ p = some d := by
  cases p with
  | none => fin_cases d <;> decide +kernel
  | some c => exact ⟨fun h => congrArg some (colourCode_injective h), fun h => congrArg code h⟩
theorem colourAt_prefix {n : ℕ} (p : Theory.Prefix n) (v : Fin n) :
    colourAt (prefixTable p) (un v.val) = code (p v) := by
  unfold colourAt prefixTable
  rw [un_length]
  have h : v.val < (List.finRange n).length := by simpa only [List.length_finRange] using v.isLt
  rw [read_fixed_pairs (fun i => code (p i)) (fun i => code_length (p i)) _ ⟨v.val, h⟩]
  simp
theorem shadeMask_entries {A : Type} (shade : Theory.Shade) (p : A → Option Theory.Shade) (l : List A) :
    shadeMask shade (l.flatMap (fun v => code (p v))) = l.map (fun v => decide (p v = some shade)) := by
  induction l with
  | nil => rfl
  | cons v r ih =>
    obtain ⟨a, b, pair⟩ := code_two (p v)
    simp only [List.flatMap_cons, List.map_cons, pair, List.cons_append, List.nil_append]
    change decide ([a, b] = colourCode shade) :: shadeMask shade (r.flatMap (fun v => code (p v))) = _
    rw [← pair, ih]
    simp only [code_eq_colour]
theorem shadeMask_prefix {n : ℕ} (shade : Theory.Shade) (p : Theory.Prefix n) :
    shadeMask shade (prefixTable p) = AnchorMachine.maskOf (Finset.univ.filter (fun v => p v = some shade)) := by
  rw [prefixTable, shadeMask_entries]
  simp [AnchorMachine.maskOf]
theorem local_home (p : Option Theory.Shade) (d : Theory.Shade) :
    sel (bflag (decide (code p = absent))) (bflag (decide (code p = colourCode d))) [true] =
      bflag (decide (∀ a, p = some a → d = a)) := by
  cases p with
  | none => fin_cases d <;> decide +kernel
  | some c => fin_cases c <;> fin_cases d <;> decide +kernel
theorem conflict_mask {n : ℕ} (x : ScratchBits) (p : Theory.Prefix n) (v : Fin n) (d : Theory.Shade) :
    List.zipWith (· && ·) (rowAt (DenseInput.matrix (un n) x) (un n) (un v.val)) (shadeMask d (prefixTable p)) =
    AnchorMachine.maskOf (Finset.univ.filter (fun u => Theory.inputAdj n x v u ∧ p u = some d)) := by
  rw [shadeMask_prefix]
  apply AnchorMachine.extMask (n := n)
  · simp [List.length_zipWith, rowAt_length]
  · simp
  · intro u
    have h₁ : u.val < (rowAt (DenseInput.matrix (un n) x) (un n) (un v.val)).length := by
      simpa only [rowAt_length] using u.isLt
    have h₂ : u.val < (AnchorMachine.maskOf (Finset.univ.filter (fun w => p w = some d))).length := by simp
    rw [AnchorMachine.zipRead _ _ _ _ h₁ h₂, rowAt_lookup, AnchorMachine.maskOf_read, AnchorMachine.maskOf_read]
    simp [Finset.mem_filter]
theorem conflict_free {n : ℕ} (x : ScratchBits) (p : Theory.Prefix n) (v : Fin n) (d : Theory.Shade) :
    countTrue (List.zipWith (· && ·) (rowAt (DenseInput.matrix (un n) x) (un n) (un v.val))
      (shadeMask d (prefixTable p))) = [] ↔ ∀ u, Theory.inputAdj n x v u → p u ≠ some d := by
  rw [conflict_mask, AnchorMachine.maskOf_count]
  simp [un, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
theorem allowedFlag_available {n : ℕ} (x : ScratchBits) (p : Theory.Prefix n) (v : Fin n) (d : Theory.Shade) :
    allowedFlag d (un n) (DenseInput.matrix (un n) x) (prefixTable p) (un v.val) =
      bflag (decide (d ∈ Theory.available (Theory.inputAdj n x) p v)) := by
  dsimp only [allowedFlag]
  rw [colourAt_prefix, local_home]
  have noConf := conflict_free x p v d
  by_cases pins : ∀ a, p v = some a → d = a
  · by_cases clean : ∀ u, Theory.inputAdj n x v u → p u ≠ some d
    · have good := (Theory.mem_available (v := v) (c := d) (adj := Theory.inputAdj n x) (fixed := p)).mpr ⟨pins, clean⟩
      rw [decide_eq_true pins, decide_eq_true good, noConf.mpr clean]
      rfl
    · have noMem : d ∉ Theory.available (Theory.inputAdj n x) p v := fun h => clean (Theory.mem_available.mp h).2
      have dirty := fun e => clean (noConf.mp e)
      rw [decide_eq_true pins, decide_eq_false noMem]
      exact ite_eq_right dirty
  · have noMem : d ∉ Theory.available (Theory.inputAdj n x) p v := fun h => pins (Theory.mem_available.mp h).1
    rw [decide_eq_false pins, decide_eq_false noMem]
    rfl
def choicesSet (a b c : Bool) : Finset Theory.Shade :=
  Finset.univ.filter (fun d => (if d = 0 then a else if d = 1 then b else c) = true)
theorem chooseThree_pairOptions (a b c : Bool) : chooseThree a b c = Theory.pairOptions (choicesSet a b c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel
theorem choice_flags (s : Finset Theory.Shade) :
    choicesSet (decide (0 ∈ s)) (decide (1 ∈ s)) (decide (2 ∈ s)) = s := by
  ext d
  fin_cases d <;> simp [choicesSet]
theorem localChoices_exact {n : ℕ} (x : ScratchBits) (p : Theory.Prefix n) (v : Fin n) :
    localChoices (un n) (DenseInput.matrix (un n) x) (prefixTable p) (un v.val) =
      encodePairChoice (Theory.pairOptions (Theory.available (Theory.inputAdj n x) p v)) := by
  unfold localChoices
  simp only [allowedFlag_available, chooseFrom_exact, chooseThree_pairOptions, choice_flags]
theorem appendChoices_none (old curr : ScratchBits) : appendChoices old curr = [] ↔ old = [] ∨ curr = [] := by
  by_cases ho : old = [] <;> by_cases hc : curr = [] <;> simp [appendChoices, sel, ho, hc, pairB]
theorem appendChoices_pack (left right a b : ScratchBits) (len : a.length = 2) :
    appendChoices (pairB left right) (a ++ b) = pairB (left ++ a) (right ++ b) := by
  have old : pairB left right ≠ [] := by simp [pairB]
  have curr : a ++ b ≠ [] := by
    intro e
    have h := congrArg List.length e
    simp [len] at h
  have take : (a ++ b).take 2 = a := by
    simpa only [len] using (@List.take_append_length Bool a b)
  have drop : (a ++ b).drop 2 = b := by
    simpa only [len] using (@List.drop_append_length Bool a b)
  simp [appendChoices, sel, old, curr, unpairB_pairB, take, drop]
def scanChoices (f : ℕ → ScratchBits) : ℕ → ScratchBits
  | 0 => pairB [] []
  | j + 1 => appendChoices (scanChoices f j) (f j)
theorem scanChoices_none (f : ℕ → ScratchBits) (j : ℕ) : scanChoices f j = [] ↔ ∃ i < j, f i = [] := by
  induction j with
  | zero => simp [scanChoices, pairB]
  | succ j ih =>
    rw [scanChoices, appendChoices_none, ih]
    constructor
    · rintro (⟨i, hi, hm⟩ | hm)
      · exact ⟨i, by omega, hm⟩
      · exact ⟨j, by omega, hm⟩
    · rintro ⟨i, hi, hm⟩
      by_cases earlier : i < j
      · exact Or.inl ⟨i, earlier, hm⟩
      · have h : i = j := by omega
        exact Or.inr (h ▸ hm)
theorem scanChoices_sides (f a b : ℕ → ScratchBits) (j : ℕ)
    (len : ∀ i < j, (a i).length = 2) (matched : ∀ i < j, f i = a i ++ b i) :
    scanChoices f j = pairB ((List.range j).flatMap a) ((List.range j).flatMap b) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scanChoices, ih (fun i hi => len i (by omega)) (fun i hi => matched i (by omega)),
      matched j (by omega), appendChoices_pack _ _ _ _ (len j (by omega)), List.range_succ]
    simp
theorem advance_pack (w g f : ScratchBits) (j : ℕ) (acc : ScratchBits) :
    advance (state (environment w g f) (un j) acc) = state (environment w g f) (un (j + 1))
      (appendChoices acc (localChoices w g f (un j))) := by
  simp [advance, widthOf, gridOf, fixedOf, envOf, indexOf, resultOf, state, environment,
    unpairB_pairB, un_succ]
theorem iterate_state (w g f : ScratchBits) (j : ℕ) :
    advance^[j] (state (environment w g f) [] (pairB [] [])) =
      state (environment w g f) (un j) (scanChoices (fun i => localChoices w g f (un i)) j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, advance_pack, scanChoices]
theorem domains_scan (w g f : ScratchBits) :
    domains w g f = scanChoices (fun i => localChoices w g f (un i)) w.length := by
  rw [domains, iterate_state]
  simp [resultOf, state, unpairB_pairB]
theorem option_missing {n : ℕ} (L : Fin n → Finset Theory.Shade) (hs : Theory.allOptions L = none) :
    ∃ v, Theory.pairOptions (L v) = none := by
  by_contra! no
  have all : ∀ v, (Theory.pairOptions (L v)).isSome := fun v => Option.isSome_iff_ne_none.mpr (no v)
  rw [Theory.allOptions, dite_eq_left all] at hs
  cases hs
theorem option_at {n : ℕ} (L : Fin n → Finset Theory.Shade) {q : Fin n → Theory.Shade × Theory.Shade}
    (hs : Theory.allOptions L = some q) (v : Fin n) : Theory.pairOptions (L v) = some (q v) := by
  unfold Theory.allOptions at hs
  split at hs
  next all => exact Option.eq_some_iff_get_eq.mpr ⟨all v, congrFun (Option.some.inj hs) v⟩
  next => cases hs
private theorem rangeFlatMap {n : ℕ} (f : Fin n → ScratchBits) :
    (List.range n).flatMap (fun i => if hi : i < n then f ⟨i, hi⟩ else []) = (List.finRange n).flatMap f := by
  have values : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [← values, List.flatMap_map]
  congr 1
  funext v
  simp [v.isLt]
def encodeDomains {n : ℕ} (qs : Option (Fin n → Theory.Shade × Theory.Shade)) : ScratchBits :=
  qs.elim [] (fun f => pairB (colourTable (fun v => (f v).1)) (colourTable (fun v => (f v).2)))
theorem domains_exact {n : ℕ} (x : ScratchBits) (p : Theory.Prefix n) :
    domains (un n) (DenseInput.matrix (un n) x) (prefixTable p) =
      encodeDomains (Theory.allOptions (Theory.available (Theory.inputAdj n x) p)) := by
  let slots := fun i : ℕ => localChoices (un n) (DenseInput.matrix (un n) x) (prefixTable p) (un i)
  rw [domains_scan, un_length]
  change scanChoices slots n = encodeDomains (Theory.allOptions (Theory.available (Theory.inputAdj n x) p))
  match hs : Theory.allOptions (Theory.available (Theory.inputAdj n x) p) with
  | none =>
    have ⟨v, hv⟩ := option_missing _ hs
    apply (scanChoices_none slots n).mpr
    refine ⟨v.val, v.isLt, ?_⟩
    dsimp only [slots]
    rw [localChoices_exact x p v, hv]
    rfl
  | some f =>
    let left := fun i => if hi : i < n then colourCode (f ⟨i, hi⟩).1 else []
    let right := fun i => if hi : i < n then colourCode (f ⟨i, hi⟩).2 else []
    have len (i : ℕ) (hi : i < n) : (left i).length = 2 := by simp [left, hi, colourCode]
    have same (i : ℕ) (hi : i < n) : slots i = left i ++ right i := by
      have thisPair := option_at _ hs (⟨i, hi⟩ : Fin n)
      dsimp only [slots]
      rw [show i = (⟨i, hi⟩ : Fin n).val from rfl, localChoices_exact, thisPair]
      simp [left, right, encodePairChoice, hi]
    rw [scanChoices_sides slots left right n len same]
    dsimp only [encodeDomains, left, right, colourTable, Option.elim]
    exact congrArg₂ pairB (rangeFlatMap (fun v : Fin n => colourCode (f v).1))
      (rangeFlatMap (fun v : Fin n => colourCode (f v).2))
end DomainMachine

namespace Theory
open PEqualNP.Search
def actualOracle (φ : CNF) : Bool := PEqualNP.Library.SearchHelpers.TwoSat.dec (encodeCNF φ)
theorem actualOracle_correct (φ : CNF) (width : IsKCNF 2 φ) :
    actualOracle φ = true ↔ Satisfiable φ := by
  unfold actualOracle
  rw [PEqualNP.Library.SearchHelpers.TwoSat.dec_iff]
  change (∃ ψ, IsKCNF 2 ψ ∧ encodeCNF ψ = encodeCNF φ ∧ Satisfiable ψ) ↔ Satisfiable φ
  constructor
  · rintro ⟨ψ, _, code, sat⟩
    rwa [PEqualNP.Library.SearchHelpers.encodeCNF_injective code] at sat
  · intro sat
    exact ⟨φ, width, rfl, sat⟩
end Theory

namespace KeepMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open Machine (Bits Plain)
def pack (n grid p : Bits) : Bits := pairB n (pairB grid p)
def vertexWidth (s : Bits) : Bits := (unpairB s).1
def graph (s : Bits) : Bits := (unpairB (unpairB s).2).1
def fixedOf (s : Bits) : Bits := (unpairB (unpairB s).2).2
def cptOracle (formula : Bits) : Bits :=
  bflag (PEqualNP.Library.SearchHelpers.TwoSat.dec formula)
theorem cpt_cptOracle : Plain cptOracle := by
  have h := cpt_bitFlag PEqualNP.Library.SearchHelpers.TwoSat.cpt_dec
  exact h
def viable (s : Bits) : Bits :=
  let domains := DomainMachine.domains (vertexWidth s) (graph s) (fixedOf s)
  let table := ClauseMachine.tablePayload (vertexWidth s) (graph s) (unpairB domains).1 (unpairB domains).2
  sel domains [] (cptOracle (ClauseMachine.codeGrid table))
set_option maxHeartbeats 1000000 in
theorem cpt_viable : Plain viable := by
  have width : Plain vertexWidth := cpt_unpairB1
  have gr : Plain graph := cpt_unpairB1_1 cpt_unpairB2
  have pr : Plain fixedOf := cpt_unpairB2_1 cpt_unpairB2
  have dom := DomainMachine.cpt_domains width gr pr
  have table := cpt_pairB2 width (cpt_pairB2 gr (cpt_pairB2 (cpt_unpairB1_1 dom) (cpt_unpairB2_1 dom)))
  exact cpt_sel dom (cpt_const []) (cpt_comp (cpt_comp table ClauseMachine.cpt_codeGrid) cpt_cptOracle)
theorem viable_exact {n : ℕ} (x : Bits) (p : Theory.Prefix n) :
    viable (pack (un n) (DenseInput.matrix (un n) x) (DomainMachine.prefixTable p)) =
      bflag ((Theory.compilePrefix (Theory.inputAdj n x) p).elim false Theory.actualOracle) := by
  unfold viable
  simp only [pack, vertexWidth, graph, fixedOf, unpairB_pairB, DomainMachine.domains_exact, Theory.compilePrefix]
  cases chosen : Theory.allOptions (Theory.available (Theory.inputAdj n x) p) with
  | none => simp [DomainMachine.encodeDomains, bflag, sel]
  | some colour =>
    simp only [DomainMachine.encodeDomains, Option.elim_some, Option.map_some, unpairB_pairB]
    rw [show ClauseMachine.tablePayload (un n) (DenseInput.matrix (un n) x)
      (ClauseMachine.colourTable (fun v => (colour v).1))
      (ClauseMachine.colourTable (fun v => (colour v).2)) = ClauseMachine.choicePayload x colour from rfl,
      ClauseMachine.codeGrid_exact]
    cases h : PEqualNP.Library.SearchHelpers.TwoSat.dec
        (PEqualNP.Search.encodeCNF (Theory.clauses (Theory.inputAdj n x) colour))
    all_goals simp [sel, pairB, cptOracle, Theory.actualOracle, h]
end KeepMachine

namespace PrefixMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.Library.SearchHelpers.TwoSat (cpt_eqF)
open MaskMachine DomainMachine
theorem code_injective : Function.Injective DomainMachine.code := by
  intro a b eq
  cases b with
  | none => exact (code_eq_absent a).mp eq
  | some c => exact (code_eq_colour a c).mp eq
theorem prefixTable_injective (n : ℕ) : Function.Injective (@prefixTable n) := by
  intro p q eq
  funext v
  apply code_injective
  rw [← colourAt_prefix p v, eq, colourAt_prefix]
theorem prefixTable_length {n : ℕ} (p : Theory.Prefix n) : (prefixTable p).length = 2 * n := by
  rw [prefixTable, List.length_flatMap]
  simp [code_length, List.map_const', two_mul, Nat.mul_two]
def emptyPrefix (width : ScratchBits) : ScratchBits := blank (width ++ width)
theorem cpt_emptyPrefix {w : ScratchBits → ScratchBits} (hw : PlainCPT w) : PlainCPT (fun s => emptyPrefix (w s)) := by
  unfold emptyPrefix
  exact cpt_comp (cpt_app2 hw hw) cpt_blank
private theorem absent_blocks {α : Type} (l : List α) :
    l.flatMap (fun _ => absent) = List.replicate (2 * l.length) false := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    rw [List.flatMap_cons, ih]
    simp [absent, Nat.mul_succ, List.replicate_succ]
theorem emptyPrefix_exact (n : ℕ) : emptyPrefix (un n) = prefixTable (fun _ : Fin n => none) := by
  rw [prefixTable]
  change emptyPrefix (un n) = (List.finRange n).flatMap (fun _ => absent)
  rw [absent_blocks]
  simp [emptyPrefix, blank, un, List.replicate_append_replicate, two_mul]
def writeEntry (a : Option Theory.Shade) (fixed i : ScratchBits) : ScratchBits :=
  writePair fixed i (bflag ((code a).getD 0 false)) (bflag ((code a).getD 1 false))
theorem cpt_writeEntry (a : Option Theory.Shade) {f i : ScratchBits → ScratchBits} (hf : PlainCPT f) (hi : PlainCPT i) :
    PlainCPT (fun s => writeEntry a (f s) (i s)) :=
  cpt_writePair hf hi (cpt_const (bflag ((code a).getD 0 false))) (cpt_const (bflag ((code a).getD 1 false)))
theorem writeEntry_length (a : Option Theory.Shade) (fixed i : ScratchBits) : (writeEntry a fixed i).length = fixed.length :=
  writePair_length _ _ _ _
private theorem not_empty_flag (b : Bool) : (!(bflag b).isEmpty) = b := by cases b <;> rfl
theorem writeEntry_entries (a : Option Theory.Shade) (l : List (Option Theory.Shade)) (j : ℕ) :
    writeEntry a (l.flatMap code) (un j) = (l.set j a).flatMap code := by
  obtain ⟨lo, hi, pair⟩ := code_two a
  rw [writeEntry, writePair_eq, un_length, not_empty_flag, not_empty_flag, pair]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  induction l generalizing j with
  | nil => simp
  | cons v r ih =>
    obtain ⟨b₀, b₁, raw⟩ := code_two v
    cases j with
    | zero => simp [raw, pair]
    | succ i =>
      have x : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      simp only [List.flatMap_cons, raw, List.cons_append, List.nil_append, List.set_cons_succ, x]
      rw [ih]
private theorem assigned_entries {n : ℕ} (p : Theory.Prefix n) (v : Fin n) (c : Theory.Shade) :
    ((List.finRange n).map p).set v.val (some c) = (List.finRange n).map (Theory.assign p v c) := by
  apply List.ext_getElem?
  intro j
  by_cases inRange : j < n
  · by_cases same : j = v.val
    · subst j
      have ok : v.val < ((List.finRange n).map p).length := by simp
      rw [List.getElem?_set_self ok]
      simp [Theory.assign, v.isLt]
    · rw [List.getElem?_set_ne (Ne.symm same)]
      have distinct : (⟨j, inRange⟩ : Fin n) ≠ v := fun e => same (congrArg Fin.val e)
      simp [Theory.assign, inRange, distinct]
  · simp [inRange]
theorem writeEntry_assign {n : ℕ} (p : Theory.Prefix n) (v : Fin n) (c : Theory.Shade) :
    writeEntry (some c) (prefixTable p) (un v.val) = prefixTable (Theory.assign p v c) := by
  have tab (q : Theory.Prefix n) : prefixTable q = ((List.finRange n).map q).flatMap DomainMachine.code := by
    simp [prefixTable, List.flatMap_map]
  rw [tab p, writeEntry_entries, assigned_entries, tab (Theory.assign p v c)]
def presenceD : Option Bool → Bool → Option Bool × Option Bool
  | none, b => (some b, none)
  | some a, b => (none, some (a || b))
def presence (fixed : ScratchBits) : ScratchBits := fstRun presenceD (fun _ => none) none fixed
theorem cpt_presence : PlainCPT presence := fst_polyTime _ _ _ presenceD (fun _ => none) none (fun _ => rfl)
private theorem presence_pair (p : Option Theory.Shade) :
    ∃ a b : Bool, code p = [a, b] ∧ (a || b) = p.isSome := by
  cases p with
  | none => exact ⟨false, false, rfl, rfl⟩
  | some c => fin_cases c <;> decide +kernel
theorem presence_entries {A : Type} (fixed : A → Option Theory.Shade) (l : List A) :
    presence (l.flatMap (fun a => code (fixed a))) = l.map (fun a => (fixed a).isSome) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, b, pair, present⟩ := presence_pair (fixed x)
    simp only [List.flatMap_cons, List.map_cons, pair, List.cons_append, List.nil_append]
    change (a || b) :: presence (xs.flatMap (fun z => code (fixed z))) = _
    rw [present, ih]
theorem presence_exact {n : ℕ} (p : Theory.Prefix n) :
    presence (prefixTable p) = AnchorMachine.maskOf (Finset.univ.filter (fun v => (p v).isSome)) := by
  rw [prefixTable, presence_entries]
  simp [AnchorMachine.maskOf]
def doneMask (width i : ScratchBits) : ScratchBits := i.take width.length ++ blank (width.drop i.length)
theorem cpt_doneMask {w i : ScratchBits → ScratchBits} (hw : PlainCPT w) (hi : PlainCPT i) : PlainCPT (fun s => doneMask (w s) (i s)) :=
  cpt_app2 (cpt_take hi hw) (cpt_comp (EdgeMachine.cpt_drop hw hi) cpt_blank)
theorem doneMask_bits (n i : ℕ) :
    doneMask (un n) (un i) = un (min i n) ++ List.replicate (n - i) false := by
  simp [doneMask, blank, un, Nat.min_comm]
theorem doneMask_exact (n i : ℕ) :
    doneMask (un n) (un i) = AnchorMachine.maskOf (Finset.univ.filter (fun v : Fin n => v.val < i)) := by
  rw [doneMask_bits]
  apply AnchorMachine.extMask (n := n)
  · simp only [List.length_append, un_length, List.length_replicate]
    omega
  · simp
  · intro v
    rw [AnchorMachine.maskOf_read]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : v.val < i
    · have head : v.val < (un (min i n)).length := by simp [lt_min h v.isLt]
      rw [List.getD, List.getElem?_append_left head]
      simp [un, h, show v.val < min i n from lt_min h v.isLt]
    · have tail : (un (min i n)).length ≤ v.val := by simp; omega
      rw [List.getD, List.getElem?_append_right tail]
      simp [h]
theorem mask_or {n : ℕ} (S T : Finset (Fin n)) :
    List.zipWith (· || ·) (AnchorMachine.maskOf S) (AnchorMachine.maskOf T) = AnchorMachine.maskOf (S ∪ T) := by
  apply AnchorMachine.extMask (n := n)
  · simp
  · simp
  · intro v
    have a : v.val < (AnchorMachine.maskOf S).length := by simp
    have b : v.val < (AnchorMachine.maskOf T).length := by simp
    rw [AnchorMachine.zipRead _ _ _ _ a b, AnchorMachine.maskOf_read, AnchorMachine.maskOf_read, AnchorMachine.maskOf_read]
    simp [Finset.mem_union]
theorem mask_injective (n : ℕ) : Function.Injective (@AnchorMachine.maskOf n) := by
  intro a b eq
  ext v
  have bits := congrArg (fun s : ScratchBits => s.getD v.val false) eq
  rw [AnchorMachine.maskOf_read, AnchorMachine.maskOf_read] at bits
  exact ⟨fun h => of_decide_eq_true (bits ▸ decide_eq_true h),
    fun h => of_decide_eq_true (bits.symm ▸ decide_eq_true h)⟩
def shapeFlag (width base i fixed : ScratchBits) : ScratchBits :=
  bflag (decide (presence fixed = List.zipWith (· || ·) base (doneMask width i)))
theorem cpt_shapeFlag {w b i f : ScratchBits → ScratchBits} (hw : PlainCPT w) (hb : PlainCPT b) (hi : PlainCPT i) (hf : PlainCPT f) :
    PlainCPT (fun s => shapeFlag (w s) (b s) (i s) (f s)) :=
  cpt_eqF (cpt_comp hf cpt_presence) (cpt_zipWith (· || ·) hb (cpt_doneMask hw hi))
theorem shapeFlag_exact {n : ℕ} (base : Finset (Fin n)) (i : ℕ) (p : Theory.Prefix n) :
    shapeFlag (un n) (AnchorMachine.maskOf base) (un i) (prefixTable p) = bflag (decide (Theory.shape base i p)) := by
  rw [shapeFlag, presence_exact, doneMask_exact, mask_or]
  have e : AnchorMachine.maskOf (Finset.univ.filter (fun v => (p v).isSome)) =
      AnchorMachine.maskOf (base ∪ Finset.univ.filter (fun v => v.val < i)) ↔ Theory.shape base i p := by
    rw [(mask_injective n).eq_iff, Finset.ext_iff]
    simp [Theory.shape]
  simp only [e]
end PrefixMachine

namespace Machine
open PEqualNP.Library.Universal
def listBits (l : List Bits) : Bits := l.flatMap (fun w => pairB w [])
@[simp] theorem listBits_nil : listBits [] = [] := rfl

theorem listBits_cons (w : Bits) (l : List Bits) : listBits (w :: l) = pairB w (listBits l) := by
  simp [listBits, pairB, List.append_assoc]
theorem listBits_append (l m : List Bits) : listBits (l ++ m) = listBits l ++ listBits m := by
  simp [listBits]
theorem listBits_length (l : List Bits) :
    (listBits l).length = l.length + 2 * (l.map List.length).sum := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [listBits_cons, pairB_length, ih]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega
theorem listBits_isEmpty (l : List Bits) : (listBits l).isEmpty = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons w l =>
    rw [listBits_cons]
    simp [pairB]
end Machine

namespace Machine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
def scanState (payload remaining output : Bits) : Bits := pairB payload (pairB remaining output)
def scanPayload (s : Bits) : Bits := (unpairB s).1
def scanRemaining (s : Bits) : Bits := (unpairB (unpairB s).2).1
def scanOutput (s : Bits) : Bits := (unpairB (unpairB s).2).2
def listStep (emit : Bits → Bits) (s : Bits) : Bits :=
  let p := scanPayload s
  let rest := scanRemaining s
  sel rest s (scanState p (unpairB rest).2 (scanOutput s ++ emit (pairB p rest)))
theorem cpt_listStep {emit : Bits → Bits} (he : Plain emit) : Plain (listStep emit) := by
  have p : Plain scanPayload := cpt_unpairB1
  have rest : Plain scanRemaining := cpt_unpairB1_1 cpt_unpairB2
  have acc : Plain scanOutput := cpt_unpairB2_1 cpt_unpairB2
  have next := cpt_app2 acc (cpt_comp (cpt_pairB2 p rest) he)
  exact cpt_sel rest cpt_id (cpt_pairB2 p (cpt_pairB2 (cpt_unpairB2_1 rest) next))
def listCap (payload remaining fuel width : Bits) : Bits :=
  payload ++ payload ++ remaining ++ remaining ++ [true, true] ++ mulU fuel width
theorem cpt_listCap {p r f w : Bits → Bits} (hp : Plain p) (hr : Plain r) (hf : Plain f) (hw : Plain w) :
    Plain (fun s => listCap (p s) (r s) (f s) (w s)) :=
  cpt_app2 (cpt_app2 (cpt_app2 (cpt_app2 (cpt_app2 hp hp) hr) hr) (cpt_const [true, true]))
    (cpt_mulU2 hf hw)
def listMap (emit : Bits → Bits) (p raw fuel width : Bits) : Bits :=
  scanOutput (bounded (listStep emit) (listCap p raw fuel width) (scanState p raw []) fuel)
theorem cpt_listMap {emit p d f w : Bits → Bits} (he : Plain emit)
    (hp : Plain p) (hd : Plain d) (hf : Plain f) (hw : Plain w) :
    Plain (fun s => listMap emit (p s) (d s) (f s) (w s)) := by
  have init : Plain (fun s => scanState (p s) (d s) []) :=
    cpt_pairB2 hp (cpt_pairB2 hd (cpt_const []))
  have out : Plain scanOutput := cpt_unpairB2_1 cpt_unpairB2
  exact cpt_comp (cpt_bounded (cpt_listStep he) (cpt_listCap hp hd hf hw) init hf) out
def firstEmits (emit : Bits → Bits) (p : Bits) : ℕ → List Bits → Bits
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, w :: l => emit (pairB p (listBits (w :: l))) ++ firstEmits emit p k l
def allEmits (emit : Bits → Bits) (p : Bits) : List Bits → Bits
  | [] => []
  | w :: l => emit (pairB p (listBits (w :: l))) ++ allEmits emit p l
theorem firstEmits_all (emit : Bits → Bits) (p : Bits) (k : ℕ) (l : List Bits)
    (enough : l.length ≤ k) : firstEmits emit p k l = allEmits emit p l := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons w l ih =>
    cases k with
    | zero => simp at enough
    | succ k =>
      simp only [firstEmits, allEmits, List.append_cancel_left_eq]
      exact ih k (by simpa using enough)
private theorem listStep_end (emit : Bits → Bits) (p out : Bits) :
    listStep emit (scanState p [] out) = scanState p [] out := by
  simp [listStep, scanState, scanRemaining, unpairB_pairB]
private theorem listStep_more (emit : Bits → Bits) (p w out : Bits) (l : List Bits) :
    listStep emit (scanState p (listBits (w :: l)) out) =
      scanState p (listBits l) (out ++ emit (pairB p (listBits (w :: l)))) := by
  have present : listBits (w :: l) ≠ [] := by
    intro h
    have empty := congrArg List.isEmpty h
    simp [listBits_isEmpty] at empty
  simp only [listStep, scanState, scanPayload, scanRemaining, scanOutput,
    unpairB_pairB, sel, present, ite_false]
  rw [show (unpairB (listBits (w :: l))).2 = listBits l by rw [listBits_cons, unpairB_pairB]]
theorem listStep_iter (emit : Bits → Bits) (p : Bits) (k : ℕ) (l : List Bits) (out : Bits) :
    (listStep emit)^[k] (scanState p (listBits l) out) =
      scanState p (listBits (l.drop k)) (out ++ firstEmits emit p k l) := by
  induction k generalizing l out with
  | zero => simp [firstEmits]
  | succ k ih =>
    cases l with
    | nil =>
      simp only [listBits_nil, List.drop_nil, firstEmits, List.append_nil]
      exact Function.iterate_fixed (listStep_end emit p out) (k + 1)
    | cons w l =>
      rw [Function.iterate_succ_apply, listStep_more, ih]
      simp only [List.drop_succ_cons, firstEmits, List.append_assoc]
def EmitLimit (emit : Bits → Bits) (p : Bits) (l : List Bits) (width : ℕ) : Prop :=
  ∀ (prior : List Bits) (w : Bits) (later : List Bits),
    l = prior ++ w :: later → (emit (pairB p (listBits (w :: later)))).length ≤ width
private theorem firstEmits_length (emit : Bits → Bits) (p : Bits) (k width : ℕ)
    (l : List Bits) (safe : EmitLimit emit p l width) :
    (firstEmits emit p k l).length ≤ k * width := by
  induction k generalizing l with
  | zero => simp [firstEmits]
  | succ k ih =>
    cases l with
    | nil => simp [firstEmits]
    | cons w l =>
      have h := safe [] w l rfl
      have t := ih l (fun prior v later e => safe (w :: prior) v later (congrArg (w :: ·) e))
      simp only [firstEmits, List.length_append, Nat.succ_mul]
      omega
theorem listMap_exact (emit : Bits → Bits) (p fuel width : Bits) (l : List Bits)
    (safe : EmitLimit emit p l width.length) :
    listMap emit p (listBits l) fuel width = firstEmits emit p fuel.length l := by
  have fits : ∀ j, 0 < j → j ≤ fuel.length →
      ((listStep emit)^[j] (scanState p (listBits l) [])).length ≤
        (listCap p (listBits l) fuel width).length := by
    intro j _ hj
    have bound := firstEmits_length emit p j width.length l safe
    have mono := Nat.mul_le_mul_right width.length hj
    have remains : (listBits (l.drop j)).length ≤ (listBits l).length := by
      calc
        _ ≤ (listBits (l.take j) ++ listBits (l.drop j)).length := by simp
        _ = _ := by rw [← listBits_append, List.take_append_drop]
    rw [listStep_iter]
    simp only [scanState, listCap, pairB_length, List.length_append, List.nil_append, List.length_cons,
      List.length_nil, un_length, mulU]
    omega
  rw [listMap, bounded_of_fits _ _ _ _ fits, listStep_iter]
  simp [scanState, scanOutput, unpairB_pairB]
theorem listMap_full (emit : Bits → Bits) (p width : Bits) (l : List Bits)
    (safe : EmitLimit emit p l width.length) :
    listMap emit p (listBits l) (listBits l) width = allEmits emit p l := by
  rw [listMap_exact _ _ _ _ _ safe]
  apply firstEmits_all
  simp [listBits_length]
end Machine

namespace Machine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.Library.SearchHelpers.TwoSat (cpt_eqF)
def nextItem (s : Bits) : Bits := (unpairB (unpairB s).2).1
def nextItems (s : Bits) : Bits := (unpairB (unpairB s).2).2
theorem cpt_nextItem : Plain nextItem := cpt_unpairB1_1 cpt_unpairB2
theorem cpt_nextItems : Plain nextItems := cpt_unpairB2_1 cpt_unpairB2
theorem nextItem_pair (p w : Bits) (l : List Bits) :
    nextItem (pairB p (listBits (w :: l))) = w := by
  simp [nextItem, listBits_cons, unpairB_pairB]
theorem nextItems_pair (p w : Bits) (l : List Bits) :
    nextItems (pairB p (listBits (w :: l))) = listBits l := by
  simp [nextItems, listBits_cons, unpairB_pairB]
private theorem oneItem_limit (emit : Bits → Bits) (p : Bits) (l : List Bits)
    (fits : ∀ w tail, (emit (pairB p (listBits (w :: tail)))).length ≤ (pairB w []).length) :
    EmitLimit emit p l (listBits l).length := by
  intro prior w later eq
  exact (fits w later).trans (by
    calc
      (pairB w []).length ≤ (listBits (w :: later)).length := by simp [listBits_cons, pairB_length]
      _ ≤ (listBits l).length := by rw [eq, listBits_append, List.length_append]; omega)
private theorem single_append (w u : Bits) : pairB w [] ++ u = pairB w u := by
  simp [pairB, List.append_assoc]
def keepItem (keep : Bits → Bits) (s : Bits) : Bits :=
  let w := nextItem s
  sel (keep (pairB (unpairB s).1 w)) [] (pairB w [])
theorem cpt_keepItem {keep : Bits → Bits} (hk : Plain keep) : Plain (keepItem keep) :=
  cpt_sel (cpt_comp (cpt_pairB2 cpt_unpairB1 cpt_nextItem) hk)
    (cpt_const []) (cpt_pairB2 cpt_nextItem (cpt_const []))
def selectList (keep : Bits → Bits) (p raw : Bits) : Bits := listMap (keepItem keep) p raw raw raw
theorem cpt_selectList {keep p raw : Bits → Bits} (hk : Plain keep) (hp : Plain p) (hr : Plain raw) :
    Plain (fun s => selectList keep (p s) (raw s)) :=
  cpt_listMap (cpt_keepItem hk) hp hr hr hr
theorem selectList_exact (keep : Bits → Bits) (p : Bits) (l : List Bits) :
    selectList keep p (listBits l) = listBits (l.filter (fun w => !(keep (pairB p w)).isEmpty)) := by
  have fits := oneItem_limit (keepItem keep) p l (by
    intro w tail
    simp only [keepItem, unpairB_pairB, nextItem_pair, sel]
    split <;> simp)
  rw [selectList, listMap_full _ _ _ _ fits]
  clear fits
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [allEmits, keepItem, unpairB_pairB, nextItem_pair]
    cases hk : keep (pairB p w) <;> simp [hk, sel, ih, listBits_cons, single_append]
def matchItem (s : Bits) : Bits := bflag (decide ((unpairB s).1 = nextItem s))
theorem cpt_matchItem : Plain matchItem := cpt_eqF cpt_unpairB1 cpt_nextItem
def presentIn (w raw : Bits) : Bits := listMap matchItem w raw raw [true]
theorem cpt_presentIn {w raw : Bits → Bits} (hw : Plain w) (hr : Plain raw) :
    Plain (fun s => presentIn (w s) (raw s)) :=
  cpt_listMap cpt_matchItem hw hr hr (cpt_const [true])
theorem presentIn_iff (w : Bits) (l : List Bits) : presentIn w (listBits l) ≠ [] ↔ w ∈ l := by
  have fits : EmitLimit matchItem w l 1 := by
    intro p v tail _
    unfold matchItem bflag
    split <;> simp
  rw [presentIn, listMap_full _ _ _ _ fits]
  clear fits
  induction l with
  | nil => simp [allEmits]
  | cons v l ih =>
    simp only [allEmits, matchItem, unpairB_pairB, nextItem_pair]
    by_cases eq : w = v <;> simp [eq, bflag, ih]
def uniqueItem (s : Bits) : Bits :=
  let w := nextItem s
  sel (presentIn w (nextItems s)) (pairB w []) []
theorem cpt_uniqueItem : Plain uniqueItem :=
  cpt_sel (cpt_presentIn cpt_nextItem cpt_nextItems)
    (cpt_pairB2 cpt_nextItem (cpt_const [])) (cpt_const [])
def distinctList (raw : Bits) : Bits := listMap uniqueItem [] raw raw raw
theorem cpt_distinctList : Plain distinctList :=
  cpt_listMap cpt_uniqueItem (cpt_const []) cpt_id cpt_id cpt_id
theorem distinctList_exact (l : List Bits) : distinctList (listBits l) = listBits l.dedup := by
  have fits := oneItem_limit uniqueItem [] l (by
    intro w tail
    simp only [uniqueItem, nextItem_pair, nextItems_pair, sel]
    split <;> simp)
  rw [distinctList, listMap_full _ _ _ _ fits]
  clear fits
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [allEmits, uniqueItem, nextItem_pair, nextItems_pair, List.dedup_cons]
    by_cases dup : w ∈ l
    · simp [dup, sel, (presentIn_iff _ _).mpr dup, ih]
    · have empty : presentIn w (listBits l) = [] := by
        by_contra nonempty
        exact dup ((presentIn_iff _ _).mp nonempty)
      simp [dup, sel, empty, ih, listBits_cons, single_append]
def copyItem (s : Bits) : Bits := pairB (nextItem s) []
theorem cpt_copyItem : Plain copyItem := cpt_pairB2 cpt_nextItem (cpt_const [])
def takeList (fuel raw : Bits) : Bits := listMap copyItem [] raw fuel raw
theorem cpt_takeList {f r : Bits → Bits} (hf : Plain f) (hr : Plain r) :
    Plain (fun s => takeList (f s) (r s)) :=
  cpt_listMap cpt_copyItem (cpt_const []) hr hf hr
theorem takeList_exact (fuel : Bits) (l : List Bits) :
    takeList fuel (listBits l) = listBits (l.take fuel.length) := by
  have fits := oneItem_limit copyItem [] l (by intro w tail; simp [copyItem, nextItem_pair])
  rw [takeList, listMap_exact _ _ _ _ _ fits]
  clear fits
  generalize fuel.length = j
  induction j generalizing l with
  | zero => simp [firstEmits]
  | succ j ih =>
    cases l with
    | nil => rfl
    | cons w l =>
      simp [firstEmits, copyItem, nextItem, unpairB_pairB, List.take_succ_cons, ih, listBits_cons, single_append]
end Machine

namespace FrontierMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open Machine
def pruneContext (n grid base stage : Bits) : Bits := pairB n (pairB grid (pairB base stage))
def pruneWidth (s : Bits) : Bits := (unpairB s).1
def pruneGraph (s : Bits) : Bits := (unpairB (unpairB s).2).1
def pruneBase (s : Bits) : Bits := (unpairB (unpairB (unpairB s).2).2).1
def pruneStage (s : Bits) : Bits := (unpairB (unpairB (unpairB s).2).2).2
def keepOn (payload : Bits) : Bits :=
  let s := (unpairB payload).1
  let q := (unpairB payload).2
  sel (PrefixMachine.shapeFlag (pruneWidth s) (pruneBase s) (pruneStage s) q)
    [] (KeepMachine.viable (KeepMachine.pack (pruneWidth s) (pruneGraph s) q))
set_option maxHeartbeats 1000000 in
theorem cpt_keepOn : Plain keepOn := by
  have n := cpt_unpairB1_1 cpt_unpairB1
  have tail := cpt_unpairB2_1 cpt_unpairB1
  have gr := cpt_unpairB1_1 tail
  have tail2 := cpt_unpairB2_1 tail
  have base := cpt_unpairB1_1 tail2
  have stage := cpt_unpairB2_1 tail2
  have shape := PrefixMachine.cpt_shapeFlag n base stage cpt_unpairB2
  have viable := cpt_comp (cpt_pairB2 n (cpt_pairB2 gr cpt_unpairB2)) KeepMachine.cpt_viable
  exact cpt_sel shape (cpt_const []) viable
def runPrune (context cap raw : Bits) : Bits :=
  takeList cap (distinctList (selectList keepOn context raw))
theorem cpt_runPrune {c k r : Bits → Bits} (hc : Plain c) (hk : Plain k) (hr : Plain r) :
    Plain (fun s => runPrune (c s) (k s) (r s)) :=
  cpt_takeList hk (cpt_comp (cpt_selectList cpt_keepOn hc hr) cpt_distinctList)
abbrev encodedPrefixes {n : ℕ} (l : List (Theory.Prefix n)) : Bits :=
  listBits (l.map DomainMachine.prefixTable)
def naturalContext {n : ℕ} (x : Bits) (base : Finset (Fin n)) (stage : ℕ) : Bits :=
  pruneContext (un n) (DenseInput.matrix (un n) x) (AnchorMachine.maskOf base) (un stage)
theorem keepOn_exact {n : ℕ} (x : Bits) (base : Finset (Fin n)) (stage : ℕ) (p : Theory.Prefix n) :
    keepOn (pairB (naturalContext x base stage) (DomainMachine.prefixTable p)) =
      bflag (Theory.keepPrefix Theory.actualOracle (Theory.inputAdj n x) base stage p) := by
  simp only [keepOn, naturalContext, pruneContext, pruneWidth, pruneGraph, pruneBase, pruneStage,
    unpairB_pairB, PrefixMachine.shapeFlag_exact, KeepMachine.viable_exact, Theory.keepPrefix]
  by_cases h : Theory.shape base stage p <;> simp [h, sel, bflag]
theorem runPrune_exact {n : ℕ} (x : Bits) (base : Finset (Fin n)) (stage cap : ℕ)
    (l : List (Theory.Prefix n)) :
    runPrune (naturalContext x base stage) (un cap) (encodedPrefixes l) =
      encodedPrefixes (Theory.prune (Theory.keepPrefix Theory.actualOracle (Theory.inputAdj n x) base stage) cap l) := by
  let keep := Theory.keepPrefix Theory.actualOracle (Theory.inputAdj n x) base stage
  have sameKeep :
      (fun w => !(keepOn (pairB (naturalContext x base stage) w)).isEmpty) ∘
        DomainMachine.prefixTable = keep := by
    funext p
    simp only [Function.comp_apply, keepOn_exact]
    change (!(bflag (keep p)).isEmpty) = keep p
    cases keep p <;> rfl
  have filterMap :
      (l.map DomainMachine.prefixTable).filter
        (fun w => !(keepOn (pairB (naturalContext x base stage) w)).isEmpty) =
      (l.filter keep).map DomainMachine.prefixTable := by rw [List.filter_map, sameKeep]
  unfold runPrune encodedPrefixes Theory.prune
  rw [selectList_exact, filterMap, distinctList_exact,
    List.dedup_map_of_injective (PrefixMachine.prefixTable_injective n), takeList_exact, un_length]
  rw [← List.map_take]
end FrontierMachine

namespace BranchGuard
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open MaskMachine
def once (limit count : ScratchBits) : ScratchBits := limit.drop count.length
def twice (limit count : ScratchBits) : ScratchBits := (once limit count).drop count.length
def canTriple (limit count : ScratchBits) : ScratchBits := Machine.fits (twice limit count) count
theorem cpt_canTriple {w c : ScratchBits → ScratchBits} (hw : PlainCPT w) (hc : PlainCPT c) :
    PlainCPT (fun s => canTriple (w s) (c s)) :=
  Machine.cpt_fits (EdgeMachine.cpt_drop (EdgeMachine.cpt_drop hw hc) hc) hc
theorem canTriple_exact (limit count : ScratchBits) :
    canTriple limit count = if 3 * count.length ≤ limit.length then [true] else [] := by
  unfold canTriple Machine.fits twice once
  simp only [List.length_drop]
  have e : count.length ≤ limit.length - count.length - count.length ↔ 3 * count.length ≤ limit.length := by omega
  simp only [e]

def clipped (limit count : ScratchBits) : ScratchBits :=
  (count.take limit.length ++ count.take (once limit count).length) ++ count.take (twice limit count).length
theorem cpt_clipped {w c : ScratchBits → ScratchBits} (hw : PlainCPT w) (hc : PlainCPT c) : PlainCPT (fun s => clipped (w s) (c s)) := by
  have one := EdgeMachine.cpt_drop hw hc
  have two := EdgeMachine.cpt_drop one hc
  exact cpt_app2 (cpt_app2 (cpt_take hc hw) (cpt_take hc one)) (cpt_take hc two)
theorem clipped_exact (limit : ScratchBits) (u : ℕ) (fits : 3 * u ≤ limit.length) : clipped limit (un u) = un (3 * u) := by
  have one : u ≤ limit.length := by omega
  have two : u ≤ (once limit (un u)).length := by simp [once]; omega
  have three : u ≤ (twice limit (un u)).length := by simp [twice, once]; omega
  have takeAll (w : ℕ) (le : u ≤ w) : (un u).take w = un u := List.take_of_length_le (by simpa using le)
  rw [clipped, takeAll _ one, takeAll _ two, takeAll _ three]
  simp only [un, List.replicate_append_replicate]
  congr 1
  omega
def next (limit count : ScratchBits) : ScratchBits := sel count [] (sel (canTriple limit count) [] (clipped limit count))
theorem cpt_next {w c : ScratchBits → ScratchBits} (hw : PlainCPT w) (hc : PlainCPT c) : PlainCPT (fun s => next (w s) (c s)) :=
  cpt_sel hc (cpt_const []) (cpt_sel (cpt_canTriple hw hc) (cpt_const []) (cpt_clipped hw hc))
theorem next_exact (limit : ScratchBits) (u : ℕ) (pos : 0 < u) :
    next limit (un u) = if 3 * u ≤ limit.length then un (3 * u) else [] := by
  have nonempty : un u ≠ [] := by simp [un, Nat.ne_of_gt pos]
  rw [next, canTriple_exact, un_length]
  by_cases fit : 3 * u ≤ limit.length
  · simp [nonempty, fit, sel, clipped_exact limit u fit]
  · simp [nonempty, fit, sel]
def step (s : ScratchBits) : ScratchBits := pairB (unpairB s).1 (next (unpairB s).1 (unpairB s).2)
theorem cpt_step : PlainCPT step := cpt_pairB2 cpt_unpairB1 (cpt_next cpt_unpairB1 cpt_unpairB2)
def capacity (limit : ScratchBits) : ScratchBits := ((limit ++ limit) ++ limit) ++ [false]
theorem cpt_capacity {w : ScratchBits → ScratchBits} (hw : PlainCPT w) : PlainCPT (fun s => capacity (w s)) :=
  cpt_app2 (cpt_app2 (cpt_app2 hw hw) hw) (cpt_const [false])
def start (limit : ScratchBits) : ScratchBits := pairB limit (sel limit [] [true])
theorem cpt_start {w : ScratchBits → ScratchBits} (hw : PlainCPT w) : PlainCPT (fun s => start (w s)) :=
  cpt_pairB2 hw (cpt_sel hw (cpt_const []) (cpt_const [true]))
theorem start_exact (limit : ScratchBits) : start limit = pairB limit (if 1 ≤ limit.length then un 1 else []) := by
  cases limit <;> simp [start, un]
theorem iterate_counter (limit : ScratchBits) (j : ℕ) :
    step^[j] (start limit) = pairB limit (if 3 ^ j ≤ limit.length then un (3 ^ j) else []) := by
  induction j with
  | zero => simpa using start_exact limit
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, step, unpairB_pairB]
    by_cases ok : 3 ^ j ≤ limit.length
    · rw [ite_eq_left ok, next_exact _ _ (Nat.pow_pos (by decide))]
      simp [pow_succ, Nat.mul_comm]
    · have large : limit.length < 3 ^ j := Nat.lt_of_not_ge ok
      have monotone : 3 ^ j ≤ 3 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ j)
      have notFit := Nat.not_le_of_gt (large.trans_le monotone)
      simp [ok, notFit, next]
theorem counter_fits (limit fuel : ScratchBits) (j : ℕ) (_ : 0 < j) (_ : j ≤ fuel.length) :
    (step^[j] (start limit)).length ≤ (capacity limit).length := by
  rw [iterate_counter, pairB_length]
  unfold capacity
  split
  · simp only [un_length, List.length_append, List.length_singleton]
    omega
  · simp only [List.length_nil, List.length_append, List.length_singleton]
    omega
def powerFits (limit fuel : ScratchBits) : ScratchBits :=
  sel (unpairB (Machine.bounded step (capacity limit) (start limit) fuel)).2 [] [true]
theorem cpt_powerFits {w f : ScratchBits → ScratchBits} (hw : PlainCPT w) (hf : PlainCPT f) : PlainCPT (fun s => powerFits (w s) (f s)) := by
  have run := Machine.cpt_bounded cpt_step (cpt_capacity hw) (cpt_start hw) hf
  exact cpt_sel (cpt_unpairB2_1 run) (cpt_const []) (cpt_const [true])
theorem powerFits_exact (limit fuel : ScratchBits) : powerFits limit fuel = bflag (decide (3 ^ fuel.length ≤ limit.length)) := by
  unfold powerFits
  rw [Machine.bounded_of_fits _ _ _ _ (counter_fits limit fuel), iterate_counter, unpairB_pairB]
  by_cases ok : 3 ^ fuel.length ≤ limit.length <;> simp [ok, sel, bflag, un]
def uncoveredFits (limit mask : ScratchBits) : ScratchBits := powerFits limit (countTrue mask)
theorem cpt_uncoveredFits {w m : ScratchBits → ScratchBits} (hw : PlainCPT w) (hm : PlainCPT m) : PlainCPT (fun s => uncoveredFits (w s) (m s)) :=
  cpt_powerFits hw (cpt_comp hm cpt_countTrue)
theorem uncoveredFits_theory {n : ℕ} (b : ℕ) (U : Finset (Fin n)) :
    uncoveredFits (un b) (AnchorMachine.maskOf U) = bflag (decide (3 ^ U.card ≤ b)) := by
  rw [uncoveredFits, AnchorMachine.maskOf_count, powerFits_exact, un_length, un_length]
end BranchGuard

namespace SeedMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PrefixMachine DomainMachine MaskMachine
open Machine (listBits listBits_cons)
def encodePool {n : ℕ} (l : List (Theory.Prefix n)) : ScratchBits := listBits (l.map prefixTable)
def emit (packed : ScratchBits) : ScratchBits :=
  let i := (unpairB packed).1
  let p := (unpairB packed).2
  pairB (writeEntry (some 0) p i) (pairB (writeEntry (some 1) p i) (pairB (writeEntry (some 2) p i) []))
theorem cpt_emit : PlainCPT emit := by
  have paint (c : Theory.Shade) := cpt_writeEntry (some c) cpt_unpairB2 cpt_unpairB1
  exact cpt_pairB2 (paint 0) (cpt_pairB2 (paint 1) (cpt_pairB2 (paint 2) (cpt_const [])))
theorem emit_exact {n : ℕ} (v : Fin n) (p : Theory.Prefix n) :
    emit (pairB (un v.val) (prefixTable p)) =
      encodePool ((List.finRange 3).map (Theory.assign p v)) := by
  have e : List.finRange 3 = [0, 1, 2] := by decide +kernel
  simp [emit, encodePool, e, listBits_cons, unpairB_pairB, writeEntry_assign]
theorem emit_length (i p : ScratchBits) : (emit (pairB i p)).length = 6 * p.length + 3 := by
  simp only [emit, unpairB_pairB, pairB_length, writeEntry_length, List.length_nil]
  omega
def emitHead (packed : ScratchBits) : ScratchBits := emit (pairB (unpairB packed).1 (unpairB (unpairB packed).2).1)
theorem cpt_emitHead : PlainCPT emitHead := by
  unfold emitHead
  exact cpt_comp (cpt_pairB2 cpt_unpairB1 (cpt_unpairB1_1 cpt_unpairB2)) cpt_emit
def emitWidth (p : ScratchBits) : ScratchBits :=
  let triple := (p ++ p) ++ p
  (triple ++ triple) ++ [true, true, true]
theorem cpt_emitWidth {p : ScratchBits → ScratchBits} (h : PlainCPT p) : PlainCPT (fun s => emitWidth (p s)) := by
  have triple := cpt_app2 (cpt_app2 h h) h
  exact cpt_app2 (cpt_app2 triple triple) (cpt_const [true, true, true])
theorem emitWidth_length (p : ScratchBits) : (emitWidth p).length = 6 * p.length + 3 := by
  simp only [emitWidth, List.length_append, List.length_cons, List.length_nil]
  omega
def expand (packed : ScratchBits) : ScratchBits :=
  let i := (unpairB packed).1
  let pool := (unpairB packed).2
  Machine.listMap emitHead i pool pool (emitWidth (unpairB pool).1)
theorem cpt_expand : PlainCPT expand :=
  Machine.cpt_listMap cpt_emitHead cpt_unpairB1 cpt_unpairB2 cpt_unpairB2
    (cpt_emitWidth (cpt_unpairB1_1 cpt_unpairB2))
def ExactExpansion (n : ℕ) (exp : ScratchBits → ScratchBits) : Prop :=
  ∀ (v : Fin n) (l : List (Theory.Prefix n)),
    exp (pairB (un v.val) (encodePool l)) =
      encodePool (l.flatMap (fun p => (List.finRange 3).map (Theory.assign p v)))
theorem allEmits_exact {n : ℕ} (v : Fin n) (l : List (Theory.Prefix n)) :
    Machine.allEmits emitHead (un v.val) (l.map prefixTable) =
      encodePool (l.flatMap (fun p => (List.finRange 3).map (Theory.assign p v))) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, Machine.allEmits, emitHead, unpairB_pairB, listBits_cons, unpairB_pairB, emit_exact, ih]
    simp [encodePool, List.flatMap_cons, List.map_append, Machine.listBits_append]
theorem expand_exact (n : ℕ) : ExactExpansion n expand := by
  intro v l
  rw [expand, unpairB_pairB]
  unfold encodePool
  have cap : Machine.EmitLimit emitHead (un v.val) (l.map prefixTable)
      (emitWidth (unpairB (listBits (l.map prefixTable))).1).length := by
    intro prior current later eq
    have cur : current ∈ l.map prefixTable := by simp [eq]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp cur
    have head : (unpairB (listBits (l.map prefixTable))).1.length = 2 * n := by
      cases l with
      | nil => simp at hp
      | cons first rest => simp [listBits_cons, unpairB_pairB, prefixTable_length]
    rw [emitWidth_length, head, emitHead, unpairB_pairB, listBits_cons, unpairB_pairB, emit_length, prefixTable_length]
  rw [Machine.listMap_full _ _ _ _ cap]
  exact allEmits_exact v l
def state (mask counter pool : ScratchBits) : ScratchBits := pairB mask (pairB counter pool)
def maskOf (s : ScratchBits) : ScratchBits := (unpairB s).1
def counterOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).1
def poolOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).2
private theorem cpt_pool : PlainCPT poolOf := cpt_unpairB2_1 cpt_unpairB2
def step (exp : ScratchBits → ScratchBits) (s : ScratchBits) : ScratchBits :=
  let i := (counterOf s).tail
  state (maskOf s) i (sel (readFlag (maskOf s) i) (poolOf s) (exp (pairB i (poolOf s))))
theorem cpt_step {exp : ScratchBits → ScratchBits} (h : PlainCPT exp) : PlainCPT (step exp) := by
  have m : PlainCPT maskOf := cpt_unpairB1
  have i := cpt_tail1 (cpt_unpairB1_1 cpt_unpairB2)
  exact cpt_pairB2 m (cpt_pairB2 i (cpt_sel (cpt_readFlag m i) cpt_pool (cpt_comp (cpt_pairB2 i cpt_pool) h)))
def start (width mask : ScratchBits) : ScratchBits := state mask width (pairB (emptyPrefix width) [])
theorem cpt_start {w m : ScratchBits → ScratchBits} (hw : PlainCPT w) (hm : PlainCPT m) : PlainCPT (fun s => start (w s) (m s)) :=
  cpt_pairB2 hm (cpt_pairB2 hw (cpt_pairB2 (cpt_emptyPrefix hw) (cpt_const [])))
def candidateBound (width budget : ScratchBits) : ScratchBits :=
  let twice := width ++ width
  let square := mulU twice twice
  mulU (mulU square square) budget
theorem cpt_candidateBound {w b : ScratchBits → ScratchBits} (hw : PlainCPT w) (hb : PlainCPT b) : PlainCPT (fun s => candidateBound (w s) (b s)) := by
  have twice := cpt_app2 hw hw
  have square := cpt_mulU2 twice twice
  exact cpt_mulU2 (cpt_mulU2 square square) hb
theorem candidateBound_length (w b : ScratchBits) : (candidateBound w b).length = (2 * w.length) ^ 4 * b.length := by
  simp only [candidateBound, mulU, un_length, List.length_append, two_mul]
  ring
def capacity (width bound : ScratchBits) : ScratchBits :=
  let four := ((width ++ width) ++ width) ++ width
  (four ++ [true, true]) ++ mulU (four ++ [true]) bound
theorem cpt_capacity {w b : ScratchBits → ScratchBits} (hw : PlainCPT w) (hb : PlainCPT b) : PlainCPT (fun s => capacity (w s) (b s)) := by
  have four := cpt_app2 (cpt_app2 (cpt_app2 hw hw) hw) hw
  exact cpt_app2 (cpt_app2 four (cpt_const [true, true])) (cpt_mulU2 (cpt_app2 four (cpt_const [true])) hb)
theorem capacity_length (w b : ScratchBits) : (capacity w b).length = 4 * w.length + 2 + (4 * w.length + 1) * b.length := by
  simp only [capacity, mulU, List.length_append, List.length_cons, List.length_nil, un_length]
  ring
def run (exp : ScratchBits → ScratchBits) (width mask bound : ScratchBits) : ScratchBits :=
  poolOf (Machine.bounded (step exp) (capacity width bound) (start width mask) width)
theorem cpt_run {exp w m b : ScratchBits → ScratchBits} (h : PlainCPT exp) (hw : PlainCPT w) (hm : PlainCPT m) (hb : PlainCPT b) :
    PlainCPT (fun s => run exp (w s) (m s) (b s)) := by
  unfold run
  have loop := Machine.cpt_bounded (cpt_step h) (cpt_capacity hw hb) (cpt_start hw hm) hw
  exact cpt_comp (g := poolOf) loop cpt_pool
theorem step_exact {n : ℕ} (exp : ScratchBits → ScratchBits) (h : ExactExpansion n exp) (S : Finset (Fin n))
    (v : Fin n) (l : List (Theory.Prefix n)) :
    step exp (state (AnchorMachine.maskOf S) (un (v.val + 1)) (encodePool l)) =
      state (AnchorMachine.maskOf S) (un v.val)
      (encodePool (if v ∈ S then l.flatMap (fun p => (List.finRange 3).map (Theory.assign p v)) else l)) := by
  have tail : (un (v.val + 1)).tail = un v.val := rfl
  unfold step maskOf counterOf poolOf
  simp only [state, unpairB_pairB, tail]
  rw [readFlag_eq, un_length, AnchorMachine.maskOf_read]
  rw [h v l]
  by_cases inside : v ∈ S <;> simp [inside, bflag, sel]
def suffix {n : ℕ} (S : Finset (Fin n)) (k : ℕ) : List (Fin n) :=
  ((List.finRange n).drop k).filter (fun v => decide (v ∈ S))
theorem suffix_next {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    suffix S v.val = if v ∈ S then v :: suffix S (v.val + 1) else suffix S (v.val + 1) := by
  unfold suffix
  have bound : v.val < (List.finRange n).length := by simpa only [List.length_finRange] using v.isLt
  rw [List.drop_eq_getElem_cons bound]
  by_cases inside : v ∈ S <;> simp [inside]
theorem iterate_exact {n : ℕ} (exp : ScratchBits → ScratchBits) (h : ExactExpansion n exp) (S : Finset (Fin n))
    (j : ℕ) (bound : j ≤ n) :
    (step exp)^[j] (start (un n) (AnchorMachine.maskOf S)) =
      state (AnchorMachine.maskOf S) (un (n - j))
        (encodePool (Theory.seedPrefixes (suffix S (n - j)))) := by
  induction j with
  | zero =>
    have empty : suffix S n = [] := by
      unfold suffix
      rw [List.drop_eq_nil_of_le (by simp)]
      rfl
    simp [empty, start, emptyPrefix_exact, encodePool, listBits_cons, Theory.seedPrefixes]
  | succ j ih =>
    let v : Fin n := ⟨n - (j + 1), by omega⟩
    have more : n - j = v.val + 1 := by dsimp [v]; omega
    rw [Function.iterate_succ_apply', ih (by omega), more, step_exact exp h S v]
    change state (AnchorMachine.maskOf S) (un v.val) _ =
      state (AnchorMachine.maskOf S) (un v.val) (encodePool (Theory.seedPrefixes (suffix S v.val)))
    rw [suffix_next S v]
    by_cases here : v ∈ S <;> simp [here, Theory.seedPrefixes]
theorem suffix_length {n : ℕ} (S : Finset (Fin n)) (k : ℕ) : (suffix S k).length ≤ S.card := by
  have ds : ((List.finRange n).drop k).Nodup := (List.nodup_finRange n).drop
  have nodup : (suffix S k).Nodup := ds.filter _
  rw [← List.toFinset_card_of_nodup nodup]
  apply Finset.card_le_card
  intro x hx
  have present := List.mem_filter.mp (List.mem_toFinset.mp hx)
  exact of_decide_eq_true present.2
theorem encodePool_length {n : ℕ} (l : List (Theory.Prefix n)) : (encodePool l).length = (4 * n + 1) * l.length := by
  simp [encodePool, Machine.listBits_length, List.map_map, Function.comp_def, prefixTable_length, List.map_const']
  ring
theorem iteration_fits {n : ℕ} (exp : ScratchBits → ScratchBits) (h : ExactExpansion n exp) (S : Finset (Fin n))
    (bound : ScratchBits) (allowed : 3 ^ S.card ≤ bound.length) (j : ℕ) (hj : j ≤ (un n).length) :
    ((step exp)^[j] (start (un n) (AnchorMachine.maskOf S))).length ≤ (capacity (un n) bound).length := by
  simp only [un_length] at hj
  rw [iterate_exact exp h S j hj, state, pairB_length, pairB_length, AnchorMachine.maskOf_length,
    un_length, encodePool_length, Theory.seedPrefixes_length, capacity_length, un_length]
  have expBound := (Nat.pow_le_pow_right (by decide) (suffix_length S (n - j))).trans allowed
  have encoded := Nat.mul_le_mul_left (4 * n + 1) expBound
  omega
theorem run_exact {n : ℕ} (exp : ScratchBits → ScratchBits) (h : ExactExpansion n exp) (S : Finset (Fin n))
    (bound : ScratchBits) (allowed : 3 ^ S.card ≤ bound.length) :
    run exp (un n) (AnchorMachine.maskOf S) bound = encodePool (Theory.prefixesFor S) := by
  unfold run
  rw [Machine.bounded_of_fits _ _ _ _ (fun j _ hj => iteration_fits exp h S bound allowed j hj),
    un_length, iterate_exact exp h S n le_rfl]
  simp [poolOf, state, unpairB_pairB, suffix, Theory.prefixesFor]
def guarded (width budget anchors uncovered : ScratchBits) : ScratchBits :=
  let base := List.zipWith (· || ·) anchors uncovered
  sel (BranchGuard.uncoveredFits budget uncovered) [] (run expand width base (candidateBound width budget))
theorem cpt_guarded {w b a u : ScratchBits → ScratchBits} (hw : PlainCPT w) (hb : PlainCPT b) (ha : PlainCPT a) (hu : PlainCPT u) :
    PlainCPT (fun s => guarded (w s) (b s) (a s) (u s)) :=
  cpt_sel (BranchGuard.cpt_uncoveredFits hb hu) (cpt_const [])
    (cpt_run cpt_expand hw (cpt_zipWith (· || ·) ha hu) (cpt_candidateBound hw hb))
theorem guarded_anchors {n : ℕ} [NeZero n] (adj : Fin n → Fin n → Prop) [DecidableRel adj] (b : ℕ) :
    let parts := Theory.anchors adj (2 * (n.log2 + 1))
    guarded (un n) (un b) (AnchorMachine.maskOf parts.1) (AnchorMachine.maskOf parts.2) =
      if 3 ^ parts.2.card ≤ b then encodePool (Theory.prefixesFor (parts.1 ∪ parts.2)) else [] := by
  let parts := Theory.anchors adj (2 * (n.log2 + 1))
  change guarded (un n) (un b) (AnchorMachine.maskOf parts.1) (AnchorMachine.maskOf parts.2) =
    (if 3 ^ parts.2.card ≤ b then encodePool (Theory.prefixesFor (parts.1 ∪ parts.2)) else [])
  dsimp only [guarded]
  rw [BranchGuard.uncoveredFits_theory, mask_or]
  by_cases ok : 3 ^ parts.2.card ≤ b
  · have enough : (Theory.prefixesFor (parts.1 ∪ parts.2)).length ≤ (2 * n) ^ 4 * b :=
      Theory.guarded_seed_count adj b ok
    have count : 3 ^ (parts.1 ∪ parts.2).card ≤ (candidateBound (un n) (un b)).length := by
      rw [candidateBound_length, un_length, un_length]
      rwa [Theory.prefixesFor_length] at enough
    rw [decide_eq_true ok, ite_eq_left ok]
    exact run_exact expand (expand_exact n) _ _ count
  · rw [decide_eq_false ok, ite_eq_right ok]
    rfl
def fromAnchors (s : ScratchBits) : ScratchBits :=
  let data := (unpairB s).2
  sel s [] (guarded (AnchorMachine.widthOf data) (unpairB s).1
    (AnchorMachine.anchorsOf data) (AnchorMachine.uncoveredOf data))
theorem cpt_fromAnchors : PlainCPT fromAnchors := by
  have graph := cpt_unpairB1_1 cpt_unpairB2
  have masks := cpt_unpairB2_1 cpt_unpairB2
  have width := cpt_unpairB1_1 graph
  have a := cpt_unpairB1_1 masks
  have u := cpt_unpairB2_1 masks
  exact cpt_sel cpt_id (cpt_const []) (cpt_guarded width cpt_unpairB1 a u)
def fromInput (p : ℕ × ℕ × ScratchBits) : ScratchBits := fromAnchors (AnchorMachine.fromInput p)
theorem fromInput_theory {n : ℕ} [NeZero n] (b : ℕ) (x : ScratchBits) (fits : n ≤ x.length + 1) :
    let parts := Theory.anchors (Theory.inputAdj n x) (2 * (n.log2 + 1))
    fromInput (b, n, x) =
      if 3 ^ parts.2.card ≤ b then encodePool (Theory.prefixesFor (parts.1 ∪ parts.2)) else [] := by
  let parts := Theory.anchors (Theory.inputAdj n x) (2 * (n.log2 + 1))
  have ne : pairB (un b) (AnchorMachine.packedTheory x parts) ≠ [] := by simp [pairB]
  rw [fromInput, AnchorMachine.fromInput_theory b x fits, fromAnchors]
  rw [sel, ite_eq_right ne]
  simp only [unpairB_pairB, AnchorMachine.widthOf, AnchorMachine.anchorsOf,
    AnchorMachine.uncoveredOf, AnchorMachine.graphOf, AnchorMachine.packedTheory, AnchorMachine.pack]
  exact guarded_anchors (Theory.inputAdj n x) b
end SeedMachine

namespace FrontierMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open Machine
def expandItem (s : Bits) : Bits :=
  let ctx := (unpairB s).1
  let n := (unpairB ctx).1
  let i := (unpairB ctx).2
  let w := nextItem s
  let copy := pairB w []
  let present := MaskMachine.readFlag (PrefixMachine.presence w) i
  sel (n.drop i.length) copy (sel present (SeedMachine.emit (pairB i w)) copy)
set_option maxHeartbeats 1000000 in
theorem cpt_expandItem : Plain expandItem := by
  have n := cpt_unpairB1_1 cpt_unpairB1
  have i := cpt_unpairB2_1 cpt_unpairB1
  have copy := cpt_pairB2 cpt_nextItem (cpt_const [])
  have present := MaskMachine.cpt_readFlag (cpt_comp cpt_nextItem PrefixMachine.cpt_presence) i
  have paint := cpt_comp (cpt_pairB2 i cpt_nextItem) SeedMachine.cpt_emit
  exact cpt_sel (EdgeMachine.cpt_drop n i) copy (cpt_sel present paint copy)
def expandList (n i raw : Bits) : Bits :=
  listMap expandItem (pairB n i) raw raw (SeedMachine.emitWidth (n ++ n))
theorem cpt_expandList {n i r : Bits → Bits} (hn : Plain n) (hi : Plain i) (hr : Plain r) :
    Plain (fun s => expandList (n s) (i s) (r s)) :=
  cpt_listMap cpt_expandItem (cpt_pairB2 hn hi) hr hr (SeedMachine.cpt_emitWidth (cpt_app2 hn hn))
private theorem readPresence {n : ℕ} (p : Theory.Prefix n) (v : Fin n) :
    MaskMachine.readFlag (PrefixMachine.presence (DomainMachine.prefixTable p)) (un v.val) =
      bflag (p v).isSome := by
  rw [MaskMachine.readFlag_eq, un_length, PrefixMachine.presence_exact, AnchorMachine.maskOf_read]
  have eq : (v ∈ Finset.univ.filter (fun v => (p v).isSome)) ↔ (p v).isSome = true := by simp
  simp only [eq, Bool.decide_coe]
theorem expandItem_exact {n : ℕ} (j : ℕ) (p : Theory.Prefix n) (l : List Bits) :
    expandItem (pairB (pairB (un n) (un j)) (listBits (DomainMachine.prefixTable p :: l))) =
      encodedPrefixes (Theory.extendPrefix j p) := by
  simp only [expandItem, unpairB_pairB, nextItem_pair]
  by_cases within : j < n
  · have nonempty : (un n).drop (un j).length ≠ [] := by
      rw [un_length]
      exact fun empty => (Nat.not_le_of_gt within) (by simpa using List.drop_eq_nil_iff.mp empty)
    let jFin : Fin n := ⟨j, within⟩
    have sound : MaskMachine.readFlag (PrefixMachine.presence (DomainMachine.prefixTable p)) (un j) =
        bflag (p jFin).isSome := readPresence p jFin
    rw [sound]
    simp only [sel, nonempty, ite_false, Theory.extendPrefix, within, dite_true]
    cases h : (p jFin).isSome
    · simpa [h, bflag, jFin, SeedMachine.encodePool, encodedPrefixes] using SeedMachine.emit_exact jFin p
    · simp [h, bflag, encodedPrefixes, listBits_cons, jFin]
  · have empty : (un n).drop (un j).length = [] := by
      rw [un_length]
      exact List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt within)
    simp [empty, sel, Theory.extendPrefix, within, encodedPrefixes, listBits_cons]
private theorem expandItem_length {n : ℕ} (j : ℕ) (p : Theory.Prefix n) (l : List Bits) :
    (expandItem (pairB (pairB (un n) (un j)) (listBits (DomainMachine.prefixTable p :: l)))).length ≤
      (SeedMachine.emitWidth (un n ++ un n)).length := by
  simp only [expandItem, unpairB_pairB, nextItem_pair]
  unfold sel
  split_ifs <;> simp only [SeedMachine.emit_length, SeedMachine.emitWidth_length, List.length_append,
    un_length, PrefixMachine.prefixTable_length, pairB_length, List.length_nil] <;> omega
theorem expandList_exact {n : ℕ} (j : ℕ) (l : List (Theory.Prefix n)) :
    expandList (un n) (un j) (encodedPrefixes l) =
      encodedPrefixes (l.flatMap (Theory.extendPrefix j)) := by
  have fits : EmitLimit expandItem (pairB (un n) (un j)) (l.map DomainMachine.prefixTable)
      (SeedMachine.emitWidth (un n ++ un n)).length := by
    intro prior w later eq
    have member : w ∈ l.map DomainMachine.prefixTable := by rw [eq]; simp
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp member
    exact expandItem_length j p later
  rw [expandList, listMap_full _ _ _ _ fits]
  clear fits
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, allEmits, expandItem_exact, ih, List.flatMap_cons,
      encodedPrefixes, List.map_append, listBits_append]
end FrontierMachine

namespace FrontierMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open Machine
def state (context stage data : Bits) : Bits := pairB context (pairB stage data)
def contextOf (s : Bits) : Bits := (unpairB s).1
def stageOf (s : Bits) : Bits := (unpairB (unpairB s).2).1
def poolOf (s : Bits) : Bits := (unpairB (unpairB s).2).2
def cptContext (context stage : Bits) : Bits :=
  pruneContext (pruneWidth context) (pruneGraph context) (pruneBase context) stage
private theorem cpt_pruneWidth : Plain pruneWidth := cpt_unpairB1
private theorem cpt_pruneGraph : Plain pruneGraph := cpt_unpairB1_1 cpt_unpairB2
private theorem cpt_pruneBase : Plain pruneBase := cpt_unpairB1_1 (cpt_unpairB2_1 cpt_unpairB2)
private theorem cpt_pruneStage : Plain pruneStage := cpt_unpairB2_1 (cpt_unpairB2_1 cpt_unpairB2)
theorem cpt_cptContext {c i : Bits → Bits} (hc : Plain c) (hi : Plain i) :
    Plain (fun s => cptContext (c s) (i s)) :=
  cpt_pairB2 (cpt_comp hc cpt_pruneWidth)
    (cpt_pairB2 (cpt_comp hc cpt_pruneGraph) (cpt_pairB2 (cpt_comp hc cpt_pruneBase) hi))
def step (s : Bits) : Bits :=
  let c := contextOf s
  let i := stageOf s
  let next := true :: i
  let expanded := expandList (pruneWidth c) i (poolOf s)
  state c next (runPrune (cptContext c next) (pruneStage c) expanded)
set_option maxHeartbeats 1000000 in
theorem cpt_step : Plain step := by
  have c : Plain contextOf := cpt_unpairB1
  have i : Plain stageOf := cpt_unpairB1_1 cpt_unpairB2
  have data : Plain poolOf := cpt_unpairB2_1 cpt_unpairB2
  have next := cpt_cons1 true i
  have expanded := cpt_expandList (cpt_comp c cpt_pruneWidth) i data
  exact cpt_pairB2 c (cpt_pairB2 next (cpt_runPrune (cpt_cptContext c next)
    (cpt_comp c cpt_pruneStage) expanded))
def start (c seed : Bits) : Bits :=
  state c [] (runPrune (cptContext c []) (pruneStage c) seed)
theorem cpt_start {c l : Bits → Bits} (hc : Plain c) (hl : Plain l) : Plain (fun s => start (c s) (l s)) := by
  have nil := cpt_const []
  exact cpt_pairB2 hc (cpt_pairB2 nil
    (cpt_runPrune (cpt_cptContext hc nil) (cpt_comp hc cpt_pruneStage) hl))
def stateCap (c : Bits) : Bits :=
  let n := pruneWidth c
  let cap := pruneStage c
  let cell := mulU n (un 4) ++ [true]
  c ++ c ++ n ++ n ++ [true, true] ++ mulU cap cell
private theorem cpt_stateCap : Plain stateCap := by
  have cell := cpt_app2 (cpt_mulU2 cpt_pruneWidth (cpt_const (un 4))) (cpt_const [true])
  have init := cpt_app2 (cpt_app2 (cpt_app2 cpt_id cpt_id) cpt_pruneWidth) cpt_pruneWidth
  exact cpt_app2 (cpt_app2 init (cpt_const [true,true])) (cpt_mulU2 cpt_pruneStage cell)
def run (c seed : Bits) : Bits :=
  poolOf (bounded step (stateCap c) (start c seed) (pruneWidth c))
theorem cpt_run {c l : Bits → Bits} (hc : Plain c) (hl : Plain l) : Plain (fun s => run (c s) (l s)) := by
  have hit := cpt_bounded cpt_step (cpt_comp hc cpt_stateCap) (cpt_start hc hl) (cpt_comp hc cpt_pruneWidth)
  exact cpt_comp hit (cpt_unpairB2_1 cpt_unpairB2)
private theorem encodePool_length {n : ℕ} (l : List (Theory.Prefix n)) :
    (encodedPrefixes l).length = (4 * n + 1) * l.length := by
  induction l with
  | nil => simp [encodedPrefixes]
  | cons p l ih =>
    simp only [encodedPrefixes, List.map_cons, listBits_cons, pairB_length,
      PrefixMachine.prefixTable_length, List.length_cons, Nat.mul_succ] at *
    omega
abbrev model {n : ℕ} (x : Bits) (S : Finset (Fin n)) (cap : ℕ) (seed : List (Theory.Prefix n)) :=
  Theory.frontier Theory.extendPrefix (Theory.keepPrefix Theory.actualOracle (Theory.inputAdj n x) S) cap seed
private theorem rebuildContext {n : ℕ} (x : Bits) (S : Finset (Fin n)) (cap i : ℕ) :
    cptContext (naturalContext x S cap) (un i) = naturalContext x S i := by
  simp [cptContext, naturalContext, pruneContext, pruneWidth, pruneBase, pruneGraph, unpairB_pairB]
private theorem natWidth {n : ℕ} (x : Bits) (S : Finset (Fin n)) (cap : ℕ) :
    pruneWidth (naturalContext x S cap) = un n := by
  simp [naturalContext, pruneWidth, pruneContext, unpairB_pairB]
private theorem natCap {n : ℕ} (x : Bits) (S : Finset (Fin n)) (cap : ℕ) :
    pruneStage (naturalContext x S cap) = un cap := by
  simp [naturalContext, pruneStage, pruneContext, unpairB_pairB]
theorem step_model {n : ℕ} (x : Bits) (S : Finset (Fin n)) (cap i : ℕ)
    (l : List (Theory.Prefix n)) :
    step (state (naturalContext x S cap) (un i) (encodedPrefixes l)) =
      state (naturalContext x S cap) (un (i + 1))
        (encodedPrefixes (Theory.prune (Theory.keepPrefix Theory.actualOracle (Theory.inputAdj n x) S (i + 1))
          cap (l.flatMap (Theory.extendPrefix i)))) := by
  simp only [step, state, contextOf, stageOf, poolOf, unpairB_pairB, natWidth, natCap, ← un_succ]
  rw [expandList_exact, rebuildContext, runPrune_exact]
theorem iter_model {n : ℕ} (x : Bits) (S : Finset (Fin n)) (cap : ℕ) (seed : List (Theory.Prefix n))
    (j : ℕ) :
    step^[j] (start (naturalContext x S cap) (encodedPrefixes seed)) =
      state (naturalContext x S cap) (un j) (encodedPrefixes (model x S cap seed j)) := by
  induction j with
  | zero =>
    simp only [start, model, Theory.frontier, Function.iterate_zero_apply]
    rw [show ([] : Bits) = un 0 from rfl, rebuildContext, natCap, runPrune_exact]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, step_model]
    rfl
theorem run_exact {n : ℕ} (x : Bits) (S : Finset (Fin n)) (cap : ℕ) (seed : List (Theory.Prefix n)) :
    run (naturalContext x S cap) (encodedPrefixes seed) = encodedPrefixes (model x S cap seed n) := by
  let context := naturalContext x S cap
  have fits : ∀ j, 0 < j → j ≤ (un n).length →
      (step^[j] (start context (encodedPrefixes seed))).length ≤ (stateCap context).length := by
    intro j _ hj
    have bound := Theory.frontier_length Theory.extendPrefix
      (Theory.keepPrefix Theory.actualOracle (Theory.inputAdj n x) S) cap seed j
    have grow : (4 * n + 1) * (model x S cap seed j).length ≤ (4 * n + 1) * cap :=
      Nat.mul_le_mul_left _ bound
    dsimp only [context]
    rw [iter_model]
    simp only [state, stateCap, pairB_length, encodePool_length, natWidth, natCap, mulU, un_length,
      List.length_append, List.length_cons, List.length_nil] at *
    rw [Nat.mul_comm n 4, Nat.mul_comm cap (4 * n + 1)]
    omega
  rw [run, natWidth, bounded_of_fits _ _ _ _ fits, un_length, iter_model]
  simp [poolOf, state, unpairB_pairB]
end FrontierMachine

namespace WordMachine
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal

open Machine (Bits Plain)
def total (c : Fin 3) (b : Bool) : ℕ := c.val + if b then 3 else 0
def carry (c : Fin 3) (b : Bool) : Fin 3 :=
  ⟨total c b / 2, by have := c.isLt; cases b <;> simp [total] <;> omega⟩
def output (c : Fin 3) (b : Bool) : Bool := decide (total c b % 2 = 1)
def mulBits (c : Fin 3) : Bits → Bits
  | [] => Nat.bits c.val
  | b :: l => output c b :: mulBits (carry c b) l
private theorem carry_identity (b : Bool) (n : ℕ) (c : Fin 3) :
    3 * Nat.bit b n + c.val = Nat.bit (output c b) (3 * n + (carry c b).val) := by
  cases b
  · by_cases h : c.val % 2 = 1 <;> simp [Nat.bit, output, carry, total, h] <;> omega
  · by_cases h : (c.val + 3) % 2 = 1 <;> simp [Nat.bit, output, carry, total, h] <;> omega
theorem mulBits_bits (n : ℕ) (c : Fin 3) :
    mulBits c (Nat.bits n) = Nat.bits (3 * n + c.val) := by
  induction n using Nat.binaryRec' generalizing c with
  | zero => simp [mulBits]
  | bit b n nonzero ih =>
    rw [Nat.bits_append_bit _ _ nonzero, mulBits, carry_identity, Nat.bits_append_bit]
    · rw [ih]
    · intro impossible
      have n0 : n = 0 := by omega
      have bitTrue := nonzero n0
      rw [bitTrue] at impossible
      simp only [carry, total, ite_true] at impossible
      omega
inductive Phase
  | marker
  | digit
  | second
  | finish
  | done
  deriving DecidableEq
instance : Fintype Phase :=
  Fintype.ofList [.marker, .digit, .second, .finish, .done] (fun p => by cases p <;> simp)
abbrev State := Fin 3 × Phase
def mulTransition : State → Bool → State × Option Bool × Option Bool
  | (c, .marker), true => ((c, .digit), some true, none)
  | (c, .marker), false =>
      if c = 0 then ((c, .done), some false, none)
      else ((c, if c = 1 then .finish else .second), some true, some (decide (c = 1)))
  | (c, .digit), b => ((carry c b, .marker), some (output c b), none)
  | (c, .second), _ => ((c, .finish), some true, some true)
  | (c, .finish), _ => ((c, .finish), none, none)
  | (c, .done), _ => ((c, .done), none, none)
def mulEnd : State → Option Bool
  | (_, .finish) => some false
  | _ => none
def digitCode (l : Bits) : Bits := l.flatMap (fun b => [true, b]) ++ [false]
def multiply (c : Fin 3) (input : Bits) : Bits :=
  fstRun2 mulTransition mulEnd (c, .marker) (input ++ [false])
theorem cpt_multiply (c : Fin 3) : Plain (multiply c) := by
  have run : Plain (fstRun2 mulTransition mulEnd (c, .marker)) :=
    fst2_polyTime _ _ _ mulTransition mulEnd (c, .marker) (fun _ => rfl)
  unfold multiply
  exact cpt_comp (cpt_app2 cpt_id (cpt_const [false])) run
private theorem mulRun_digitCode (c : Fin 3) (l : Bits) :
    multiply c (digitCode l) = digitCode (mulBits c l) := by
  induction l generalizing c with
  | nil => fin_cases c <;> decide +kernel
  | cons b l ih =>
    simp only [multiply, digitCode, List.flatMap_cons, mulBits, List.cons_append,
      List.nil_append, fstRun2, mulTransition, Option.toList_some, Option.toList_none,
      List.append_nil, List.nil_append] at ih ⊢
    rw [ih]
theorem multiply_encode (c : Fin 3) (n : ℕ) :
    multiply c (encodeNat n) = encodeNat (3 * n + c.val) := by
  change multiply c (digitCode n.bits) = digitCode ((3 * n + c.val).bits)
  rw [mulRun_digitCode, mulBits_bits]
def extra : Phase → ℕ
  | .marker | .digit => 3
  | .second => 2
  | .finish => 1
  | .done => 0
private theorem mulRun_length (q : State) (l : Bits) :
    (fstRun2 mulTransition mulEnd q l).length ≤ l.length + extra q.2 := by
  induction l generalizing q with
  | nil =>
    obtain ⟨c, p⟩ := q
    cases p <;> simp [fstRun2, mulEnd, extra]
  | cons b l ih =>
    obtain ⟨c, p⟩ := q
    cases p with
    | marker =>
      cases b
      · by_cases zero : c = 0
        · have bound := ih (c, Phase.done)
          simp [fstRun2, mulTransition, extra, zero] at *
          omega
        · by_cases one : c = 1
          · have bound := ih (c, Phase.finish)
            simp [fstRun2, mulTransition, extra, zero, one] at *
            omega
          · have bound := ih (c, Phase.second)
            simp [fstRun2, mulTransition, extra, zero, one] at *
            omega
      · have bound := ih (c, Phase.digit)
        simp [fstRun2, mulTransition, extra] at *
        omega
    | digit =>
      have bound := ih (carry c b, Phase.marker)
      simp [fstRun2, mulTransition, extra] at *
      omega
    | second =>
      have bound := ih (c, Phase.finish)
      simp [fstRun2, mulTransition, extra] at *
      omega
    | finish =>
      have bound := ih (c, Phase.finish)
      simp [fstRun2, mulTransition, extra] at *
      omega
    | done =>
      have bound := ih (c, Phase.done)
      simp [fstRun2, mulTransition, extra] at *
      omega
theorem multiply_length (c : Fin 3) (l : Bits) : (multiply c l).length ≤ l.length + 4 := by
  have bound := mulRun_length (c, Phase.marker) (l ++ [false])
  simpa [multiply, extra, Nat.add_assoc] using bound
end WordMachine

namespace WordOutput
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.Library.SearchHelpers.TwoSat (cpt_eqF)

open ClauseMachine DomainMachine
def shadeOf (d : ScratchBits) : Theory.Shade := if d = colourCode 2 then 2 else if d = colourCode 1 then 1 else 0
def multiplyDigit (d acc : ScratchBits) : ScratchBits :=
  sel (bflag (decide (d = colourCode 2)))
    (sel (bflag (decide (d = colourCode 1))) (WordMachine.multiply 0 acc) (WordMachine.multiply 1 acc))
    (WordMachine.multiply 2 acc)
theorem multiplyDigit_eq (d acc : ScratchBits) : multiplyDigit d acc = WordMachine.multiply (shadeOf d) acc := by
  unfold multiplyDigit shadeOf
  by_cases two : d = colourCode 2
  · rw [decide_eq_true two, ite_eq_left two]
    rfl
  · rw [decide_eq_false two, ite_eq_right two]
    by_cases one : d = colourCode 1
    · rw [decide_eq_true one, ite_eq_left one]
      rfl
    · rw [decide_eq_false one, ite_eq_right one]
      rfl
theorem shadeOf_code (c : Option Theory.Shade) : shadeOf (DomainMachine.code c) = c.getD 0 := by
  cases c with
  | none => decide +kernel
  | some c => fin_cases c <;> decide +kernel
theorem cpt_multiplyDigit {d a : ScratchBits → ScratchBits} (hd : PlainCPT d) (ha : PlainCPT a) : PlainCPT (fun s => multiplyDigit (d s) (a s)) :=
  cpt_sel (cpt_eqF hd (cpt_const (colourCode 2)))
    (cpt_sel (cpt_eqF hd (cpt_const (colourCode 1)))
      (cpt_comp ha (WordMachine.cpt_multiply 0)) (cpt_comp ha (WordMachine.cpt_multiply 1)))
    (cpt_comp ha (WordMachine.cpt_multiply 2))
theorem multiplyDigit_length (d a : ScratchBits) : (multiplyDigit d a).length ≤ a.length + 4 := by
  rw [multiplyDigit_eq]
  exact WordMachine.multiply_length _ _
def state (fixed counter acc : ScratchBits) : ScratchBits := pairB fixed (pairB counter acc)
def fixedOf (s : ScratchBits) : ScratchBits := (unpairB s).1
def counterOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).1
def accOf (s : ScratchBits) : ScratchBits := (unpairB (unpairB s).2).2
private theorem cpt_acc : PlainCPT accOf := cpt_unpairB2_1 cpt_unpairB2
def step (s : ScratchBits) : ScratchBits :=
  let idx := (counterOf s).tail
  state (fixedOf s) idx (multiplyDigit (colourAt (fixedOf s) idx) (accOf s))
theorem cpt_step : PlainCPT step := by
  have fixed : PlainCPT fixedOf := cpt_unpairB1
  have idx := cpt_tail1 (cpt_unpairB1_1 cpt_unpairB2)
  exact cpt_pairB2 fixed (cpt_pairB2 idx (cpt_multiplyDigit (cpt_colourAt fixed idx) cpt_acc))
theorem step_growth (s : ScratchBits) : (step s).length ≤ s.length + 6 := by
  have out := InputMachine.repack_length s
  have mid := InputMachine.repack_length (unpairB s).2
  rw [pairB_length] at out mid
  have bit := multiplyDigit_length (colourAt (fixedOf s) (counterOf s).tail) (accOf s)
  simp only [step, state, pairB_length, fixedOf, counterOf, accOf, List.length_tail] at *
  omega
def binaryWord (width fixed : ScratchBits) : ScratchBits := accOf (step^[width.length] (state fixed width (encodeNat 0)))
theorem cpt_binaryWord {w f : ScratchBits → ScratchBits} (hw : PlainCPT w) (hf : PlainCPT f) : PlainCPT (fun s => binaryWord (w s) (f s)) := by
  have init := cpt_pairB2 hf (cpt_pairB2 hw (cpt_const (encodeNat 0)))
  exact cpt_comp (g := accOf) (cpt_iterGrow cpt_step 6 step_growth hw init) cpt_acc
theorem step_acc_growth (s : ScratchBits) : (accOf (step s)).length ≤ (accOf s).length + 4 := by
  conv_lhs => simp only [step, state, accOf, unpairB_pairB]
  exact multiplyDigit_length _ _
theorem iter_acc_growth (s : ScratchBits) (j : ℕ) : (accOf (step^[j] s)).length ≤ (accOf s).length + 4 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have grow := step_acc_growth (step^[j] s)
    omega
theorem binaryWord_length (w fixed : ScratchBits) : (binaryWord w fixed).length ≤ 4 * w.length + 1 := by
  have bound := iter_acc_growth (state fixed w (encodeNat 0)) w.length
  simpa [binaryWord, accOf, state, unpairB_pairB, encodeNat, Nat.add_comm] using bound
theorem step_exact {n : ℕ} (p : Theory.Prefix n) (v : Fin n) (prev : ℕ) :
    step (state (prefixTable p) (un (v.val + 1)) (encodeNat prev)) =
      state (prefixTable p) (un v.val) (encodeNat (3 * prev + (Theory.finish p v).val)) := by
  have drop : (un (v.val + 1)).tail = un v.val := rfl
  simp only [step, state, fixedOf, counterOf, accOf, unpairB_pairB, drop]
  rw [colourAt_prefix, multiplyDigit_eq, shadeOf_code, WordMachine.multiply_encode]
  rfl
def horner : List ℕ → ℕ
  | [] => 0
  | c :: rest => 3 * horner rest + c
theorem horner_ofFn {n : ℕ} (f : Fin n → ℕ) :
    horner (List.ofFn f) = ∑ v : Fin n, f v * 3 ^ v.val := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [List.ofFn_succ, horner, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    ring
theorem iterate_exact {n : ℕ} (p : Theory.Prefix n) (j : ℕ) (bound : j ≤ n) :
    step^[j] (state (prefixTable p) (un n) (encodeNat 0)) =
      state (prefixTable p) (un (n - j))
      (encodeNat (horner (((List.finRange n).drop (n - j)).map (fun v => (Theory.finish p v).val)))) := by
  induction j with
  | zero =>
    have endOf : (List.finRange n).drop n = [] := List.drop_eq_nil_of_le (by simp)
    simp [endOf, horner]
  | succ j ih =>
    let v : Fin n := ⟨n - (j + 1), by omega⟩
    have more : n - j = v.val + 1 := by dsimp [v]; omega
    rw [Function.iterate_succ_apply', ih (by omega), more, step_exact p v]
    have index : v.val < (List.finRange n).length := by simpa only [List.length_finRange] using v.isLt
    have cut : (List.finRange n).drop v.val = v :: (List.finRange n).drop (v.val + 1) := by
      rw [List.drop_eq_getElem_cons index]
      simp
    change state _ (un v.val) _ = state _ (un v.val)
      (encodeNat (horner (((List.finRange n).drop v.val).map (fun w => (Theory.finish p w).val))))
    rw [cut]
    rfl
theorem binaryWord_exact {n : ℕ} (p : Theory.Prefix n) :
    binaryWord (un n) (prefixTable p) = encodeNat (Theory.word (Theory.finish p)) := by
  rw [binaryWord, un_length, iterate_exact p n le_rfl]
  simp only [Nat.sub_self, List.drop_zero, state, accOf, unpairB_pairB]
  rw [List.finRange, List.map_ofFn, horner_ofFn]
  rfl
end WordOutput

namespace WordOutput
open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal

open Machine (listBits listBits_cons listBits_append)
open DomainMachine (prefixTable)
def emitToken (s : ScratchBits) : ScratchBits := pairB (binaryWord (unpairB s).1 (Machine.nextItem s)) []
theorem cpt_emitToken : PlainCPT emitToken :=
  cpt_pairB2 (cpt_binaryWord cpt_unpairB1 Machine.cpt_nextItem) (cpt_const [])
def tokenWidth (width : ScratchBits) : ScratchBits :=
  let twice := width ++ width
  let four := twice ++ twice
  (four ++ four) ++ [true, true, true]
theorem cpt_tokenWidth {w : ScratchBits → ScratchBits} (hw : PlainCPT w) : PlainCPT (fun s => tokenWidth (w s)) := by
  have twice := cpt_app2 hw hw
  have four := cpt_app2 twice twice
  exact cpt_app2 (cpt_app2 four four) (cpt_const [true, true, true])
theorem tokenWidth_length (w : ScratchBits) : (tokenWidth w).length = 8 * w.length + 3 := by
  simp only [tokenWidth, List.length_append, List.length_cons, List.length_nil]
  omega
def mapWords (width raw : ScratchBits) : ScratchBits := Machine.listMap emitToken width raw raw (tokenWidth width)
theorem cpt_mapWords {w r : ScratchBits → ScratchBits} (hw : PlainCPT w) (hr : PlainCPT r) : PlainCPT (fun s => mapWords (w s) (r s)) :=
  Machine.cpt_listMap cpt_emitToken hw hr hr (cpt_tokenWidth hw)
theorem token_limit (width : ScratchBits) (entries : List ScratchBits) : Machine.EmitLimit emitToken width entries (tokenWidth width).length := by
  intro prior p next _
  simp only [emitToken, Machine.nextItem_pair, unpairB_pairB, pairB_length, List.length_nil, tokenWidth_length]
  have len := binaryWord_length width p
  omega
theorem mapWords_exact (width : ScratchBits) (entries : List ScratchBits) :
    mapWords width (listBits entries) = listBits (entries.map (binaryWord width)) := by
  rw [mapWords, Machine.listMap_full _ _ _ _ (token_limit width entries)]
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rw [List.map_cons, Machine.allEmits, emitToken, unpairB_pairB, Machine.nextItem_pair, ih]
    simp [listBits_cons, pairB, List.append_assoc]
def flattenWords (raw : ScratchBits) : ScratchBits := Machine.listMap Machine.nextItem [] raw raw raw
theorem cpt_flattenWords : PlainCPT flattenWords :=
  Machine.cpt_listMap Machine.cpt_nextItem (cpt_const []) cpt_id cpt_id cpt_id
theorem flatten_token_limit (entries : List ScratchBits) : Machine.EmitLimit Machine.nextItem [] entries (listBits entries).length := by
  intro before cur after eq
  rw [Machine.nextItem_pair, eq, listBits_append, listBits_cons, List.length_append, pairB_length]
  omega
theorem flattenWords_exact (entries : List ScratchBits) : flattenWords (listBits entries) = entries.flatten := by
  rw [flattenWords, Machine.listMap_full _ _ _ _ (flatten_token_limit entries)]
  induction entries with
  | nil => rfl
  | cons a r ih => simp [Machine.allEmits, Machine.nextItem_pair, ih]
def finishWords (width entries : ScratchBits) : ScratchBits := flattenWords (Machine.distinctList (mapWords width entries))
theorem cpt_finishWords {w r : ScratchBits → ScratchBits} (hw : PlainCPT w) (hr : PlainCPT r) :
    PlainCPT (fun s => finishWords (w s) (r s)) := by
  unfold finishWords
  exact cpt_comp (cpt_comp (cpt_mapWords hw hr) Machine.cpt_distinctList) cpt_flattenWords
theorem finishWords_exact {n : ℕ} (l : List (Theory.Prefix n)) :
    finishWords (un n) (listBits (l.map prefixTable)) =
      ((l.map (Theory.word ∘ Theory.finish)).dedup).flatMap encodeNat := by
  have numbers : (l.map prefixTable).map (binaryWord (un n)) =
      (l.map (Theory.word ∘ Theory.finish)).map encodeNat := by
    simp [List.map_map, Function.comp_def, binaryWord_exact]
  rw [finishWords, mapWords_exact, numbers, Machine.distinctList_exact,
    List.dedup_map_of_injective InputMachine.encodeNat_injective, flattenWords_exact, List.flatMap_def]
end WordOutput

abbrev Colour := Fin 3
section Cells
variable {V : Type}
variable (W : Finset V) (hidden actual : V → Colour)
variable (adj : V → V → Prop) [DecidableRel adj]
def cell (bucket shade : Colour) : Finset V :=
  W.filter (fun v => hidden v = bucket ∧ actual v = shade)
def Compatible (f : V → Colour) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, adj u v → f u ≠ f v
def Spare (h : ℕ) : Prop :=
  ∀ v ∈ W, (W.filter (fun u => hidden u ≠ hidden v ∧ ¬ adj v u)).card ≤ h
theorem other_buckets_bound {h : ℕ}
    (proper : Compatible W adj actual) (spare : Spare W hidden adj h) (v : V) (hv : v ∈ W) :
    (W.filter (fun u => hidden u ≠ hidden v ∧ actual u = actual v)).card ≤ h := by
  have sub : (W.filter (fun u => hidden u ≠ hidden v ∧ actual u = actual v)) ⊆
      W.filter (fun u => hidden u ≠ hidden v ∧ ¬ adj v u) := by
    intro u hu
    obtain ⟨inside, diff, same⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨inside, diff, fun edge => proper v hv u inside edge same.symm⟩
  exact (Finset.card_le_card sub).trans (spare v hv)
theorem exactly_observed_outside_a_bucket {h : ℕ}
    (proper : Compatible W adj actual) (spare : Spare W hidden adj h)
    {bucket shade : Colour} (v : V) (hv : v ∈ cell W hidden actual bucket shade)
    (tight : (W.filter (fun u => hidden u ≠ bucket ∧ actual u = shade)).card = h) :
    ∀ u ∈ W, hidden u ≠ bucket → (¬ adj v u ↔ actual u = shade) := by
  obtain ⟨inside, hbucket, hshade⟩ := Finset.mem_filter.mp (show v ∈ W.filter _ from hv)
  let expected := W.filter (fun u => hidden u ≠ bucket ∧ actual u = shade)
  let observed := W.filter (fun u => hidden u ≠ bucket ∧ ¬ adj v u)
  have sub : expected ⊆ observed := by
    intro u hu
    obtain ⟨present, diff, same⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨present, diff, fun edge =>
      proper v inside u present edge (hshade.trans same.symm)⟩
  have cap : observed.card ≤ h := by simpa only [observed, hbucket] using spare v inside
  have eq : expected = observed := Finset.eq_of_subset_of_card_le sub (cap.trans tight.ge)
  intro u hu diff
  have same : u ∈ observed ↔ u ∈ expected :=
    (congrArg (fun A : Finset V => u ∈ A) eq).symm.to_iff
  constructor
  · intro hn
    have member := same.mp (Finset.mem_filter.mpr ⟨hu, diff, hn⟩)
    exact (Finset.mem_filter.mp member).2.2
  · intro colour
    have member := same.mpr (Finset.mem_filter.mpr ⟨hu, diff, colour⟩)
    exact (Finset.mem_filter.mp member).2.2
end Cells

namespace Matrix
abbrev Table := Fin 3 → Fin 3 → ℕ
def row (m : Table) (i : Fin 3) := m i 0 + m i 1 + m i 2
def col (m : Table) (c : Fin 3) := m 0 c + m 1 c + m 2 c
def others (m : Table) (i c : Fin 3) : ℕ :=
  (if i = 0 then 0 else m 0 c) + (if i = 1 then 0 else m 1 c) + (if i = 2 then 0 else m 2 c)
def Cap (m : Table) (h : ℕ) : Prop :=
  ∀ i c, 0 < m i c → others m i c ≤ h
def Rows (m : Table) (h : ℕ) : Prop :=
  ∀ i, max 1 (2 * h) ≤ row m i
def Exclusive (m : Table) (c : Fin 3) : Prop :=
  ∃ i, 0 < m i c ∧ ∀ j, j ≠ i → m j c = 0
open scoped BigOperators
theorem row_sum (m : Table) (i : Fin 3) : row m i = ∑ c : Fin 3, m i c := by
  simp [row, Fin.sum_univ_three, Nat.add_assoc]
theorem others_sum (m : Table) (i c : Fin 3) :
    others m i c = ∑ j : Fin 3, if j = i then 0 else m j c := by
  simp [others, Fin.sum_univ_three, eq_comm, Nat.add_assoc]
def rename (m : Table) (σ τ : Equiv.Perm (Fin 3)) : Table :=
  fun i c => m (σ i) (τ c)
theorem rows_rename {m : Table} {h : ℕ} (r : Rows m h) (σ τ : Equiv.Perm (Fin 3)) :
    Rows (rename m σ τ) h := by
  intro i
  have eq : row (rename m σ τ) i = row m (σ i) := by
    rw [row_sum, row_sum]
    exact Equiv.sum_comp τ (fun c => m (σ i) c)
  rw [eq]
  exact r (σ i)
theorem cap_rename {m : Table} {h : ℕ} (p : Cap m h) (σ τ : Equiv.Perm (Fin 3)) :
    Cap (rename m σ τ) h := by
  intro i c positive
  have eq : others (rename m σ τ) i c = others m (σ i) (τ c) := by
    rw [others_sum, others_sum]
    simpa only [rename, σ.injective.eq_iff] using
      Equiv.sum_comp σ (fun j => if j = σ i then 0 else m j (τ c))
  rw [eq]
  exact p (σ i) (τ c) positive
theorem exclusive_rename (m : Table) (σ τ : Equiv.Perm (Fin 3)) (c : Fin 3) :
    Exclusive (rename m σ τ) c ↔ Exclusive m (τ c) := by
  constructor
  · rintro ⟨i, present, other⟩
    refine ⟨σ i, present, ?_⟩
    intro j diff
    have noEq : σ.symm j ≠ i := fun eq => diff (by simpa using congrArg σ eq)
    simpa only [rename, Equiv.apply_symm_apply] using other (σ.symm j) noEq
  · rintro ⟨i, present, other⟩
    refine ⟨σ.symm i, ?_, ?_⟩
    · simpa only [rename, Equiv.apply_symm_apply] using present
    · intro j diff
      exact other (σ j) (fun eq => diff (by simpa using congrArg σ.symm eq))
theorem shared_entries {m : Table} {h : ℕ} (cap : Cap m h) {c : Fin 3}
    (shared : ¬ Exclusive m c) (i : Fin 3) : m i c ≤ h := by
  by_contra! over
  refine shared ⟨i, by omega, ?_⟩
  intro j ne
  by_contra! present
  have bound := cap j c (by omega)
  have smaller : m i c ≤ others m j c := by
    fin_cases i <;> fin_cases j <;> simp_all [others]
  omega
theorem shared_column {m : Table} {h : ℕ} (cap : Cap m h) {c : Fin 3}
    (shared : ¬ Exclusive m c) : col m c ≤ 2 * h := by
  have z := shared_entries cap shared 0
  have o := shared_entries cap shared 1
  have t := shared_entries cap shared 2
  have triple : 0 < m 0 c → 0 < m 1 c → 0 < m 2 c → col m c ≤ 2 * h := by
    intro p q r
    have hp := cap 0 c p
    have hq := cap 1 c q
    have hr := cap 2 c r
    simp [others] at hp hq hr
    unfold col
    omega
  by_cases p : 0 < m 0 c <;> by_cases q : 0 < m 1 c <;> by_cases r : 0 < m 2 c
  all_goals first | exact triple p q r | unfold col; omega
theorem single_exclusive_at_zero {m : Table} {h : ℕ} (cap : Cap m h) (rows : Rows m h)
    (zero1 : m 1 0 = 0) (zero2 : m 2 0 = 0)
    (shared1 : ¬ Exclusive m 1) (shared2 : ¬ Exclusive m 2) :
    0 < h ∧ m 0 1 = 0 ∧ m 0 2 = 0 ∧
      m 1 1 = h ∧ m 1 2 = h ∧ m 2 1 = h ∧ m 2 2 = h := by
  have a := shared_entries cap shared1 1
  have b := shared_entries cap shared2 1
  have c := shared_entries cap shared1 2
  have d := shared_entries cap shared2 2
  have r1 := rows 1
  have r2 := rows 2
  have lower1 := (le_max_right 1 (2 * h)).trans r1
  have lower2 := (le_max_right 1 (2 * h)).trans r2
  have positive := (le_max_left 1 (2 * h)).trans r1
  unfold row at lower1 lower2 positive
  have impossible1 : 0 < m 0 1 → m 1 1 + m 2 1 ≤ h := by
    intro cond
    simpa [others] using cap 0 1 cond
  have impossible2 : 0 < m 0 2 → m 1 2 + m 2 2 ≤ h := by
    intro cond
    simpa [others] using cap 0 2 cond
  have no1 : m 0 1 = 0 := by
    by_contra! busy
    have := impossible1 (by omega)
    omega
  have no2 : m 0 2 = 0 := by
    by_contra! busy
    have := impossible2 (by omega)
    omega
  exact ⟨by omega, no1, no2, by omega, by omega, by omega, by omega⟩
theorem two_exclusive_impossible {m : Table} {h : ℕ} (cap : Cap m h) (rows : Rows m h)
    (first : Exclusive m 0) (second : Exclusive m 1) (third : ¬ Exclusive m 2) :
    False := by
  obtain ⟨i, _, exclusive0⟩ := first
  obtain ⟨j, _, exclusive1⟩ := second
  have another : ∀ a b : Fin 3, ∃ r : Fin 3, r ≠ a ∧ r ≠ b := by decide +kernel
  obtain ⟨r, ri, rj⟩ := another i j
  have empty0 := exclusive0 r ri
  have empty1 := exclusive1 r rj
  have upper := shared_entries cap third r
  have lower := (le_max_right 1 (2 * h)).trans (rows r)
  have positive := (le_max_left 1 (2 * h)).trans (rows r)
  unfold row at lower positive
  omega
theorem no_exclusive_saturated {m : Table} {h : ℕ} (cap : Cap m h) (rows : Rows m h)
    (shared : ∀ c, ¬ Exclusive m c) :
    0 < h ∧ ∀ c,
      (m 0 c = h ∧ m 1 c = h ∧ m 2 c = 0) ∨
      (m 0 c = h ∧ m 1 c = 0 ∧ m 2 c = h) ∨
      (m 0 c = 0 ∧ m 1 c = h ∧ m 2 c = h) := by
  have allCols (c : Fin 3) := shared_column cap (shared c)
  have allRows (r : Fin 3) := (le_max_right 1 (2 * h)).trans (rows r)
  have positive := (le_max_left 1 (2 * h)).trans (rows 0)
  have c0 := allCols 0
  have c1 := allCols 1
  have c2 := allCols 2
  have r0 := allRows 0
  have r1 := allRows 1
  have r2 := allRows 2
  unfold col at c0 c1 c2
  unfold row at r0 r1 r2 positive
  have hpos : 0 < h := by omega
  have full : ∀ c, col m c = 2 * h := by
    intro c
    have cases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide +kernel
    rcases cases c with rfl | rfl | rfl <;> unfold col <;> omega
  refine ⟨hpos, ?_⟩
  intro c
  have sum := full c
  unfold col at sum
  have x := shared_entries cap (shared c) 0
  have y := shared_entries cap (shared c) 1
  have z := shared_entries cap (shared c) 2
  have someEmpty : m 0 c = 0 ∨ m 1 c = 0 ∨ m 2 c = 0 := by
    by_contra! fullSupport
    have first := cap 0 c (by omega)
    have second := cap 1 c (by omega)
    have third := cap 2 c (by omega)
    simp [others] at first second third
    omega
  rcases someEmpty with zero | zero | zero
  · exact Or.inr (Or.inr ⟨zero, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, zero, by omega⟩)
  · exact Or.inl ⟨by omega, by omega, zero⟩
private theorem cases_three : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide +kernel
theorem one_exclusive_exact_outside {m : Table} {h : ℕ} (cap : Cap m h) (rows : Rows m h)
    (zero1 : m 1 0 = 0) (zero2 : m 2 0 = 0)
    (shared1 : ¬ Exclusive m 1) (shared2 : ¬ Exclusive m 2) :
    (∀ c, 0 < m 0 c → c = 0) ∧
      ∀ i c, i ≠ 0 → 0 < m i c → c ≠ 0 ∧ others m i c = h := by
  obtain ⟨_, m01, m02, m11, m12, m21, m22⟩ :=
    single_exclusive_at_zero cap rows zero1 zero2 shared1 shared2
  refine ⟨?_, ?_⟩
  · intro c pos
    rcases cases_three c with rfl | rfl | rfl <;> first | rfl | omega
  · intro i c ne pos
    rcases cases_three i with rfl | rfl | rfl
    · exact (ne rfl).elim
    all_goals
      rcases cases_three c with rfl | rfl | rfl <;> norm_num [others, *] at * <;> omega
theorem no_exclusive_exact_outside {m : Table} {h : ℕ} (cap : Cap m h)
    (rows : Rows m h) (shared : ∀ c, ¬ Exclusive m c) (i c : Fin 3)
    (present : 0 < m i c) : others m i c = h := by
  obtain ⟨_, all⟩ := no_exclusive_saturated cap rows shared
  rcases cases_three i with rfl | rfl | rfl
  all_goals
    rcases all c with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
      norm_num [others] <;> omega
theorem no_exclusive_discriminate {m : Table} {h : ℕ} (cap : Cap m h)
    (rows : Rows m h) (shared : ∀ c, ¬ Exclusive m c) {c d : Fin 3}
    (different : c ≠ d) : ∃ i, 0 < m i c ∧ m i d = 0 := by
  obtain ⟨positive, all⟩ := no_exclusive_saturated cap rows shared
  have two_empty (r : Fin 3) (ec : m r c = 0) (ed : m r d = 0) : False := by
    have u0 := shared_entries cap (shared 0) r
    have u1 := shared_entries cap (shared 1) r
    have u2 := shared_entries cap (shared 2) r
    have low := (le_max_right 1 (2 * h)).trans (rows r)
    unfold row at low
    rcases cases_three c with rfl | rfl | rfl
    all_goals
      rcases cases_three d with rfl | rfl | rfl <;> (first | exact different rfl | omega)
  by_contra! no
  have incl0 := no 0
  have incl1 := no 1
  have incl2 := no 2
  rcases all c with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
  all_goals
    rcases all d with ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ <;>
      (first
        | exact two_empty 0 a0 b0
        | exact two_empty 1 a1 b1
        | exact two_empty 2 a2 b2
        | exact incl0 (by omega) b0
        | exact incl1 (by omega) b1
        | exact incl2 (by omega) b2)
theorem all_exclusive_unique {m : Table} {h : ℕ} (rows : Rows m h)
    (all : ∀ c, Exclusive m c) (r : Fin 3) : ∃! c, 0 < m r c := by
  have witness (s : Fin 3) : ∃ c, 0 < m s c := by
    by_contra! empty
    have e0 := empty 0
    have e1 := empty 1
    have e2 := empty 2
    have pos := (le_max_left 1 (2 * h)).trans (rows s)
    unfold row at pos
    omega
  let pick (s : Fin 3) := Classical.choose (witness s)
  have picked (s : Fin 3) : 0 < m s (pick s) := Classical.choose_spec (witness s)
  have unique {s c : Fin 3} (a : 0 < m s c) {t : Fin 3} (b : 0 < m t c) : s = t := by
    obtain ⟨p, _, only⟩ := all c
    by_cases sp : s = p
    · by_cases tp : t = p
      · exact sp.trans tp.symm
      · have := only t tp
        omega
    · have := only s sp
      omega
  have injective : Function.Injective pick := by
    intro s t eq
    exact unique (picked s) (eq.symm ▸ picked t)
  have surj : Function.Surjective pick := (Finite.injective_iff_surjective (f := pick)).mp injective
  refine ⟨pick r, picked r, ?_⟩
  intro c hc
  obtain ⟨s, rfl⟩ := surj c
  exact congrArg pick (unique (picked s) hc)
end Matrix

open scoped BigOperators
variable {V : Type}
def counts (W : Finset V) (hidden actual : V → Colour) : Matrix.Table :=
  fun i c => (cell W hidden actual i c).card
theorem row_is_bucket (W : Finset V) (hidden actual : V → Colour) (i : Colour) :
    Matrix.row (counts W hidden actual) i = (W.filter (fun v => hidden v = i)).card := by
  rw [Matrix.row_sum]
  symm
  refine (Finset.card_eq_sum_card_fiberwise (f := actual) (s := W.filter (fun v => hidden v = i))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  simp [counts, cell, Finset.filter_filter]
theorem others_are_outside (W : Finset V) (hidden actual : V → Colour) (i c : Colour) :
    Matrix.others (counts W hidden actual) i c =
      (W.filter (fun v => hidden v ≠ i ∧ actual v = c)).card := by
  rw [Matrix.others_sum]
  let candidates := W.filter (fun v => hidden v ≠ i ∧ actual v = c)
  have count := Finset.card_eq_sum_card_fiberwise (f := hidden) (s := candidates)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  refine (count.trans (Finset.sum_congr rfl ?_)).symm
  intro j _
  by_cases eq : j = i
  · subst j
    have empty : candidates.filter (fun v => hidden v = i) = ∅ := by
      ext v
      simp only [candidates, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, differs, _⟩, equal⟩
      exact differs equal
    simp [empty]
  · rw [ite_eq_right eq]
    congr 1
    ext v
    simp only [candidates, cell, Finset.mem_filter]
    constructor
    · rintro ⟨⟨inside, _, colour⟩, place⟩
      exact ⟨inside, place, colour⟩
    · rintro ⟨inside, place, colour⟩
      exact ⟨⟨inside, fun eq' => eq (place.symm.trans eq'), colour⟩, place⟩
theorem counts_rows (W : Finset V) (hidden actual : V → Colour) (h : ℕ)
    (large : ∀ i, max 1 (2 * h) ≤ (W.filter fun v => hidden v = i).card) :
    Matrix.Rows (counts W hidden actual) h := by
  intro i
  rw [row_is_bucket]
  exact large i
theorem counts_cap (W : Finset V) (hidden actual : V → Colour)
    (adj : V → V → Prop) [DecidableRel adj] (h : ℕ)
    (proper : Compatible W adj actual) (spare : Spare W hidden adj h) :
    Matrix.Cap (counts W hidden actual) h := by
  intro i c positive
  obtain ⟨v, hit⟩ := Finset.card_pos.mp positive
  obtain ⟨inside, bucket, shade⟩ := Finset.mem_filter.mp (show v ∈ W.filter _ from hit)
  rw [others_are_outside]
  simpa only [bucket, shade] using other_buckets_bound W hidden actual adj proper spare v inside

variable {V : Type}
def SameSupport (m n : Matrix.Table) : Prop := ∀ i c, 0 < m i c ↔ 0 < n i c
theorem exclusive_same_support {m n : Matrix.Table} (same : SameSupport m n) (c : Colour) :
    Matrix.Exclusive m c ↔ Matrix.Exclusive n c := by
  constructor
  · rintro ⟨i, present, only⟩
    refine ⟨i, (same i c).mp present, ?_⟩
    intro j ne
    by_contra! pos
    have first := (same j c).mpr (by omega)
    have second := only j ne
    omega
  · rintro ⟨i, present, only⟩
    refine ⟨i, (same i c).mpr present, ?_⟩
    intro j ne
    by_contra! pos
    have first := (same j c).mp (by omega)
    have second := only j ne
    omega
theorem count_present {W : Finset V} {z f : V → Colour} {v : V} (hv : v ∈ W) :
    0 < counts W z f (z v) (f v) :=
  Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl, rfl⟩⟩
theorem no_exclusive_agree (W : Finset V) (z f g : V → Colour)
    (adj : V → V → Prop) [DecidableRel adj] (h : ℕ)
    (properF : Compatible W adj f) (properG : Compatible W adj g)
    (spare : Spare W z adj h) (large : ∀ i, max 1 (2 * h) ≤ (W.filter (fun v => z v = i)).card)
    (support : SameSupport (counts W z f) (counts W z g))
    (shared : ∀ c, ¬ Matrix.Exclusive (counts W z f) c) :
    ∀ v ∈ W, f v = g v := by
  have capF := counts_cap W z f adj h properF spare
  have capG := counts_cap W z g adj h properG spare
  have rowsF := counts_rows W z f h large
  have rowsG := counts_rows W z g h large
  have sharedG (c : Colour) : ¬ Matrix.Exclusive (counts W z g) c :=
    fun ex => shared c ((exclusive_same_support support c).mpr ex)
  intro v hv
  by_contra unequal
  obtain ⟨i, positiveF, zeroF⟩ := Matrix.no_exclusive_discriminate capF rowsF shared unequal
  have diff : i ≠ z v := by
    intro eq
    subst i
    have posG := count_present (z := z) (f := g) hv
    have posF := (support (z v) (g v)).mpr posG
    omega
  have existsF : (cell W z f i (f v)).Nonempty := Finset.card_pos.mp positiveF
  obtain ⟨u, hu⟩ := existsF
  obtain ⟨inside, bucket, colour⟩ := Finset.mem_filter.mp (show u ∈ W.filter _ from hu)
  have notAdj : ¬ adj v u := fun edge => properF v hv u inside edge colour.symm
  have memberV : v ∈ cell W z g (z v) (g v) := Finset.mem_filter.mpr ⟨hv, rfl, rfl⟩
  have tight : (W.filter (fun u => z u ≠ z v ∧ g u = g v)).card = h := by
    rw [← others_are_outside W z g]
    exact Matrix.no_exclusive_exact_outside capG rowsG sharedG (z v) (g v) (count_present hv)
  have saturation := exactly_observed_outside_a_bucket W z g adj properG spare v memberV tight
  have sameColour := (saturation u inside (fun eq => diff (bucket.symm.trans eq))).mp notAdj
  have nowPositive := count_present (z := z) (f := g) inside
  rw [bucket, sameColour] at nowPositive
  have contradict := (support i (g v)).mpr nowPositive
  omega
theorem all_exclusive_agree (W : Finset V) (z f g : V → Colour) (h : ℕ)
    (large : ∀ i, max 1 (2 * h) ≤ (W.filter (fun v => z v = i)).card)
    (support : SameSupport (counts W z f) (counts W z g))
    (all : ∀ c, Matrix.Exclusive (counts W z f) c) :
    ∀ v ∈ W, f v = g v := by
  intro v hv
  obtain ⟨c, _, unique⟩ := Matrix.all_exclusive_unique (counts_rows W z f h large) all (z v)
  have first := unique (f v) (count_present hv)
  have second := unique (g v) ((support (z v) (g v)).mpr (count_present hv))
  exact first.trans second.symm
theorem one_exclusive_agree_zero (W : Finset V) (z f g : V → Colour)
    (adj : V → V → Prop) [DecidableRel adj] (h : ℕ)
    (properF : Compatible W adj f) (properG : Compatible W adj g)
    (spare : Spare W z adj h) (large : ∀ i, max 1 (2 * h) ≤ (W.filter (fun v => z v = i)).card)
    (support : SameSupport (counts W z f) (counts W z g))
    (zero1 : counts W z f 1 0 = 0) (zero2 : counts W z f 2 0 = 0)
    (shared1 : ¬ Matrix.Exclusive (counts W z f) 1)
    (shared2 : ¬ Matrix.Exclusive (counts W z f) 2)
    (rep : Colour → V) (present : ∀ c, rep c ∈ W) (placed : ∀ c, z (rep c) = c)
    (rep_agreement : ∀ c, f (rep c) = g (rep c)) :
    ∀ v ∈ W, f v = g v := by
  have capF := counts_cap W z f adj h properF spare
  have capG := counts_cap W z g adj h properG spare
  have rowsF := counts_rows W z f h large
  have rowsG := counts_rows W z g h large
  have absent (r : Colour) (zero : counts W z f r 0 = 0) : counts W z g r 0 = 0 := by
    by_contra! pos
    have first := (support r 0).mpr (by omega)
    omega
  have same_ex (c : Colour) := exclusive_same_support support c
  have fshape := Matrix.one_exclusive_exact_outside capF rowsF zero1 zero2 shared1 shared2
  have gshape := Matrix.one_exclusive_exact_outside capG rowsG (absent 1 zero1) (absent 2 zero2)
    (fun ex => shared1 ((same_ex 1).mpr ex)) (fun ex => shared2 ((same_ex 2).mpr ex))
  intro v hv
  have fpos := count_present (z := z) (f := f) hv
  have gpos := count_present (z := z) (f := g) hv
  by_cases primary : z v = 0
  · rw [primary] at fpos gpos
    exact (fshape.1 _ fpos).trans (gshape.1 _ gpos).symm
  have other : ∀ a : Colour, ∃ b : Colour, b ≠ 0 ∧ b ≠ a := by decide +kernel
  obtain ⟨j, j0, jv⟩ := other (z v)
  let w := rep j
  have hw : w ∈ W := present j
  have nw : z w ≠ 0 := (placed j) ▸ j0
  have nv : z v ≠ z w := fun eq => jv ((placed j).symm.trans eq.symm)
  have fmem : w ∈ cell W z f (z w) (f w) := Finset.mem_filter.mpr ⟨hw, rfl, rfl⟩
  have gmem : w ∈ cell W z g (z w) (g w) := Finset.mem_filter.mpr ⟨hw, rfl, rfl⟩
  have ftight := (fshape.2 (z w) (f w) nw (count_present hw)).2
  have gtight := (gshape.2 (z w) (g w) nw (count_present hw)).2
  rw [others_are_outside] at ftight gtight
  have iffF := exactly_observed_outside_a_bucket W z f adj properF spare w fmem ftight v hv nv
  have iffG := exactly_observed_outside_a_bucket W z g adj properG spare w gmem gtight v hv nv
  have iffColour : f v = f w ↔ g v = f w := (iffF.symm.trans iffG).trans
    (by rw [show g w = f w from (rep_agreement j).symm])
  have only_two : ∀ a b c : Colour, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ((a = c) ↔ (b = c)) → a = b := by
    simp only [iff_iff_eq]
    decide +kernel
  exact only_two (f v) (g v) (f w) (fshape.2 _ _ primary fpos).1
    (gshape.2 _ _ primary gpos).1 (fshape.2 _ _ nw (count_present hw)).1 iffColour

private theorem colour_cases (c : Colour) : c = 0 ∨ c = 1 ∨ c = 2 :=
  (by decide +kernel : ∀ c : Colour, c = 0 ∨ c = 1 ∨ c = 2) c
private theorem permutation_pair (p q : Colour) (distinct : p ≠ q) :
    ∃ τ : Equiv.Perm Colour, τ 0 = p ∧ τ 1 = q := by
  let first := Equiv.swap 0 p
  let k := first.symm q
  have first_zero : first 0 = p := Equiv.swap_apply_left 0 p
  have k_ne : k ≠ 0 := by
    intro eq
    have same := congrArg first eq
    rw [show first k = q from first.apply_symm_apply q, first_zero] at same
    exact distinct same.symm
  let second := Equiv.swap 1 k
  refine ⟨second.trans first, ?_, ?_⟩
  · change first (Equiv.swap 1 k 0) = p
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Colour) ≠ 1) k_ne.symm, first_zero]
  · change first (Equiv.swap 1 k 1) = q
    rw [Equiv.swap_apply_left]
    exact first.apply_symm_apply q
private theorem all_exclusive_of_two {m : Matrix.Table} {h : ℕ}
    (cap : Matrix.Cap m h) (rows : Matrix.Rows m h) {p q : Colour}
    (distinct : p ≠ q) (first : Matrix.Exclusive m p) (second : Matrix.Exclusive m q) :
    ∀ c, Matrix.Exclusive m c := by
  obtain ⟨τ, zero, one⟩ := permutation_pair p q distinct
  let σ : Equiv.Perm Colour := Equiv.refl _
  let n := Matrix.rename m σ τ
  have ex (c : Colour) : Matrix.Exclusive n c ↔ Matrix.Exclusive m (τ c) :=
    Matrix.exclusive_rename m σ τ c
  have e0 : Matrix.Exclusive n 0 := (ex 0).mpr (zero.symm ▸ first)
  have e1 : Matrix.Exclusive n 1 := (ex 1).mpr (one.symm ▸ second)
  have e2 : Matrix.Exclusive n 2 := by
    by_contra missing
    exact Matrix.two_exclusive_impossible (Matrix.cap_rename cap σ τ)
      (Matrix.rows_rename rows σ τ) e0 e1 missing
  intro c
  obtain ⟨j, rfl⟩ := τ.surjective c
  exact (ex j).mp (by rcases colour_cases j with rfl | rfl | rfl <;> assumption)
variable {V : Type}
private theorem renamed_counts (W : Finset V) (z f : V → Colour)
    (σ τ : Equiv.Perm Colour) (i c : Colour) :
    counts W (σ.symm ∘ z) (τ.symm ∘ f) i c = counts W z f (σ i) (τ c) := by
  simp only [counts, cell, Function.comp_apply, Equiv.symm_apply_eq]
theorem compatible_agree_of_signature (W : Finset V) (z f g : V → Colour)
    (adj : V → V → Prop) [DecidableRel adj] (h : ℕ)
    (properF : Compatible W adj f) (properG : Compatible W adj g)
    (spare : Spare W z adj h) (large : ∀ i, max 1 (2 * h) ≤ (W.filter (fun v => z v = i)).card)
    (support : SameSupport (counts W z f) (counts W z g))
    (rep : Colour → V) (present : ∀ c, rep c ∈ W) (placed : ∀ c, z (rep c) = c)
    (agreement : ∀ c, f (rep c) = g (rep c)) :
    ∀ v ∈ W, f v = g v := by
  classical
  by_cases all : ∀ c, Matrix.Exclusive (counts W z f) c
  · exact all_exclusive_agree W z f g h large support all
  by_cases none : ∀ c, ¬ Matrix.Exclusive (counts W z f) c
  · exact no_exclusive_agree W z f g adj h properF properG spare large support none
  have someExclusive : ∃ c, Matrix.Exclusive (counts W z f) c := by simpa using none
  obtain ⟨c, i, chosen, otherRows⟩ := someExclusive
  have only (d : Colour) (ne : d ≠ c) : ¬ Matrix.Exclusive (counts W z f) d := by
    intro second
    exact all (all_exclusive_of_two (counts_cap W z f adj h properF spare)
      (counts_rows W z f h large) ne.symm ⟨i, chosen, otherRows⟩ second)
  let σ := Equiv.swap 0 i
  let τ := Equiv.swap 0 c
  let z' := σ.symm ∘ z
  let f' := τ.symm ∘ f
  let g' := τ.symm ∘ g
  have σ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  have τ0 : τ 0 = c := Equiv.swap_apply_left 0 c
  have fCount (a b : Colour) : counts W z' f' a b = counts W z f (σ a) (τ b) :=
    renamed_counts W z f σ τ a b
  have gCount (a b : Colour) : counts W z' g' a b = counts W z g (σ a) (τ b) :=
    renamed_counts W z g σ τ a b
  have fOK : Compatible W adj f' := fun u hu v hv edge equal =>
    properF u hu v hv edge (τ.symm.injective equal)
  have gOK : Compatible W adj g' := fun u hu v hv edge equal =>
    properG u hu v hv edge (τ.symm.injective equal)
  have spare' : Spare W z' adj h := by
    intro v hv
    have filters : (W.filter fun u => z' u ≠ z' v ∧ ¬ adj v u) =
        W.filter (fun u => z u ≠ z v ∧ ¬ adj v u) := by
      ext u
      simp only [Finset.mem_filter, z', Function.comp_apply, ne_eq, σ.symm.injective.eq_iff]
    rw [filters]
    exact spare v hv
  have large' (a : Colour) : max 1 (2 * h) ≤ (W.filter fun v => z' v = a).card := by
    simpa only [z', Function.comp_apply, Equiv.symm_apply_eq] using large (σ a)
  have support' : SameSupport (counts W z' f') (counts W z' g') := by
    intro a b
    rw [fCount, gCount]
    exact support (σ a) (τ b)
  have offrow (a : Colour) (ne : a ≠ 0) : counts W z' f' a 0 = 0 := by
    rw [fCount, τ0]
    exact otherRows (σ a) (fun eq => ne (σ.injective (eq.trans σ0.symm)))
  have otherCol (b : Colour) (ne : b ≠ 0) : ¬ Matrix.Exclusive (counts W z' f') b := by
    have hcount : counts W z' f' = Matrix.rename (counts W z f) σ τ :=
      funext fun a => funext (fCount a)
    rw [hcount, Matrix.exclusive_rename]
    exact only (τ b) (fun eq => ne (τ.injective (eq.trans τ0.symm)))
  have exact' := one_exclusive_agree_zero W z' f' g' adj h fOK gOK spare' large' support'
    (offrow 1 (by decide)) (offrow 2 (by decide)) (otherCol 1 (by decide)) (otherCol 2 (by decide))
    (rep ∘ σ) (fun a => present (σ a))
    (fun a => by simp only [z', Function.comp_apply, placed, Equiv.symm_apply_apply])
    (fun a => congrArg τ.symm (agreement (σ a)))
  exact fun v hv => τ.symm.injective (exact' v hv)
def colourCap : ℕ := 2 ^ 9 * 3 ^ 3
theorem compatible_card [Fintype V] (z : V → Colour) (adj : V → V → Prop) [DecidableRel adj]
    (h : ℕ) (F : Finset (V → Colour))
    (proper : ∀ f ∈ F, Compatible Finset.univ adj f)
    (spare : Spare Finset.univ z adj h)
    (large : ∀ i, max 1 (2 * h) ≤ (Finset.univ.filter (fun v => z v = i)).card) :
    F.card ≤ colourCap := by
  classical
  have exist (i : Colour) : ∃ v, z v = i := by
    have nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_left 1 (2 * h)).trans (large i)))
    obtain ⟨v, hv⟩ := nonempty
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  let rep i := Classical.choose (exist i)
  have placed (i : Colour) : z (rep i) = i := Classical.choose_spec (exist i)
  let code (f : V → Colour) : (Colour → Colour → Bool) × (Colour → Colour) :=
    (fun i c => decide (0 < counts Finset.univ z f i c), f ∘ rep)
  have inj : (F : Set (V → Colour)).InjOn code := by
    intro f hf g hg equal
    have support : SameSupport (counts Finset.univ z f) (counts Finset.univ z g) := by
      intro i c
      have eq := congrFun (congrFun (congrArg Prod.fst equal) i) c
      exact ⟨fun h => of_decide_eq_true (eq.symm.trans (decide_eq_true h)),
        fun h => of_decide_eq_true (eq.trans (decide_eq_true h))⟩
    have samples (i : Colour) : f (rep i) = g (rep i) := congrFun (congrArg Prod.snd equal) i
    have eq := compatible_agree_of_signature Finset.univ z f g adj h (proper f hf)
      (proper g hg) spare large support rep (fun _ => Finset.mem_univ _) placed samples
    exact funext fun v => eq v (Finset.mem_univ _)
  calc
    F.card = (F.image code).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ Fintype.card ((Colour → Colour → Bool) × (Colour → Colour)) := Finset.card_le_univ _
    _ = colourCap := by
      rw [Fintype.card_prod]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num [colourCap]
private theorem card_on_subtype (W : Finset V) (p : V → Prop) [DecidablePred p] :
    ((Finset.univ : Finset W).filter (fun v => p v.val)).card = (W.filter p).card := by
  refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_filter.mpr ⟨v.property, (Finset.mem_filter.mp hv).2⟩
  · intro u _ v _ equal
    exact Subtype.ext equal
  · intro v hv
    obtain ⟨inW, property⟩ := Finset.mem_filter.mp hv
    exact ⟨⟨v, inW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, property⟩, rfl⟩
theorem compatible_projection_card (W : Finset V) (z : V → Colour)
    (adj : V → V → Prop) [DecidableRel adj] (h : ℕ) (F : Finset (V → Colour))
    [DecidableEq (W → Colour)]
    (proper : ∀ f ∈ F, Compatible W adj f)
    (spare : Spare W z adj h)
    (large : ∀ i, max 1 (2 * h) ≤ (W.filter (fun v => z v = i)).card) :
    (F.image (fun f (v : W) => f v.val)).card ≤ colourCap := by
  let z' (v : W) := z v.val
  let adj' (u v : W) := adj u.val v.val
  letI : DecidableRel adj' := fun u v => inferInstanceAs (Decidable (adj u.val v.val))
  let F' := F.image (fun f (v : W) => f v.val)
  apply compatible_card z' adj' h F'
  · intro f hf u _ v _ edge
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    exact proper g hg u.val u.property v.val v.property edge
  · intro v _
    change ((Finset.univ : Finset W).filter
      (fun u => z u.val ≠ z v.val ∧ ¬ adj v.val u.val)).card ≤ h
    exact (card_on_subtype W (fun u => z u ≠ z v.val ∧ ¬ adj v.val u)).le.trans
      (spare v.val v.property)
  · intro i
    change max 1 (2 * h) ≤ ((Finset.univ : Finset W).filter (fun v => z v.val = i)).card
    rw [card_on_subtype W (fun v => z v = i)]
    exact large i

open Theory

def officialIn (p : Nat × Nat × List Bool) : List Bool :=
  List.replicate p.1 true ++ [false] ++ encodeNat p.2.1 ++ p.2.2
def officialOut (l : List Nat) : List Bool := l.flatMap encodeNat
def solver : Nat × Nat × List Bool → List Nat := solveWith actualOracle colourCap
theorem solver_core_cap (n : ℕ) (x : List Bool) (h : ℕ)
    (D : Finset (Fin n)) (z : Fin n → Shade)
    (large : ∀ i, max 1 (2 * h) ≤ (bucket (goodVertices D) z i).card)
    (spare : Spare (goodVertices D) z (inputAdj n x) h) :
    ((full (inputAdj n x)).image (fun f (v : goodVertices D) => f v.val)).card ≤ colourCap := by
  apply compatible_projection_card (goodVertices D) z (inputAdj n x) h _ _ spare large
  intro f hf u _ v _ edge
  exact mem_full.mp hf u v edge
theorem solver_semantics (r b n : ℕ) (x : List Bool) (valid : x.length = n.choose 2) :
    (solver (b, n, x)).Nodup ∧
    (solver (b, n, x)).toFinset ⊆ (full (inputAdj n x)).image word ∧
    ∀ (k h : ℕ) (D : Finset (Fin n)) (z : Fin n → Shade),
      D.card ≤ k →
      (∀ i, max 1 (2 * h) ≤ (bucket (goodVertices D) z i).card) →
      Spare (goodVertices D) z (inputAdj n x) h →
      3 ^ k * 2 ^ (3 * k / (2 ^ r - 1)) ≤ b →
      (solver (b, n, x)).toFinset = (full (inputAdj n x)).image word := by
  refine ⟨solveWith_nodup actualOracle colourCap b n x,
    solveWith_sound actualOracle actualOracle_correct colourCap b n x, ?_⟩
  intro k h D z exceptional large spare budget
  exact solveWith_complete actualOracle actualOracle_correct colourCap b n x valid r k h D z
    exceptional large spare budget (solver_core_cap n x h D z large spare)
theorem official_from_solver_cpt (machine : ComputableInPolyTime officialIn officialOut solver) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let code := PEqualNP.CircuitLowerBounds.encodeNat
    let enc := fun p : Nat × Nat × List Bool =>
      List.replicate p.1 true ++ [false] ++ code p.2.1 ++ p.2.2
    let out := fun l : List Nat => l.flatMap code
    ∀ r : Nat, 0 < r → ∃ solve : Nat × Nat × List Bool → List Nat,
      PEqualNP.Library.ComputableInPolyTime enc out solve ∧
      ∀ (b n : Nat) (x : List Bool), x.length = Nat.choose n 2 →
        let y := solve (b,n,x)
        let V := (Finset.univ : Finset (Fin n))
        let adj := fun (u v : Fin n) =>
          let a := min u.val v.val
          let j := max u.val v.val
          u ≠ v ∧ x.getD (a*(2*n-a-1)/2 + (j-a-1)) false = true
        let proper := fun f : Fin n → Fin 3 => ∀ u v, adj u v → f u ≠ f v
        let words := ((Finset.univ : Finset (Fin n → Fin 3)).filter proper).image
          (fun f => V.sum (fun v => (f v).val * 3^v.val))
        y.Nodup ∧ y.toFinset ⊆ words ∧
        ∀ (k h : Nat) (D : Finset (Fin n)) (z : Fin n → Fin 3),
          D.card ≤ k → (∀ i, max 1 (2*h) ≤ ((V \ D).filter (fun v => z v = i)).card) →
          (∀ v ∈ V \ D, ((V \ D).filter (fun u => z u ≠ z v ∧ ¬adj u v)).card ≤ h) →
          3^k * 2^(3*k / (2^r-1)) ≤ b → y.toFinset = words := by
  dsimp only
  intro r _
  refine ⟨solver, machine, ?_⟩
  intro b n x valid
  obtain ⟨unique, sound, complete⟩ := solver_semantics r b n x valid
  refine ⟨unique, ?_, ?_⟩
  · intro a inside
    have member : a ∈ @List.toFinset ℕ instDecidableEqNat (solver (b, n, x)) := by
      simpa only [@List.mem_toFinset] using inside
    have proven := sound member
    simpa only [@Finset.mem_image, @Finset.mem_filter, Finset.mem_univ, true_and,
      mem_full, Theory.proper, inputAdj, word] using proven
  · intro k h D z excluded large spare budget
    have bound (i : Shade) : max 1 (2 * h) ≤ (bucket (goodVertices D) z i).card := by
      convert large i using 1
      congr 1
      ext v
      simp only [bucket, goodVertices, @Finset.mem_filter, @Finset.mem_sdiff]
    have density : Spare (goodVertices D) z (inputAdj n x) h := by
      intro v hv
      have count := spare v (by simpa only [goodVertices, @Finset.mem_sdiff] using hv)
      convert count using 1
      congr 1
      ext u
      have member {P : Fin n → Prop} {d : DecidablePred P} {F : Finset (Fin n)} :
          u ∈ @Finset.filter _ P d F ↔ u ∈ F ∧ P u := @Finset.mem_filter _ P d F u
      have symmetric : inputAdj n x v u ↔ inputAdj n x u v := by
        unfold inputAdj
        rw [min_comm v.val u.val, max_comm v.val u.val]
        exact and_congr ne_comm Iff.rfl
      simp only [member, goodVertices, @Finset.mem_sdiff]
      exact and_congr Iff.rfl (and_congr Iff.rfl (not_congr symmetric))
    have known := complete k h D z excluded bound density budget
    ext a
    simpa only [@List.mem_toFinset, @Finset.mem_image, @Finset.mem_filter, Finset.mem_univ,
      true_and, mem_full, Theory.proper, inputAdj, word] using Finset.ext_iff.mp known a

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open Machine (Bits Plain listBits_length)
def endContext (a : Bits) : Bits :=
  let b := (unpairB a).1
  let state := (unpairB a).2
  let S := List.zipWith (· || ·) (AnchorMachine.anchorsOf state) (AnchorMachine.uncoveredOf state)
  FrontierMachine.pruneContext (AnchorMachine.widthOf state) (AnchorMachine.denseOf state) S
    (mulU (un colourCap) b)
private theorem cpt_endContext : Plain endContext := by
  have t := cpt_unpairB2_1 cpt_unpairB2
  have x := cpt_unpairB1_1 cpt_unpairB2
  have n := cpt_unpairB1_1 x
  have gr := cpt_unpairB2_1 x
  have base := MaskMachine.cpt_zipWith (· || ·) (cpt_unpairB1_1 t) (cpt_unpairB2_1 t)
  exact cpt_pairB2 n (cpt_pairB2 gr (cpt_pairB2 base (cpt_mulU2 (cpt_const (un colourCap)) cpt_unpairB1)))
def solveAnchored (a : Bits) : Bits :=
  let seed := SeedMachine.fromAnchors a
  let ctx := endContext a
  sel seed [] (WordOutput.finishWords (FrontierMachine.pruneWidth ctx) (FrontierMachine.run ctx seed))
set_option maxHeartbeats 1200000 in
theorem cpt_solveAnchored : Plain solveAnchored := by
  have width := cpt_unpairB1_1 cpt_endContext
  have seeds := SeedMachine.cpt_fromAnchors
  exact cpt_sel seeds (cpt_const [])
    (WordOutput.cpt_finishWords width (FrontierMachine.cpt_run cpt_endContext seeds))
def solveBits (p : ℕ × ℕ × Bits) : Bits := solveAnchored (AnchorMachine.fromInput p)
theorem cpt_solveBits : ComputableInPolyTime officialIn (fun x : Bits => x) solveBits := by
  change ComputableInPolyTime InputMachine.inputCode (fun x : Bits => x)
    (fun p => solveAnchored (AnchorMachine.fromInput p))
  exact cpt_comp (f := AnchorMachine.fromInput) (g := solveAnchored)
    AnchorMachine.cpt_fromInput cpt_solveAnchored
private theorem endContext_exact {n : ℕ} (b : ℕ) (x : Bits) (S : Finset (Fin n) × Finset (Fin n)) :
    endContext (pairB (un b) (AnchorMachine.packedTheory x S)) =
      FrontierMachine.naturalContext x (S.1 ∪ S.2) (colourCap * b) := by
  simp only [endContext, AnchorMachine.packedTheory, AnchorMachine.pack, AnchorMachine.widthOf,
    AnchorMachine.denseOf, AnchorMachine.graphOf, AnchorMachine.anchorsOf, AnchorMachine.uncoveredOf,
    unpairB_pairB, PrefixMachine.mask_or, FrontierMachine.naturalContext, mulU, un_length]
private theorem seed_nonempty {n : ℕ} (S : Finset (Fin n)) :
    SeedMachine.encodePool (Theory.prefixesFor S) ≠ [] := by
  have count : 0 < (SeedMachine.encodePool (Theory.prefixesFor S)).length := by
    rw [SeedMachine.encodePool, listBits_length, List.length_map, Theory.prefixesFor_length]
    have pos : 0 < (3 : ℕ) ^ S.card := Nat.pow_pos (by decide)
    omega
  exact fun e => by simp [e] at count
set_option maxHeartbeats 1200000 in
theorem solveBits_exact (p : ℕ × ℕ × Bits) : solveBits p = officialOut (solver p) := by
  rcases p with ⟨b,n,x⟩
  by_cases valid : n ≠ 0 ∧ n ≤ x.length + 1
  · let : NeZero n := ⟨valid.1⟩
    let parts := Theory.anchors (Theory.inputAdj n x) (2 * (n.log2 + 1))
    have seed : SeedMachine.fromAnchors (AnchorMachine.fromInput (b,n,x)) =
        if 3 ^ parts.2.card ≤ b then SeedMachine.encodePool (Theory.prefixesFor (parts.1 ∪ parts.2)) else [] :=
      SeedMachine.fromInput_theory b x valid.2
    have result : solver (b,n,x) =
        if 3 ^ parts.2.card ≤ b then Theory.enumerate Theory.actualOracle
          (Theory.inputAdj n x) (parts.1 ∪ parts.2) (colourCap * b) else [] := by
      simp only [solver, Theory.solveWith, dite_eq_left valid]
      rfl
    simp only [solveBits, solveAnchored, seed, result]
    by_cases budget : 3 ^ parts.2.card ≤ b
    · have source : AnchorMachine.fromInput (b,n,x) = pairB (un b) (AnchorMachine.packedTheory x parts) :=
        AnchorMachine.fromInput_theory b x valid.2
      rw [ite_eq_left budget, sel, ite_eq_right (seed_nonempty _), source, endContext_exact]
      rw [show FrontierMachine.pruneWidth (FrontierMachine.naturalContext x
          (parts.1 ∪ parts.2) (colourCap * b)) = un n by
        simp [FrontierMachine.pruneWidth, FrontierMachine.naturalContext, FrontierMachine.pruneContext, unpairB_pairB]]
      have seeds := FrontierMachine.run_exact x (parts.1 ∪ parts.2) (colourCap * b)
        (Theory.prefixesFor (parts.1 ∪ parts.2))
      rw [show SeedMachine.encodePool (Theory.prefixesFor (parts.1 ∪ parts.2)) =
        FrontierMachine.encodedPrefixes (Theory.prefixesFor (parts.1 ∪ parts.2)) from rfl, seeds]
      rw [WordOutput.finishWords_exact]
      simp only [ite_eq_left budget, officialOut, Theory.enumerate, FrontierMachine.model,
        Function.comp_def]
    · simp [budget, sel, officialOut]
  · simp [solveBits, AnchorMachine.fromInput_rejects _ _ _ valid, solveAnchored,
      SeedMachine.fromAnchors, sel, solver, Theory.solveWith, valid, officialOut]
theorem solver_cpt : ComputableInPolyTime officialIn officialOut solver := by
  obtain ⟨machine⟩ := cpt_solveBits
  refine ⟨⟨machine.toTM2ComputableAux, machine.time, ?_⟩⟩
  intro p
  simpa only [solveBits_exact] using machine.outputsFun p

end MachineSupport
end PEqualNP.Outside.L_meta_77448

theorem PEqualNP.Outside.L_meta_77448 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let code := PEqualNP.CircuitLowerBounds.encodeNat
let enc := fun p : Nat × Nat × List Bool =>
  List.replicate p.1 true ++ [false] ++ code p.2.1 ++ p.2.2
let out := fun l : List Nat => l.flatMap code
∀ r : Nat, 0 < r → ∃ solve : Nat × Nat × List Bool → List Nat,
  PEqualNP.Library.ComputableInPolyTime enc out solve ∧
  ∀ (b n : Nat) (x : List Bool), x.length = Nat.choose n 2 →
    let y := solve (b,n,x)
    let V := (Finset.univ : Finset (Fin n))
    let adj := fun (u v : Fin n) =>
      let a := min u.val v.val
      let j := max u.val v.val
      u ≠ v ∧ x.getD (a*(2*n-a-1)/2 + (j-a-1)) false = true
    let proper := fun f : Fin n → Fin 3 => ∀ u v, adj u v → f u ≠ f v
    let words := ((Finset.univ : Finset (Fin n → Fin 3)).filter proper).image
      (fun f => V.sum (fun v => (f v).val * 3^v.val))
    y.Nodup ∧ y.toFinset ⊆ words ∧
    ∀ (k h : Nat) (D : Finset (Fin n)) (z : Fin n → Fin 3),
      D.card ≤ k → (∀ i, max 1 (2*h) ≤ ((V \ D).filter (fun v => z v = i)).card) →
      (∀ v ∈ V \ D, ((V \ D).filter (fun u => z u ≠ z v ∧ ¬adj u v)).card ≤ h) →
      3^k * 2^(3*k / (2^r-1)) ≤ b → y.toFinset = words) :=
  PEqualNP.Outside.L_meta_77448.MachineSupport.official_from_solver_cpt PEqualNP.Outside.L_meta_77448.MachineSupport.solver_cpt
