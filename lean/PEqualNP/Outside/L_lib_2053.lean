import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2053

open Finset

section alg

variable {k h : ℕ} (H : Fin h → Fin k → Fin 3)

def ss (t : ℕ) (l : Bool) (x : Fin k → Fin 3) (j : Fin h) : Fin 3 :=
  ∑ i : Fin k, if decide (i.val < t) = l then H j i * x i else 0

def live (t : ℕ) : Finset (Fin h → Fin 3) :=
  (univ.image (ss H t true)) ∩ (univ.image (ss H t false))

def cm (t : ℕ) (a : Fin 3) (j : Fin h) : Fin 3 := ∑ i : Fin k, if i.val = t then H j i * a else 0

theorem sT (t : ℕ) (x : Fin k → Fin 3) (j : Fin h) :
    ss H t true x j = ∑ i, if i.val < t then H j i * x i else 0 := by simp [ss]

theorem sF (t : ℕ) (x : Fin k → Fin 3) (j : Fin h) :
    ss H t false x j = ∑ i, if i.val < t then 0 else H j i * x i := by
  simp only [ss]; congr 1; funext i; by_cases hi : i.val < t <;> simp [hi]

theorem sadd (t : ℕ) (x : Fin k → Fin 3) (j : Fin h) :
    ss H t true x j + ss H t false x j = ss H k true x j := by
  rw [sT, sF, sT, ← sum_add_distrib]; congr 1; funext i
  by_cases hi : i.val < t <;> simp [hi, i.isLt]

theorem locT (t : ℕ) {x y : Fin k → Fin 3} (hxy : ∀ i : Fin k, i.val < t → x i = y i) :
    ss H t true x = ss H t true y := by
  funext j; rw [sT, sT]; congr 1; funext i
  by_cases hi : i.val < t <;> simp [hi, hxy i]

theorem locF (t : ℕ) {x y : Fin k → Fin 3} (hxy : ∀ i : Fin k, t ≤ i.val → x i = y i) :
    ss H t false x = ss H t false y := by
  funext j; rw [sF, sF]; congr 1; funext i
  by_cases hi : i.val < t
  · simp [hi]
  · simp [hi, hxy i (by omega)]

theorem sucT (t : ℕ) (ht : t < k) (x : Fin k → Fin 3) (j : Fin h) :
    ss H (t+1) true x j = ss H t true x j + cm H t (x ⟨t, ht⟩) j := by
  simp only [sT, cm, ← sum_add_distrib]; congr 1; funext i
  by_cases h2 : i.val = t
  · have : i = ⟨t, ht⟩ := Fin.ext h2
    subst this; simp
  · by_cases h1 : i.val < t
    · simp [h1, h2, show i.val < t+1 by omega]
    · simp [h1, h2, show ¬ i.val < t+1 by omega]

theorem sucF (t : ℕ) (ht : t < k) (x : Fin k → Fin 3) (j : Fin h) :
    ss H t false x j = cm H t (x ⟨t, ht⟩) j + ss H (t+1) false x j := by
  simp only [sF, cm, ← sum_add_distrib]; congr 1; funext i
  by_cases h2 : i.val = t
  · have : i = ⟨t, ht⟩ := Fin.ext h2
    subst this; simp
  · by_cases h1 : i.val < t
    · simp [h1, h2, show i.val < t+1 by omega]
    · simp [h1, h2, show ¬ i.val < t+1 by omega]

theorem two (t : ℕ) (l : Bool) (x : Fin k → Fin 3) (j : Fin h) :
    ss H t l (fun i => 2 * x i) j = 2 * ss H t l x j := by
  simp only [ss, mul_sum]; refine sum_congr rfl fun i _ => ?_
  split_ifs
  · exact mul_left_comm _ _ _
  · simp

theorem f3a : ∀ p q : Fin 3, p + q = 0 → p = 2 * q := by decide

theorem f3b : ∀ p : Fin 3, p + 2 * p = 0 := by decide

theorem mem_live (t : ℕ) (s : Fin h → Fin 3) :
    s ∈ live H t ↔ (∃ x, ss H t true x = s) ∧ ∃ x, ss H t false x = s := by
  simp [live]

theorem zlive (t : ℕ) : (0 : Fin h → Fin 3) ∈ live H t := by
  rw [mem_live]; exact ⟨⟨0, by funext j; simp [ss]⟩, ⟨0, by funext j; simp [ss]⟩⟩

theorem L1 (t : ℕ) (x : Fin k → Fin 3) (hx : ∀ j, ss H k true x j = 0) :
    ss H t true x ∈ live H t := by
  rw [mem_live]; refine ⟨⟨x, rfl⟩, fun i => 2 * x i, ?_⟩
  funext j; rw [two]; exact (f3a _ _ (by rw [sadd]; exact hx j)).symm

theorem negL (t : ℕ) (s : Fin h → Fin 3) (hs : s ∈ live H t) :
    ∃ z, ∀ j, s j + ss H t false z j = 0 := by
  obtain ⟨-, z, rfl⟩ := (mem_live H t s).1 hs
  exact ⟨fun i => 2 * z i, fun j => by rw [two]; exact f3b _⟩

theorem L2 (t : ℕ) (s : Fin h → Fin 3) (hs : s ∈ live H t) (x : Fin k → Fin 3)
    (hx : ss H t true x = s) :
    ∃ y, (∀ j, ss H k true y j = 0) ∧ ∀ i : Fin k, i.val < t → y i = x i := by
  obtain ⟨z, hz⟩ := negL H t s hs
  refine ⟨fun i => if i.val < t then x i else z i, fun j => ?_, fun i hi => if_pos hi⟩
  rw [← sadd H t _ j, locT H t (y := x) (fun i hi => if_pos hi),
    locF H t (y := z) (fun i hi => if_neg (by omega)), hx]
  exact hz j

theorem L3 (t : ℕ) (s : Fin h → Fin 3) (hs : s ∈ live H t) (x : Fin k → Fin 3)
    (hx : ∀ j, s j + ss H t false x j = 0) :
    ∃ y, (∀ j, ss H k true y j = 0) ∧ ∀ i : Fin k, t ≤ i.val → y i = x i := by
  obtain ⟨⟨z, rfl⟩, -⟩ := (mem_live H t s).1 hs
  refine ⟨fun i => if i.val < t then z i else x i, fun j => ?_, fun i hi => if_neg (by omega)⟩
  rw [← sadd H t _ j, locT H t (y := z) (fun i hi => if_pos hi),
    locF H t (y := x) (fun i hi => if_neg (by omega))]
  exact hx j

end alg

structure Prog (E : Type) where
  p : ℕ
  lst : Fin p → Finset (Fin 3)
  cs : List (((Fin 4 → Fin 3) → Bool) × (Fin 4 → E ⊕ Fin p))

namespace Prog

variable {E E' : Type}

def Den (P : Prog E) (e : E → Fin 3) : Prop :=
  ∃ y : Fin P.p → Fin 3, (∀ a, y a ∈ P.lst a) ∧
    ∀ c ∈ P.cs, c.1 (fun r => Sum.elim e y (c.2 r)) = true

def size (P : Prog E) : ℕ := P.p + P.cs.length

def top : Prog E := ⟨0, Fin.elim0, []⟩

def atom (R : (Fin 4 → Fin 3) → Bool) (σ : Fin 4 → E) : Prog E :=
  ⟨0, Fin.elim0, [(R, fun r => Sum.inl (σ r))]⟩

def liftL (q : ℕ) {p : ℕ} : E ⊕ Fin p → E ⊕ Fin (p + q)
  | Sum.inl e => Sum.inl e
  | Sum.inr a => Sum.inr (Fin.castAdd q a)

def liftR (p : ℕ) {q : ℕ} : E ⊕ Fin q → E ⊕ Fin (p + q)
  | Sum.inl e => Sum.inl e
  | Sum.inr a => Sum.inr (Fin.natAdd p a)

def and (P Q : Prog E) : Prog E :=
  ⟨P.p + Q.p, Fin.append P.lst Q.lst,
    P.cs.map (fun c => (c.1, fun r => liftL Q.p (c.2 r))) ++
    Q.cs.map (fun c => (c.1, fun r => liftR P.p (c.2 r)))⟩

def all : List (Prog E) → Prog E
  | [] => top
  | P :: L => and P (all L)

def mapE {n : ℕ} (f : E → E') : E ⊕ Fin n → E' ⊕ Fin n
  | Sum.inl e => Sum.inl (f e)
  | Sum.inr a => Sum.inr a

def map (f : E → E') (P : Prog E) : Prog E' :=
  ⟨P.p, P.lst, P.cs.map (fun c => (c.1, fun r => mapE f (c.2 r)))⟩

def hideE (q p : ℕ) : (E ⊕ Fin q) ⊕ Fin p → E ⊕ Fin (q + p)
  | Sum.inl (Sum.inl e) => Sum.inl e
  | Sum.inl (Sum.inr b) => Sum.inr (Fin.castAdd p b)
  | Sum.inr a => Sum.inr (Fin.natAdd q a)

def hide (q : ℕ) (L : Fin q → Finset (Fin 3)) (P : Prog (E ⊕ Fin q)) : Prog E :=
  ⟨q + P.p, Fin.append L P.lst, P.cs.map (fun c => (c.1, fun r => hideE q P.p (c.2 r)))⟩

theorem den_top (e : E → Fin 3) : (top : Prog E).Den e :=
  ⟨Fin.elim0, fun a => a.elim0, fun c hc => absurd hc (List.not_mem_nil)⟩

theorem size_top : (top : Prog E).size = 0 := rfl

theorem den_atom (R : (Fin 4 → Fin 3) → Bool) (σ : Fin 4 → E) (e : E → Fin 3) :
    (atom R σ).Den e ↔ R (fun r => e (σ r)) = true := by
  constructor
  · rintro ⟨y, -, hc⟩
    exact hc _ (List.mem_singleton_self _)
  · intro hR
    refine ⟨Fin.elim0, fun a => a.elim0, fun c hc => ?_⟩
    rw [show c = _ from List.mem_singleton.1 hc]; exact hR

theorem size_atom (R : (Fin 4 → Fin 3) → Bool) (σ : Fin 4 → E) : (atom R σ).size = 1 := rfl

theorem elimL {p q : ℕ} (e : E → Fin 3) (y : Fin (p + q) → Fin 3) (x : E ⊕ Fin p) :
    Sum.elim e y (liftL q x) = Sum.elim e (fun a => y (Fin.castAdd q a)) x := by
  cases x <;> rfl

theorem elimR {p q : ℕ} (e : E → Fin 3) (y : Fin (p + q) → Fin 3) (x : E ⊕ Fin q) :
    Sum.elim e y (liftR p x) = Sum.elim e (fun a => y (Fin.natAdd p a)) x := by
  cases x <;> rfl

theorem den_and (P Q : Prog E) (e : E → Fin 3) : (and P Q).Den e ↔ P.Den e ∧ Q.Den e := by
  dsimp only [Den, and]
  constructor
  · rintro ⟨y, hy, hc⟩
    refine ⟨⟨fun a => y (Fin.castAdd Q.p a), fun a => ?_, fun c hcm => ?_⟩,
      ⟨fun a => y (Fin.natAdd P.p a), fun a => ?_, fun c hcm => ?_⟩⟩
    · simpa using hy (Fin.castAdd Q.p a)
    · have := hc _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun c : ((Fin 4 → Fin 3) → Bool) × (Fin 4 → E ⊕ Fin P.p) => (c.1, fun r => liftL Q.p (c.2 r))) hcm))
      simpa only [elimL] using this
    · simpa using hy (Fin.natAdd P.p a)
    · have := hc _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun c : ((Fin 4 → Fin 3) → Bool) × (Fin 4 → E ⊕ Fin Q.p) => (c.1, fun r => liftR P.p (c.2 r))) hcm))
      simpa only [elimR] using this
  · rintro ⟨⟨y1, hy1, hc1⟩, ⟨y2, hy2, hc2⟩⟩
    refine ⟨Fin.append y1 y2, fun a => ?_, fun c hcm => ?_⟩
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simpa using hy1 a
      · simpa using hy2 a
    · rw [List.mem_append, List.mem_map, List.mem_map] at hcm
      rcases hcm with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
      · simp only [elimL, Fin.append_left]; exact hc1 c' hc'
      · simp only [elimR, Fin.append_right]; exact hc2 c' hc'

theorem size_and (P Q : Prog E) : (and P Q).size = P.size + Q.size := by
  simp [size, and]; omega

theorem den_all (L : List (Prog E)) (e : E → Fin 3) : (all L).Den e ↔ ∀ P ∈ L, P.Den e := by
  induction L with
  | nil => simp [all, den_top]
  | cons P L ih => simp [all, den_and, ih]

theorem size_all (L : List (Prog E)) : (all L).size = (L.map size).sum := by
  induction L with
  | nil => rfl
  | cons P L ih => simp [all, size_and, ih]

theorem elimM {n : ℕ} (f : E → E') (e : E' → Fin 3) (y : Fin n → Fin 3) (x : E ⊕ Fin n) :
    Sum.elim e y (mapE f x) = Sum.elim (fun x => e (f x)) y x := by
  cases x <;> rfl

theorem den_map (f : E → E') (P : Prog E) (e : E' → Fin 3) :
    (map f P).Den e ↔ P.Den (fun x => e (f x)) := by
  dsimp only [Den, map]
  constructor
  · rintro ⟨y, hy, hc⟩
    refine ⟨y, hy, fun c hcm => ?_⟩
    have := hc _ (List.mem_map_of_mem (f := fun c : ((Fin 4 → Fin 3) → Bool) × (Fin 4 → E ⊕ Fin P.p) => (c.1, fun r => mapE f (c.2 r))) hcm)
    simpa only [elimM] using this
  · rintro ⟨y, hy, hc⟩
    refine ⟨y, hy, fun c hcm => ?_⟩
    rw [List.mem_map] at hcm
    obtain ⟨c', hc', rfl⟩ := hcm
    simp only [elimM]; exact hc c' hc'

theorem size_map (f : E → E') (P : Prog E) : (map f P).size = P.size := by
  simp [size, map]

theorem elimH {q p : ℕ} (e : E → Fin 3) (y : Fin (q + p) → Fin 3) (x : (E ⊕ Fin q) ⊕ Fin p) :
    Sum.elim e y (hideE q p x) =
      Sum.elim (Sum.elim e (fun b => y (Fin.castAdd p b))) (fun a => y (Fin.natAdd q a)) x := by
  rcases x with (x | x) | x <;> rfl

theorem den_hide (q : ℕ) (L : Fin q → Finset (Fin 3)) (P : Prog (E ⊕ Fin q)) (e : E → Fin 3) :
    (hide q L P).Den e ↔ ∃ y : Fin q → Fin 3, (∀ a, y a ∈ L a) ∧ P.Den (Sum.elim e y) := by
  dsimp only [Den, hide]
  constructor
  · rintro ⟨y, hy, hc⟩
    refine ⟨fun b => y (Fin.castAdd P.p b), fun a => ?_, fun a => y (Fin.natAdd q a), fun a => ?_, fun c hcm => ?_⟩
    · simpa using hy (Fin.castAdd P.p a)
    · simpa using hy (Fin.natAdd q a)
    · have := hc _ (List.mem_map_of_mem (f := fun c : ((Fin 4 → Fin 3) → Bool) × (Fin 4 → (E ⊕ Fin q) ⊕ Fin P.p) => (c.1, fun r => hideE q P.p (c.2 r))) hcm)
      simpa only [elimH] using this
  · rintro ⟨y1, hy1, y2, hy2, hc⟩
    refine ⟨Fin.append y1 y2, fun a => ?_, fun c hcm => ?_⟩
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simpa using hy1 a
      · simpa using hy2 a
    · rw [List.mem_map] at hcm
      obtain ⟨c', hc', rfl⟩ := hcm
      simp only [elimH, Fin.append_left, Fin.append_right]; exact hc c' hc'

theorem size_hide (q : ℕ) (L : Fin q → Finset (Fin 3)) (P : Prog (E ⊕ Fin q)) :
    (hide q L P).size = q + P.size := by
  simp [size, hide]; omega

end Prog

namespace Prog

variable {E E' : Type}

def neR : (Fin 4 → Fin 3) → Bool := fun v => decide (v 0 ≠ v 1)

def NE (P : Prog E) : Prop := ∀ c ∈ P.cs, c.1 = neR

theorem ne_top : NE (top : Prog E) := fun c hc => absurd hc List.not_mem_nil

theorem ne_and {P Q : Prog E} (hP : NE P) (hQ : NE Q) : NE (and P Q) := by
  show ∀ c ∈ (P.cs.map (fun c => (c.1, fun r => liftL Q.p (c.2 r))) ++
    Q.cs.map (fun c => (c.1, fun r => liftR P.p (c.2 r))) :
      List (((Fin 4 → Fin 3) → Bool) × (Fin 4 → E ⊕ Fin (P.p + Q.p)))), c.1 = neR
  intro c hc
  rw [List.mem_append, List.mem_map, List.mem_map] at hc
  rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
  · exact hP c' hc'
  · exact hQ c' hc'

theorem ne_all (L : List (Prog E)) (hL : ∀ P ∈ L, NE P) : NE (all L) := by
  induction L with
  | nil => exact ne_top
  | cons P L ih =>
    exact ne_and (hL P List.mem_cons_self) (ih fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ))

theorem ne_map (f : E → E') {P : Prog E} (hP : NE P) : NE (map f P) := by
  show ∀ c ∈ (P.cs.map (fun c => (c.1, fun r => mapE f (c.2 r))) :
      List (((Fin 4 → Fin 3) → Bool) × (Fin 4 → E' ⊕ Fin P.p))), c.1 = neR
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact hP c' hc'

theorem ne_hide (q : ℕ) (L : Fin q → Finset (Fin 3)) {P : Prog (E ⊕ Fin q)} (hP : NE P) :
    NE (hide q L P) := by
  show ∀ c ∈ (P.cs.map (fun c => (c.1, fun r => hideE q P.p (c.2 r))) :
      List (((Fin 4 → Fin 3) → Bool) × (Fin 4 → E ⊕ Fin (q + P.p)))), c.1 = neR
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact hP c' hc'

def ed {n : ℕ} (u v : Fin 2 ⊕ Fin n) : ((Fin 4 → Fin 3) → Bool) × (Fin 4 → Fin 2 ⊕ Fin n) :=
  (neR, ![u, v, u, u])

def lit : Fin 3 → Prog (Fin 2)
  | 0 => ⟨2, ![{0, 2}, {1, 2}], [ed (.inl 0) (.inr 0), ed (.inl 1) (.inr 1), ed (.inr 0) (.inr 1)]⟩
  | 1 => ⟨2, ![{1, 2}, {1, 2}], [ed (.inl 0) (.inr 0), ed (.inl 1) (.inr 1), ed (.inr 0) (.inr 1)]⟩
  | 2 => ⟨2, ![{1, 2}, {1, 2}], [ed (.inl 0) (.inr 0), ed (.inl 1) (.inr 0)]⟩

def ed3 {n : ℕ} (u v : Fin 3 ⊕ Fin n) : ((Fin 4 → Fin 3) → Bool) × (Fin 4 → Fin 3 ⊕ Fin n) :=
  (neR, ![u, v, u, u])

def orG : Prog (Fin 3) :=
  ⟨4, ![{0, 2}, {0, 2}, {0, 2}, {0, 1, 2}],
    [ed3 (.inl 0) (.inr 0), ed3 (.inl 1) (.inr 1), ed3 (.inl 2) (.inr 3),
     ed3 (.inr 0) (.inr 2), ed3 (.inr 1) (.inr 3), ed3 (.inr 2) (.inr 3)]⟩

theorem lit_ok : ∀ τ x q : Fin 3, q ≠ 2 → ((lit τ).Den ![x, q] ↔ ¬(q = 1 ∧ x = τ)) := by
  unfold Den; decide

theorem or_ok : ∀ a b o : Fin 3, a ≠ 2 → b ≠ 2 → o ≠ 2 →
    (orG.Den ![a, b, o] ↔ ¬(o = 1 ∧ a = 0 ∧ b = 0)) := by
  unfold Den; decide

theorem ne_lit (τ : Fin 3) : NE (lit τ) := by
  fin_cases τ <;> simp [NE, lit, ed] <;> intro a b hab <;> simpa using List.mem_map_of_mem (f := Prod.fst) hab

theorem ne_or : NE orG := by
  simp [NE, orG, ed3]; intro a b hab; simpa using List.mem_map_of_mem (f := Prod.fst) hab

end Prog

namespace Prog

variable {E E' : Type}

theorem lit_ok' : ∀ (τ : Fin 3) (v : Fin 2 → Fin 3), v 1 ≠ 2 →
    ((lit τ).Den v ↔ ¬(v 1 = 1 ∧ v 0 = τ)) := by
  unfold Den; decide

theorem or_ok' : ∀ v : Fin 3 → Fin 3, v 0 ≠ 2 → v 1 ≠ 2 → v 2 ≠ 2 →
    (orG.Den v ↔ ¬(v 2 = 1 ∧ v 0 = 0 ∧ v 1 = 0)) := by
  unfold Den; decide

def clL (bt : Bool) : Fin 7 → Finset (Fin 3) :=
  fun a => if a.val = 6 then (if bt then {0, 1} else {1}) else {0, 1}

def cl (bt : Bool) (τ : Fin 4 → Fin 3) : Prog (Fin 4) :=
  hide 7 (clL bt)
    (all [map ![Sum.inl 0, Sum.inr 0] (lit (τ 0)), map ![Sum.inl 1, Sum.inr 1] (lit (τ 1)),
      map ![Sum.inl 2, Sum.inr 2] (lit (τ 2)), map ![Sum.inl 3, Sum.inr 3] (lit (τ 3)),
      map ![Sum.inr 0, Sum.inr 1, Sum.inr 4] orG, map ![Sum.inr 4, Sum.inr 2, Sum.inr 5] orG,
      map ![Sum.inr 5, Sum.inr 3, Sum.inr 6] orG])

theorem b01 (u : Fin 3) (hu : u ∈ ({0, 1} : Finset (Fin 3))) : u ≠ 2 := by
  revert u; decide

theorem b01' (u : Fin 3) (hu : u ∈ ({0, 1} : Finset (Fin 3))) : u ≠ 0 → u = 1 := by
  revert u; decide

theorem cl_ok (bt : Bool) (τ : Fin 4 → Fin 3) (x : Fin 4 → Fin 3) :
    (cl bt τ).Den x ↔ (bt = true ∨ ∃ l, x l ≠ τ l) := by
  unfold cl
  rw [den_hide]
  simp only [den_all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, den_map]
  have hL : ∀ (y : Fin 7 → Fin 3), (∀ a, y a ∈ clL bt a) → ∀ a : Fin 7, a.val ≠ 6 → y a ∈ ({0, 1} : Finset (Fin 3)) := by
    intro y hy a ha; have := hy a; simp only [clL, ha, if_false] at this; exact this
  have h6 : ∀ (y : Fin 7 → Fin 3), (∀ a, y a ∈ clL bt a) → y 6 ≠ 2 ∧ (bt = false → y 6 = 1) := by
    intro y hy; have h := hy 6; revert h; generalize y 6 = u; revert u; cases bt <;> decide
  constructor
  · rintro ⟨y, hy, h0, h1, h2, h3, h4, h5, h7⟩
    by_cases hb : bt = true
    · exact Or.inl hb
    right
    have q : ∀ a : Fin 7, a.val ≠ 6 → y a ≠ 2 := fun a ha => b01 _ (hL y hy a ha)
    have q' : ∀ a : Fin 7, a.val ≠ 6 → y a ≠ 0 → y a = 1 := fun a ha => b01' _ (hL y hy a ha)
    rw [lit_ok' _ _ (by simpa using q 0 (by decide))] at h0
    rw [lit_ok' _ _ (by simpa using q 1 (by decide))] at h1
    rw [lit_ok' _ _ (by simpa using q 2 (by decide))] at h2
    rw [lit_ok' _ _ (by simpa using q 3 (by decide))] at h3
    rw [or_ok' _ (by simpa using q 0 (by decide)) (by simpa using q 1 (by decide))
      (by simpa using q 4 (by decide))] at h4
    rw [or_ok' _ (by simpa using q 4 (by decide)) (by simpa using q 2 (by decide))
      (by simpa using q 5 (by decide))] at h5
    rw [or_ok' _ (by simpa using q 5 (by decide)) (by simpa using q 3 (by decide))
      (by simpa using (h6 y hy).1)] at h7
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Sum.elim_inl, Sum.elim_inr] at h0 h1 h2 h3 h4 h5 h7
    have y6 : y 6 = 1 := (h6 y hy).2 (by simpa using hb)
    by_contra hne0
    have hne : ∀ l, x l = τ l := fun l => by
      by_contra hc; exact hne0 ⟨l, hc⟩
    have e0 : y 0 = 0 := by
      by_contra hc; exact h0 ⟨q' 0 (by decide) hc, hne 0⟩
    have e1 : y 1 = 0 := by
      by_contra hc; exact h1 ⟨q' 1 (by decide) hc, hne 1⟩
    have e2 : y 2 = 0 := by
      by_contra hc; exact h2 ⟨q' 2 (by decide) hc, hne 2⟩
    have e3 : y 3 = 0 := by
      by_contra hc; exact h3 ⟨q' 3 (by decide) hc, hne 3⟩
    have e4 : y 4 = 0 := by
      by_contra hc; exact h4 ⟨q' 4 (by decide) hc, e0, e1⟩
    have e5 : y 5 = 0 := by
      by_contra hc; exact h5 ⟨q' 5 (by decide) hc, e4, e2⟩
    exact h7 ⟨y6, e5, e3⟩
  · intro hx
    have hm : ∀ u v : Fin 3, u ≠ 2 → v ≠ 2 → max u v ≠ 2 := by decide
    have hm2 : ∀ u v : Fin 3, u ≠ 2 → v ≠ 2 → ¬(max u v = 1 ∧ u = 0 ∧ v = 0) := by decide
    have hmx : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 → (a = 1 ∨ b = 1) → max a b = 1 := by decide
    have h01 : ∀ u : Fin 3, u ≠ 2 → u ∈ ({0, 1} : Finset (Fin 3)) := by decide
    obtain ⟨q, hqdef⟩ : ∃ q : Fin 4 → Fin 3, q = fun l => if x l = τ l then 0 else 1 := ⟨_, rfl⟩
    have hq : ∀ l, q l ≠ 2 := by
      intro l; rw [hqdef]; by_cases h : x l = τ l <;> simp [h] <;> decide
    have hl : ∀ l, ¬(q l = 1 ∧ x l = τ l) := by
      intro l; rw [hqdef]; by_cases h : x l = τ l <;> simp [h]
    have hq1 : ∀ l, x l ≠ τ l → q l = 1 := by
      intro l h; rw [hqdef]; simp [h]
    obtain ⟨o1, ho1⟩ : ∃ o, o = max (q 0) (q 1) := ⟨_, rfl⟩
    obtain ⟨o2, ho2⟩ : ∃ o, o = max o1 (q 2) := ⟨_, rfl⟩
    obtain ⟨o3, ho3⟩ : ∃ o, o = max o2 (q 3) := ⟨_, rfl⟩
    have g1 : o1 ≠ 2 := ho1 ▸ hm _ _ (hq _) (hq _)
    have g2 : o2 ≠ 2 := ho2 ▸ hm _ _ g1 (hq _)
    have g3 : o3 ≠ 2 := ho3 ▸ hm _ _ g2 (hq _)
    have g3' : bt = false → o3 = 1 := by
      intro hb
      rcases hx with hx | ⟨l, hl'⟩
      · rw [hb] at hx; exact absurd hx (by decide)
      · have hql := hq1 l hl'
        subst ho1 ho2 ho3
        fin_cases l
        · exact hmx _ _ g2 (hq _) (Or.inl (hmx _ _ g1 (hq _) (Or.inl (hmx _ _ (hq _) (hq _) (Or.inl hql)))))
        · exact hmx _ _ g2 (hq _) (Or.inl (hmx _ _ g1 (hq _) (Or.inl (hmx _ _ (hq _) (hq _) (Or.inr hql)))))
        · exact hmx _ _ g2 (hq _) (Or.inl (hmx _ _ g1 (hq _) (Or.inr hql)))
        · exact hmx _ _ g2 (hq _) (Or.inr hql)
    refine ⟨![q 0, q 1, q 2, q 3, o1, o2, o3], fun a => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases a
      · exact h01 _ (hq _)
      · exact h01 _ (hq _)
      · exact h01 _ (hq _)
      · exact h01 _ (hq _)
      · exact h01 _ g1
      · exact h01 _ g2
      · show o3 ∈ clL bt 6
        cases bt
        · simp [clL, g3' rfl]
        · exact h01 _ g3
    · rw [lit_ok' _ _ (by simpa using hq 0)]; simpa using hl 0
    · rw [lit_ok' _ _ (by simpa using hq 1)]; simpa using hl 1
    · rw [lit_ok' _ _ (by simpa using hq 2)]; simpa using hl 2
    · rw [lit_ok' _ _ (by simpa using hq 3)]; simpa using hl 3
    · rw [or_ok' _ (by simpa using hq 0) (by simpa using hq 1) (by simpa using g1)]
      have := hm2 _ _ (hq 0) (hq 1); rw [← ho1] at this; simpa using this
    · rw [or_ok' _ (by simpa using g1) (by simpa using hq 2) (by simpa using g2)]
      have := hm2 _ _ g1 (hq 2); rw [← ho2] at this; simpa using this
    · rw [or_ok' _ (by simpa using g2) (by simpa using hq 3) (by simpa using g3)]
      have := hm2 _ _ g2 (hq 3); rw [← ho3] at this; simpa using this

end Prog

namespace Prog

variable {E E' : Type}

noncomputable def rel (R : (Fin 4 → Fin 3) → Bool) : Prog (Fin 4) :=
  all ((Finset.univ : Finset (Fin 4 → Fin 3)).toList.map (fun τ => cl (R τ) τ))

theorem rel_ok (R : (Fin 4 → Fin 3) → Bool) (x : Fin 4 → Fin 3) :
    (rel R).Den x ↔ R x = true := by
  unfold rel
  rw [den_all]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, cl_ok]
  constructor
  · intro h
    rcases h x with h | ⟨l, hl⟩
    · exact h
    · exact absurd rfl hl
  · intro hR τ
    by_cases hτ : τ = x
    · subst hτ; exact Or.inl hR
    · right; by_contra hc
      exact hτ (funext fun l => by by_contra h2; exact hc ⟨l, fun h3 => h2 h3.symm⟩)

theorem ne_cl (bt : Bool) (τ : Fin 4 → Fin 3) : NE (cl bt τ) := by
  unfold cl
  refine ne_hide _ _ (ne_all _ ?_)
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ne_map _ (ne_lit _) | exact ne_map _ ne_or

theorem ne_rel (R : (Fin 4 → Fin 3) → Bool) : NE (rel R) := by
  unfold rel
  refine ne_all _ ?_
  intro P hP
  simp only [List.mem_map] at hP
  obtain ⟨τ, -, rfl⟩ := hP
  exact ne_cl _ _

theorem size_lit (τ : Fin 3) : (lit τ).size ≤ 5 := by
  fin_cases τ <;> decide

theorem size_or : orG.size = 10 := rfl

theorem size_cl (bt : Bool) (τ : Fin 4 → Fin 3) : (cl bt τ).size ≤ 57 := by
  unfold cl
  rw [size_hide, size_all]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size_map, size_or]
  have h0 := size_lit (τ 0); have h1 := size_lit (τ 1)
  have h2 := size_lit (τ 2); have h3 := size_lit (τ 3)
  omega

theorem size_rel (R : (Fin 4 → Fin 3) → Bool) : (rel R).size ≤ 4617 := by
  unfold rel
  rw [size_all, List.map_map]
  have hlen : ((Finset.univ : Finset (Fin 4 → Fin 3)).toList.map (size ∘ fun τ => cl (R τ) τ)).length = 81 := by
    rw [List.length_map, Finset.length_toList, Finset.card_univ]; simp
  have := List.sum_le_card_nsmul ((Finset.univ : Finset (Fin 4 → Fin 3)).toList.map (size ∘ fun τ => cl (R τ) τ)) 57
    (by
      intro a ha
      simp only [List.mem_map, Function.comp] at ha
      obtain ⟨τ, -, rfl⟩ := ha
      exact size_cl _ _)
  rw [hlen] at this
  simpa using this

noncomputable def comp (P : Prog E) : Prog E :=
  hide P.p P.lst (all (P.cs.map (fun c => map c.2 (rel c.1))))

theorem comp_den (P : Prog E) (e : E → Fin 3) : (comp P).Den e ↔ P.Den e := by
  unfold comp
  rw [den_hide]
  simp only [den_all, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    den_map, rel_ok]
  rfl

theorem comp_ne (P : Prog E) : NE (comp P) := by
  unfold comp
  refine ne_hide _ _ (ne_all _ ?_)
  intro Q hQ
  simp only [List.mem_map] at hQ
  obtain ⟨c, -, rfl⟩ := hQ
  exact ne_map _ (ne_rel _)

theorem comp_size (P : Prog E) : (comp P).size ≤ 4617 * P.size := by
  unfold comp
  rw [size_hide, size_all, List.map_map]
  have := List.sum_le_card_nsmul (P.cs.map (size ∘ fun c => map c.2 (rel c.1))) 4617
    (by
      intro a ha
      simp only [List.mem_map, Function.comp] at ha
      obtain ⟨c, -, rfl⟩ := ha
      rw [size_map]; exact size_rel _)
  rw [List.length_map] at this
  simp only [smul_eq_mul] at this
  have hs : P.size = P.p + P.cs.length := rfl
  rw [hs]; omega

end Prog

section modB

theorem mb_ssadd {k h : ℕ} (H : Fin h → Fin k → Fin 3) (t : ℕ) (l : Bool) (x y : Fin k → Fin 3) :
    ss H t l (x + y) = ss H t l x + ss H t l y := by
  funext j
  simp only [ss, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_add]

theorem live_add {k h : ℕ} (H : Fin h → Fin k → Fin 3) (t : ℕ) :
    ∀ u ∈ live H t, ∀ v ∈ live H t, u + v ∈ live H t := by
  intro u hu v hv
  rw [mem_live] at hu hv ⊢
  obtain ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ := hu
  obtain ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ := hv
  exact ⟨⟨x1 + x2, by rw [mb_ssadd, hx1, hx2]⟩, ⟨y1 + y2, by rw [mb_ssadd, hy1, hy2]⟩⟩

def mbEmb {d h : ℕ} (β : Fin d → Fin h → Fin 3) (c : Fin d → Fin 3) : Fin h → Fin 3 :=
  ∑ l, fun j => c l * β l j

theorem mbEmb_apply {d h : ℕ} (β : Fin d → Fin h → Fin 3) (c : Fin d → Fin 3) (j : Fin h) :
    mbEmb β c j = ∑ l, c l * β l j := by
  simp [mbEmb, Finset.sum_apply]

theorem mbEmb_succ {d h : ℕ} (β : Fin (d+1) → Fin h → Fin 3) (c : Fin (d+1) → Fin 3) (j : Fin h) :
    mbEmb β c j = c 0 * β 0 j + mbEmb (Fin.tail β) (Fin.tail c) j := by
  rw [mbEmb_apply, mbEmb_apply, Fin.sum_univ_succ]
  rfl

theorem mb_smul {h : ℕ} (L : Finset (Fin h → Fin 3)) (hz : (0 : Fin h → Fin 3) ∈ L)
    (hadd : ∀ u ∈ L, ∀ v ∈ L, u + v ∈ L) (a : Fin 3) (x : Fin h → Fin 3) (hx : x ∈ L) :
    (fun j => a * x j) ∈ L := by
  have key : ∀ a b : Fin 3, a * b = if a = 0 then 0 else if a = 1 then b else b + b := by decide
  have e : (fun j => a * x j) = if a = 0 then 0 else if a = 1 then x else x + x := by
    funext j; rw [key]; split_ifs <;> rfl
  rw [e]; split_ifs
  exacts [hz, hx, hadd _ hx _ hx]

theorem mb_emb_mem {d h : ℕ} (L : Finset (Fin h → Fin 3)) (hz : (0 : Fin h → Fin 3) ∈ L)
    (hadd : ∀ u ∈ L, ∀ v ∈ L, u + v ∈ L) (β : Fin d → Fin h → Fin 3) (hβ : ∀ l, β l ∈ L)
    (c : Fin d → Fin 3) : mbEmb β c ∈ L :=
  Finset.sum_induction _ (· ∈ L) (fun a b ha hb => hadd a ha b hb) hz
    (fun l _ => mb_smul L hz hadd (c l) (β l) (hβ l))

theorem mb_card {d h : ℕ} (β : Fin d → Fin h → Fin 3) (hinj : Function.Injective (mbEmb β)) :
    ((Finset.univ : Finset (Fin d → Fin 3)).image (mbEmb β)).card = 3^d := by
  rw [Finset.card_image_of_injective _ hinj]; simp

theorem mb_inj_cons {d h : ℕ} (β : Fin d → Fin h → Fin 3) (v : Fin h → Fin 3)
    (hinj : Function.Injective (mbEmb β)) (hv : ∀ c, mbEmb β c ≠ v) :
    Function.Injective (mbEmb (Fin.cons v β : Fin (d+1) → Fin h → Fin 3)) := by
  intro c c' hcc
  have hj : ∀ j, c 0 * v j + mbEmb β (Fin.tail c) j = c' 0 * v j + mbEmb β (Fin.tail c') j := by
    intro j
    have := congrFun hcc j
    rw [mbEmb_succ, mbEmb_succ] at this
    simpa using this
  by_cases ha : c 0 = c' 0
  · have ht : mbEmb β (Fin.tail c) = mbEmb β (Fin.tail c') := by
      funext j; have := hj j; rw [ha] at this; exact add_left_cancel this
    have ht2 := hinj ht
    rw [← Fin.cons_self_tail c, ← Fin.cons_self_tail c', ha, ht2]
  · exfalso
    apply hv (fun l => (c 0 - c' 0) * (Fin.tail c' l + 2 * Fin.tail c l))
    funext j
    have key : ∀ a a' w e e' : Fin 3, a ≠ a' → a * w + e = a' * w + e' →
        (a - a') * (e' + 2 * e) = w := by decide
    rw [mbEmb_apply]
    have hs : ∑ l, (c 0 - c' 0) * (Fin.tail c' l + 2 * Fin.tail c l) * β l j =
        (c 0 - c' 0) * (mbEmb β (Fin.tail c') j + 2 * mbEmb β (Fin.tail c) j) := by
      rw [mbEmb_apply, mbEmb_apply, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc, add_mul, mul_assoc 2]
    rw [hs]
    exact key _ _ _ _ _ ha (hj j)

theorem mb_ext {d h : ℕ} (L : Finset (Fin h → Fin 3)) (hz : (0 : Fin h → Fin 3) ∈ L)
    (hadd : ∀ u ∈ L, ∀ v ∈ L, u + v ∈ L) (β : Fin d → Fin h → Fin 3) (hβ : ∀ l, β l ∈ L)
    (hinj : Function.Injective (mbEmb β)) (v : Fin h → Fin 3) (hvL : v ∈ L)
    (hv : ∀ c, mbEmb β c ≠ v) :
    (∀ l, (Fin.cons v β : Fin (d+1) → Fin h → Fin 3) l ∈ L) ∧
    Function.Injective (mbEmb (Fin.cons v β : Fin (d+1) → Fin h → Fin 3)) ∧
    3^(d+1) ≤ L.card ∧ 3^d < 3^(d+1) := by
  have hβ' : ∀ l, (Fin.cons v β : Fin (d+1) → Fin h → Fin 3) l ∈ L := by
    intro l; refine Fin.cases ?_ ?_ l
    · simpa using hvL
    · intro i; simpa using hβ i
  have hi := mb_inj_cons β v hinj hv
  refine ⟨hβ', hi, ?_, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
  rw [← mb_card _ hi]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs
  exact mb_emb_mem L hz hadd _ hβ' c

theorem mb_grow {h : ℕ} (L : Finset (Fin h → Fin 3)) (hz : (0 : Fin h → Fin 3) ∈ L)
    (hadd : ∀ u ∈ L, ∀ v ∈ L, u + v ∈ L) : ∀ (n d : ℕ) (β : Fin d → Fin h → Fin 3),
    (∀ l, β l ∈ L) → Function.Injective (mbEmb β) → L.card - 3^d ≤ n →
    ∃ (d' : ℕ) (β' : Fin d' → Fin h → Fin 3), Function.Injective (mbEmb β') ∧
      ∀ s, s ∈ L ↔ ∃ c, mbEmb β' c = s := by
  intro n
  induction n with
  | zero =>
    intro d β hβ hinj hn
    by_cases hall : ∀ s ∈ L, ∃ c, mbEmb β c = s
    · exact ⟨d, β, hinj, fun s => ⟨hall s, fun ⟨c, hc⟩ => hc ▸ mb_emb_mem L hz hadd β hβ c⟩⟩
    · exfalso
      push_neg at hall
      obtain ⟨v, hvL, hv⟩ := hall
      obtain ⟨-, -, hle, hlt⟩ := mb_ext L hz hadd β hβ hinj v hvL hv
      omega
  | succ n ih =>
    intro d β hβ hinj hn
    by_cases hall : ∀ s ∈ L, ∃ c, mbEmb β c = s
    · exact ⟨d, β, hinj, fun s => ⟨hall s, fun ⟨c, hc⟩ => hc ▸ mb_emb_mem L hz hadd β hβ c⟩⟩
    · push_neg at hall
      obtain ⟨v, hvL, hv⟩ := hall
      obtain ⟨hβ', hi, hle, hlt⟩ := mb_ext L hz hadd β hβ hinj v hvL hv
      exact ih (d+1) _ hβ' hi (by omega)

def mbF (d h : ℕ) : Fin d ⊕ Fin h → (Fin (d+1) ⊕ Fin h) ⊕ Fin h
  | Sum.inl l => Sum.inl (Sum.inl l.succ)
  | Sum.inr j => Sum.inr j

def mbSig (d h : ℕ) (j : Fin h) (r : Fin 4) : (Fin (d+1) ⊕ Fin h) ⊕ Fin h :=
  if r.val = 0 then Sum.inl (Sum.inr j) else
    if r.val = 1 then Sum.inr j else Sum.inl (Sum.inl 0)

def mbProg {h : ℕ} : (d : ℕ) → (Fin d → Fin h → Fin 3) → Prog (Fin d ⊕ Fin h)
  | 0, _ => Prog.all ((List.finRange h).map fun j =>
      Prog.atom (fun w => decide (w 0 = 0)) (fun _ => Sum.inr j))
  | d+1, β => Prog.hide h (fun _ => Finset.univ)
      (Prog.all (Prog.map (mbF d h) (mbProg d (Fin.tail β)) ::
        (List.finRange h).map fun j =>
          Prog.atom (fun w => decide (w 0 = w 1 + w 2 * β 0 j)) (mbSig d h j)))

theorem mb_all_map {E α : Type} (l : List α) (f : α → Prog E) (e : E → Fin 3) :
    (Prog.all (l.map f)).Den e ↔ ∀ a ∈ l, (f a).Den e := by
  rw [Prog.den_all]; simp

theorem mb_all_cons {E α : Type} (P : Prog E) (l : List α) (f : α → Prog E) (e : E → Fin 3) :
    (Prog.all (P :: l.map f)).Den e ↔ P.Den e ∧ ∀ a ∈ l, (f a).Den e := by
  rw [Prog.den_all]; simp

theorem mb_atom {d h : ℕ} (β : Fin (d+1) → Fin h → Fin 3) (j : Fin h)
    (e : (Fin (d+1) ⊕ Fin h) ⊕ Fin h → Fin 3) :
    (Prog.atom (fun w => decide (w 0 = w 1 + w 2 * β 0 j)) (mbSig d h j)).Den e ↔
      e (Sum.inl (Sum.inr j)) = e (Sum.inr j) + e (Sum.inl (Sum.inl 0)) * β 0 j := by
  rw [Prog.den_atom]
  simp [mbSig]

theorem mb_den {h : ℕ} : ∀ (d : ℕ) (β : Fin d → Fin h → Fin 3) (c : Fin d → Fin 3)
    (s : Fin h → Fin 3), (mbProg d β).Den (Sum.elim c s) ↔ s = mbEmb β c
  | 0, β, c, s => by
    simp only [mbProg]
    rw [mb_all_map]
    simp only [List.mem_finRange, true_implies, Prog.den_atom, Sum.elim_inr]
    have : mbEmb β c = 0 := by simp [mbEmb]
    rw [this, funext_iff]
    constructor
    · intro hh a; exact of_decide_eq_true (hh a)
    · intro hh a; exact decide_eq_true (hh a)
  | d+1, β, c, s => by
    simp only [mbProg]
    rw [Prog.den_hide]
    simp only [Finset.mem_univ, implies_true, true_and]
    constructor
    · rintro ⟨y, hy⟩
      rw [mb_all_cons, Prog.den_map] at hy
      obtain ⟨h1, h2⟩ := hy
      have hf : (fun x => Sum.elim (Sum.elim c s) y (mbF d h x)) = Sum.elim (Fin.tail c) y := by
        funext x; cases x <;> rfl
      rw [hf, mb_den d] at h1
      funext j
      have := h2 j (List.mem_finRange j)
      rw [mb_atom] at this
      simp only [Sum.elim_inl, Sum.elim_inr] at this
      rw [mbEmb_succ, ← h1, this, add_comm]
    · intro hs
      refine ⟨mbEmb (Fin.tail β) (Fin.tail c), ?_⟩
      rw [mb_all_cons, Prog.den_map]
      have hf : (fun x => Sum.elim (Sum.elim c s) (mbEmb (Fin.tail β) (Fin.tail c)) (mbF d h x)) =
          Sum.elim (Fin.tail c) (mbEmb (Fin.tail β) (Fin.tail c)) := by
        funext x; cases x <;> rfl
      rw [hf, mb_den d]
      refine ⟨rfl, fun j _ => ?_⟩
      rw [mb_atom]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hs, mbEmb_succ, add_comm]

theorem mb_size {h : ℕ} : ∀ (d : ℕ) (β : Fin d → Fin h → Fin 3),
    (mbProg d β).size = h + 2 * h * d
  | 0, β => by
    simp only [mbProg, Prog.size_all, List.map_map]
    simp [Function.comp_def, Prog.size_atom]
  | d+1, β => by
    simp only [mbProg, Prog.size_hide, Prog.size_all, List.map_cons, List.sum_cons,
      Prog.size_map, List.map_map]
    rw [mb_size d]
    simp [Function.comp_def, Prog.size_atom]
    ring

theorem basisProg {h : ℕ} (L : Finset (Fin h → Fin 3)) (hz : (0 : Fin h → Fin 3) ∈ L)
    (hadd : ∀ u ∈ L, ∀ v ∈ L, u + v ∈ L) :
    ∃ (d : ℕ) (P : Prog (Fin d ⊕ Fin h)) (emb : (Fin d → Fin 3) → (Fin h → Fin 3)),
      L.card = 3^d ∧ d ≤ h ∧ Function.Injective emb ∧ (∀ s, s ∈ L ↔ ∃ c, emb c = s) ∧
      P.size ≤ 100*(d+1)*(h+1) ∧ ∀ c s, P.Den (Sum.elim c s) ↔ s = emb c := by
  obtain ⟨d, β, hinj, hmem⟩ := mb_grow L hz hadd L.card 0 (fun l => l.elim0)
    (fun l => l.elim0) (fun a b _ => funext fun l => l.elim0) (by omega)
  have hL : L = (Finset.univ : Finset (Fin d → Fin 3)).image (mbEmb β) := by
    ext s; simp [hmem]
  have hc : L.card = 3^d := by rw [hL]; exact mb_card β hinj
  have hdh : d ≤ h := by
    have h1 : L.card ≤ 3^h := by
      have := Finset.card_le_univ L
      simpa using this
    rw [hc] at h1
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  refine ⟨d, mbProg d β, mbEmb β, hc, hdh, hinj, hmem, ?_, mb_den d β⟩
  rw [mb_size]
  nlinarith

end modB

section back

variable {k h : ℕ} (H : Fin h → Fin k → Fin 3)

def spl (t : ℕ) (p q : Fin k → Fin 3) : Fin k → Fin 3 := fun i => if i.val < t then p i else q i

theorem spl_ss (t : ℕ) (p q : Fin k → Fin 3) (j : Fin h) :
    ss H k true (spl t p q) j = ss H t true p j + ss H t false q j := by
  rw [← sadd H t (spl t p q) j, locT H t (x := spl t p q) (y := p) (fun i hi => if_pos hi),
    locF H t (x := spl t p q) (y := q) (fun i hi => if_neg (by omega))]

theorem back (b : Fin (k+1) → ℕ)
    (pal : (t : Fin (k+1)) → Fin (b t) → Finset (Fin 3))
    (Slab : (i : Fin k) → (Fin (b i.castSucc) → Fin 3) → Fin 3 → (Fin (b i.succ) → Fin 3) → Prop)
    (hP : ∀ x : Fin k → Fin 3, (∀ j, ss H k true x j = 0) ↔
      ∃ z : (t : Fin (k+1)) → Fin (b t) → Fin 3, (∀ t v, z t v ∈ pal t v) ∧
        ∀ i : Fin k, Slab i (z i.castSucc) (x i) (z i.succ)) :
    ∀ t : Fin (k+1), (live H t.val).card ≤ ∏ v, (pal t v).card := by
  classical
  intro t
  have hc : ∀ s : Fin h → Fin 3, ∃ (p q : Fin k → Fin 3) (z : (t : Fin (k+1)) → Fin (b t) → Fin 3),
      s ∈ live H t.val → (ss H t.val true p = s ∧ (∀ j, s j + ss H t.val false q j = 0) ∧
        (∀ t v, z t v ∈ pal t v) ∧
        ∀ i : Fin k, Slab i (z i.castSucc) (spl t.val p q i) (z i.succ)) := by
    intro s
    by_cases hs : s ∈ live H t.val
    · obtain ⟨⟨p, hp⟩, -⟩ := (mem_live H _ s).1 hs
      obtain ⟨q, hq⟩ := negL H _ s hs
      have hw : ∀ j, ss H k true (spl t.val p q) j = 0 := by
        intro j; rw [spl_ss, hp]; exact hq j
      obtain ⟨z, hz1, hz2⟩ := (hP _).1 hw
      exact ⟨p, q, z, fun _ => ⟨hp, hq, hz1, hz2⟩⟩
    · exact ⟨0, 0, fun _ _ => 0, fun h' => absurd h' hs⟩
  choose p q z hz using hc
  have hcard : (Fintype.piFinset (pal t)).card = ∏ v, (pal t v).card := Fintype.card_piFinset _
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun s => z s t) ?_ ?_
  · intro s hs
    exact Fintype.mem_piFinset.2 (fun v => (hz s hs).2.2.1 t v)
  · intro s hs s' hs' heq
    have hs1 := hz s hs
    have hs2 := hz s' hs'
    have heq' : z s t = z s' t := heq
    have hsame : ∀ t' : Fin (k+1), t'.val = t.val → z s t' = z s' t' := by
      intro t' ht'
      have e : t' = t := Fin.ext ht'
      subst e; exact heq'
    let Z : (t' : Fin (k+1)) → Fin (b t') → Fin 3 :=
      fun t' => if t'.val ≤ t.val then z s t' else z s' t'
    have hy : ∀ j, ss H k true (spl t.val (p s) (q s')) j = 0 := by
      refine (hP _).2 ⟨Z, ?_, ?_⟩
      · intro t' v
        show (if t'.val ≤ t.val then z s t' else z s' t') v ∈ pal t' v
        split_ifs
        · exact hs1.2.2.1 t' v
        · exact hs2.2.2.1 t' v
      · intro i
        by_cases hi : i.val < t.val
        · have e1 : Z i.castSucc = z s i.castSucc := if_pos (by simp; omega)
          have e2 : Z i.succ = z s i.succ := if_pos (by simp; omega)
          have e3 : spl t.val (p s) (q s') i = spl t.val (p s) (q s) i := by
            simp [spl, hi]
          rw [e1, e2, e3]; exact hs1.2.2.2 i
        · have e1 : Z i.castSucc = z s' i.castSucc := by
            show (if i.castSucc.val ≤ t.val then z s i.castSucc else z s' i.castSucc) = _
            split_ifs with hh
            · exact hsame _ (by simp at hh ⊢; omega)
            · rfl
          have e2 : Z i.succ = z s' i.succ := if_neg (by simp; omega)
          have e3 : spl t.val (p s) (q s') i = spl t.val (p s') (q s') i := by
            simp [spl, hi]
          rw [e1, e2, e3]; exact hs2.2.2.2 i
    funext j
    have a1 := hy j
    rw [spl_ss, hs1.1] at a1
    have a2 := hs2.2.1 j
    have : s j = s' j := by
      have := a1.trans a2.symm
      exact add_right_cancel this
    exact this

end back

section packsec

def val3 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => val3 f n + f n * 3^n

theorem val3_lt (f : ℕ → ℕ) (n : ℕ) (hf : ∀ p < n, f p < 3) : val3 f n < 3^n := by
  induction n with
  | zero => simp [val3]
  | succ n ih =>
    simp only [val3]
    have h1 := ih (fun p hp => hf p (by omega))
    have h2 := hf n (by omega)
    have h3 : f n * 3^n ≤ 2 * 3^n := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ]; omega

theorem val3_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ p < n, f p = g p) : val3 f n = val3 g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [val3]; rw [ih (fun p hp => h p (by omega)), h n (by omega)]

theorem val3_zero (f : ℕ → ℕ) (n : ℕ) (h : ∀ p < n, f p = 0) : val3 f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [val3]; rw [ih (fun p hp => h p (by omega)), h n (by omega)]; simp

theorem val3_tail (f : ℕ → ℕ) (d j : ℕ) (h : ∀ p, d ≤ p → f p = 0) : val3 f (d + j) = val3 f d := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc]; simp only [val3]; rw [ih, h (d+j) (by omega)]; simp

theorem val3_inj (f g : ℕ → ℕ) (n : ℕ) (hf : ∀ p < n, f p < 3) (hg : ∀ p < n, g p < 3)
    (he : val3 f n = val3 g n) : ∀ p < n, f p = g p := by
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    simp only [val3] at he
    have hf1 := val3_lt f n (fun p hp => hf p (by omega))
    have hg1 := val3_lt g n (fun p hp => hg p (by omega))
    have key : f n = g n := by
      have e1 : (val3 f n + f n * 3^n) / 3^n = f n := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hf1, zero_add]
      have e2 : (val3 g n + g n * 3^n) / 3^n = g n := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hg1, zero_add]
      rw [← e1, ← e2, he]
    have h2 : val3 f n = val3 g n := by rw [key] at he; omega
    intro p hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · exact ih (fun p hp => hf p (by omega)) (fun p hp => hg p (by omega)) h2 p hp
    · subst hp; exact key

theorem carry_id (r : ℕ) (Y Y' C : ℕ → ℕ) (n : ℕ)
    (hc : ∀ p < n, r * Y p + C p = Y' p + 3 * C (p+1)) :
    val3 Y' n + 3^n * C n = r * val3 Y n + C 0 := by
  induction n with
  | zero => simp [val3]
  | succ n ih =>
    have h1 := ih (fun p hp => hc p (by omega))
    have h2 := hc n (by omega)
    simp only [val3, pow_succ]
    calc val3 Y' n + Y' n * 3^n + 3^n*3 * C (n+1)
        = val3 Y' n + 3^n * (Y' n + 3 * C (n+1)) := by ring
      _ = val3 Y' n + 3^n * (r * Y n + C n) := by rw [h2]
      _ = (val3 Y' n + 3^n * C n) + r * (Y n * 3^n) := by ring
      _ = r * (val3 Y n + Y n * 3^n) + C 0 := by rw [h1]; ring

def mv (rr dg : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | v+1 => rr v * mv rr dg v + dg v

theorem mv_congr (rr dg dg' : ℕ → ℕ) (v : ℕ) (h : ∀ u < v, dg u = dg' u) :
    mv rr dg v = mv rr dg' v := by
  induction v with
  | zero => rfl
  | succ v ih => simp only [mv]; rw [ih (fun u hu => h u (by omega)), h v (by omega)]

theorem mv_lt (rr dg : ℕ → ℕ) (v : ℕ) (h : ∀ u < v, dg u < rr u) :
    mv rr dg v < ∏ u ∈ range v, rr u := by
  induction v with
  | zero => simp [mv]
  | succ v ih =>
    simp only [mv, prod_range_succ]
    have h1 := ih (fun u hu => h u (by omega))
    have h2 := h v (by omega)
    calc rr v * mv rr dg v + dg v < rr v * mv rr dg v + rr v := by omega
      _ = rr v * (mv rr dg v + 1) := by ring
      _ ≤ rr v * ∏ u ∈ range v, rr u := Nat.mul_le_mul_left _ h1
      _ = _ := mul_comm _ _

theorem mv_inj (rr dg dg' : ℕ → ℕ) (v : ℕ) (h : ∀ u < v, dg u < rr u) (h' : ∀ u < v, dg' u < rr u)
    (he : mv rr dg v = mv rr dg' v) : ∀ u < v, dg u = dg' u := by
  induction v with
  | zero => intro u hu; omega
  | succ v ih =>
    simp only [mv] at he
    have hv := h v (by omega)
    have hv' := h' v (by omega)
    have hr : 0 < rr v := by omega
    have k1 : dg v = dg' v := by
      have e1 : (dg v + rr v * mv rr dg v) % rr v = dg v := by
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hv
      have e2 : (dg' v + rr v * mv rr dg' v) % rr v = dg' v := by
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hv'
      rw [← e1, ← e2, add_comm (dg v), add_comm (dg' v), he]
    have k2 : mv rr dg v = mv rr dg' v := by
      rw [k1] at he; exact Nat.eq_of_mul_eq_mul_left hr (by omega)
    intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
    · exact ih (fun u hu => h u (by omega)) (fun u hu => h' u (by omega)) k2 u hu
    · subst hu; exact k1

theorem mv_surj (rr : ℕ → ℕ) (hr : ∀ u, 0 < rr u) (v : ℕ) :
    ∀ N < ∏ u ∈ range v, rr u, ∃ dg : ℕ → ℕ, (∀ u < v, dg u < rr u) ∧ mv rr dg v = N := by
  induction v with
  | zero =>
    intro N hN
    simp at hN
    exact ⟨fun _ => 0, fun u hu => by omega, by simp [mv, hN]⟩
  | succ v ih =>
    intro N hN
    rw [prod_range_succ] at hN
    obtain ⟨dg, h1, h2⟩ := ih (N / rr v) (by rw [Nat.div_lt_iff_lt_mul (hr v)]; exact hN)
    refine ⟨fun u => if u = v then N % rr v else dg u, fun u hu => ?_, ?_⟩
    · by_cases huv : u = v
      · simp only [huv, if_true]; exact Nat.mod_lt _ (hr v)
      · simp only [huv, if_false]; exact h1 u (by omega)
    · simp only [mv, if_true]
      rw [mv_congr rr _ dg v (fun u hu => by simp [show u ≠ v by omega]), h2]
      exact Nat.div_add_mod N (rr v)

def cstep (r dd : ℕ) (Y : ℕ → ℕ) : ℕ → ℕ
  | 0 => dd
  | p+1 => (r * Y p + cstep r dd Y p) / 3

def ystep (r dd : ℕ) (Y : ℕ → ℕ) (p : ℕ) : ℕ := (r * Y p + cstep r dd Y p) % 3

theorem step_eq (r dd : ℕ) (Y : ℕ → ℕ) (p : ℕ) :
    r * Y p + cstep r dd Y p = ystep r dd Y p + 3 * cstep r dd Y (p+1) := by
  simp only [ystep, cstep]; exact (Nat.mod_add_div _ 3).symm

theorem cstep_lt (r dd : ℕ) (Y : ℕ → ℕ) (hr : r ≤ 3) (hd : dd < 3) (hY : ∀ p, Y p < 3) :
    ∀ p, cstep r dd Y p < 3 := by
  intro p
  induction p with
  | zero => exact hd
  | succ p ih =>
    simp only [cstep]
    have : r * Y p ≤ 3 * 2 := Nat.mul_le_mul hr (by have := hY p; omega)
    omega

def ychain (rr dg : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | v+1 => ystep (rr v) (dg v) (ychain rr dg v)

theorem ychain_lt (rr dg : ℕ → ℕ) (v p : ℕ) : ychain rr dg v p < 3 := by
  cases v with
  | zero => simp [ychain]
  | succ v => simp only [ychain, ystep]; exact Nat.mod_lt _ (by norm_num)

theorem chain_val (rr dg : ℕ → ℕ) (b B : ℕ) (hbB : b ≤ B) (hr : ∀ u, rr u ≤ 3)
    (hdg : ∀ u < b, dg u < rr u) :
    ∀ v ≤ b, val3 (ychain rr dg v) B = mv rr dg v ∧
      (v < b → cstep (rr v) (dg v) (ychain rr dg v) B = 0) := by
  have mvB : ∀ v ≤ b, mv rr dg v < 3^B := by
    intro v hv
    calc mv rr dg v < ∏ u ∈ range v, rr u := mv_lt rr dg v (fun u hu => hdg u (by omega))
      _ ≤ 3 ^ (range v).card := Finset.prod_le_pow_card _ _ _ (fun u _ => hr u)
      _ = 3 ^ v := by rw [card_range]
      _ ≤ 3 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have stepv : ∀ v < b, val3 (ychain rr dg v) B = mv rr dg v →
      val3 (ychain rr dg (v+1)) B = mv rr dg (v+1) ∧
      cstep (rr v) (dg v) (ychain rr dg v) B = 0 := by
    intro v hv hval
    have hc := carry_id (rr v) (ychain rr dg v) (ychain rr dg (v+1))
      (cstep (rr v) (dg v) (ychain rr dg v)) B (fun p _ => step_eq _ _ _ p)
    simp only [cstep] at hc
    rw [hval] at hc
    have hm : rr v * mv rr dg v + dg v = mv rr dg (v+1) := rfl
    rw [hm] at hc
    have hlt := mvB (v+1) (by omega)
    have hz : cstep (rr v) (dg v) (ychain rr dg v) B = 0 := by
      by_contra hne
      have : 3^B ≤ 3^B * cstep (rr v) (dg v) (ychain rr dg v) B :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
      omega
    rw [hz] at hc
    exact ⟨by omega, hz⟩
  intro v
  induction v with
  | zero =>
    intro _
    refine ⟨val3_zero _ _ (fun p _ => rfl), fun hv => ?_⟩
    exact (stepv 0 hv (val3_zero _ _ (fun p _ => rfl))).2
  | succ v ih =>
    intro hv
    have h1 := (stepv v (by omega) (ih (by omega)).1).1
    exact ⟨h1, fun hv2 => (stepv (v+1) hv2 h1).2⟩

end packsec
section packprog

open Classical

def emb (s : Finset (Fin 3)) (i : Fin s.card) : Fin 3 := s.orderEmbOfFin rfl i

theorem emb_mem (s : Finset (Fin 3)) (i : Fin s.card) : emb s i ∈ s :=
  Finset.orderEmbOfFin_mem s rfl i

theorem emb_inj (s : Finset (Fin 3)) : Function.Injective (emb s) :=
  (s.orderEmbOfFin rfl).injective

theorem emb_surj (s : Finset (Fin 3)) (x : Fin 3) (hx : x ∈ s) : ∃ i, emb s i = x := by
  have : x ∈ Set.range (s.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
  exact this

def Rd (s : Finset (Fin 3)) : (Fin 4 → Fin 3) → Bool := fun w =>
  decide (∃ i : Fin s.card, i.val = (w 1).val ∧ w 0 = emb s i)

def Rh (r : ℕ) : (Fin 4 → Fin 3) → Bool := fun w =>
  decide (r * (w 0).val + (w 1).val = (w 2).val + 3 * (w 3).val)

def Rz : (Fin 4 → Fin 3) → Bool := fun w => decide (w 0 = 0)

def Re : (Fin 4 → Fin 3) → Bool := fun w => decide (w 0 = w 1)

variable (b d : ℕ) (pal : Fin b → Finset (Fin 3))

abbrev VV := ((Fin b ⊕ Fin d) ⊕ Fin ((b+1)*(d+b))) ⊕ Fin (b*(d+b+1))

def vY (v : Fin (b+1)) (p : Fin (d+b)) : VV b d := Sum.inl (Sum.inr (finProdFinEquiv (v,p)))
def vC (v : Fin b) (p : Fin (d+b+1)) : VV b d := Sum.inr (finProdFinEquiv (v,p))
def vZ (v : Fin b) : VV b d := Sum.inl (Sum.inl (Sum.inl v))
def vc (l : Fin d) : VV b d := Sum.inl (Sum.inl (Sum.inr l))

def at1 (v : Fin b) : Prog (VV b d) :=
  Prog.atom (Rd (pal v)) ![vZ b d v, vC b d v 0, vZ b d v, vZ b d v]

def at2 (i : Fin (b*(d+b))) : Prog (VV b d) :=
  Prog.atom (Rh (pal (finProdFinEquiv.symm i).1).card)
    ![vY b d (finProdFinEquiv.symm i).1.castSucc (finProdFinEquiv.symm i).2,
      vC b d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2.castSucc,
      vY b d (finProdFinEquiv.symm i).1.succ (finProdFinEquiv.symm i).2,
      vC b d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2.succ]

def at3 (v : Fin b) : Prog (VV b d) :=
  Prog.atom Rz ![vC b d v (Fin.last _), vC b d v (Fin.last _), vC b d v (Fin.last _),
    vC b d v (Fin.last _)]

def at4 (p : Fin (d+b)) : Prog (VV b d) :=
  Prog.atom Rz ![vY b d 0 p, vY b d 0 p, vY b d 0 p, vY b d 0 p]

def at5 (p : Fin (d+b)) : Prog (VV b d) :=
  if h : p.val < d then
    Prog.atom Re ![vY b d (Fin.last b) p, vc b d ⟨p.val, h⟩, vc b d ⟨p.val, h⟩, vc b d ⟨p.val, h⟩]
  else
    Prog.atom Rz ![vY b d (Fin.last b) p, vY b d (Fin.last b) p, vY b d (Fin.last b) p,
      vY b d (Fin.last b) p]

def body : Prog (VV b d) :=
  Prog.all ((List.finRange b).map (at1 b d pal) ++ (List.finRange (b*(d+b))).map (at2 b d pal) ++
    (List.finRange b).map (at3 b d) ++ (List.finRange (d+b)).map (at4 b d) ++
    (List.finRange (d+b)).map (at5 b d))

def prog : Prog (Fin b ⊕ Fin d) :=
  Prog.hide _ (fun _ => univ) (Prog.hide _ (fun _ => univ) (body b d pal))

def cN (c : Fin d → Fin 3) (p : ℕ) : ℕ := if h : p < d then (c ⟨p, h⟩).val else 0

def Cond (z : Fin b → Fin 3) (c : Fin d → Fin 3)
    (Y : Fin (b+1) → Fin (d+b) → Fin 3) (Cc : Fin b → Fin (d+b+1) → Fin 3) : Prop :=
  (∀ v : Fin b, ∃ i : Fin (pal v).card, i.val = (Cc v 0).val ∧ z v = emb (pal v) i) ∧
  (∀ v : Fin b, ∀ p : Fin (d+b), (pal v).card * (Y v.castSucc p).val + (Cc v p.castSucc).val =
      (Y v.succ p).val + 3 * (Cc v p.succ).val) ∧
  (∀ v : Fin b, Cc v (Fin.last _) = 0) ∧
  (∀ p, Y 0 p = 0) ∧
  (∀ p : Fin (d+b), (Y (Fin.last b) p).val = cN d c p.val)

theorem size_prog : (prog b d pal).size ≤ 10 * (b+d+1)^2 := by
  have h1 : ∀ L : List (Prog (VV b d)), (∀ P ∈ L, P.size = 1) → (L.map Prog.size).sum = L.length := by
    intro L hL
    induction L with
    | nil => rfl
    | cons P L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [hL P (by simp), ih (fun Q hQ => hL Q (by simp [hQ]))]; ring
  have h2 : (body b d pal).size = b + b*(d+b) + b + (d+b) + (d+b) := by
    rw [body, Prog.size_all, h1]
    · simp; ring
    · intro P hP
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hP
      rcases hP with (((⟨v, rfl⟩ | ⟨v, rfl⟩) | ⟨v, rfl⟩) | ⟨v, rfl⟩) | ⟨v, rfl⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · unfold at5; split <;> rfl
  rw [prog, Prog.size_hide, Prog.size_hide, h2]
  nlinarith

theorem den_body (env : VV b d → Fin 3) : (body b d pal).Den env ↔
    (∀ v, (at1 b d pal v).Den env) ∧ (∀ i, (at2 b d pal i).Den env) ∧
    (∀ v, (at3 b d v).Den env) ∧ (∀ p, (at4 b d p).Den env) ∧ (∀ p, (at5 b d p).Den env) := by
  simp only [body, Prog.den_all, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    or_imp, forall_and, forall_exists_index, forall_apply_eq_imp_iff]
  tauto

section envs
variable (z : Fin b → Fin 3) (c : Fin d → Fin 3) (y1 : Fin ((b+1)*(d+b)) → Fin 3)
  (y2 : Fin (b*(d+b+1)) → Fin 3)

theorem d1 (v : Fin b) : (at1 b d pal v).Den (Sum.elim (Sum.elim (Sum.elim z c) y1) y2) ↔
    ∃ i : Fin (pal v).card, i.val = (y2 (finProdFinEquiv (v,0))).val ∧ z v = emb (pal v) i := by
  simp only [at1, Prog.den_atom, Rd, vZ, vC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Sum.elim_inl, Sum.elim_inr]; exact decide_eq_true_iff

theorem d2 (v : Fin b) (p : Fin (d+b)) :
    (at2 b d pal (finProdFinEquiv (v,p))).Den (Sum.elim (Sum.elim (Sum.elim z c) y1) y2) ↔
    (pal v).card * (y1 (finProdFinEquiv (v.castSucc,p))).val +
      (y2 (finProdFinEquiv (v,p.castSucc))).val =
      (y1 (finProdFinEquiv (v.succ,p))).val + 3 * (y2 (finProdFinEquiv (v,p.succ))).val := by
  simp [at2, Prog.den_atom, Rh, vY, vC]; exact decide_eq_true_iff

theorem d3 (v : Fin b) : (at3 b d v).Den (Sum.elim (Sum.elim (Sum.elim z c) y1) y2) ↔
    y2 (finProdFinEquiv (v, Fin.last _)) = 0 := by
  simp [at3, Prog.den_atom, Rz, vC]; exact decide_eq_true_iff

theorem d4 (p : Fin (d+b)) : (at4 b d p).Den (Sum.elim (Sum.elim (Sum.elim z c) y1) y2) ↔
    y1 (finProdFinEquiv (0, p)) = 0 := by
  simp [at4, Prog.den_atom, Rz, vY]; exact decide_eq_true_iff

theorem d5 (p : Fin (d+b)) : (at5 b d p).Den (Sum.elim (Sum.elim (Sum.elim z c) y1) y2) ↔
    (y1 (finProdFinEquiv (Fin.last b, p))).val = cN d c p.val := by
  unfold at5 cN
  split
  · next h =>
    rw [Prog.den_atom]
    simp only [Re, vY, vc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Sum.elim_inl, Sum.elim_inr, decide_eq_true_iff]
    exact decide_eq_true_iff.trans Fin.val_inj.symm
  · next h =>
    rw [Prog.den_atom]
    simp only [Rz, vY, Matrix.cons_val_zero, Sum.elim_inl, Sum.elim_inr, decide_eq_true_iff]
    exact decide_eq_true_iff.trans Fin.val_eq_zero_iff.symm

end envs

theorem den_prog (z : Fin b → Fin 3) (c : Fin d → Fin 3) :
    (prog b d pal).Den (Sum.elim z c) ↔ ∃ Y Cc, Cond b d pal z c Y Cc := by
  simp only [prog, Prog.den_hide, mem_univ, implies_true, true_and, den_body]
  constructor
  · rintro ⟨y1, y2, h1, h2, h3, h4, h5⟩
    refine ⟨fun v p => y1 (finProdFinEquiv (v,p)), fun v p => y2 (finProdFinEquiv (v,p)),
      fun v => (d1 b d pal z c y1 y2 v).1 (h1 v), fun v p => ?_,
      fun v => (d3 b d z c y1 y2 v).1 (h3 v), fun p => (d4 b d z c y1 y2 p).1 (h4 p),
      fun p => (d5 b d z c y1 y2 p).1 (h5 p)⟩
    exact (d2 b d pal z c y1 y2 v p).1 (h2 _)
  · rintro ⟨Y, Cc, h1, h2, h3, h4, h5⟩
    refine ⟨fun i => Y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2,
      fun i => Cc (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, fun v => ?_, fun i => ?_,
      fun v => ?_, fun p => ?_, fun p => ?_⟩
    · rw [d1]; simpa using h1 v
    · obtain ⟨⟨v, p⟩, rfl⟩ := finProdFinEquiv.surjective i
      rw [d2]; simpa using h2 v p
    · rw [d3]; simpa using h3 v
    · rw [d4]; simpa using h4 p
    · rw [d5]; simpa using h5 p

end packprog
section packsem

open Classical

def ex2 {m n : ℕ} (F : Fin m → Fin n → Fin 3) (u p : ℕ) : ℕ :=
  if h : u < m ∧ p < n then (F ⟨u, h.1⟩ ⟨p, h.2⟩).val else 0

theorem ex2_eq {m n : ℕ} (F : Fin m → Fin n → Fin 3) (u : Fin m) (p : Fin n) :
    ex2 F u.val p.val = (F u p).val := by simp [ex2]

variable (b d : ℕ) (pal : Fin b → Finset (Fin 3))

def rr (u : ℕ) : ℕ := if h : u < b then (pal ⟨u, h⟩).card else 1

theorem rr_eq (v : Fin b) : rr b pal v.val = (pal v).card := by simp [rr]

theorem rr_le (u : ℕ) : rr b pal u ≤ 3 := by
  unfold rr; split
  · exact (Finset.card_le_univ _).trans (by simp)
  · norm_num

theorem cN_lt (c : Fin d → Fin 3) (p : ℕ) : cN d c p < 3 := by
  unfold cN; split
  · exact Fin.isLt _
  · norm_num

theorem cN_tail (c : Fin d → Fin 3) (j : ℕ) : val3 (cN d c) (d + j) = val3 (cN d c) d :=
  val3_tail _ d j (fun p hp => by simp [cN, show ¬ p < d by omega])

theorem sem (z : Fin b → Fin 3) (c : Fin d → Fin 3) :
    (∃ Y Cc, Cond b d pal z c Y Cc) ↔ ∃ dg : ℕ → ℕ,
      (∀ v : Fin b, ∃ i : Fin (pal v).card, i.val = dg v ∧ z v = emb (pal v) i) ∧
      mv (rr b pal) dg b = val3 (cN d c) d := by
  constructor
  · rintro ⟨Y, Cc, h1, h2, h3, h4, h5⟩
    refine ⟨fun u => ex2 Cc u 0, fun v => ?_, ?_⟩
    · obtain ⟨i, hi, hz⟩ := h1 v
      refine ⟨i, ?_, hz⟩
      have := ex2_eq Cc v 0
      simp only [Fin.val_zero] at this
      rw [hi]; exact this.symm
    · have key : ∀ u ≤ b, val3 (ex2 Y u) (d+b) = mv (rr b pal) (fun u => ex2 Cc u 0) u := by
        intro u
        induction u with
        | zero =>
          intro _
          refine val3_zero _ _ (fun p hp => ?_)
          have := ex2_eq Y 0 ⟨p, hp⟩
          simp only [Fin.val_zero] at this
          rw [this, h4]; rfl
        | succ u ih =>
          intro hu
          have hc := carry_id (rr b pal u) (ex2 Y u) (ex2 Y (u+1)) (ex2 Cc u) (d+b) (by
            intro p hp
            have e := h2 ⟨u, by omega⟩ ⟨p, hp⟩
            have a1 := ex2_eq Y (Fin.castSucc ⟨u, by omega⟩) ⟨p, hp⟩
            have a2 := ex2_eq Cc ⟨u, by omega⟩ (Fin.castSucc ⟨p, hp⟩)
            have a3 := ex2_eq Y (Fin.succ ⟨u, by omega⟩) ⟨p, hp⟩
            have a4 := ex2_eq Cc ⟨u, by omega⟩ (Fin.succ ⟨p, hp⟩)
            have a5 := rr_eq b pal ⟨u, by omega⟩
            simp only [Fin.coe_castSucc, Fin.val_succ] at a1 a2 a3 a4 a5
            rw [a1, a2, a3, a4, a5]; exact e)
          have hl := ex2_eq Cc ⟨u, by omega⟩ (Fin.last _)
          simp only [Fin.val_last] at hl
          rw [hl, h3, ih (by omega)] at hc
          simp only [Fin.val_zero, mul_zero, add_zero] at hc
          rw [hc]; rfl
      rw [← key b le_rfl, ← cN_tail d c b]
      refine val3_congr _ _ _ (fun p hp => ?_)
      have := ex2_eq Y (Fin.last b) ⟨p, hp⟩
      simp only [Fin.val_last] at this
      rw [this, h5]
  · rintro ⟨dg, hrep, hmv⟩
    have hdg : ∀ u < b, dg u < rr b pal u := by
      intro u hu
      obtain ⟨i, hi, -⟩ := hrep ⟨u, hu⟩
      rw [rr_eq b pal ⟨u, hu⟩] at *
      rw [← hi]; exact i.isLt
    have ch := chain_val (rr b pal) dg b (d+b) (by omega) (rr_le b pal) hdg
    have cl : ∀ v : Fin b, ∀ p, cstep (rr b pal v) (dg v) (ychain (rr b pal) dg v) p < 3 :=
      fun v => cstep_lt _ _ _ (rr_le b pal _) (by have := hdg v v.isLt; have := rr_le b pal v; omega)
        (ychain_lt _ _ _)
    refine ⟨fun v p => ⟨ychain (rr b pal) dg v p % 3, Nat.mod_lt _ (by norm_num)⟩,
      fun v p => ⟨cstep (rr b pal v) (dg v) (ychain (rr b pal) dg v) p % 3, Nat.mod_lt _ (by norm_num)⟩,
      fun v => ?_, fun v p => ?_, fun v => ?_, fun p => ?_, fun p => ?_⟩
    · obtain ⟨i, hi, hz⟩ := hrep v
      refine ⟨i, ?_, hz⟩
      simp only [Fin.val_zero, cstep]
      rw [Nat.mod_eq_of_lt (by have := hdg v v.isLt; have := rr_le b pal v; omega)]; exact hi
    · simp only [Fin.coe_castSucc, Fin.val_succ]
      rw [Nat.mod_eq_of_lt (ychain_lt _ _ _ _), Nat.mod_eq_of_lt (cl v _),
        Nat.mod_eq_of_lt (ychain_lt _ _ _ _), Nat.mod_eq_of_lt (cl v _), ← rr_eq b pal v]
      exact step_eq _ _ _ _
    · apply Fin.ext
      simp only [Fin.val_last, Fin.val_zero]
      rw [(ch v (by omega)).2 v.isLt]
    · apply Fin.ext
      simp [ychain]
    · simp only [Fin.val_last]
      rw [Nat.mod_eq_of_lt (ychain_lt _ _ _ _)]
      have e : val3 (ychain (rr b pal) dg b) (d+b) = val3 (cN d c) (d+b) := by
        rw [(ch b le_rfl).1, hmv, cN_tail]
      exact val3_inj _ _ _ (fun p _ => ychain_lt _ _ _ _) (fun p _ => cN_lt d c p) e p.val p.isLt

theorem packProg (b d : ℕ) (pal : Fin b → Finset (Fin 3)) (hcap : 3^d ≤ ∏ v, (pal v).card) :
    ∃ (P : Prog (Fin b ⊕ Fin d)) (pack : (Fin d → Fin 3) → Fin b → Fin 3),
      P.size ≤ 1000*(b+d+1)^2 ∧ (∀ c v, pack c v ∈ pal v) ∧ Function.Injective pack ∧
      ∀ z c, (∀ v, z v ∈ pal v) → (P.Den (Sum.elim z c) ↔ z = pack c) := by
  have hprod : ∏ v : Fin b, (pal v).card = ∏ u ∈ range b, rr b pal u := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl (fun v _ => (rr_eq b pal v).symm)
  have hpos : ∀ u, 0 < rr b pal u := by
    intro u
    unfold rr; split
    · next hu =>
      rw [Nat.pos_iff_ne_zero]
      intro h0
      have : ∏ v, (pal v).card = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨u, hu⟩) h0
      have : 0 < 3^d := by positivity
      omega
    · norm_num
  have hex : ∀ c : Fin d → Fin 3, ∃ dg : ℕ → ℕ, (∀ u < b, dg u < rr b pal u) ∧
      mv (rr b pal) dg b = val3 (cN d c) d := by
    intro c
    refine mv_surj (rr b pal) hpos b _ ?_
    rw [← hprod]
    exact lt_of_lt_of_le (val3_lt _ _ (fun p _ => cN_lt d c p)) hcap
  choose dgc hdgc hmvc using hex
  have hb : ∀ c (v : Fin b), dgc c v < (pal v).card := fun c v => by
    rw [← rr_eq b pal v]; exact hdgc c v v.isLt
  refine ⟨prog b d pal, fun c v => emb (pal v) ⟨dgc c v, hb c v⟩,
    (size_prog b d pal).trans (by nlinarith), fun c v => emb_mem _ _, ?_, ?_⟩
  · intro c c' he
    have h1 : ∀ u < b, dgc c u = dgc c' u := by
      intro u hu
      have := congrFun he ⟨u, hu⟩
      have := emb_inj _ this
      simpa using this
    have h2 := mv_congr (rr b pal) _ _ b h1
    rw [hmvc, hmvc] at h2
    have h3 := val3_inj _ _ d (fun p _ => cN_lt d c p) (fun p _ => cN_lt d c' p) h2
    funext l
    have := h3 l.val l.isLt
    simp only [cN, l.isLt, dif_pos] at this
    exact Fin.ext this
  · intro z c hz
    rw [den_prog, sem]
    constructor
    · rintro ⟨dg, hrep, hmv⟩
      have hdg : ∀ u < b, dg u < rr b pal u := by
        intro u hu
        obtain ⟨i, hi, -⟩ := hrep ⟨u, hu⟩
        rw [rr_eq b pal ⟨u, hu⟩, ← hi]; exact i.isLt
      have he := mv_inj (rr b pal) dg (dgc c) b hdg (hdgc c) (by rw [hmv, hmvc])
      funext v
      obtain ⟨i, hi, hzv⟩ := hrep v
      rw [hzv]
      congr 1
      apply Fin.ext
      simp only
      rw [hi, he v v.isLt]
    · intro hzc
      refine ⟨dgc c, fun v => ⟨⟨dgc c v, hb c v⟩, rfl, by rw [hzc]⟩, hmvc c⟩

end packsem

section chain

variable {k h : ℕ} (H : Fin h → Fin k → Fin 3)

theorem live0 (s : Fin h → Fin 3) (hs : s ∈ live H 0) : s = 0 := by
  obtain ⟨⟨x, rfl⟩, -⟩ := (mem_live H 0 s).1 hs
  funext j; simp [ss]

theorem livek (s : Fin h → Fin 3) (hs : s ∈ live H k) : s = 0 := by
  obtain ⟨-, ⟨x, rfl⟩⟩ := (mem_live H k s).1 hs
  funext j; simp [ss]

theorem cm_eq (i : Fin k) (a : Fin 3) (j : Fin h) : cm H i.val a j = H j i * a := by
  unfold cm
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Fin.val_ne_of_ne hb]
  · simp

theorem chainD (b : Fin (k+1) → ℕ) (pal : (t : Fin (k+1)) → Fin (b t) → Finset (Fin 3))
    (d : Fin (k+1) → ℕ)
    (pack : (t : Fin (k+1)) → (Fin (d t) → Fin 3) → Fin (b t) → Fin 3)
    (emb : (t : Fin (k+1)) → (Fin (d t) → Fin 3) → Fin h → Fin 3)
    (hpal : ∀ t c v, pack t c v ∈ pal t v) (hpinj : ∀ t, Function.Injective (pack t))
    (hrange : ∀ t s, s ∈ live H t.val ↔ ∃ c, emb t c = s) (x : Fin k → Fin 3) :
    (∀ j, ss H k true x j = 0) ↔
      ∃ z : (t : Fin (k+1)) → Fin (b t) → Fin 3, (∀ t v, z t v ∈ pal t v) ∧
        ∀ i : Fin k, ∃ s s' : Fin h → Fin 3,
          (∃ c, z i.castSucc = pack i.castSucc c ∧ s = emb i.castSucc c) ∧
          (∃ c, z i.succ = pack i.succ c ∧ s' = emb i.succ c) ∧
          ∀ j, s' j = s j + H j i * x i := by
  constructor
  · intro hx
    have hc : ∀ t : Fin (k+1), ∃ c, emb t c = ss H t.val true x :=
      fun t => (hrange t _).1 (L1 H t.val x hx)
    choose c hc using hc
    refine ⟨fun t => pack t (c t), fun t v => hpal _ _ _, fun i => ⟨ss H i.val true x,
      ss H (i.val+1) true x, ⟨c i.castSucc, rfl, (hc i.castSucc).symm⟩,
      ⟨c i.succ, rfl, (hc i.succ).symm⟩, fun j => ?_⟩⟩
    rw [sucT H i.val i.isLt, cm_eq]
  · rintro ⟨z, -, hz⟩
    choose S S' hS hS' htr using hz
    have hmem : ∀ i : Fin k, S' i ∈ live H (i.val + 1) := by
      intro i
      obtain ⟨c, -, hc⟩ := hS' i
      exact (hrange i.succ _).2 ⟨c, hc.symm⟩
    have key : ∀ (t : ℕ) (ht : t < k), ss H t true x = S ⟨t, ht⟩ := by
      intro t
      induction t with
      | zero =>
        intro ht
        obtain ⟨c, -, hc⟩ := hS ⟨0, ht⟩
        have hm : S ⟨0, ht⟩ ∈ live H 0 := (hrange (Fin.castSucc ⟨0, ht⟩) _).2 ⟨c, hc.symm⟩
        rw [live0 H _ hm]; funext j; simp [ss]
      | succ t ih =>
        intro ht
        have ht' : t < k := by omega
        obtain ⟨c1, hz1, hc1⟩ := hS' ⟨t, ht'⟩
        obtain ⟨c2, hz2, hc2⟩ := hS ⟨t+1, ht⟩
        have hz1' : z (Fin.castSucc ⟨t+1, ht⟩) = pack (Fin.castSucc ⟨t+1, ht⟩) c1 := hz1
        have hc1' : S' ⟨t, ht'⟩ = emb (Fin.castSucc ⟨t+1, ht⟩) c1 := hc1
        have hcc : c1 = c2 := hpinj _ (hz1'.symm.trans hz2)
        funext j
        rw [sucT H t ht' x j, ih ht', cm_eq H ⟨t, ht'⟩, ← htr, hc1', hc2, hcc]
    intro j
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [ss]
    · have hk1 : k - 1 < k := by omega
      have e2 : ss H k true x = S' ⟨k-1, hk1⟩ := by
        funext j
        have := sucT H (k-1) hk1 x j
        rw [show k - 1 + 1 = k by omega] at this
        rw [this, key (k-1) hk1, cm_eq H ⟨k-1, hk1⟩, ← htr]
      have hm := hmem ⟨k-1, hk1⟩
      simp only [show k - 1 + 1 = k by omega] at hm
      rw [e2, livek H _ hm]; rfl

end chain

section fin

open Prog

def decP {b d h : ℕ} (PP : Prog (Fin b ⊕ Fin d)) (BP : Prog (Fin d ⊕ Fin h)) : Prog (Fin b ⊕ Fin h) :=
  hide d (fun _ => Finset.univ)
    (all [map (Sum.elim (fun v => Sum.inl (Sum.inl v)) Sum.inr) PP,
      map (Sum.elim Sum.inr (fun j => Sum.inl (Sum.inr j))) BP])

theorem decP_den {b d h : ℕ} (PP : Prog (Fin b ⊕ Fin d)) (BP : Prog (Fin d ⊕ Fin h))
    (z : Fin b → Fin 3) (s : Fin h → Fin 3) :
    (decP PP BP).Den (Sum.elim z s) ↔ ∃ c, PP.Den (Sum.elim z c) ∧ BP.Den (Sum.elim c s) := by
  unfold decP
  rw [den_hide]
  simp only [den_all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    den_map, Finset.mem_univ, implies_true, true_and]
  have e1 : ∀ c : Fin d → Fin 3, (fun x => Sum.elim (Sum.elim z s) c
      (Sum.elim (fun v => Sum.inl (Sum.inl v)) Sum.inr x)) = Sum.elim z c := by
    intro c; funext x; cases x <;> rfl
  have e2 : ∀ c : Fin d → Fin 3, (fun x => Sum.elim (Sum.elim z s) c
      (Sum.elim Sum.inr (fun j => Sum.inl (Sum.inr j)) x)) = Sum.elim c s := by
    intro c; funext x; cases x <;> rfl
  simp only [e1, e2]

theorem decP_size {b d h : ℕ} (PP : Prog (Fin b ⊕ Fin d)) (BP : Prog (Fin d ⊕ Fin h)) :
    (decP PP BP).size = d + (PP.size + (BP.size + 0)) := by
  unfold decP
  rw [size_hide, size_all]
  simp [size_map, size_top]

def trR (c : Fin 3) : (Fin 4 → Fin 3) → Bool := fun w => decide (w 2 = w 0 + c * w 1)

def slabP {bl br h : ℕ} (Hc : Fin h → Fin 3) (DL : Prog (Fin bl ⊕ Fin h))
    (DR : Prog (Fin br ⊕ Fin h)) : Prog (Fin bl ⊕ (Unit ⊕ Fin br)) :=
  hide h (fun _ => Finset.univ) (hide h (fun _ => Finset.univ) (all
    ([map (Sum.elim (fun v => Sum.inl (Sum.inl (Sum.inl v))) (fun j => Sum.inl (Sum.inr j))) DL,
      map (Sum.elim (fun v => Sum.inl (Sum.inl (Sum.inr (Sum.inr v)))) (fun j => Sum.inr j)) DR] ++
      (List.finRange h).map (fun j => atom (trR (Hc j))
        ![Sum.inl (Sum.inr j), Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))), Sum.inr j, Sum.inr j]))))

theorem slabP_den {bl br h : ℕ} (Hc : Fin h → Fin 3) (DL : Prog (Fin bl ⊕ Fin h))
    (DR : Prog (Fin br ⊕ Fin h)) (zl : Fin bl → Fin 3) (a : Fin 3) (zr : Fin br → Fin 3) :
    (slabP Hc DL DR).Den (Sum.elim zl (Sum.elim (fun _ : Unit => a) zr)) ↔
      ∃ s s' : Fin h → Fin 3, DL.Den (Sum.elim zl s) ∧ DR.Den (Sum.elim zr s') ∧
        ∀ j, s' j = s j + Hc j * a := by
  unfold slabP
  rw [den_hide]
  simp only [den_hide, den_all, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    den_map, Finset.mem_univ, implies_true, true_and]
  refine exists_congr fun s => exists_congr fun s' => ?_
  have e1 : (fun x => Sum.elim (Sum.elim (Sum.elim zl (Sum.elim (fun _ : Unit => a) zr)) s) s'
      (Sum.elim (fun v => Sum.inl (Sum.inl (Sum.inl v))) (fun j => Sum.inl (Sum.inr j)) x)) =
      Sum.elim zl s := by
    funext x; cases x <;> rfl
  have e2 : (fun x => Sum.elim (Sum.elim (Sum.elim zl (Sum.elim (fun _ : Unit => a) zr)) s) s'
      (Sum.elim (fun v => Sum.inl (Sum.inl (Sum.inr (Sum.inr v)))) (fun j => Sum.inr j) x)) =
      Sum.elim zr s' := by
    funext x; cases x <;> rfl
  constructor
  · intro hP
    refine ⟨?_, ?_, fun j => ?_⟩
    · have := hP _ (Or.inl (Or.inl rfl)); rw [den_map, e1] at this; exact this
    · have := hP _ (Or.inl (Or.inr rfl)); rw [den_map, e2] at this; exact this
    · have := hP _ (Or.inr (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))
      rw [den_atom] at this
      exact of_decide_eq_true this
  · rintro ⟨h1, h2, h3⟩ P hP
    rcases hP with (rfl | rfl) | hP
    · rw [den_map, e1]; exact h1
    · rw [den_map, e2]; exact h2
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hP
      rw [den_atom]
      exact decide_eq_true (h3 j)

theorem slabP_size {bl br h : ℕ} (Hc : Fin h → Fin 3) (DL : Prog (Fin bl ⊕ Fin h))
    (DR : Prog (Fin br ⊕ Fin h)) : (slabP Hc DL DR).size = h + (h + (DL.size + (DR.size + h))) := by
  unfold slabP
  rw [size_hide, size_hide, size_all]
  have hl : ∀ (l : List (Fin h)), (l.map (fun j => (atom (trR (Hc j))
      ![Sum.inl (Sum.inr j), Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))), Sum.inr j, Sum.inr j] :
        Prog (((Fin bl ⊕ (Unit ⊕ Fin br)) ⊕ Fin h) ⊕ Fin h)).size)).sum = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons j l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, size_atom]; omega
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, size_map, List.map_map]
  have := hl (List.finRange h)
  simp only [List.length_finRange] at this
  simp only [Function.comp_def, this]
  omega

def toV {bl br n : ℕ} : (Fin bl ⊕ (Unit ⊕ Fin br)) ⊕ Fin n → Fin bl ⊕ (Unit ⊕ (Fin br ⊕ Fin n))
  | Sum.inl (Sum.inl v) => Sum.inl v
  | Sum.inl (Sum.inr (Sum.inl u)) => Sum.inr (Sum.inl u)
  | Sum.inl (Sum.inr (Sum.inr v)) => Sum.inr (Sum.inr (Sum.inl v))
  | Sum.inr a => Sum.inr (Sum.inr (Sum.inr a))

theorem toV_col {bl br n : ℕ} (zl : Fin bl → Fin 3) (a : Fin 3) (zr : Fin br → Fin 3)
    (f : Fin n → Fin 3) (w : (Fin bl ⊕ (Unit ⊕ Fin br)) ⊕ Fin n) :
    Sum.elim zl (Sum.elim (fun _ : Unit => a) (Sum.elim zr f)) (toV w) =
      Sum.elim (Sum.elim zl (Sum.elim (fun _ : Unit => a) zr)) f w := by
  rcases w with (w | (w | w)) | w <;> rfl

theorem toG {bl br : ℕ} (Q : Prog (Fin bl ⊕ (Unit ⊕ Fin br))) (hQ : NE Q)
    (zl : Fin bl → Fin 3) (a : Fin 3) (zr : Fin br → Fin 3) :
    Q.Den (Sum.elim zl (Sum.elim (fun _ : Unit => a) zr)) ↔
      ∃ f : Fin Q.p → Fin 3, (∀ v, decide (f v ∈ Q.lst v) = true) ∧
        ∀ e : Fin Q.cs.length,
          Sum.elim zl (Sum.elim (fun _ : Unit => a) (Sum.elim zr f)) (toV ((Q.cs.get e).2 0)) ≠
          Sum.elim zl (Sum.elim (fun _ : Unit => a) (Sum.elim zr f)) (toV ((Q.cs.get e).2 1)) := by
  unfold Den
  refine exists_congr fun f => and_congr (by simp) ?_
  simp only [toV_col]
  constructor
  · intro h e
    have := h _ (List.get_mem Q.cs e)
    rw [hQ _ (List.get_mem Q.cs e)] at this
    simpa [neR] using this
  · intro h c hc
    obtain ⟨e, rfl⟩ := List.get_of_mem hc
    rw [hQ _ hc]
    simpa [neR] using h e

end fin

section mainsec

open Prog

theorem bnd_aux (N bl d h P B : ℕ) (hN : bl + h + 1 ≤ N) (hd : d ≤ h)
    (hP : P ≤ 1000*(bl+d+1)^2) (hB : B ≤ 100*(d+1)*(h+1)) :
    d + (P + (B + 0)) ≤ 1101 * N^2 := by
  have h1 : (bl+d+1)^2 ≤ N^2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (d+1)*(h+1) ≤ N*N := Nat.mul_le_mul (by omega) (by omega)
  have h3 : d ≤ N*N := le_trans (by omega : d ≤ N) (Nat.le_mul_self N)
  have h4 : N^2 = N*N := sq N
  nlinarith

theorem mainF (k h : ℕ) (H : Fin h → Fin k → Fin 3) (b : Fin (k+1) → ℕ)
    (pal : (t : Fin (k+1)) → Fin (b t) → Finset (Fin 3)) :
    (∀ t : Fin (k+1), (live H t.val).card ≤ ∏ v : Fin (b t), (pal t v).card) ↔
    ∃ n m : Fin k → ℕ, ∃ (src dst : (i : Fin k) → Fin (m i) →
        (Fin (b i.castSucc) ⊕ (Unit ⊕ (Fin (b i.succ) ⊕ Fin (n i)))))
      (allow : (i : Fin k) → Fin (n i) → Fin 3 → Bool),
      (∀ i, n i + m i ≤ 10180485*(k+h+b i.castSucc+b i.succ+1)^2) ∧
      ∀ x : Fin k → Fin 3, (∀ j, ss H k true x j = 0) ↔
        ∃ (z : (t : Fin (k+1)) → Fin (b t) → Fin 3) (f : (i : Fin k) → Fin (n i) → Fin 3),
          (∀ t v, z t v ∈ pal t v) ∧ (∀ i v, allow i v (f i v) = true) ∧
          ∀ i : Fin k, ∀ e,
            Sum.elim (z i.castSucc) (Sum.elim (fun _ : Unit => x i) (Sum.elim (z i.succ) (f i)))
              (src i e) ≠
            Sum.elim (z i.castSucc) (Sum.elim (fun _ : Unit => x i) (Sum.elim (z i.succ) (f i)))
              (dst i e) := by
  constructor
  · intro hcap
    have hB := fun t : Fin (k+1) => basisProg (live H t.val) (zlive H t.val) (live_add H t.val)
    choose d BP emb hcard hdh hinj hrange hBsize hBden using hB
    have hC := fun t : Fin (k+1) => packProg (b t) (d t) (pal t) (by rw [← hcard t]; exact hcap t)
    choose PP pack hPsize hpal hpinj hPden using hC
    let Q : (i : Fin k) → Prog (Fin (b i.castSucc) ⊕ (Unit ⊕ Fin (b i.succ))) := fun i =>
      comp (slabP (fun j => H j i) (decP (PP i.castSucc) (BP i.castSucc))
        (decP (PP i.succ) (BP i.succ)))
    refine ⟨fun i => (Q i).p, fun i => (Q i).cs.length,
      fun i e => toV (((Q i).cs.get e).2 0), fun i e => toV (((Q i).cs.get e).2 1),
      fun i v c => decide (c ∈ (Q i).lst v), fun i => ?_, fun x => ?_⟩
    · have hs := comp_size (slabP (fun j => H j i) (decP (PP i.castSucc) (BP i.castSucc))
        (decP (PP i.succ) (BP i.succ)))
      rw [slabP_size, decP_size, decP_size] at hs
      have hL := bnd_aux (k+h+b i.castSucc+b i.succ+1) (b i.castSucc) (d i.castSucc) h _ _
        (by omega) (hdh _) (hPsize _) (hBsize _)
      have hR := bnd_aux (k+h+b i.castSucc+b i.succ+1) (b i.succ) (d i.succ) h _ _
        (by omega) (hdh _) (hPsize _) (hBsize _)
      have hh : h ≤ (k+h+b i.castSucc+b i.succ+1)^2 := by
        have : h ≤ k+h+b i.castSucc+b i.succ+1 := by omega
        nlinarith
      have hQs : (Q i).p + (Q i).cs.length = (Q i).size := rfl
      show (Q i).p + (Q i).cs.length ≤ _
      rw [hQs]
      change (comp _).size ≤ _
      omega
    · rw [chainD H b pal d pack emb hpal hpinj (fun t s => hrange t s) x]
      have per : ∀ z : (t : Fin (k+1)) → Fin (b t) → Fin 3, (∀ t v, z t v ∈ pal t v) →
          ∀ i : Fin k, ((∃ s s' : Fin h → Fin 3,
            (∃ c, z i.castSucc = pack i.castSucc c ∧ s = emb i.castSucc c) ∧
            (∃ c, z i.succ = pack i.succ c ∧ s' = emb i.succ c) ∧
            ∀ j, s' j = s j + H j i * x i) ↔
          ∃ fi : Fin (Q i).p → Fin 3, (∀ v, decide (fi v ∈ (Q i).lst v) = true) ∧
            ∀ e : Fin (Q i).cs.length,
              Sum.elim (z i.castSucc) (Sum.elim (fun _ : Unit => x i) (Sum.elim (z i.succ) fi))
                (toV (((Q i).cs.get e).2 0)) ≠
              Sum.elim (z i.castSucc) (Sum.elim (fun _ : Unit => x i) (Sum.elim (z i.succ) fi))
                (toV (((Q i).cs.get e).2 1))) := by
        intro z hz i
        rw [← toG (Q i) (comp_ne _), comp_den, slabP_den]
        refine exists_congr fun s => exists_congr fun s' => and_congr ?_ (and_congr ?_ Iff.rfl)
        · rw [decP_den]
          refine exists_congr fun c => ?_
          rw [hPden _ _ _ (hz _), hBden]
        · rw [decP_den]
          refine exists_congr fun c => ?_
          rw [hPden _ _ _ (hz _), hBden]
      constructor
      · rintro ⟨z, hz, hs⟩
        have hf := fun i => (per z hz i).1 (hs i)
        choose f hf1 hf2 using hf
        exact ⟨z, f, hz, hf1, hf2⟩
      · rintro ⟨z, f, hz, ha, he⟩
        exact ⟨z, hz, fun i => (per z hz i).2 ⟨f i, ha i, he i⟩⟩
  · rintro ⟨n, m, src, dst, allow, -, hP⟩
    refine back H b pal (fun i zl a zr => ∃ fi : Fin (n i) → Fin 3,
      (∀ v, allow i v (fi v) = true) ∧ ∀ e,
        Sum.elim zl (Sum.elim (fun _ : Unit => a) (Sum.elim zr fi)) (src i e) ≠
        Sum.elim zl (Sum.elim (fun _ : Unit => a) (Sum.elim zr fi)) (dst i e)) (fun x => ?_)
    rw [hP x]
    constructor
    · rintro ⟨z, f, hz, ha, he⟩
      exact ⟨z, hz, fun i => ⟨f i, ha i, he i⟩⟩
    · rintro ⟨z, hz, hs⟩
      choose f hf1 hf2 using hs
      exact ⟨z, f, hz, hf1, hf2⟩

end mainsec

end PEqualNP.Outside.L_lib_2053

theorem PEqualNP.Outside.L_lib_2053 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ (k h : Nat) (H : Fin h → Fin k → Fin 3),
  let W := Fin k → Fin 3
  let sideSum := fun (t : Nat) (left : Bool) (x : W) (j : Fin h) =>
    ∑ i : Fin k, if decide (i.val < t) = left then H j i * x i else 0
  let live := fun (t : Nat) =>
    ((Finset.univ : Finset W).image (sideSum t true)) ∩
    ((Finset.univ : Finset W).image (sideSum t false))
  ∀ (b : Fin (k+1) → Nat) (pal : (t : Fin (k+1)) → Fin (b t) → Finset (Fin 3)),
    (∀ t : Fin (k+1), (live t.val).card ≤ ∏ v : Fin (b t), (pal t v).card) ↔
    ∃ n m : Fin k → Nat,
      let V := fun i : Fin k =>
        Sum (Fin (b i.castSucc)) (Sum Unit (Sum (Fin (b i.succ)) (Fin (n i))))
      ∃ (src dst : (i : Fin k) → Fin (m i) → V i)
        (allow : (i : Fin k) → Fin (n i) → Fin 3 → Bool),
        (∀ i, n i + m i ≤ K*(k+h+b i.castSucc+b i.succ+1)^2) ∧
        ∀ x : W, (∀ j, sideSum k true x j = 0) ↔
          ∃ (z : (t : Fin (k+1)) → Fin (b t) → Fin 3)
            (f : (i : Fin k) → Fin (n i) → Fin 3),
            (∀ t v, z t v ∈ pal t v) ∧ (∀ i v, allow i v (f i v) = true) ∧
            ∀ i : Fin k,
              let col : V i → Fin 3 := Sum.elim (z i.castSucc)
                (Sum.elim (fun _ => x i) (Sum.elim (z i.succ) (f i)))
              ∀ e, col (src i e) ≠ col (dst i e) := by
  refine ⟨10180485, ?_⟩
  intro k h H
  intro W sideSum live b pal
  have e1 : sideSum = PEqualNP.Outside.L_lib_2053.ss H := by
    funext t l x j
    simp only [sideSum, PEqualNP.Outside.L_lib_2053.ss]
    refine Finset.sum_congr rfl fun i _ => ?_
    convert rfl
  have e2 : live = PEqualNP.Outside.L_lib_2053.live H := by
    funext t
    simp only [live, PEqualNP.Outside.L_lib_2053.live, e1]
    convert rfl
  simp only [e1, e2]
  exact PEqualNP.Outside.L_lib_2053.mainF k h H b pal
