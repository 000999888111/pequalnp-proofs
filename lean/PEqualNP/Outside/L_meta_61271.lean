import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61271

abbrev Cell := Fin 5 × Fin 5

abbrev Gate := Set Cell × Set Cell × Bool

def Base : Set (Set Cell) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def step (A : Set (Set Cell)) (g : Gate) : Set (Set Cell) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def Sep (D : List (Set Cell)) (u v : Cell) : Prop := ∃ d ∈ D, u ∈ d ∧ v ∉ d

theorem one (A : Set (Set Cell)) (g : Gate) (D : List (Set Cell)) (h : ∀ d ∈ D, d ∈ step A g) :
    ∃ D' : List (Set Cell), (∀ d ∈ D', d ∈ A) ∧ D'.length ≤ D.length + 1 ∧
      ∀ u v, Sep D u v → Sep D' u v := by
  classical
  obtain ⟨X, Y, b⟩ := g
  by_cases hall : ∀ d ∈ D, d ∈ A
  · exact ⟨D, hall, Nat.le_succ _, fun _ _ h => h⟩
  · obtain ⟨d0, hd0, hd0A⟩ : ∃ d0 ∈ D, d0 ∉ A := by
      by_contra hne
      exact hall (fun d hd => by
        by_contra hdA
        exact hne ⟨d, hd, hdA⟩)
    have hg : X ∈ A ∧ Y ∈ A := by
      rcases h d0 hd0 with h1 | ⟨h1, h2, _⟩
      · exact absurd h1 hd0A
      · exact ⟨h1, h2⟩
    refine ⟨X :: Y :: D.filter (fun d => decide (d ∈ A)), ?_, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hd
      rcases hd with rfl | rfl | ⟨_, hdA⟩
      · exact hg.1
      · exact hg.2
      · exact hdA
    · have hlt : (D.filter (fun d => decide (d ∈ A))).length < D.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨d0, hd0, by simpa using hd0A⟩
      simp only [List.length_cons]
      omega
    · rintro u v ⟨d, hd, hu, hv⟩
      by_cases hdA : d ∈ A
      · exact ⟨d, by simp [hd, hdA], hu, hv⟩
      · rcases h d hd with h1 | ⟨_, _, hz⟩
        · exact absurd h1 hdA
        · cases b
          · have hz' : d = X ∪ Y := by simpa using hz
            subst hz'
            have hvX : v ∉ X := fun hx => hv (Or.inl hx)
            have hvY : v ∉ Y := fun hy => hv (Or.inr hy)
            rcases hu with hu | hu
            · exact ⟨X, by simp, hu, hvX⟩
            · exact ⟨Y, by simp, hu, hvY⟩
          · have hz' : d = X ∩ Y := by simpa using hz
            subst hz'
            by_cases hvX : v ∈ X
            · exact ⟨Y, by simp, hu.2, fun hy => hv ⟨hvX, hy⟩⟩
            · exact ⟨X, by simp, hu.1, hvX⟩

theorem back : ∀ (gs : List Gate) (A : Set (Set Cell)) (D : List (Set Cell)),
    (∀ d ∈ D, d ∈ gs.foldl step A) →
    ∃ D' : List (Set Cell), (∀ d ∈ D', d ∈ A) ∧ D'.length ≤ D.length + gs.length ∧
      ∀ u v, Sep D u v → Sep D' u v := by
  intro gs
  induction gs with
  | nil => intro A D h; exact ⟨D, h, by simp, fun _ _ h => h⟩
  | cons g gs ih =>
    intro A D h
    obtain ⟨D1, h1, l1, s1⟩ := ih (step A g) D h
    obtain ⟨D2, h2, l2, s2⟩ := one A g D1 h1
    refine ⟨D2, h2, ?_, fun u v h => s2 u v (s1 u v h)⟩
    simp only [List.length_cons]
    omega

theorem split : ∀ D : List (Set Cell), (∀ d ∈ D, d ∈ Base) →
    ∃ (R Cc : List (Set (Fin 5))), R.length + Cc.length = D.length ∧
      ∀ d ∈ D, (∃ a ∈ R, d = {p | p.1 ∈ a}) ∨ (∃ b ∈ Cc, d = {p | p.2 ∈ b}) := by
  intro D
  induction D with
  | nil => intro _; exact ⟨[], [], rfl, by simp⟩
  | cons d D ih =>
    intro h
    obtain ⟨R, Cc, hl, hD⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h d (by simp) with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine ⟨a :: R, Cc, by simp only [List.length_cons]; omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl ⟨a, by simp, ha⟩
      · rcases hD x hx with ⟨a', ha', e⟩ | r
        · exact Or.inl ⟨a', List.mem_cons_of_mem _ ha', e⟩
        · exact Or.inr r
    · refine ⟨R, b :: Cc, by simp only [List.length_cons]; omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨b, by simp, hb⟩
      · rcases hD x hx with l | ⟨b', hb', e⟩
        · exact Or.inl l
        · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', e⟩

theorem three (l : List (Set (Fin 5))) (h : l.length ≤ 3) :
    ∃ b1 b2 b3 : Set (Fin 5), ∀ x ∈ l, x = b1 ∨ x = b2 ∨ x = b3 := by
  match l, h with
  | [], _ => exact ⟨∅, ∅, ∅, by simp⟩
  | [a], _ => exact ⟨a, a, a, by simp⟩
  | [a, b], _ => exact ⟨a, b, b, by simp⟩
  | [a, b, c], _ => exact ⟨a, b, c, by simp⟩
  | _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega

def sel (x0 x1 x2 x3 x4 : Bool) (j : Fin 5) : Bool :=
  match j.val with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | _ => x4

theorem sel_dec (b : Set (Fin 5)) [DecidablePred (· ∈ b)] (j : Fin 5) :
    sel (decide (0 ∈ b)) (decide (1 ∈ b)) (decide (2 ∈ b)) (decide (3 ∈ b)) (decide (4 ∈ b)) j
      = decide (j ∈ b) := by
  fin_cases j <;> rfl

def all2 (f : Bool → Bool) : Bool := f false && f true

theorem all2_spec (f : Bool → Bool) (h : all2 f = true) (b : Bool) : f b = true := by
  unfold all2 at h
  cases b
  · exact (Bool.and_eq_true_iff.mp h).1
  · exact (Bool.and_eq_true_iff.mp h).2

def all5 (f : Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  all2 fun a => all2 fun b => all2 fun c => all2 fun d => all2 fun e => f a b c d e

theorem all5_spec (f : Bool → Bool → Bool → Bool → Bool → Bool) (h : all5 f = true) (a b c d e : Bool) :
    f a b c d e = true :=
  all2_spec _ (all2_spec _ (all2_spec _ (all2_spec _ (all2_spec _ h a) b) c) d) e

def imp (x0 x1 x2 x3 x4 : Bool) (q : Fin 5 × Fin 5) : Bool :=
  !(sel x0 x1 x2 x3 x4 q.1) || sel x0 x1 x2 x3 x4 q.2

def bad (P : List (Fin 5 × Fin 5)) : Bool :=
  all5 fun x0 x1 x2 x3 x4 => all5 fun y0 y1 y2 y3 y4 => all5 fun z0 z1 z2 z3 z4 =>
    P.any fun q => imp x0 x1 x2 x3 x4 q && imp y0 y1 y2 y3 y4 q && imp z0 z1 z2 z3 z4 q

theorem bad_spec (P : List (Fin 5 × Fin 5)) (h : bad P = true) (b1 b2 b3 : Set (Fin 5)) :
    ∃ q ∈ P, (q.1 ∈ b1 → q.2 ∈ b1) ∧ (q.1 ∈ b2 → q.2 ∈ b2) ∧ (q.1 ∈ b3 → q.2 ∈ b3) := by
  classical
  have key := all5_spec _ (all5_spec _ (all5_spec _ h
    (decide (0 ∈ b1)) (decide (1 ∈ b1)) (decide (2 ∈ b1)) (decide (3 ∈ b1)) (decide (4 ∈ b1)))
    (decide (0 ∈ b2)) (decide (1 ∈ b2)) (decide (2 ∈ b2)) (decide (3 ∈ b2)) (decide (4 ∈ b2)))
    (decide (0 ∈ b3)) (decide (1 ∈ b3)) (decide (2 ∈ b3)) (decide (3 ∈ b3)) (decide (4 ∈ b3))
  obtain ⟨q, hq, hq2⟩ := List.any_eq_true.mp key
  refine ⟨q, hq, ?_⟩
  simp only [imp, sel_dec, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hq2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq2
  exact ⟨fun h => h1.resolve_left (fun n => n h), fun h => h2.resolve_left (fun n => n h),
    fun h => h3.resolve_left (fun n => n h)⟩

def tb (i j : Fin 5) : Bool := Nat.testBit 26914881 (5 * i.val + j.val)

def TS : Set Cell := {p | Nat.testBit 26914881 (5 * p.1.val + p.2.val) = true}

def PC : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 4), (4, 1), (4, 2), (4, 3)]

def PR : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3)]

theorem pc_wit : ∀ q ∈ PC, ∃ i : Fin 5, tb i q.1 = true ∧ tb i q.2 = false := by decide

theorem pr_wit : ∀ q ∈ PR, ∃ j : Fin 5, tb q.1 j = true ∧ tb q.2 j = false := by decide

theorem pc_bad : bad PC = true := by decide +kernel

theorem pr_bad : bad PR = true := by decide +kernel

theorem main : ¬ (∃ gs : List Gate, gs.length ≤ 6 ∧ TS ∈ gs.foldl step Base) := by
  rintro ⟨gs, hlen, hT⟩
  obtain ⟨D, hD, hDl, hsep⟩ := back gs Base [TS] (by simpa using hT)
  obtain ⟨R, Cc, hRC, hty⟩ := split D hD
  have hl : R.length + Cc.length ≤ 7 := by
    simp only [List.length_cons, List.length_nil] at hDl
    omega
  have hS : ∀ u v, u ∈ TS → v ∉ TS → Sep D u v :=
    fun u v hu hv => hsep u v ⟨TS, by simp, hu, hv⟩
  rcases Nat.lt_or_ge Cc.length 4 with hc | hc
  · obtain ⟨b1, b2, b3, hb⟩ := three Cc (by omega)
    obtain ⟨q, hq, h1, h2, h3⟩ := bad_spec PC pc_bad b1 b2 b3
    obtain ⟨i, hi1, hi0⟩ := pc_wit q hq
    have hu : ((i, q.1) : Cell) ∈ TS := hi1
    have hv : ((i, q.2) : Cell) ∉ TS := by
      intro hv'
      have hv'' : tb i q.2 = true := hv'
      rw [hi0] at hv''
      exact Bool.false_ne_true hv''
    obtain ⟨d, hd, hdu, hdv⟩ := hS _ _ hu hv
    rcases hty d hd with ⟨a, _, rfl⟩ | ⟨b, hbm, rfl⟩
    · exact hdv hdu
    · rcases hb b hbm with rfl | rfl | rfl
      · exact hdv (h1 hdu)
      · exact hdv (h2 hdu)
      · exact hdv (h3 hdu)
  · obtain ⟨a1, a2, a3, ha⟩ := three R (by omega)
    obtain ⟨q, hq, h1, h2, h3⟩ := bad_spec PR pr_bad a1 a2 a3
    obtain ⟨j, hj1, hj0⟩ := pr_wit q hq
    have hu : ((q.1, j) : Cell) ∈ TS := hj1
    have hv : ((q.2, j) : Cell) ∉ TS := by
      intro hv'
      have hv'' : tb q.2 j = true := hv'
      rw [hj0] at hv''
      exact Bool.false_ne_true hv''
    obtain ⟨d, hd, hdu, hdv⟩ := hS _ _ hu hv
    rcases hty d hd with ⟨a, ham, rfl⟩ | ⟨b, _, rfl⟩
    · rcases ha a ham with rfl | rfl | rfl
      · exact hdv (h1 hdu)
      · exact hdv (h2 hdu)
      · exact hdv (h3 hdu)
    · exact hdv hdu

end PEqualNP.Outside.L_meta_61271

theorem PEqualNP.Outside.L_meta_61271 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 26914881 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) :=
  PEqualNP.Outside.L_meta_61271.main
