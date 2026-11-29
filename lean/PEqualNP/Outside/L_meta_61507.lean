import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61507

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

def Fl (A : Set (Set Cell)) : ℕ → Set Cell → ℕ → Prop
  | 0, _, _ => False
  | n + 1, z, l => (z ∈ A ∧ l = 1) ∨
      ∃ (x y : Set Cell) (b : Bool) (l1 l2 : ℕ), l = l1 + l2 ∧
        z = (if b then x ∩ y else x ∪ y) ∧ Fl A n x l1 ∧ Fl A n y l2

theorem Fl_succ (A : Set (Set Cell)) : ∀ (n : ℕ) (z : Set Cell) (l : ℕ), Fl A n z l → Fl A (n + 1) z l := by
  intro n
  induction n with
  | zero => intro z l h; simp only [Fl] at h
  | succ n ih =>
    intro z l h
    rw [Fl] at h
    rw [Fl]
    rcases h with h | ⟨x, y, b, l1, l2, hl, hz, hx, hy⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, y, b, l1, l2, hl, hz, ih _ _ hx, ih _ _ hy⟩

theorem Fl_le (A : Set (Set Cell)) {n m : ℕ} (h : n ≤ m) {z : Set Cell} {l : ℕ} (hF : Fl A n z l) :
    Fl A m z l := by
  induction h with
  | refl => exact hF
  | step _ ih => exact Fl_succ A _ _ _ ih

noncomputable def keep (B : Set (Set Cell)) (D : List (Set Cell)) : List (Set Cell) :=
  D.filter (fun d => @decide (d ∈ B) (Classical.propDecidable _))

theorem mem_keep (B : Set (Set Cell)) (D : List (Set Cell)) (d : Set Cell) :
    d ∈ keep B D ↔ d ∈ D ∧ d ∈ B := by
  simp [keep]

noncomputable def pick (B : Set (Set Cell)) (f : Set Cell → ℕ) (c : ℕ) (d : Set Cell) : ℕ :=
  @ite _ (d ∈ B) (Classical.propDecidable _) (f d) c

theorem pick_pos (B : Set (Set Cell)) (f : Set Cell → ℕ) (c : ℕ) (d : Set Cell) (h : d ∈ B) :
    pick B f c d = f d := by
  simp [pick, h]

theorem pick_neg (B : Set (Set Cell)) (f : Set Cell → ℕ) (c : ℕ) (d : Set Cell) (h : d ∉ B) :
    pick B f c d = c := by
  simp [pick, h]

theorem keep_cons_pos (B : Set (Set Cell)) (D : List (Set Cell)) (d : Set Cell) (h : d ∈ B) :
    keep B (d :: D) = d :: keep B D := by
  simp [keep, h]

theorem keep_cons_neg (B : Set (Set Cell)) (D : List (Set Cell)) (d : Set Cell) (h : d ∉ B) :
    keep B (d :: D) = keep B D := by
  simp [keep, h]

theorem keep_len (B : Set (Set Cell)) : ∀ D : List (Set Cell), (keep B D).length ≤ D.length := by
  intro D
  induction D with
  | nil => simp [keep]
  | cons d D ih =>
    by_cases hd : d ∈ B
    · rw [keep_cons_pos B D d hd]; simp only [List.length_cons]; omega
    · rw [keep_cons_neg B D d hd]; simp only [List.length_cons]; omega

theorem keep_lt (B : Set (Set Cell)) : ∀ D : List (Set Cell), (∃ d ∈ D, d ∉ B) →
    (keep B D).length < D.length := by
  intro D
  induction D with
  | nil => rintro ⟨d, hd, _⟩; simp at hd
  | cons d D ih =>
    rintro ⟨d0, hd0, hd0B⟩
    by_cases hd : d ∈ B
    · rw [keep_cons_pos B D d hd]
      rcases List.mem_cons.mp hd0 with rfl | hd0'
      · exact absurd hd hd0B
      · have := ih ⟨d0, hd0', hd0B⟩
        simp only [List.length_cons]; omega
    · rw [keep_cons_neg B D d hd]
      have := keep_len B D
      simp only [List.length_cons]; omega

theorem sum_keep (B : Set (Set Cell)) (f : Set Cell → ℕ) (c : ℕ) : ∀ D : List (Set Cell),
    (D.map (pick B f c)).sum + (keep B D).length * c = ((keep B D).map f).sum + D.length * c := by
  intro D
  induction D with
  | nil => simp [keep]
  | cons d D ih =>
    by_cases hd : d ∈ B
    · rw [keep_cons_pos B D d hd]
      simp only [List.map_cons, List.sum_cons, List.length_cons, pick_pos B f c d hd, Nat.succ_mul]
      omega
    · rw [keep_cons_neg B D d hd]
      simp only [List.map_cons, List.sum_cons, List.length_cons, pick_neg B f c d hd, Nat.succ_mul]
      omega

theorem sepStep (B : Set (Set Cell)) (g : Gate) (D : List (Set Cell))
    (h : ∀ d ∈ D, d ∈ step B g) (u v : Cell) (hs : Sep D u v) :
    Sep (g.1 :: g.2.1 :: keep B D) u v := by
  obtain ⟨X, Y, b⟩ := g
  obtain ⟨d, hd, hu, hv⟩ := hs
  by_cases hdA : d ∈ B
  · exact ⟨d, by simp [mem_keep, hd, hdA], hu, hv⟩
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

theorem dich (A : Set (Set Cell)) : ∀ (gs : List Gate) (D : List (Set Cell)),
    (∀ d ∈ D, d ∈ gs.foldl step A) →
    (∃ D' : List (Set Cell), (∀ d ∈ D', d ∈ A) ∧ D'.length + 1 ≤ D.length + gs.length ∧
        ∀ u v, Sep D u v → Sep D' u v) ∨
    (∃ f : Set Cell → ℕ, (∀ d ∈ D, ∃ n, Fl A n d (f d)) ∧ (D.map f).sum ≤ D.length + gs.length) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro D h
    refine Or.inr ⟨fun _ => 1, fun d hd => ⟨1, ?_⟩, ?_⟩
    · rw [Fl]; exact Or.inl ⟨h d hd, rfl⟩
    · simp
  | append_singleton gs g ih =>
    intro D h
    rw [List.foldl_append] at h
    simp only [List.foldl_cons, List.foldl_nil] at h
    by_cases hall : ∀ d ∈ D, d ∈ gs.foldl step A
    · rcases ih D hall with ⟨D', h1, h2, h3⟩ | ⟨f, h1, h2⟩
      · refine Or.inl ⟨D', h1, ?_, h3⟩
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · refine Or.inr ⟨f, h1, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · obtain ⟨d0, hd0, hd0B⟩ : ∃ d0 ∈ D, d0 ∉ gs.foldl step A := by
        by_contra hne
        exact hall (fun d hd => by
          by_contra hdA
          exact hne ⟨d, hd, hdA⟩)
      have hg : g.1 ∈ gs.foldl step A ∧ g.2.1 ∈ gs.foldl step A := by
        rcases h d0 hd0 with h1 | ⟨h1, h2, _⟩
        · exact absurd h1 hd0B
        · exact ⟨h1, h2⟩
      have hout : ∀ d ∈ D, d ∉ gs.foldl step A →
          d = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) := by
        intro d hd hdB
        rcases h d hd with h1 | ⟨_, _, hz⟩
        · exact absurd h1 hdB
        · exact hz
      have hkB : ∀ d ∈ g.1 :: g.2.1 :: keep (gs.foldl step A) D, d ∈ gs.foldl step A := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hg.1
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hg.2
        · exact ((mem_keep _ _ _).mp hd).2
      have hsep : ∀ u v, Sep D u v → Sep (g.1 :: g.2.1 :: keep (gs.foldl step A) D) u v :=
        sepStep (gs.foldl step A) g D h
      have hlen := keep_lt (gs.foldl step A) D ⟨d0, hd0, hd0B⟩
      rcases Nat.lt_or_ge ((keep (gs.foldl step A) D).length + 1) D.length with hm | hm
      · obtain ⟨D', h1, h2, h3⟩ := back gs A (g.1 :: g.2.1 :: keep (gs.foldl step A) D) hkB
        refine Or.inl ⟨D', h1, ?_, fun u v hs => h3 u v (hsep u v hs)⟩
        simp only [List.length_cons, List.length_append, List.length_nil] at h2 ⊢
        omega
      · rcases ih (g.1 :: g.2.1 :: keep (gs.foldl step A) D) hkB with ⟨D', h1, h2, h3⟩ | ⟨f, h1, h2⟩
        · refine Or.inl ⟨D', h1, ?_, fun u v hs => h3 u v (hsep u v hs)⟩
          simp only [List.length_cons, List.length_append, List.length_nil] at h2 ⊢
          omega
        · refine Or.inr ⟨pick (gs.foldl step A) f (f g.1 + f g.2.1), ?_, ?_⟩
          · intro d hd
            by_cases hdB : d ∈ gs.foldl step A
            · obtain ⟨n, hn⟩ := h1 d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                ((mem_keep _ _ _).mpr ⟨hd, hdB⟩)))
              exact ⟨n, by rw [pick_pos _ _ _ _ hdB]; exact hn⟩
            · obtain ⟨n1, hn1⟩ := h1 g.1 (by simp)
              obtain ⟨n2, hn2⟩ := h1 g.2.1 (by simp)
              refine ⟨max n1 n2 + 1, ?_⟩
              rw [pick_neg _ _ _ _ hdB, Fl]
              exact Or.inr ⟨g.1, g.2.1, g.2.2, f g.1, f g.2.1, rfl, hout d hd hdB,
                Fl_le A (le_max_left _ _) hn1, Fl_le A (le_max_right _ _) hn2⟩
          · have hs := sum_keep (gs.foldl step A) f (f g.1 + f g.2.1) D
            simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_append,
              List.length_nil] at h2 ⊢
            have hDl : D.length = (keep (gs.foldl step A) D).length + 1 := by omega
            rw [hDl, Nat.succ_mul] at hs
            omega

def rowS (a : Set (Fin 5)) : Set Cell := {p | p.1 ∈ a}

def colS (a : Set (Fin 5)) : Set Cell := {p | p.2 ∈ a}

def Fm : ℕ → Set Cell → ℕ → ℕ → Prop
  | 0, _, _, _ => False
  | n + 1, z, p, q => ((∃ a : Set (Fin 5), z = rowS a) ∧ p = 1 ∧ q = 0) ∨
      ((∃ a : Set (Fin 5), z = colS a) ∧ p = 0 ∧ q = 1) ∨
      ∃ (x y : Set Cell) (b : Bool) (p1 q1 p2 q2 : ℕ), p = p1 + p2 ∧ q = q1 + q2 ∧
        z = (if b then x ∩ y else x ∪ y) ∧ Fm n x p1 q1 ∧ Fm n y p2 q2

theorem Fl_Fm : ∀ (n : ℕ) (z : Set Cell) (l : ℕ), Fl Base n z l → ∃ p q, p + q = l ∧ Fm n z p q := by
  intro n
  induction n with
  | zero => intro z l h; simp only [Fl] at h
  | succ n ih =>
    intro z l h
    rw [Fl] at h
    rcases h with ⟨hz, rfl⟩ | ⟨x, y, b, l1, l2, hl, hz, hx, hy⟩
    · rcases hz with ⟨a, ha⟩ | ⟨a, ha⟩
      · refine ⟨1, 0, rfl, ?_⟩
        rw [Fm]; exact Or.inl ⟨⟨a, ha⟩, rfl, rfl⟩
      · refine ⟨0, 1, rfl, ?_⟩
        rw [Fm]; exact Or.inr (Or.inl ⟨⟨a, ha⟩, rfl, rfl⟩)
    · obtain ⟨p1, q1, h1, hx'⟩ := ih _ _ hx
      obtain ⟨p2, q2, h2, hy'⟩ := ih _ _ hy
      refine ⟨p1 + p2, q1 + q2, by omega, ?_⟩
      rw [Fm]
      exact Or.inr (Or.inr ⟨x, y, b, p1, q1, p2, q2, rfl, rfl, hz, hx', hy'⟩)

theorem Fm_pos : ∀ (n : ℕ) (z : Set Cell) (p q : ℕ), Fm n z p q → 1 ≤ p + q := by
  intro n
  induction n with
  | zero => intro z p q h; simp only [Fm] at h
  | succ n ih =>
    intro z p q h
    rw [Fm] at h
    rcases h with ⟨_, hp, _⟩ | ⟨_, _, hq⟩ | ⟨x, y, b, p1, q1, p2, q2, hp, hq, _, hx, _⟩
    · omega
    · omega
    · have := ih _ _ _ hx
      omega

theorem Fm_row : ∀ (n : ℕ) (z : Set Cell) (p : ℕ), Fm n z p 0 → ∃ a : Set (Fin 5), z = rowS a := by
  intro n
  induction n with
  | zero => intro z p h; simp only [Fm] at h
  | succ n ih =>
    intro z p h
    rw [Fm] at h
    rcases h with ⟨ha, _, _⟩ | ⟨_, _, hq⟩ | ⟨x, y, b, p1, q1, p2, q2, hp, hq, hz, hx, hy⟩
    · exact ha
    · omega
    · have h1 : q1 = 0 := by omega
      have h2 : q2 = 0 := by omega
      subst h1; subst h2
      obtain ⟨a1, rfl⟩ := ih _ _ hx
      obtain ⟨a2, rfl⟩ := ih _ _ hy
      cases b
      · exact ⟨a1 ∪ a2, by rw [hz]; rfl⟩
      · exact ⟨a1 ∩ a2, by rw [hz]; rfl⟩

theorem Fm_col : ∀ (n : ℕ) (z : Set Cell) (q : ℕ), Fm n z 0 q → ∃ a : Set (Fin 5), z = colS a := by
  intro n
  induction n with
  | zero => intro z q h; simp only [Fm] at h
  | succ n ih =>
    intro z q h
    rw [Fm] at h
    rcases h with ⟨_, hp, _⟩ | ⟨ha, _, _⟩ | ⟨x, y, b, p1, q1, p2, q2, hp, hq, hz, hx, hy⟩
    · omega
    · exact ha
    · have h1 : p1 = 0 := by omega
      have h2 : p2 = 0 := by omega
      subst h1; subst h2
      obtain ⟨a1, rfl⟩ := ih _ _ hx
      obtain ⟨a2, rfl⟩ := ih _ _ hy
      cases b
      · exact ⟨a1 ∪ a2, by rw [hz]; rfl⟩
      · exact ⟨a1 ∩ a2, by rw [hz]; rfl⟩

theorem Fm_compl : ∀ (n : ℕ) (z : Set Cell) (p q : ℕ), Fm n z p q → Fm n zᶜ p q := by
  intro n
  induction n with
  | zero => intro z p q h; simp only [Fm] at h
  | succ n ih =>
    intro z p q h
    rw [Fm] at h
    rw [Fm]
    rcases h with ⟨⟨a, rfl⟩, hp, hq⟩ | ⟨⟨a, rfl⟩, hp, hq⟩ |
      ⟨x, y, b, p1, q1, p2, q2, hp, hq, hz, hx, hy⟩
    · exact Or.inl ⟨⟨aᶜ, rfl⟩, hp, hq⟩
    · exact Or.inr (Or.inl ⟨⟨aᶜ, rfl⟩, hp, hq⟩)
    · refine Or.inr (Or.inr ⟨xᶜ, yᶜ, !b, p1, q1, p2, q2, hp, hq, ?_, ih _ _ _ hx, ih _ _ _ hy⟩)
      subst hz
      cases b
      · simp
      · simp

def Cut (rc cc : List (Set (Fin 5))) (z : Set Cell) : Prop :=
  ∀ u v : Cell, u ∈ z → v ∉ z →
    (∃ s ∈ rc, u.1 ∈ s ∧ v.1 ∉ s) ∨ (∃ s ∈ cc, u.2 ∈ s ∧ v.2 ∉ s)

theorem cut_left {rc cc rc' cc' : List (Set (Fin 5))} {u v : Cell}
    (h : (∃ s ∈ rc, u.1 ∈ s ∧ v.1 ∉ s) ∨ (∃ s ∈ cc, u.2 ∈ s ∧ v.2 ∉ s)) :
    (∃ s ∈ rc ++ rc', u.1 ∈ s ∧ v.1 ∉ s) ∨ (∃ s ∈ cc ++ cc', u.2 ∈ s ∧ v.2 ∉ s) := by
  rcases h with ⟨s, hs, h1, h2⟩ | ⟨s, hs, h1, h2⟩
  · exact Or.inl ⟨s, List.mem_append.mpr (Or.inl hs), h1, h2⟩
  · exact Or.inr ⟨s, List.mem_append.mpr (Or.inl hs), h1, h2⟩

theorem cut_right {rc cc rc' cc' : List (Set (Fin 5))} {u v : Cell}
    (h : (∃ s ∈ rc', u.1 ∈ s ∧ v.1 ∉ s) ∨ (∃ s ∈ cc', u.2 ∈ s ∧ v.2 ∉ s)) :
    (∃ s ∈ rc ++ rc', u.1 ∈ s ∧ v.1 ∉ s) ∨ (∃ s ∈ cc ++ cc', u.2 ∈ s ∧ v.2 ∉ s) := by
  rcases h with ⟨s, hs, h1, h2⟩ | ⟨s, hs, h1, h2⟩
  · exact Or.inl ⟨s, List.mem_append.mpr (Or.inr hs), h1, h2⟩
  · exact Or.inr ⟨s, List.mem_append.mpr (Or.inr hs), h1, h2⟩

theorem Fm_cuts : ∀ (n : ℕ) (z : Set Cell) (p q : ℕ), Fm n z p q →
    ∃ rc cc : List (Set (Fin 5)), rc.length = p ∧ cc.length = q ∧ Cut rc cc z := by
  intro n
  induction n with
  | zero => intro z p q h; simp only [Fm] at h
  | succ n ih =>
    intro z p q h
    rw [Fm] at h
    rcases h with ⟨⟨a, rfl⟩, hp, hq⟩ | ⟨⟨a, rfl⟩, hp, hq⟩ |
      ⟨x, y, b, p1, q1, p2, q2, hp, hq, hz, hx, hy⟩
    · exact ⟨[a], [], by simp [hp], by simp [hq],
        fun u v hu hv => Or.inl ⟨a, by simp, hu, hv⟩⟩
    · exact ⟨[], [a], by simp [hp], by simp [hq],
        fun u v hu hv => Or.inr ⟨a, by simp, hu, hv⟩⟩
    · obtain ⟨r1, c1, hr1, hc1, hs1⟩ := ih _ _ _ hx
      obtain ⟨r2, c2, hr2, hc2, hs2⟩ := ih _ _ _ hy
      refine ⟨r1 ++ r2, c1 ++ c2, by simp [hr1, hr2, hp], by simp [hc1, hc2, hq], ?_⟩
      intro u v hu hv
      subst hz
      cases b
      · have hvx : v ∉ x := fun hh => hv (Or.inl hh)
        have hvy : v ∉ y := fun hh => hv (Or.inr hh)
        rcases hu with hu | hu
        · exact cut_left (hs1 u v hu hvx)
        · exact cut_right (hs2 u v hu hvy)
      · by_cases hvx : v ∈ x
        · exact cut_right (hs2 u v hu.2 (fun hh => hv ⟨hvx, hh⟩))
        · exact cut_left (hs1 u v hu.1 hvx)

def VERT : List ℕ := [0, 1, 2, 3, 4]

def EDG : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 3), (2, 4),
   (3, 0), (3, 1), (3, 2), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3)]

def CUTS : List (ℕ × ℕ) :=
  [(0, 33554431), (1, 33554401), (2, 33553503), (3, 33553507), (4, 33526783), (5, 33527781), (6, 33528031), (7, 33529063),
   (8, 32800767), (9, 32833513), (10, 32865631), (11, 32898411), (12, 32912383), (13, 32946157), (14, 32979423), (15, 33013231),
   (16, 17825791), (17, 18874353), (18, 19922527), (19, 20971123), (20, 22008831), (21, 23058421), (22, 24107743), (23, 25157367),
   (24, 25985023), (25, 27066361), (26, 28147551), (27, 29228923), (28, 30307327), (29, 31389693), (30, 32472031), (31, 33554431)]

def firstEdge (G : ℕ) : Option (ℕ × ℕ) := EDG.find? (fun e => G.testBit (5 * e.1 + e.2))

def OBS1 : List ℕ :=
  [2, 4, 8, 16, 32, 128, 256, 512, 1024, 2048,
   8192, 16384, 32768, 65536, 131072, 524288, 1048576, 2097152, 4194304, 8388608]

def OBS2 : List ℕ :=
  [1572864, 1064960, 40960, 8421376, 132096, 4195328, 1049088, 33024, 2113536, 4210688,
   8912896, 73728, 2621440, 1152, 2080, 65568, 2097184, 133120, 139264, 2097664,
   4718592, 8454144, 4196352, 8519680, 65792, 2176, 147456, 532480, 8404992, 2560,
   4202496, 66048, 2304, 524544, 2097408, 8389120, 16512, 4194816, 8320, 131328,
   65664, 2097280, 1048592, 48, 1040, 32776, 32784, 40, 1032, 36,
   1028, 524296, 1048584, 2097168, 4194320, 8388624, 8196, 16388, 32772, 65544,
   131080, 1048580, 34, 130, 258, 514, 1026, 2052, 32770, 1048578]

def OBS3 : List ℕ :=
  [4726784, 8536064, 2621696, 8454656, 4196864, 73856, 133376, 2113664, 1572872, 8421392,
   4195344, 2097200, 40964, 132104, 1064964, 1597568, 8446080, 1720576, 4850944, 12624384,
   2695200, 1575680, 12715520, 1131136, 2138496, 8424192, 10567712, 1647104, 2229632, 4261504,
   6816896, 10535168, 2246688, 4270112, 1198592, 4237568, 6817824, 65576, 8586368, 8587296,
   42128, 43392, 1067648, 1639168, 1728512, 198016, 6293120, 10519296, 165136, 1066120,
   12640256, 206880, 1605904, 6309920, 9470472, 11075616, 13239296, 1066128, 1613840, 5244424,
   9486344, 35120, 106544, 1051176, 1605892, 9470468, 42120, 1051184, 1197072, 3162152,
   66736, 165124, 1114672, 2777088, 5244420, 134192, 12673024, 35112, 534912, 8407680,
   207360, 213376, 4784896, 13240320, 6300288, 10617600, 6310144, 4236296, 2098344, 11075712,
   2130216, 4197416, 533640, 2695680, 8406160, 4751632, 10567936, 3248, 98608, 173072,
   1114660, 2130212, 2247168, 5768196, 8553476, 8937600, 180484, 5251588, 8915712, 9568776,
   526632, 4866304, 8391216, 3240, 2236800, 4270336, 4276864, 2662416, 12722688, 3146280,
   5260296, 6817920, 8587392, 9519112, 4260400, 2245648, 9994244, 66724, 98596, 2098340,
   3146276, 8912952, 8913944, 1187852, 4243476, 82084, 2105508, 2228520, 3670052, 8486948,
   4269064, 180236, 533516, 2654232, 4751384, 5251092, 8406036, 9502744, 9568280, 147500,
   532524, 2622488, 4202548, 4718648, 8405044, 8455192, 8519736, 139308, 4210740, 4866056,
   8937476, 12722192, 1092232, 1092240, 1100168, 1100176, 1163664, 1223184, 1246980, 1246992,
   1254928, 1261872, 1269808, 1576336, 1583280, 1639812, 1639824, 1714224, 2687496, 3187336,
   3278596, 4294404, 5294344, 6326020, 6326024, 6348840, 8425096, 8439976, 10520196, 10520200,
   10551568, 12634152, 6293648, 1154, 2084, 3334, 3590, 8358, 16550, 33026,
   34950, 35334, 49286, 66826, 67082, 74764, 76036, 76292, 98442, 98826,
   106530, 107010, 131370, 134178, 134658, 139650, 147842, 165900, 173058, 198792,
   199176, 213128, 524586, 525578, 532866, 534788, 1049090, 1050758, 1050886, 1056902,
   1114250, 1114378, 1122316, 1122820, 1130632, 1179914, 1181708, 1182216, 1196290, 1197058,
   1269794, 1575172, 1581186, 1613826, 1714210, 2098450, 2098706, 2114580, 2115844, 2116100,
   2130066, 2130450, 2138256, 2146324, 2146564, 2172180, 2172436, 2180364, 2180620, 2212364,
   2229520, 2244648, 2263192, 2263576, 2271760, 2277898, 2285602, 2286082, 2303504, 2622600,
   2625036, 2629668, 2631174, 2646020, 2656396, 2656780, 2687112, 2761762, 2762242, 2768904,
   3145874, 3146002, 3162146, 3162370, 3219732, 3279000, 3285144, 3285268, 3285640, 3285764,
   3670050, 3670146, 4194866, 4197410, 4197634, 4203138, 4211330, 4227602, 4229140, 4229392,
   4235778, 4236290, 4261384, 4268080, 4294808, 4309144, 4309392, 4309516, 4309764, 4333874,
   4334122, 4342066, 4342314, 4375050, 4407600, 4719362, 4719874, 4720680, 4735146, 4735270,
   4753546, 4767882, 4784648, 4785444, 4800804, 4851720, 5244948, 5260290, 5310616, 5310744,
   5316882, 5327112, 5333026, 5333250, 5382418, 5768194, 5769220, 6293776, 6299792, 6332968,
   6341896, 6348834, 6374664, 6431272, 8389170, 8390162, 8405634, 8407556, 8423940, 8437890,
   8455312, 8457492, 8470564, 8471814, 8478724, 8486946, 8487042, 8520450, 8521218, 8521776,
   8528050, 8528422, 8553474, 8554500, 8913666, 8916244, 8916368, 8916492, 8916616, 8921266,
   8921638, 8922630, 8923312, 8929450, 8929574, 8930566, 8931496, 9486338, 9504916, 9505044,
   9570450, 9576594, 9994242, 10028164, 10029188, 10094626, 10094722, 10551440, 10617104, 10618404,
   10625572, 11043972, 11044996, 11142178, 11142180, 12634146, 12656656, 12665890, 12666114, 12716048,
   13142050, 13142146, 13173794, 13173796]

def OBS4 : List ℕ :=
  [107694, 108966, 167214, 175494, 200106, 208044, 238986, 239916, 1157806, 1174182,
   1232270, 1232774, 1249070, 1255980, 1262986, 1263278, 1265198, 1270958, 1616262, 1616686,
   1631630, 1680782, 1681290, 1681966, 1747246, 1754510, 1763628, 1773354, 1795244, 1797006,
   2205110, 2221238, 2264506, 2270610, 2279724, 2279862, 2280882, 2288038, 2313404, 2313644,
   2696364, 2696634, 2714028, 2729394, 2730300, 2730412, 2788666, 2811324, 2812294, 2827690,
   2836908, 2844042, 3163318, 3164838, 3197366, 3205542, 3229358, 3237038, 3294610, 3295788,
   3296444, 3296654, 3296684, 3297158, 3687866, 3689262, 3694758, 3703098, 3705646, 3711378,
   3719606, 3727750, 3736362, 3737018, 3744300, 3752622, 3760300, 3776828, 3776910, 3776940,
   3777418, 3792956, 3793794, 3817770, 3818890, 3819820, 3820604, 3821442, 3825708, 3826050,
   3836206, 3868074, 4302474, 4303156, 4304060, 4304534, 4304564, 4304774, 4362038, 4369718,
   4394682, 4402858, 4826300, 4828038, 4828986, 4853034, 4861244, 4861834, 4892058, 4894004,
   4894090, 4926252, 4926764, 4927114, 5246518, 5262982, 5287574, 5287814, 5312186, 5319220,
   5319342, 5320362, 5326474, 5335718, 5377838, 5393966, 5771014, 5779004, 5793422, 5809180,
   5810452, 5810950, 5811734, 5825678, 5834426, 5834506, 5842444, 5842570, 5843500, 5843716,
   5860004, 5874830, 5902090, 5909564, 5915914, 5918222, 5923852, 5932826, 5940506, 5941518,
   5942538, 5957900, 5958404, 5975084, 6295218, 6311092, 6328118, 6333878, 6334098, 6335798,
   6342964, 6350006, 6368444, 6368948, 6426042, 6442418, 6819000, 6827922, 6842804, 6850872,
   6851382, 6857880, 6858130, 6859060, 6859152, 6874262, 6890680, 6891144, 6892416, 6893232,
   6908324, 6924708, 6950200, 6958978, 6965544, 6966704, 6973824, 6991234, 7015224, 7021992,
   7023400, 7023912, 7038104, 7038344, 7358098, 7359028, 7867964, 7868186, 7868216, 7868306,
   7876014, 7881914, 7883558, 7889084, 7889798, 7890104, 7890566, 7891124, 7891718, 7898906,
   7899026, 7899942, 7905596, 7906586, 7921724, 7922822, 7923764, 7931066, 7932476, 7932728,
   7938954, 7940904, 7955330, 7956098, 7956644, 7971510, 7998524, 7999362, 8012954, 8014628,
   8021144, 8021384, 8022284, 8022788, 8047894, 8081064, 8496826, 8497974, 8511654, 8556294,
   8572220, 8578454, 8588472, 8605578, 8612524, 8621372, 8621850, 8621880, 8621962, 8627386,
   8629030, 8638134, 8642748, 8643462, 8643768, 8643974, 8644780, 8645382, 9489030, 9489206,
   9496214, 9536058, 9538358, 9544366, 9552522, 9560710, 9618460, 9619980, 9620230, 9620750,
   9626774, 9636408, 9636654, 9651352, 9651850, 9652780, 9652872, 9659534, 9668378, 9668490,
   9669414, 9683516, 9684506, 9691196, 9692294, 9693228, 9997062, 10018950, 10060554, 10068526,
   10084878, 10142478, 10142990, 10149900, 10160938, 10177320, 10183820, 10184328, 10568884, 10569402,
   10578612, 10584882, 10585786, 10592694, 10600756, 10608820, 10651066, 10651410, 10667284, 10667410,
   10668340, 10668804, 10676644, 10699960, 10700176, 10701696, 10702248, 10709668, 10716346, 10717500,
   10718008, 10732434, 10734384, 10740610, 10741122, 10741924, 11076792, 11100324, 11108664, 11116978,
   11133360, 11175226, 11191578, 11200788, 11200900, 11223480, 11225512, 11231616, 11585174, 11585426,
   11585846, 11617962, 11618876, 11618996, 11649596, 11649686, 11649716, 11649938, 11657276, 11658114,
   11683004, 11684742, 11685690, 11715734, 11750052, 11780526, 12092178, 12108086, 12116246, 12124728,
   12141226, 12149416, 12182682, 12184356, 12206396, 12206986, 12207164, 12209026, 12239156, 12239626,
   12240138, 12241666, 12247316, 12247428, 12271928, 12272266, 12272696, 12273960, 12279948, 12280456,
   12689970, 12691090, 12692020, 12692540, 12693378, 12705844, 12706434, 12717618, 12734012, 12734354,
   12750610, 12756498, 12758294, 12766268, 12772372, 12783160, 12790320, 12791464, 12799874, 12806784,
   12815420, 12816258, 12821658, 12823332, 12838040, 12838544, 12839444, 12839684, 13214268, 13214610,
   13214780, 13216642, 13241400, 13242114, 13280280, 13282580, 13283088, 13314816, 13315608, 13315720,
   13674134, 13683254, 13691444, 13700666, 13723324, 13724294, 13732406, 13780634, 13782572, 13782674,
   13797146, 13813274, 13814294, 13815314, 13822484, 13822724, 13848194, 13872654, 14197526, 14198294,
   14213140, 14222906, 14231066, 14248460, 14248580, 14262828, 14263058, 14263826, 14265090, 14279180,
   14279300, 14304280, 14306828, 14307080, 14322492, 14346114, 14353976, 14355210, 14362136, 14362248,
   14371340, 14371592, 14716722, 14738612, 14740374, 14756532, 14763698, 14771858, 14780082, 14830388,
   14830994, 14831156, 14863412, 14879544, 14894768, 14895920, 14896688, 14902424, 14902928, 14921136,
   15239986, 15248176, 15262868, 15263120, 15278776, 15280816, 15295104, 15311250, 15311416, 15311928,
   15313456, 15327380, 15327632, 15354624, 15355160, 15355280, 15369528, 15371026, 15378708, 15379216,
   15385880, 15386000, 15402906, 15427644]

def hit (O : List ℕ) (G : ℕ) : Bool := O.any fun o => Nat.beq (G &&& o) o

def peel (F : ℕ → Bool) (G : ℕ) : Bool :=
  match firstEdge G with
  | none => false
  | some e => CUTS.all (fun c => !(c.1.testBit e.1) || (c.1.testBit e.2 || F (G &&& c.2)))

def lamGt (t G : ℕ) : Bool :=
  match t with
  | 0 => hit OBS1 G
  | 1 => hit OBS2 G
  | 2 => hit OBS3 G
  | 3 => hit OBS4 G
  | _ => false

def Cov (cuts : List (Set (Fin 5))) (G : ℕ) : Prop :=
  ∀ i i' : Fin 5, G.testBit (5 * i.val + i'.val) = true → ∃ s ∈ cuts, i ∈ s ∧ i' ∉ s

theorem EDG_lt : ∀ e ∈ EDG, e.1 < 5 ∧ e.2 < 5 := by decide

theorem firstEdge_spec (G : ℕ) (e : ℕ × ℕ) (h : firstEdge G = some e) :
    e.1 < 5 ∧ e.2 < 5 ∧ G.testBit (5 * e.1 + e.2) = true := by
  unfold firstEdge at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  exact ⟨(EDG_lt e h2).1, (EDG_lt e h2).2, h1⟩

theorem CUTS_cov : ∀ c ∈ CUTS, ∀ j j' : Fin 5, c.2.testBit (5 * j.val + j'.val) = true →
    ¬ (c.1.testBit j.val = true ∧ c.1.testBit j'.val = false) := by decide +kernel

theorem CUTS_all : ∀ b0 b1 b2 b3 b4 : Bool, ∃ c ∈ CUTS, c.1.testBit 0 = b0 ∧ c.1.testBit 1 = b1 ∧
    c.1.testBit 2 = b2 ∧ c.1.testBit 3 = b3 ∧ c.1.testBit 4 = b4 := by decide +kernel

theorem cut_mask (s : Set (Fin 5)) :
    ∃ c ∈ CUTS, ∀ k : Fin 5, (c.1.testBit k.val = true ↔ k ∈ s) := by
  classical
  obtain ⟨c, hc, h0, h1, h2, h3, h4⟩ := CUTS_all (decide ((0 : Fin 5) ∈ s)) (decide ((1 : Fin 5) ∈ s))
    (decide ((2 : Fin 5) ∈ s)) (decide ((3 : Fin 5) ∈ s)) (decide ((4 : Fin 5) ∈ s))
  refine ⟨c, hc, ?_⟩
  intro k
  fin_cases k
  · show c.1.testBit 0 = true ↔ (0 : Fin 5) ∈ s
    rw [h0]; simp
  · show c.1.testBit 1 = true ↔ (1 : Fin 5) ∈ s
    rw [h1]; simp
  · show c.1.testBit 2 = true ↔ (2 : Fin 5) ∈ s
    rw [h2]; simp
  · show c.1.testBit 3 = true ↔ (3 : Fin 5) ∈ s
    rw [h3]; simp
  · show c.1.testBit 4 = true ↔ (4 : Fin 5) ∈ s
    rw [h4]; simp

def NoCov (t G : ℕ) : Prop := ∀ cuts : List (Set (Fin 5)), cuts.length ≤ t → ¬ Cov cuts G

theorem hit_sound (O : List ℕ) (t : ℕ) (hO : ∀ o ∈ O, NoCov t o) (G : ℕ) (h : hit O G = true) :
    NoCov t G := by
  unfold hit at h
  obtain ⟨o, ho, hb⟩ := List.any_eq_true.mp h
  have e : G &&& o = o := Nat.eq_of_beq_eq_true hb
  intro cuts hl hc
  refine hO o ho cuts hl ?_
  intro i i' hbit
  apply hc
  have h2 : (G &&& o).testBit (5 * i.val + i'.val) = true := by rw [e]; exact hbit
  rw [Nat.testBit_and] at h2
  exact (Bool.and_eq_true_iff.mp h2).1

theorem peel_sound (F : ℕ → Bool) (t : ℕ) (hF : ∀ G, F G = true → NoCov t G) (G : ℕ)
    (h : peel F G = true) : NoCov (t + 1) G := by
  intro cuts hl hc
  unfold peel at h
  cases hfe : firstEdge G with
  | none => rw [hfe] at h; simp at h
  | some e =>
    rw [hfe] at h
    simp only at h
    obtain ⟨e1, e2, hb⟩ := firstEdge_spec G e hfe
    obtain ⟨s, hs, hi, hi'⟩ := hc ⟨e.1, e1⟩ ⟨e.2, e2⟩ hb
    obtain ⟨c, hcC, hck⟩ := cut_mask s
    have hall := List.all_eq_true.mp h c hcC
    have t1 : c.1.testBit e.1 = true := (hck ⟨e.1, e1⟩).mpr hi
    have t2 : c.1.testBit e.2 = false := by
      cases hx : c.1.testBit e.2 with
      | false => rfl
      | true => exact absurd ((hck ⟨e.2, e2⟩).mp hx) hi'
    rw [t1, t2] at hall
    simp only [Bool.not_true, Bool.false_or] at hall
    classical
    refine hF (G &&& c.2) hall (cuts.erase s) ?_ ?_
    · rw [List.length_erase_of_mem hs]; omega
    · intro j j' hbit
      rw [Nat.testBit_and] at hbit
      have hb1 := (Bool.and_eq_true_iff.mp hbit).1
      have hb2 := (Bool.and_eq_true_iff.mp hbit).2
      obtain ⟨s', hs', hj, hj'⟩ := hc j j' hb1
      by_cases hss : s' = s
      · subst hss
        exfalso
        refine CUTS_cov c hcC j j' hb2 ⟨(hck j).mpr hj, ?_⟩
        cases hx : c.1.testBit j'.val with
        | false => rfl
        | true => exact absurd ((hck j').mp hx) hj'
      · exact ⟨s', (List.mem_erase_of_ne hss).mpr hs', hj, hj'⟩

theorem obs1_ok : ∀ o ∈ OBS1, ∃ i i' : Fin 5, o.testBit (5 * i.val + i'.val) = true := by
  decide +kernel

theorem S0 (G : ℕ) (h : hit OBS1 G = true) : NoCov 0 G := by
  refine hit_sound OBS1 0 ?_ G h
  intro o ho cuts hl hc
  obtain ⟨i, i', hb⟩ := obs1_ok o ho
  obtain ⟨s, hs, _, _⟩ := hc i i' hb
  have h0 : cuts = [] := List.length_eq_zero_iff.mp (by omega)
  rw [h0] at hs
  simp at hs

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem obs2_ok : OBS2.all (peel (hit OBS1)) = true := by decide +kernel

theorem S1 (G : ℕ) (h : hit OBS2 G = true) : NoCov 1 G :=
  hit_sound OBS2 1 (fun o ho => peel_sound _ 0 S0 o (List.all_eq_true.mp obs2_ok o ho)) G h

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem obs3_ok : OBS3.all (peel (hit OBS2)) = true := by decide +kernel

theorem S2 (G : ℕ) (h : hit OBS3 G = true) : NoCov 2 G :=
  hit_sound OBS3 2 (fun o ho => peel_sound _ 1 S1 o (List.all_eq_true.mp obs3_ok o ho)) G h

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem obs4_ok : OBS4.all (peel (hit OBS3)) = true := by decide +kernel

theorem S3 (G : ℕ) (h : hit OBS4 G = true) : NoCov 3 G :=
  hit_sound OBS4 3 (fun o ho => peel_sound _ 2 S2 o (List.all_eq_true.mp obs4_ok o ho)) G h

theorem lamGt_sound : ∀ (t G : ℕ), lamGt t G = true →
    ∀ cuts : List (Set (Fin 5)), cuts.length ≤ t → ¬ Cov cuts G := by
  intro t G h
  match t, h with
  | 0, h => exact S0 G h
  | 1, h => exact S1 G h
  | 2, h => exact S2 G h
  | 3, h => exact S3 G h
  | _ + 4, h => simp [lamGt] at h

def bump (a G : ℕ) : ℕ :=
  match lamGt a G with
  | true => a + 1
  | false => a

def fN {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

theorem fN_eq {α : Type} (w : ℕ) (k : ℕ → α) : fN w k = k w := by cases w <;> rfl

def Sat (P Q p q : ℕ) : Prop :=
  ∃ (n : ℕ) (z : Set Cell), Fm n z p q ∧
    (∀ c : Cell, P.testBit (5 * c.1.val + c.2.val) = true → c ∈ z) ∧
    (∀ c : Cell, Q.testBit (5 * c.1.val + c.2.val) = true → c ∉ z)

theorem Sat_dual {P Q p q : ℕ} (h : Sat P Q p q) : Sat Q P p q := by
  obtain ⟨n, z, hF, hP, hQ⟩ := h
  exact ⟨n, zᶜ, Fm_compl n z p q hF, fun c hc => hQ c hc, fun c hc hn => hn (hP c hc)⟩

def rowHas (M i : ℕ) : Bool := VERT.any fun j => M.testBit (5 * i + j)

def colHas (M j : ℕ) : Bool := VERT.any fun i => M.testBit (5 * i + j)

def rowfit (P Q : ℕ) : Bool := VERT.all fun i => !(rowHas P i && rowHas Q i)

def colfit (P Q : ℕ) : Bool := VERT.all fun j => !(colHas P j && colHas Q j)

theorem VERT_lt : ∀ i ∈ VERT, i < 5 := by decide

theorem rowfit_of (P Q : ℕ) (a : Set (Fin 5))
    (hP : ∀ c : Cell, P.testBit (5 * c.1.val + c.2.val) = true → c ∈ rowS a)
    (hQ : ∀ c : Cell, Q.testBit (5 * c.1.val + c.2.val) = true → c ∉ rowS a) : rowfit P Q = true := by
  unfold rowfit
  rw [List.all_eq_true]
  intro i hi
  have hi5 := VERT_lt i hi
  cases h1 : rowHas P i with
  | false => rfl
  | true =>
    cases h2 : rowHas Q i with
    | false => rfl
    | true =>
      exfalso
      unfold rowHas at h1 h2
      obtain ⟨j, hj, hbj⟩ := List.any_eq_true.mp h1
      obtain ⟨j', hj', hbj'⟩ := List.any_eq_true.mp h2
      have m1 := hP (⟨i, hi5⟩, ⟨j, VERT_lt j hj⟩) hbj
      have m2 := hQ (⟨i, hi5⟩, ⟨j', VERT_lt j' hj'⟩) hbj'
      exact m2 m1

theorem colfit_of (P Q : ℕ) (a : Set (Fin 5))
    (hP : ∀ c : Cell, P.testBit (5 * c.1.val + c.2.val) = true → c ∈ colS a)
    (hQ : ∀ c : Cell, Q.testBit (5 * c.1.val + c.2.val) = true → c ∉ colS a) : colfit P Q = true := by
  unfold colfit
  rw [List.all_eq_true]
  intro j hj
  have hj5 := VERT_lt j hj
  cases h1 : colHas P j with
  | false => rfl
  | true =>
    cases h2 : colHas Q j with
    | false => rfl
    | true =>
      exfalso
      unfold colHas at h1 h2
      obtain ⟨i, hi, hbi⟩ := List.any_eq_true.mp h1
      obtain ⟨i', hi', hbi'⟩ := List.any_eq_true.mp h2
      have m1 := hP (⟨i, VERT_lt i hi⟩, ⟨j, hj5⟩) hbi
      have m2 := hQ (⟨i', VERT_lt i' hi'⟩, ⟨j, hj5⟩) hbi'
      exact m2 m1

def eR (P i' j : ℕ) : ℕ :=
  VERT.foldl (fun acc i => bif P.testBit (5 * i + j) then acc ||| (1 <<< (5 * i + i')) else acc) 0

def eC (P i' j : ℕ) : ℕ :=
  VERT.foldl (fun acc j2 => bif P.testBit (5 * i' + j2) then acc ||| (1 <<< (5 * j2 + j)) else acc) 0

theorem one_shl_bit (k n : ℕ) (h : (1 <<< k).testBit n = true) : k = n := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
  simpa using h

theorem fold_bit (c : ℕ → Bool) (g : ℕ → ℕ) : ∀ (xs : List ℕ) (a n : ℕ),
    (xs.foldl (fun acc x => bif c x then acc ||| (1 <<< g x) else acc) a).testBit n = true →
    a.testBit n = true ∨ ∃ x ∈ xs, c x = true ∧ g x = n := by
  intro xs
  induction xs with
  | nil => intro a n h; exact Or.inl h
  | cons x xs ih =>
    intro a n h
    rw [List.foldl_cons] at h
    rcases ih _ _ h with h1 | ⟨y, hy, hc, hg⟩
    · cases hcx : c x with
      | false =>
        rw [hcx] at h1
        exact Or.inl h1
      | true =>
        rw [hcx] at h1
        simp only [Bool.cond_true] at h1
        rw [Nat.testBit_or] at h1
        rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨x, List.mem_cons_self, hcx, one_shl_bit _ _ h2⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hc, hg⟩

def CELLS : List (ℕ × ℕ) :=
  [(4, 4), (4, 3), (4, 2), (4, 1), (4, 0), (3, 4), (3, 3), (3, 2), (3, 1), (3, 0),
   (2, 4), (2, 3), (2, 2), (2, 1), (2, 0), (1, 4), (1, 3), (1, 2), (1, 1), (1, 0),
   (0, 4), (0, 3), (0, 2), (0, 1), (0, 0)]

theorem CELLS_lt : ∀ c ∈ CELLS, c.1 < 5 ∧ c.2 < 5 := by decide

def mkL (P Q : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → Bool) → Bool
  | [], acc, k => k acc
  | c :: rest, acc, k =>
    bif Q.testBit (5 * c.1 + c.2) then
      fN (eR P c.1 c.2) fun r => fN (eC P c.1 c.2) fun cc => fN (1 <<< (5 * c.1 + c.2)) fun b =>
        mkL P Q rest ((b, r, cc) :: acc) k
    else mkL P Q rest acc k

def Valid (P Q : ℕ) (e : ℕ × ℕ × ℕ) : Prop :=
  ∃ i j : ℕ, ∃ (hi : i < 5) (hj : j < 5), Q.testBit (5 * i + j) = true ∧ e.1 = 1 <<< (5 * i + j) ∧
    e.2.1 = eR P i j ∧ e.2.2 = eC P i j

theorem mkL_spec (P Q : ℕ) : ∀ (cells : List (ℕ × ℕ)) (acc : List (ℕ × ℕ × ℕ))
    (k : List (ℕ × ℕ × ℕ) → Bool), (∀ c ∈ cells, c.1 < 5 ∧ c.2 < 5) → (∀ e ∈ acc, Valid P Q e) →
    mkL P Q cells acc k = true → ∃ L, (∀ e ∈ L, Valid P Q e) ∧ k L = true := by
  intro cells
  induction cells with
  | nil => intro acc k _ hacc h; exact ⟨acc, hacc, h⟩
  | cons c rest ih =>
    intro acc k hc hacc h
    rw [mkL] at h
    have hrest : ∀ c' ∈ rest, c'.1 < 5 ∧ c'.2 < 5 := fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')
    cases hb : Q.testBit (5 * c.1 + c.2) with
    | false =>
      rw [hb] at h
      exact ih acc k hrest hacc h
    | true =>
      rw [hb] at h
      simp only [Bool.cond_true, fN_eq] at h
      refine ih _ k hrest ?_ h
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨c.1, c.2, (hc c List.mem_cons_self).1, (hc c List.mem_cons_self).2, hb, rfl, rfl, rfl⟩
      · exact hacc e he

def ovr (p q a1 c1 a2 c2 : ℕ) : Bool := Nat.blt p (a1 + a2) || Nat.blt q (c1 + c2)

def fin (rf : ℕ → ℕ → ℕ → ℕ → Bool) (P Q1 Q2 p q a1 c1 a2 c2 : ℕ) : Bool :=
  (List.range (p + 1 - (a1 + a2))).all fun dp => (List.range (q + 1 - (c1 + c2))).all fun dq =>
    Nat.beq (a1 + dp + (c1 + dq)) 0 || (Nat.beq (p - (a1 + dp) + (q - (c1 + dq))) 0 ||
      (rf P Q1 (a1 + dp) (c1 + dq) || rf P Q2 (p - (a1 + dp)) (q - (c1 + dq))))

def spl (rf : ℕ → ℕ → ℕ → ℕ → Bool) (P p q : ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], Q1, _, _, a1, c1, Q2, _, _, a2, c2 => fin rf P Q1 Q2 p q a1 c1 a2 c2
  | e :: rest, Q1, R1, C1, a1, c1, Q2, R2, C2, a2, c2 =>
    (fN (R1 ||| e.2.1) fun R1' => fN (C1 ||| e.2.2) fun C1' => fN (bump a1 R1') fun a1' =>
      fN (bump c1 C1') fun c1' =>
        ovr p q a1' c1' a2 c2 || fN (Q1 ||| e.1) fun Q1' =>
          spl rf P p q rest Q1' R1' C1' a1' c1' Q2 R2 C2 a2 c2) &&
    (fN (R2 ||| e.2.1) fun R2' => fN (C2 ||| e.2.2) fun C2' => fN (bump a2 R2') fun a2' =>
      fN (bump c2 C2') fun c2' =>
        ovr p q a2' c2' a1 c1 || fN (Q2 ||| e.1) fun Q2' =>
          spl rf P p q rest Q2' R2' C2' a2' c2' Q1 R1 C1 a1 c1)

def spl0 (rf : ℕ → ℕ → ℕ → ℕ → Bool) (P p q : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => fin rf P 0 0 p q 0 0 0 0
  | e :: rest =>
    fN (0 ||| e.2.1) fun R1' => fN (0 ||| e.2.2) fun C1' => fN (bump 0 R1') fun a1' =>
      fN (bump 0 C1') fun c1' =>
        ovr p q a1' c1' 0 0 || fN (0 ||| e.1) fun Q1' =>
          spl rf P p q rest Q1' R1' C1' a1' c1' 0 0 0 0 0

def refute : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, P, Q, p, q =>
    bif Nat.beq p 0 then (Nat.beq q 0 || !colfit P Q)
    else bif Nat.beq q 0 then !rowfit P Q
    else (!rowfit P Q && !colfit P Q) &&
      (mkL P Q CELLS [] (fun L => spl0 (fun P' Q' p' q' => refute f P' Q' p' q') P p q L) &&
       mkL Q P CELLS [] (fun L => spl0 (fun Q' P' p' q' => refute f P' Q' p' q') Q p q L))

def Inv (x : Set Cell) (Q1 R1 C1 a1 c1 : ℕ) : Prop :=
  (∀ c : Cell, Q1.testBit (5 * c.1.val + c.2.val) = true → c ∉ x) ∧
  (∀ i i' : Fin 5, R1.testBit (5 * i.val + i'.val) = true → ∃ j : Fin 5, (i, j) ∈ x ∧ (i', j) ∉ x) ∧
  (∀ j j' : Fin 5, C1.testBit (5 * j.val + j'.val) = true → ∃ i : Fin 5, (i, j) ∈ x ∧ (i, j') ∉ x) ∧
  (∀ rc cc : List (Set (Fin 5)), Cut rc cc x → a1 ≤ rc.length ∧ c1 ≤ cc.length)

theorem Inv_zero (x : Set Cell) : Inv x 0 0 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c h; simp at h
  · intro i i' h; simp at h
  · intro j j' h; simp at h
  · intro rc cc _; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem cut_rows {rc cc : List (Set (Fin 5))} {x : Set Cell} (h : Cut rc cc x) (R : ℕ)
    (hR : ∀ i i' : Fin 5, R.testBit (5 * i.val + i'.val) = true →
      ∃ j : Fin 5, (i, j) ∈ x ∧ (i', j) ∉ x) : Cov rc R := by
  intro i i' hb
  obtain ⟨j, h1, h2⟩ := hR i i' hb
  rcases h (i, j) (i', j) h1 h2 with ⟨s, hs, ha, hb'⟩ | ⟨s, hs, ha, hb'⟩
  · exact ⟨s, hs, ha, hb'⟩
  · exact absurd ha hb'

theorem cut_cols {rc cc : List (Set (Fin 5))} {x : Set Cell} (h : Cut rc cc x) (C : ℕ)
    (hC : ∀ j j' : Fin 5, C.testBit (5 * j.val + j'.val) = true →
      ∃ i : Fin 5, (i, j) ∈ x ∧ (i, j') ∉ x) : Cov cc C := by
  intro j j' hb
  obtain ⟨i, h1, h2⟩ := hC j j' hb
  rcases h (i, j) (i, j') h1 h2 with ⟨s, hs, ha, hb'⟩ | ⟨s, hs, ha, hb'⟩
  · exact absurd ha hb'
  · exact ⟨s, hs, ha, hb'⟩

theorem bump_le (a G : ℕ) (cuts : List (Set (Fin 5))) (hc : Cov cuts G) (ha : a ≤ cuts.length) :
    bump a G ≤ cuts.length := by
  unfold bump
  cases h : lamGt a G with
  | false => exact ha
  | true =>
    show a + 1 ≤ cuts.length
    by_contra hlt
    exact lamGt_sound a G h cuts (by omega) hc

theorem Inv_add (P : ℕ) (x : Set Cell)
    (hPx : ∀ c : Cell, P.testBit (5 * c.1.val + c.2.val) = true → c ∈ x)
    (i j : ℕ) (hi : i < 5) (hj : j < 5) (hx : ((⟨i, hi⟩, ⟨j, hj⟩) : Cell) ∉ x)
    (Q1 R1 C1 a1 c1 : ℕ) (hI : Inv x Q1 R1 C1 a1 c1) :
    Inv x (Q1 ||| 1 <<< (5 * i + j)) (R1 ||| eR P i j) (C1 ||| eC P i j)
      (bump a1 (R1 ||| eR P i j)) (bump c1 (C1 ||| eC P i j)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  have hR : ∀ k k' : Fin 5, (R1 ||| eR P i j).testBit (5 * k.val + k'.val) = true →
      ∃ j' : Fin 5, (k, j') ∈ x ∧ (k', j') ∉ x := by
    intro k k' hb
    rw [Nat.testBit_or] at hb
    rcases Bool.or_eq_true_iff.mp hb with hb | hb
    · exact h2 k k' hb
    · unfold eR at hb
      rcases fold_bit (fun i0 => P.testBit (5 * i0 + j)) (fun i0 => 5 * i0 + i) VERT 0 _ hb with
        h0 | ⟨y, hy, hc, hg⟩
      · simp at h0
      · have hy5 := VERT_lt y hy
        have hk := k.isLt
        have hk' := k'.isLt
        have e1 : y = k.val := by omega
        have e2 : i = k'.val := by omega
        refine ⟨⟨j, hj⟩, ?_, ?_⟩
        · have := hPx (k, ⟨j, hj⟩) (by rw [← e1]; exact hc)
          exact this
        · have e3 : k' = ⟨i, hi⟩ := Fin.ext e2.symm
          rw [e3]; exact hx
  have hC : ∀ k k' : Fin 5, (C1 ||| eC P i j).testBit (5 * k.val + k'.val) = true →
      ∃ i' : Fin 5, (i', k) ∈ x ∧ (i', k') ∉ x := by
    intro k k' hb
    rw [Nat.testBit_or] at hb
    rcases Bool.or_eq_true_iff.mp hb with hb | hb
    · exact h3 k k' hb
    · unfold eC at hb
      rcases fold_bit (fun j2 => P.testBit (5 * i + j2)) (fun j2 => 5 * j2 + j) VERT 0 _ hb with
        h0 | ⟨y, hy, hc, hg⟩
      · simp at h0
      · have hy5 := VERT_lt y hy
        have hk := k.isLt
        have hk' := k'.isLt
        have e1 : y = k.val := by omega
        have e2 : j = k'.val := by omega
        refine ⟨⟨i, hi⟩, ?_, ?_⟩
        · have := hPx (⟨i, hi⟩, k) (by rw [← e1]; exact hc)
          exact this
        · have e3 : k' = ⟨j, hj⟩ := Fin.ext e2.symm
          rw [e3]; exact hx
  refine ⟨?_, hR, hC, ?_⟩
  · intro c hb
    rw [Nat.testBit_or] at hb
    rcases Bool.or_eq_true_iff.mp hb with hb | hb
    · exact h1 c hb
    · have e := one_shl_bit _ _ hb
      have hc1 := c.1.isLt
      have hc2 := c.2.isLt
      have e1 : c.1 = ⟨i, hi⟩ := Fin.ext (by show c.1.val = i; omega)
      have e2 : c.2 = ⟨j, hj⟩ := Fin.ext (by show c.2.val = j; omega)
      have e3 : c = (⟨i, hi⟩, ⟨j, hj⟩) := Prod.ext e1 e2
      rw [e3]; exact hx
  · intro rc cc hcut
    obtain ⟨ha, hc⟩ := h4 rc cc hcut
    exact ⟨bump_le _ _ rc (cut_rows hcut _ hR) ha, bump_le _ _ cc (cut_cols hcut _ hC) hc⟩

theorem Inv_le {n : ℕ} {x : Set Cell} {p1 q1 Q1 R1 C1 a1 c1 : ℕ} (hF : Fm n x p1 q1)
    (hI : Inv x Q1 R1 C1 a1 c1) : a1 ≤ p1 ∧ c1 ≤ q1 := by
  obtain ⟨rc, cc, hr, hc, hcut⟩ := Fm_cuts n x p1 q1 hF
  have := hI.2.2.2 rc cc hcut
  omega

theorem ovr_false {p q a1 c1 a2 c2 p1 q1 p2 q2 : ℕ} (hp : p1 + p2 = p) (hq : q1 + q2 = q)
    (h1 : a1 ≤ p1 ∧ c1 ≤ q1) (h2 : a2 ≤ p2 ∧ c2 ≤ q2) (h : ovr p q a1 c1 a2 c2 = true) : False := by
  unfold ovr at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have := Nat.blt_eq.mp h
    omega
  · have := Nat.blt_eq.mp h
    omega

theorem fin_sound (rf : ℕ → ℕ → ℕ → ℕ → Bool) (P p q n : ℕ)
    (hrf : ∀ Q' p' q', rf P Q' p' q' = true → ¬ Sat P Q' p' q')
    (x y : Set Cell) (p1 q1 p2 q2 : ℕ) (hx : Fm n x p1 q1) (hy : Fm n y p2 q2)
    (hp : p1 + p2 = p) (hq : q1 + q2 = q)
    (hPx : ∀ c : Cell, P.testBit (5 * c.1.val + c.2.val) = true → c ∈ x)
    (hPy : ∀ c : Cell, P.testBit (5 * c.1.val + c.2.val) = true → c ∈ y)
    (Q1 R1 C1 a1 c1 Q2 R2 C2 a2 c2 : ℕ) (h1 : Inv x Q1 R1 C1 a1 c1) (h2 : Inv y Q2 R2 C2 a2 c2)
    (h : fin rf P Q1 Q2 p q a1 c1 a2 c2 = true) : False := by
  have l1 := Inv_le hx h1
  have l2 := Inv_le hy h2
  unfold fin at h
  have hA := List.all_eq_true.mp h (p1 - a1) (List.mem_range.mpr (by omega))
  have hB := List.all_eq_true.mp hA (q1 - c1) (List.mem_range.mpr (by omega))
  have e1 : a1 + (p1 - a1) = p1 := by omega
  have e2 : c1 + (q1 - c1) = q1 := by omega
  have e3 : p - p1 = p2 := by omega
  have e4 : q - q1 = q2 := by omega
  rw [e1, e2, e3, e4] at hB
  have px := Fm_pos n x p1 q1 hx
  have py := Fm_pos n y p2 q2 hy
  rcases Bool.or_eq_true_iff.mp hB with hB | hB
  · have := Nat.eq_of_beq_eq_true hB
    omega
  rcases Bool.or_eq_true_iff.mp hB with hB | hB
  · have := Nat.eq_of_beq_eq_true hB
    omega
  rcases Bool.or_eq_true_iff.mp hB with hB | hB
  · exact hrf Q1 p1 q1 hB ⟨n, x, hx, hPx, h1.1⟩
  · exact hrf Q2 p2 q2 hB ⟨n, y, hy, hPy, h2.1⟩

theorem spl_sound (rf : ℕ → ℕ → ℕ → ℕ → Bool) (P Q p q n : ℕ)
    (hrf : ∀ Q' p' q', rf P Q' p' q' = true → ¬ Sat P Q' p' q') :
    ∀ (L : List (ℕ × ℕ × ℕ)), (∀ e ∈ L, Valid P Q e) →
    ∀ (x y : Set Cell) (p1 q1 p2 q2 : ℕ), Fm n x p1 q1 → Fm n y p2 q2 → p1 + p2 = p → q1 + q2 = q →
      (∀ c : Cell, P.testBit (5 * c.1.val + c.2.val) = true → c ∈ x) →
      (∀ c : Cell, P.testBit (5 * c.1.val + c.2.val) = true → c ∈ y) →
      (∀ c : Cell, Q.testBit (5 * c.1.val + c.2.val) = true → c ∉ x ∨ c ∉ y) →
    ∀ (Q1 R1 C1 a1 c1 Q2 R2 C2 a2 c2 : ℕ), Inv x Q1 R1 C1 a1 c1 → Inv y Q2 R2 C2 a2 c2 →
      spl rf P p q L Q1 R1 C1 a1 c1 Q2 R2 C2 a2 c2 = true → False := by
  intro L
  induction L with
  | nil =>
    intro _ x y p1 q1 p2 q2 hx hy hp hq hPx hPy _ Q1 R1 C1 a1 c1 Q2 R2 C2 a2 c2 h1 h2 h
    rw [spl] at h
    exact fin_sound rf P p q n hrf x y p1 q1 p2 q2 hx hy hp hq hPx hPy _ _ _ _ _ _ _ _ _ _ h1 h2 h
  | cons e rest ih =>
    intro hL x y p1 q1 p2 q2 hx hy hp hq hPx hPy hQ Q1 R1 C1 a1 c1 Q2 R2 C2 a2 c2 h1 h2 h
    have hrest : ∀ e' ∈ rest, Valid P Q e' := fun e' he' => hL e' (List.mem_cons_of_mem _ he')
    obtain ⟨i, j, hi, hj, hQb, hb, hr, hc⟩ := hL e List.mem_cons_self
    rw [spl] at h
    simp only [fN_eq] at h
    rw [hb, hr, hc] at h
    have hA := (Bool.and_eq_true_iff.mp h).1
    have hB := (Bool.and_eq_true_iff.mp h).2
    rcases hQ (⟨i, hi⟩, ⟨j, hj⟩) hQb with hcx | hcy
    · have h1' := Inv_add P x hPx i j hi hj hcx Q1 R1 C1 a1 c1 h1
      rcases Bool.or_eq_true_iff.mp hA with hA | hA
      · exact ovr_false hp hq (Inv_le hx h1') (Inv_le hy h2) hA
      · exact ih hrest x y p1 q1 p2 q2 hx hy hp hq hPx hPy hQ _ _ _ _ _ _ _ _ _ _ h1' h2 hA
    · have h2' := Inv_add P y hPy i j hi hj hcy Q2 R2 C2 a2 c2 h2
      rcases Bool.or_eq_true_iff.mp hB with hB | hB
      · exact ovr_false (by omega) (by omega) (Inv_le hy h2') (Inv_le hx h1) hB
      · exact ih hrest y x p2 q2 p1 q1 hy hx (by omega) (by omega) hPy hPx
          (fun c hc' => (hQ c hc').symm) _ _ _ _ _ _ _ _ _ _ h2' h1 hB

theorem spl0_sound (rf : ℕ → ℕ → ℕ → ℕ → Bool) (P Q p q n : ℕ)
    (hrf : ∀ Q' p' q', rf P Q' p' q' = true → ¬ Sat P Q' p' q')
    (L : List (ℕ × ℕ × ℕ)) (hL : ∀ e ∈ L, Valid P Q e)
    (x y : Set Cell) (p1 q1 p2 q2 : ℕ) (hx : Fm n x p1 q1) (hy : Fm n y p2 q2)
    (hp : p1 + p2 = p) (hq : q1 + q2 = q)
    (hPx : ∀ c : Cell, P.testBit (5 * c.1.val + c.2.val) = true → c ∈ x)
    (hPy : ∀ c : Cell, P.testBit (5 * c.1.val + c.2.val) = true → c ∈ y)
    (hQ : ∀ c : Cell, Q.testBit (5 * c.1.val + c.2.val) = true → c ∉ x ∨ c ∉ y)
    (h : spl0 rf P p q L = true) : False := by
  cases L with
  | nil =>
    rw [spl0] at h
    exact fin_sound rf P p q n hrf x y p1 q1 p2 q2 hx hy hp hq hPx hPy _ _ _ _ _ _ _ _ _ _
      (Inv_zero x) (Inv_zero y) h
  | cons e rest =>
    have hrest : ∀ e' ∈ rest, Valid P Q e' := fun e' he' => hL e' (List.mem_cons_of_mem _ he')
    obtain ⟨i, j, hi, hj, hQb, hb, hr, hc⟩ := hL e List.mem_cons_self
    rw [spl0] at h
    simp only [fN_eq] at h
    rw [hb, hr, hc] at h
    rcases hQ (⟨i, hi⟩, ⟨j, hj⟩) hQb with hcx | hcy
    · have h1' := Inv_add P x hPx i j hi hj hcx 0 0 0 0 0 (Inv_zero x)
      rcases Bool.or_eq_true_iff.mp h with hA | hA
      · exact ovr_false hp hq (Inv_le hx h1') (Inv_le hy (Inv_zero y)) hA
      · exact spl_sound rf P Q p q n hrf rest hrest x y p1 q1 p2 q2 hx hy hp hq hPx hPy hQ
          _ _ _ _ _ _ _ _ _ _ h1' (Inv_zero y) hA
    · have h2' := Inv_add P y hPy i j hi hj hcy 0 0 0 0 0 (Inv_zero y)
      rcases Bool.or_eq_true_iff.mp h with hA | hA
      · exact ovr_false (by omega) (by omega) (Inv_le hy h2') (Inv_le hx (Inv_zero x)) hA
      · exact spl_sound rf P Q p q n hrf rest hrest y x p2 q2 p1 q1 hy hx (by omega) (by omega)
          hPy hPx (fun c hc' => (hQ c hc').symm) _ _ _ _ _ _ _ _ _ _ h2' (Inv_zero x) hA

theorem refute_sound : ∀ (f P Q p q : ℕ), refute f P Q p q = true → ¬ Sat P Q p q := by
  intro f
  induction f with
  | zero => intro P Q p q h; simp [refute] at h
  | succ f ih =>
    intro P Q p q h hS
    rw [refute] at h
    obtain ⟨n, z, hF, hP, hQ⟩ := hS
    by_cases hp0 : p = 0
    · subst hp0
      simp only [Nat.beq_refl, Bool.cond_true] at h
      obtain ⟨b, rfl⟩ := Fm_col n z q hF
      rw [colfit_of P Q b hP hQ] at h
      simp only [Bool.not_true, Bool.or_false] at h
      have hq0 : q = 0 := Nat.eq_of_beq_eq_true h
      subst hq0
      have := Fm_pos _ _ _ _ hF
      omega
    · have hpb : Nat.beq p 0 = false := by
        cases hx : Nat.beq p 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hx) hp0
      rw [hpb] at h
      simp only [Bool.cond_false] at h
      by_cases hq0 : q = 0
      · subst hq0
        simp only [Nat.beq_refl, Bool.cond_true] at h
        obtain ⟨a, rfl⟩ := Fm_row n z p hF
        rw [rowfit_of P Q a hP hQ] at h
        simp at h
      · have hqb : Nat.beq q 0 = false := by
          cases hx : Nat.beq q 0 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true hx) hq0
        rw [hqb] at h
        simp only [Bool.cond_false] at h
        have hAB := (Bool.and_eq_true_iff.mp h).2
        have hA := (Bool.and_eq_true_iff.mp hAB).1
        have hB := (Bool.and_eq_true_iff.mp hAB).2
        cases n with
        | zero => simp only [Fm] at hF
        | succ n =>
          rw [Fm] at hF
          rcases hF with ⟨_, _, hq'⟩ | ⟨_, hp', _⟩ | ⟨x, y, b, p1, q1, p2, q2, hpp, hqq, hz, hx, hy⟩
          · exact hq0 hq'
          · exact hp0 hp'
          · cases b with
            | true =>
              have hz' : z = x ∩ y := by simpa using hz
              subst hz'
              obtain ⟨L, hL, hk⟩ := mkL_spec P Q CELLS [] _ CELLS_lt (by simp) hA
              exact spl0_sound (fun P' Q' p' q' => refute f P' Q' p' q') P Q p q n
                (fun Q' p' q' hr => ih P Q' p' q' hr) L hL x y p1 q1 p2 q2 hx hy hpp.symm hqq.symm
                (fun c hc => (hP c hc).1) (fun c hc => (hP c hc).2)
                (fun c hc => by
                  by_cases hcx : c ∈ x
                  · exact Or.inr (fun hcy => hQ c hc ⟨hcx, hcy⟩)
                  · exact Or.inl hcx) hk
            | false =>
              have hz' : z = x ∪ y := by simpa using hz
              subst hz'
              obtain ⟨L, hL, hk⟩ := mkL_spec Q P CELLS [] _ CELLS_lt (by simp) hB
              exact spl0_sound (fun Q' P' p' q' => refute f P' Q' p' q') Q P p q n
                (fun P' p' q' hr hS' => ih P' Q p' q' hr (Sat_dual hS')) L hL xᶜ yᶜ p1 q1 p2 q2
                (Fm_compl n x p1 q1 hx) (Fm_compl n y p2 q2 hy) hpp.symm hqq.symm
                (fun c hc hcx => hQ c hc (Or.inl hcx)) (fun c hc hcy => hQ c hc (Or.inr hcy))
                (fun c hc => by
                  rcases hP c hc with hcx | hcy
                  · exact Or.inl (fun hn => hn hcx)
                  · exact Or.inr (fun hn => hn hcy)) hk

def T0 : ℕ := 22456513

def Q0 : ℕ := 11097918

def GR0 : ℕ := 16510886

def GC0 : ℕ := 11268030

def TS : Set Cell := {p | Nat.testBit 22456513 (5 * p.1.val + p.2.val) = true}

theorem q0_ok : ∀ c : Cell, Q0.testBit (5 * c.1.val + c.2.val) = true →
    Nat.testBit 22456513 (5 * c.1.val + c.2.val) = false := by decide

theorem gr_ok : ∀ i i' : Fin 5, GR0.testBit (5 * i.val + i'.val) = true →
    ∃ j : Fin 5, Nat.testBit 22456513 (5 * i.val + j.val) = true ∧
      Nat.testBit 22456513 (5 * i'.val + j.val) = false := by decide

theorem gc_ok : ∀ j j' : Fin 5, GC0.testBit (5 * j.val + j'.val) = true →
    ∃ i : Fin 5, Nat.testBit 22456513 (5 * i.val + j.val) = true ∧
      Nat.testBit 22456513 (5 * i.val + j'.val) = false := by decide

theorem gr_lam : lamGt 3 GR0 = true := by decide +kernel

theorem gc_lam : lamGt 3 GC0 = true := by decide +kernel

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem run : refute 9 T0 Q0 4 4 = true := by decide +kernel

theorem rootLB (rc cc : List (Set (Fin 5))) (h : Cut rc cc TS) :
    4 ≤ rc.length ∧ 4 ≤ cc.length := by
  constructor
  · by_contra hlt
    refine lamGt_sound 3 GR0 gr_lam rc (by omega) ?_
    intro i i' hb
    obtain ⟨j, h1, h0⟩ := gr_ok i i' hb
    have hv : ((i', j) : Cell) ∉ TS := by
      intro hv'
      have hv'' : Nat.testBit 22456513 (5 * i'.val + j.val) = true := hv'
      rw [h0] at hv''
      exact Bool.false_ne_true hv''
    rcases h (i, j) (i', j) h1 hv with ⟨s, hs, ha, hb'⟩ | ⟨s, hs, ha, hb'⟩
    · exact ⟨s, hs, ha, hb'⟩
    · exact absurd ha hb'
  · by_contra hlt
    refine lamGt_sound 3 GC0 gc_lam cc (by omega) ?_
    intro j j' hb
    obtain ⟨i, h1, h0⟩ := gc_ok j j' hb
    have hv : ((i, j') : Cell) ∉ TS := by
      intro hv'
      have hv'' : Nat.testBit 22456513 (5 * i.val + j'.val) = true := hv'
      rw [h0] at hv''
      exact Bool.false_ne_true hv''
    rcases h (i, j) (i, j') h1 hv with ⟨s, hs, ha, hb'⟩ | ⟨s, hs, ha, hb'⟩
    · exact absurd ha hb'
    · exact ⟨s, hs, ha, hb'⟩

theorem main : ¬ (∃ gs : List Gate, gs.length ≤ 7 ∧ TS ∈ gs.foldl step Base) := by
  rintro ⟨gs, hlen, hT⟩
  rcases dich Base gs [TS] (by simpa using hT) with ⟨D, hD, hDl, hsep⟩ | ⟨f, hf, hsum⟩
  · obtain ⟨R, Cc, hRC, hty⟩ := split D hD
    have hcut : Cut R Cc TS := by
      intro u v hu hv
      obtain ⟨d, hd, hdu, hdv⟩ := hsep u v ⟨TS, by simp, hu, hv⟩
      rcases hty d hd with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact Or.inl ⟨a, ha, hdu, hdv⟩
      · exact Or.inr ⟨b, hb, hdu, hdv⟩
    have hlb := rootLB R Cc hcut
    simp only [List.length_cons, List.length_nil] at hDl
    omega
  · obtain ⟨n, hn⟩ := hf TS (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at hsum
    obtain ⟨p, q, hpq, hFm⟩ := Fl_Fm n TS _ hn
    obtain ⟨rc, cc, hrc, hcc, hcut⟩ := Fm_cuts n TS p q hFm
    have hlb := rootLB rc cc hcut
    have hp : p = 4 := by omega
    have hq : q = 4 := by omega
    subst hp; subst hq
    refine refute_sound 9 T0 Q0 4 4 run ⟨n, TS, hFm, fun c hc => hc, fun c hc hin => ?_⟩
    have h0 := q0_ok c hc
    have h1 : Nat.testBit 22456513 (5 * c.1.val + c.2.val) = true := hin
    rw [h0] at h1
    exact Bool.false_ne_true h1

end PEqualNP.Outside.L_meta_61507

theorem PEqualNP.Outside.L_meta_61507 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 22456513 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) :=
  PEqualNP.Outside.L_meta_61507.main
