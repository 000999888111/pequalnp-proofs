import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61297_aux.Cube5

private abbrev Code := Finset (Fin 3)

def Zigzag {α : Type*} (R : α → α → Prop) (p : Fin 5 → α) : Prop :=
  (R (p 0) (p 1) ∧ R (p 2) (p 1) ∧ R (p 2) (p 3) ∧ R (p 4) (p 3)) ∨
  (R (p 1) (p 0) ∧ R (p 1) (p 2) ∧ R (p 3) (p 2) ∧ R (p 3) (p 4))

def CubeShape (R : Fin 5 → Fin 5 → Prop) : Prop :=
  (∃ i j, i ≠ j ∧ R i j ∧ R j i) ∨
  (∃ i, ∀ j, R i j) ∨ (∃ i, ∀ j, R j i) ∨
  (∃ p : Fin 5 → Fin 5, (∀ i j, i ≠ j → p i ≠ p j) ∧ Zigzag R p)

private def cycle (i : Fin 6) : Code :=
  ([{0}, {0, 1}, {1}, {1, 2}, {2}, {0, 2}] : List Code).getD i.val ∅

private def remaining (miss : Fin 6) (i : Fin 5) : Code :=
  cycle ⟨(miss.val + i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩

private theorem cycle_injective : Function.Injective cycle := by
  have h : ∀ i j : Fin 6, i ≠ j → cycle i ≠ cycle j := by decide +kernel
  intro i j hi
  by_contra hn
  exact h i j hn hi

private theorem remaining_injective (miss : Fin 6) : Function.Injective (remaining miss) := by
  have h : ∀ m : Fin 6, ∀ i j : Fin 5, i ≠ j → remaining m i ≠ remaining m j := by
    decide +kernel
  intro i j hi
  by_contra hn
  exact h miss i j hn hi

private theorem covered : ∀ (m : Fin 6) (s : Code),
    s = ∅ ∨ s = Finset.univ ∨ s = cycle m ∨ ∃ i, s = remaining m i := by
  decide +kernel

private theorem remaining_zigzag : ∀ m : Fin 6, Zigzag (· ⊆ ·) (remaining m) := by
  unfold Zigzag
  decide +kernel

theorem shapeForced {R : Fin 5 → Fin 5 → Prop} (f : Fin 5 → Code)
    (monotone : ∀ i j, f i ⊆ f j → R i j) : CubeShape R := by
  classical
  by_cases hinj : Function.Injective f
  swap
  · change ¬ (∀ i j, f i = f j → i = j) at hinj
    push Not at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    exact Or.inl ⟨i, j, hne, monotone i j (hij ▸ le_rfl), monotone j i (hij ▸ le_rfl)⟩
  by_cases hempty : ∃ i, f i = ∅
  · obtain ⟨i, hi⟩ := hempty
    exact Or.inr (Or.inl ⟨i, fun j => monotone i j (hi.symm ▸ Finset.empty_subset _)⟩)
  by_cases hfull : ∃ i, f i = Finset.univ
  · obtain ⟨i, hi⟩ := hfull
    exact Or.inr (Or.inr (Or.inl ⟨i, fun j => monotone j i (hi.symm ▸ Finset.subset_univ _)⟩))
  let F := Finset.univ.image f
  have hF : F.card = 5 := by simp [F, Finset.card_image_of_injective _ hinj]
  let C := Finset.univ.image cycle
  have hC : C.card = 6 := by simp [C, Finset.card_image_of_injective _ cycle_injective]
  have missing : ¬ C ⊆ F := by
    intro h
    have hc := Finset.card_le_card h
    omega
  obtain ⟨s, hs, hout⟩ := Finset.not_subset.mp missing
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hs
  let M := Finset.univ.image (remaining m)
  have hM : M.card = 5 := by
    simp [M, Finset.card_image_of_injective _ (remaining_injective m)]
  have contained : F ⊆ M := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rcases covered m (f i) with he | hf | hm | ⟨j, hj⟩
    · exact (hempty ⟨i, he⟩).elim
    · exact (hfull ⟨i, hf⟩).elim
    · exact (hout (hm ▸ hx)).elim
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
  have same : F = M := Finset.eq_of_subset_of_card_le contained (by omega)
  have existsIndex (j : Fin 5) : ∃ i : Fin 5, f i = remaining m j := by
    have mem : remaining m j ∈ M := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (same.symm ▸ mem)
    exact ⟨i, hi⟩
  choose p hp using existsIndex
  have inj : ∀ i j, i ≠ j → p i ≠ p j := by
    intro i j different eq
    apply different
    apply remaining_injective m
    simpa only [hp] using congrArg f eq
  have sub (i j : Fin 5) (h : remaining m i ⊆ remaining m j) : R (p i) (p j) :=
    monotone _ _ (by simpa only [hp] using h)
  refine Or.inr (Or.inr (Or.inr ⟨p, inj, ?_⟩))
  rcases remaining_zigzag m with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨sub _ _ a, sub _ _ b, sub _ _ c, sub _ _ d⟩
  · exact Or.inr ⟨sub _ _ a, sub _ _ b, sub _ _ c, sub _ _ d⟩

theorem forbiddenRestrictions {α : Type*} [DecidableEq α] (signals : Finset α)
    (small : signals.card ≤ 3) (holds : Fin 5 → α → Prop)
    (R : Fin 5 → Fin 5 → Prop) (lack : ¬ CubeShape R) :
    ∃ i j, ¬ R i j ∧ ∀ s ∈ signals, holds i s → holds j s := by
  classical
  have hcard : Fintype.card ↥signals ≤ Fintype.card (Fin 3) := by simpa using small
  obtain ⟨embed⟩ : Nonempty (↥signals ↪ Fin 3) := Function.Embedding.nonempty_of_card_le hcard
  let code (i : Fin 5) := (Finset.univ.filter (fun s : ↥signals => holds i s)).map embed
  by_contra! h
  apply lack
  apply shapeForced code
  intro i j subset
  by_contra notR
  obtain ⟨s, hs, hp, hn⟩ := h i j notR
  apply hn
  have hi : (⟨s, hs⟩ : ↥signals) ∈ Finset.univ.filter (fun t : ↥signals => holds i t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  have hj := subset (Finset.mem_map_of_mem embed hi)
  obtain ⟨t, ht, eq⟩ := Finset.mem_map.mp hj
  have he := embed.injective eq
  have hout : holds j (t : α) := (Finset.mem_filter.mp ht).2
  simpa only [he] using hout

end PEqualNP.Outside.L_meta_61297_aux.Cube5

namespace PEqualNP.Outside.L_meta_61297_aux.MatrixWidth

abbrev Pt := Fin 5 × Fin 5
abbrev Sig := Set Pt
abbrev Gate := Sig × Sig × Bool

def gateOut (g : Gate) : Sig := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set Sig) (g : Gate) : Set Sig :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = gateOut g}

def Preserves (S : Finset Sig) (p q : Pt) : Prop := ∀ t ∈ S, p ∈ t → q ∈ t

lemma mono_gate (g : Gate) {p q : Pt} (h₁ : p ∈ g.1 → q ∈ g.1)
    (h₂ : p ∈ g.2.1 → q ∈ g.2.1) : p ∈ gateOut g → q ∈ gateOut g := by
  unfold gateOut
  split
  · exact fun h => ⟨h₁ h.1,h₂ h.2⟩
  · exact Or.imp h₁ h₂

theorem slice (gs : List Gate) (A : Set Sig) (F : Finset Sig)
    (h : ∀ t ∈ F, t ∈ gs.foldl step A) :
    ∃ B : Finset Sig, (∀ t ∈ B, t ∈ A) ∧ B.card ≤ F.card + gs.length ∧
      ∀ p q, Preserves B p q → Preserves F p q := by
  classical
  induction gs generalizing A with
  | nil => exact ⟨F,h,by simp,fun _ _ hh => hh⟩
  | cons g gs ih =>
    obtain ⟨B,hs,hsize,hm⟩ := ih (step A g) h
    by_cases hb : ∀ t ∈ B, t ∈ A
    · exact ⟨B,hb,by simp only [List.length_cons];omega,hm⟩
    · push Not at hb
      obtain ⟨t,ht,hn⟩ := hb
      obtain ⟨h₁,h₂,rfl⟩ := (hs t ht).resolve_left hn
      let D := B.erase (gateOut g)
      let I := insert g.1 (insert g.2.1 D)
      have hD : ∀ t ∈ D, t ∈ A := by
        intro z hz
        obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hz
        exact (hs z hB).elim id (fun hbad => (hne hbad.2.2).elim)
      refine ⟨I,?_,?_,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact h₁
        · rcases Finset.mem_insert.mp hz with rfl|hz
          · exact h₂
          · exact hD z hz
      · have hcard := Finset.card_erase_add_one ht
        have h0 := Finset.card_insert_le g.2.1 D
        have h1 := Finset.card_insert_le g.1 (insert g.2.1 D)
        change (insert g.1 (insert g.2.1 D)).card ≤ F.card + (g::gs).length
        change D.card + 1 = B.card at hcard
        simp only [List.length_cons];omega
      · intro p q hp
        apply hm
        intro z hz
        by_cases he : z = gateOut g
        · subst z
          exact mono_gate g (hp _ (Finset.mem_insert_self ..))
            (hp _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
        · exact hp z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hz⟩)))

def RowSig (t : Sig) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}
def ColSig (t : Sig) : Prop := ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}

end PEqualNP.Outside.L_meta_61297_aux.MatrixWidth

namespace PEqualNP.Outside.L_meta_61297_aux.MatrixMore

open PEqualNP.Outside.L_meta_61297_aux.MatrixWidth

def RowLE (T : Sig) (i j : Fin 5) : Prop :=
  ∀ z, (i, z) ∈ T → (j, z) ∈ T

def ColLE (T : Sig) (i j : Fin 5) : Prop :=
  ∀ z, (z, i) ∈ T → (z, j) ∈ T

def FailsWithThree (Q : Fin 5 → Sig → Prop) (TLE : Fin 5 → Fin 5 → Prop) : Prop :=
  ∀ B : Finset Sig, B.card ≤ 3 → ∃ i j, ¬ TLE i j ∧ ∀ s ∈ B, Q i s → Q j s

theorem needs_more_than_six {T : Sig}
    (badRows : FailsWithThree (fun i s => (i, 0) ∈ s) (RowLE T))
    (badCols : FailsWithThree (fun i s => (0, i) ∈ s) (ColLE T)) :
    ¬ ∃ gs : List Gate, gs.length ≤ 6 ∧ T ∈ gs.foldl step {t | RowSig t ∨ ColSig t} := by
  classical
  rintro ⟨gs, hlen, hT⟩
  obtain ⟨B, hs, hcount, hord⟩ := slice gs _ {T} (by simpa using hT)
  have monotone (p q : Pt) (hp : Preserves B p q) : p ∈ T → q ∈ T :=
    hord p q hp T (by simp)
  let R := B.filter RowSig
  let C := B \ R
  have hr : ∀ s ∈ R, RowSig s := fun _ h => (Finset.mem_filter.mp h).2
  have hc : ∀ s ∈ C, ColSig s := by
    intro s h
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp h
    exact (hs s hb).resolve_left (fun h => hn (Finset.mem_filter.mpr ⟨hb, h⟩))
  have split (s : Sig) (h : s ∈ B) : s ∈ R ∨ s ∈ C := by
    by_cases e : s ∈ R
    · exact Or.inl e
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨h, e⟩)
  have rows : 4 ≤ R.card := by
    by_contra! low
    obtain ⟨i, j, bad, cmp⟩ := badRows R (by omega)
    apply bad
    intro z yes
    apply monotone _ _ _ yes
    intro s h
    rcases split s h with hl | hrr
    · obtain ⟨a, ha⟩ := hr s hl
      simpa [ha] using cmp s hl
    · obtain ⟨a, ha⟩ := hc s hrr
      simp [ha]
  have columns : 4 ≤ C.card := by
    by_contra! low
    obtain ⟨i, j, bad, cmp⟩ := badCols C (by omega)
    apply bad
    intro z yes
    apply monotone _ _ _ yes
    intro s h
    rcases split s h with hl | hrr
    · obtain ⟨a, ha⟩ := hr s hl
      simp [ha]
    · obtain ⟨a, ha⟩ := hc s hrr
      simpa [ha] using cmp s hrr
  have sum : C.card + R.card = B.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  simp only [Finset.card_singleton] at hcount
  omega

theorem fails_shape (Q : Fin 5 → Sig → Prop) (TLE : Fin 5 → Fin 5 → Prop)
    (lack : ¬ PEqualNP.Outside.L_meta_61297_aux.Cube5.CubeShape TLE) : FailsWithThree Q TLE := by
  classical
  exact fun B bound => PEqualNP.Outside.L_meta_61297_aux.Cube5.forbiddenRestrictions B bound Q TLE lack

end PEqualNP.Outside.L_meta_61297_aux.MatrixMore

namespace PEqualNP.Outside.L_meta_61297_aux.Matrix

private abbrev Cell := Fin 5 × Fin 5

private def target : Set Cell := {p | Nat.testBit 31923297 (5 * p.1.val + p.2.val) = true}

private def rowRel (i j : Fin 5) : Prop := ∀ z : Fin 5,
  Nat.testBit 31923297 (5 * i.val + z.val) = true → Nat.testBit 31923297 (5 * j.val + z.val) = true

private instance rowDecidable (i j : Fin 5) : Decidable (rowRel i j) := by
  unfold rowRel
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem rowCertificate : ¬ PEqualNP.Outside.L_meta_61297_aux.Cube5.CubeShape rowRel := by
  unfold PEqualNP.Outside.L_meta_61297_aux.Cube5.CubeShape PEqualNP.Outside.L_meta_61297_aux.Cube5.Zigzag
  decide +kernel

theorem rowFails : PEqualNP.Outside.L_meta_61297_aux.MatrixMore.FailsWithThree
    (fun i s => (i, 0) ∈ s) (PEqualNP.Outside.L_meta_61297_aux.MatrixMore.RowLE target) :=
  PEqualNP.Outside.L_meta_61297_aux.MatrixMore.fails_shape _ _ rowCertificate

private def colRel (i j : Fin 5) : Prop := ∀ z : Fin 5,
  Nat.testBit 31923297 (5 * z.val + i.val) = true → Nat.testBit 31923297 (5 * z.val + j.val) = true

private instance colDecidable (i j : Fin 5) : Decidable (colRel i j) := by
  unfold colRel
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem colCertificate : ¬ PEqualNP.Outside.L_meta_61297_aux.Cube5.CubeShape colRel := by
  unfold PEqualNP.Outside.L_meta_61297_aux.Cube5.CubeShape PEqualNP.Outside.L_meta_61297_aux.Cube5.Zigzag
  decide +kernel

theorem colFails : PEqualNP.Outside.L_meta_61297_aux.MatrixMore.FailsWithThree
    (fun i s => (0, i) ∈ s) (PEqualNP.Outside.L_meta_61297_aux.MatrixMore.ColLE target) :=
  PEqualNP.Outside.L_meta_61297_aux.MatrixMore.fails_shape _ _ colCertificate

end PEqualNP.Outside.L_meta_61297_aux.Matrix

theorem PEqualNP.Outside.L_meta_61297 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31923297 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  exact PEqualNP.Outside.L_meta_61297_aux.MatrixMore.needs_more_than_six PEqualNP.Outside.L_meta_61297_aux.Matrix.rowFails PEqualNP.Outside.L_meta_61297_aux.Matrix.colFails
