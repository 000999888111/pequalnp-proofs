import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_2914_aux

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Literal (n : ℕ) := Fin n × Bool

def fits {n} (w : Word n) (S : Finset (Literal n)) : Prop := ∀ v ∈ S, w v.1 = v.2

def full {n} (w : Word n) : Finset (Literal n) := Finset.univ.filter (fun v => w v.1 = v.2)

theorem fits_full {n} (w : Word n) : fits w (full w) := by
  intro v hv
  exact (Finset.mem_filter.mp hv).2

def submod {n} (f : Finset (Literal n) → ℕ) : Prop :=
  ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

theorem split_bound {n b} {f : Finset (Literal n) → ℕ} (hf : submod f)
    (conflict : ∀ S i s, (i,s) ∈ S → (i,!s) ∈ S → b < f S)
    (B : Finset (Word n)) (ne : B.Nonempty) (cheap : ∀ w ∈ B, f (full w) ≤ b) :
    ∃ S, (∀ i s, (∀ w ∈ B, w i = s) → (i,s) ∈ S) ∧ f S + B.card ≤ b+1 := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    obtain ⟨u,hu⟩ := ne
    by_cases same : ∀ w ∈ B, w = u
    · have eq : B = {u} := Finset.ext fun w => by
        simp only [Finset.mem_singleton]
        exact ⟨same w, fun h => h ▸ hu⟩
      refine ⟨full u, fun i s h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u hu⟩, ?_⟩
      simpa [eq] using Nat.add_le_add_right (cheap u hu) 1
    · push Not at same
      obtain ⟨v,hv,hdiff⟩ := same
      obtain ⟨i,hi⟩ : ∃ i, v i ≠ u i := by
        by_contra! h
        exact hdiff (funext h)
      let P (w : Word n) := w i = u i
      let L := B.filter P
      let R := B.filter (fun w => ¬ P w)
      have left := ih L (Finset.filter_ssubset.mpr ⟨v,hv,hi⟩)
        ⟨u, Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
        (fun w h => cheap w (Finset.mem_filter.mp h).1)
      have right := ih R (Finset.filter_ssubset.mpr ⟨u,hu,fun h => h rfl⟩)
        ⟨v, Finset.mem_filter.mpr ⟨hv,hi⟩⟩
        (fun w h => cheap w (Finset.mem_filter.mp h).1)
      obtain ⟨X,hX,cX⟩ := left
      obtain ⟨Y,hY,cY⟩ := right
      have hx : (i,u i) ∈ X := hX _ _ fun w hw => (Finset.mem_filter.mp hw).2
      have hy : (i, !(u i)) ∈ Y := by
        apply hY
        intro w hw
        have h : w i ≠ u i := (Finset.mem_filter.mp hw).2
        cases h₁ : w i <;> cases h₂ : u i <;> simp_all
      have costly := conflict (X ∪ Y) i (u i) (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
      have hsub := hf X Y
      have counts : L.card + R.card = B.card := Finset.card_filter_add_card_filter_not P
      refine ⟨X ∩ Y, fun j s h => Finset.mem_inter.mpr ⟨hX j s (fun w hw =>
        h w (Finset.mem_filter.mp hw).1), hY j s (fun w hw => h w (Finset.mem_filter.mp hw).1)⟩, ?_⟩
      omega

theorem necessary {n k} (A : Finset (Word n)) (b : Fin k → ℕ)
    (F : Fin k → Finset (Literal n) → ℕ) (sm : ∀ j, submod (F j))
    (recognize : ∀ S, (∃ j, F j S ≤ b j) ↔ ∃ w ∈ A, fits w S) :
    A.card ≤ ∑ j, (b j + 1) := by
  classical
  let B (j : Fin k) := A.filter (fun w => F j (full w) ≤ b j)
  have bound (j : Fin k) : (B j).card ≤ b j + 1 := by
    by_cases ne : (B j).Nonempty
    · have conflict (S : Finset (Literal n)) (i : Fin n) (s : Bool)
          (hl : (i,s) ∈ S) (hr : (i,!s) ∈ S) : b j < F j S := by
        by_contra! small
        obtain ⟨w, -, hw⟩ := (recognize S).1 ⟨j,small⟩
        have eq : s = !s := (hw _ hl).symm.trans (hw _ hr)
        cases s <;> contradiction
      obtain ⟨S,-,hs⟩ := split_bound (sm j) conflict (B j) ne (fun w hw => (Finset.mem_filter.mp hw).2)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have cover : A ⊆ Finset.univ.biUnion B := by
    intro w hw
    obtain ⟨j,hj⟩ := (recognize (full w)).2 ⟨w,hw,fits_full w⟩
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hw,hj⟩⟩
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun j _ => bound j)))

theorem fits_mono {n} {w : Word n} {X Y : Finset (Literal n)} (h : X ⊆ Y) (hw : fits w Y) :
    fits w X := fun v hv => hw v (h hv)

noncomputable def cost {n} (w : Word n) (S : Finset (Literal n)) : ℕ := by
  classical
  exact if ¬ fits w S then 1 else 0

theorem cost_submod {n} (w : Word n) : submod (cost w) := by
  classical
  intro X Y
  have interX := fits_mono (w:=w) (Finset.inter_subset_left (s₁:=X) (s₂:=Y))
  have interY := fits_mono (w:=w) (Finset.inter_subset_right (s₁:=X) (s₂:=Y))
  have both (hx : fits w X) (hy : fits w Y) : fits w (X ∪ Y) := by
    intro v hv
    exact (Finset.mem_union.mp hv).elim (hx v) (hy v)
  unfold cost
  split_ifs <;> first | omega | tauto

theorem bank_iff {n m} (g : Fin (m+1) → Word n) (S : Finset (Literal n)) :
    (∑ i, cost (g i) S) ≤ m ↔ ∃ i, fits (g i) S := by
  classical
  let bad (i : Fin (m+1)) := ¬ fits (g i) S
  have hsum : (∑ i, cost (g i) S) = (Finset.univ.filter bad).card := by
    exact Finset.sum_boole bad Finset.univ
  rw [hsum]
  constructor
  · intro h
    by_contra! hn
    have eq : Finset.univ.filter bad = Finset.univ := Finset.filter_eq_self.mpr (fun i _ => hn i)
    simp [eq] at h
  · rintro ⟨i,hi⟩
    have lt : Finset.univ.filter bad ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨i,Finset.mem_univ _,fun h => h hi⟩
    simpa using Finset.card_lt_card lt

theorem sufficient {n k} (A : Finset (Word n)) (b : Fin k → ℕ) (bound : A.card ≤ ∑ j, (b j+1)) :
    ∃ F : Fin k → Finset (Literal n) → ℕ, (∀ j, submod (F j)) ∧
      ∀ S, (∃ j, F j S ≤ b j) ↔ ∃ w ∈ A, fits w S := by
  classical
  rcases A.eq_empty_or_nonempty with empty | ⟨w,hw⟩
  · subst A
    refine ⟨fun j _ => b j + 1, fun j X Y => le_rfl, ?_⟩
    simp
  let Slots := (j : Fin k) × Fin (b j + 1)
  have card : Fintype.card ↥A ≤ Fintype.card Slots := by simpa [Slots] using bound
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  let : Nonempty ↥A := ⟨⟨w,hw⟩⟩
  let d : Slots → ↥A := Function.invFun e
  have inv (a : ↥A) : d (e a) = a := Function.leftInverse_invFun e.injective a
  let g (j : Fin k) (t : Fin (b j+1)) : Word n := (d ⟨j,t⟩).val
  refine ⟨fun j S => ∑ t, cost (g j t) S, ?_, ?_⟩
  · intro j X Y
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => cost_submod (g j t) X Y
  · intro S
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨t,ht⟩ := (bank_iff (g j) S).1 hj
      exact ⟨_,(d ⟨j,t⟩).property,ht⟩
    · rintro ⟨v,hv,hfit⟩
      let a : ↥A := ⟨v,hv⟩
      refine ⟨(e a).1, (bank_iff _ S).2 ⟨(e a).2, ?_⟩⟩
      change fits (d (e a)).val S
      rw [inv a]
      exact hfit

end PEqualNP.Outside.L_lib_2914_aux

open PEqualNP.Outside.L_lib_2914_aux

theorem PEqualNP.Outside.L_lib_2914 : (∀ n k : Nat, let V := Fin n × Bool
  ∀ (A : Finset (Fin n → Bool)) (b : Fin k → Nat),
    A.card ≤ ∑ j : Fin k, (b j + 1) ↔
      ∃ F : Fin k → Finset V → Nat,
        (∀ j X Y, F j (X ∩ Y) + F j (X ∪ Y) ≤ F j X + F j Y) ∧
        ∀ S : Finset V,
          (∃ j, F j S ≤ b j) ↔ ∃ w ∈ A, ∀ v ∈ S, w v.1 = v.2) := by
  intro n k V A b
  exact ⟨sufficient A b, fun ⟨F,sm,h⟩ => necessary A b F sm h⟩
