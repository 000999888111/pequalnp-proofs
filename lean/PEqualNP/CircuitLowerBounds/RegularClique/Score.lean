import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Weight

namespace PEqualNP.CircuitLowerBounds.RegularClique.Ranks
open Finset
open scoped Classical
noncomputable def rank (S : Finset ℝ) (x : ℝ) : ℤ :=
  ((S.filter (fun z => z≤x)).card : ℤ)

theorem rankLe {S : Finset ℝ} {p q : ℝ} (hp : p∈S) :
    rank S p ≤ rank S q ↔ p≤q := by
  constructor
  · intro h
    by_contra! lt
    have sub : S.filter (fun z => z≤q) ⊂ S.filter (fun z => z≤p) := by
      refine Finset.ssubset_iff_of_subset (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,le_trans (mem_filter.mp hz).2 lt.le⟩) |>.mpr ?_
      exact ⟨p,by simp [hp],by simp [lt.not_ge]⟩
    have card := card_lt_card sub
    unfold rank at h
    omega
  · intro h
    unfold rank
    have sub : S.filter (fun z => z≤p) ⊆ S.filter (fun z => z≤q) := fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,le_trans (mem_filter.mp hz).2 h⟩
    exact_mod_cast card_le_card sub

theorem code {X Y : Type} [Fintype X] [Fintype Y] (a : X → ℝ) (b : Y → ℝ) (cut : ℝ) :
    ∃ A : X → ℤ, ∃ B : Y → ℤ, ∀ x y, cut≤a x+b y ↔ 0≤A x+B y := by
  let S := (univ.image a) ∪ (univ.image (fun y => cut-b y))
  refine ⟨fun x => rank S (a x), fun y => -(rank S (cut-b y)),?_⟩
  intro x y
  have mem : cut-b y ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ y))
  rw [show cut≤a x+b y ↔ cut-b y≤a x by constructor <;> intro h <;> linarith, ←rankLe mem]
  change rank S (cut-b y) ≤ rank S (a x) ↔ 0≤rank S (a x) + -(rank S (cut-b y))
  omega

theorem realFloor (prior : PEqualNP.CircuitLowerBounds.CliqueInnerProduct.IPBound) (n m : ℕ) (hn : 0<n) (c : Fin m → ℤ) (t : ℤ)
    (a b : Fin m → (Fin n → Bool) → ℝ) (cut : Fin m → ℝ)
    (correct : ∀ x y, (t ≤ ∑ j, c j * (if cut j≤a j x+b j y then 1 else 0)) ↔
      (univ.filter (fun i : Fin n => x i=true ∧ y i=true)).card%2=1) :
    (2:ℤ)^n ≤ (2*(∑ j, |c j|)*((n:ℤ)+2))^2 := by
  choose A B equivalent using fun j => code (a j) (b j) (cut j)
  apply prior n m c t A B (fun _ => 0) hn
  intro x y
  simpa only [equivalent] using correct x y
#print axioms rankLe
#print axioms realFloor
end PEqualNP.CircuitLowerBounds.RegularClique.Ranks

open Finset
open scoped Classical
namespace PEqualNP.CircuitLowerBounds.RegularClique.Score
-- Constants can be assigned to either party.
theorem split {E X Y : Type} [Fintype E] (edge : E → X → Y → Prop)
    (one : ∀ e, (∃ f : X → Prop, ∀ x y, edge e x y ↔ f x) ∨
                (∃ g : Y → Prop, ∀ x y, edge e x y ↔ g y))
    (w : E → ℝ) : ∃ a : X → ℝ, ∃ b : Y → ℝ, ∀ x y,
      (∑ e, w e * (if edge e x y then 1 else 0))=a x+b y := by
  have pieces (e : E) : ∃ a : X → ℝ, ∃ b : Y → ℝ, ∀ x y,
      w e * (if edge e x y then 1 else 0)=a x+b y := by
    rcases one e with ⟨f,h⟩|⟨g,h⟩
    · exact ⟨fun x => w e * if f x then 1 else 0,fun _ => 0,fun x y => by simp [h x y]⟩
    · exact ⟨fun _ => 0,fun y => w e * if g y then 1 else 0,fun x y => by simp [h x y]⟩
  choose a b h using pieces
  exact ⟨fun x => ∑ e, a e x,fun y => ∑ e, b e y,fun x y => by simp_rw [h,sum_add_distrib]⟩

theorem floor {E : Type} [Fintype E] (prior : PEqualNP.CircuitLowerBounds.CliqueInnerProduct.IPBound) (n b : ℕ) (hn : 0<n)
    (edge : E → (Fin n → Bool) → (Fin n → Bool) → Prop)
    (one : ∀ e, (∃ f : (Fin n → Bool) → Prop, ∀ x y, edge e x y ↔ f x) ∨
                (∃ g : (Fin n → Bool) → Prop, ∀ x y, edge e x y ↔ g y))
    (w : Fin b → E → ℝ) (cut : Fin b → ℝ) (c : Fin b → ℤ) (top : ℤ)
    (correct : ∀ x y, (top ≤ ∑ j, c j * (if cut j ≤ ∑ e, w j e * (if edge e x y then 1 else 0) then 1 else 0)) ↔
      (univ.filter (fun i : Fin n => x i=true ∧ y i=true)).card%2=1) :
    (2:ℤ)^n ≤ (2*(∑ j, |c j|)*((n:ℤ)+2))^2 := by
  choose a b' splitScore using fun j => split edge one (w j)
  apply PEqualNP.CircuitLowerBounds.RegularClique.Ranks.realFloor prior n b hn c top a b' cut
  intro x y
  simpa only [splitScore] using correct x y
#print axioms floor
end PEqualNP.CircuitLowerBounds.RegularClique.Score
