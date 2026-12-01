import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3501

theorem mem_cf {α : Type} [Fintype α] (P : α → Prop) (x : α) (hx : P x) :
    x ∈ @Finset.filter α P (fun x => Classical.propDecidable (P x)) Finset.univ :=
  (@Finset.mem_filter α P (fun x => Classical.propDecidable (P x)) Finset.univ x).mpr
    ⟨Finset.mem_univ x, hx⟩

theorem of_mem_cf {α : Type} [Fintype α] (P : α → Prop) (x : α)
    (hx : x ∈ @Finset.filter α P (fun x => Classical.propDecidable (P x)) Finset.univ) : P x :=
  ((@Finset.mem_filter α P (fun x => Classical.propDecidable (P x)) Finset.univ x).mp hx).2

theorem main (b m : ℕ) (R : Finset (Fin b → Bool))
    (hR : ∀ p ∈ R, (fun i => !p i) ∈ R) (x : Fin b → Bool)
    (hx : ∃ c : (Fin b → Bool) → ZMod m, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * (if p i = true then (1 : ZMod m) else 0)) = (if x i = true then (1 : ZMod m) else 0)) :
    ∃ c : (Fin b → Bool) → ZMod m, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * (if p i = true then (1 : ZMod m) else 0))
        = (if (!x i) = true then (1 : ZMod m) else 0) := by
  obtain ⟨c, h1, h2⟩ := hx
  have hsw : ∀ p : Fin b → Bool, (fun i => !(fun j => !p j) i) = p := fun p => by
    funext i
    simp
  have hre : ∀ f : (Fin b → Bool) → ZMod m, ∑ p ∈ R, f (fun i => !p i) = ∑ p ∈ R, f p := by
    intro f
    exact Finset.sum_nbij' (fun p i => !p i) (fun p i => !p i) (fun p hp => hR p hp)
      (fun p hp => hR p hp) (fun p _ => hsw p) (fun p _ => hsw p) (fun p _ => rfl)
  refine ⟨fun p => c (fun i => !p i), (hre c).trans h1, ?_⟩
  intro i
  have e1 : ∑ p ∈ R, c (fun i => !p i) * (if p i = true then (1 : ZMod m) else 0)
      = ∑ p ∈ R, c p * (if (!p i) = true then (1 : ZMod m) else 0) := by
    rw [← hre (fun p => c p * (if (!p i) = true then (1 : ZMod m) else 0))]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp
  have e2 : ∀ p : Fin b → Bool, c p * (if (!p i) = true then (1 : ZMod m) else 0)
      = c p - c p * (if p i = true then (1 : ZMod m) else 0) := by
    intro p
    cases p i <;> simp
  rw [e1, Finset.sum_congr rfl (fun p _ => e2 p), Finset.sum_sub_distrib, h1, h2 i]
  cases x i <;> simp

end PEqualNP.Outside.L_lib_3501

theorem PEqualNP.Outside.L_lib_3501 : (∀ (b m : Nat),
  let swap : (Fin b → Bool) → (Fin b → Bool) := fun p i => !p i
  let SwapClosed : Finset (Fin b → Bool) → Prop := fun R => ∀ p ∈ R, swap p ∈ R
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin b → Bool) → (Fin b → Bool) → Prop := fun k R x =>
    ∃ c : (Fin b → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin b → Bool) → Finset (Fin b → Bool) := fun k R =>
    @Finset.filter (Fin b → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  ∀ R : Finset (Fin b → Bool), SwapClosed R → SwapClosed (hull m R)) := by
  intro b m swap SwapClosed bit InHull hull R hR x hx
  have hx' : InHull m R x := PEqualNP.Outside.L_lib_3501.of_mem_cf (InHull m R) x hx
  exact PEqualNP.Outside.L_lib_3501.mem_cf (InHull m R) (swap x) (PEqualNP.Outside.L_lib_3501.main b m R hR x hx')
