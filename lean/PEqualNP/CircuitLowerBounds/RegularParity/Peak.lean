import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity
open Finset

theorem fluxStep (n k : Nat) :
    ((n+1).choose (k+1) : ℤ)*(2*((k:ℤ)+1)-((n:ℤ)+1)) =
    ((n:ℤ)+1)*((n.choose k : ℤ)-(n.choose (k+1) : ℤ)) := by
  have h : ((n:ℤ)+1)*(n.choose k : ℤ)=((n+1).choose (k+1) : ℤ)*((k:ℤ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have p : ((n+1).choose (k+1) : ℤ)=(n.choose k : ℤ)+(n.choose (k+1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ n k
  rw [p] at h ⊢
  linarith only [h]

theorem partialFlux (n t : Nat) :
    (∑ k ∈ range (t+1), ((n+1).choose k : ℤ)*max 0 (2*(k:ℤ)-((n:ℤ)+1))) =
    ((n:ℤ)+1)*((n.choose (n/2) : ℤ)-(n.choose (max (n/2) t) : ℤ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih]
    by_cases pre : t<n/2
    · rw [max_eq_left (by omega : t≤n/2),max_eq_left (by omega : t+1≤n/2)]
      have neg : 2*((t+1:Nat):ℤ)-((n:ℤ)+1)≤0 := by omega
      rw [max_eq_left neg]; simp
    · rw [max_eq_right (by omega : n/2≤t),max_eq_right (by omega : n/2≤t+1)]
      have pos : 0≤2*((t+1:Nat):ℤ)-((n:ℤ)+1) := by omega
      rw [max_eq_right pos]
      push_cast
      rw [fluxStep]
      ring

theorem peak (m : Nat) (hm : 0<m) :
    (∑ k ∈ range (m+1), (m.choose k : ℤ)*max 0 (2*(k:ℤ)-(m:ℤ))) =
    (m:ℤ)*((m-1).choose ((m-1)/2) : ℤ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simpa [max_eq_right (by omega : n/2≤n+1),Nat.choose_eq_zero_of_lt (by omega : n<n+1)] using partialFlux n (n+1)

#print axioms peak
end PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity

namespace PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity
open Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def changes (f : Finset I → ℤ) :=
  ∑ i : I, ∑ s ∈ (univ.erase i).powerset, |f (insert i s)-f s|

theorem flux (f : Finset I → ℤ) (mon : ∀ i s, f s ≤ f (insert i s)) :
    changes f = ∑ s ∈ univ.powerset, f s*(2*(s.card:ℤ)-(Fintype.card I:ℤ)) := by
  have row (i : I) : (∑ s ∈ (univ.erase i).powerset, |f (insert i s)-f s|) =
      ∑ s ∈ univ.powerset, if i∈s then f s else -(f s) := by
    have eq := sum_powerset_insert (notMem_erase i univ) (fun s => if i∈s then f s else -(f s))
    rw [insert_erase (mem_univ i)] at eq
    rw [eq]
    have left : (∑ s ∈ (univ.erase i).powerset, if i∈s then f s else -(f s)) =
        ∑ s ∈ (univ.erase i).powerset, -(f s) := by
      apply sum_congr rfl
      intro s hs
      simp [notMem_mono (mem_powerset.mp hs) (notMem_erase i univ)]
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (mon i _))]
    rw [left,sum_sub_distrib,sum_neg_distrib]
    simp; abel
  unfold changes
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have form (i : I) : (if i∈s then f s else -(f s))=(if i∈s then 2*f s else 0)-f s := by
    by_cases h : i∈s <;> simp [h] <;> ring
  simp_rw [form]
  rw [sum_sub_distrib,←sum_filter]
  have eq : univ.filter (fun i => i∈s)=s := by ext; simp
  rw [eq]; simp; ring

theorem monotoneBound (f : Finset I → ℤ) (hn : 0<Fintype.card I)
    (mon : ∀ i s, f s≤f (insert i s)) (bit : ∀ s, f s=0 ∨ f s=1) :
    changes f ≤ (Fintype.card I : ℤ)*((Fintype.card I-1).choose ((Fintype.card I-1)/2) : ℤ) := by
  rw [flux f mon,←peak _ hn]
  let q := fun k : Nat => max 0 (2*(k:ℤ)-(Fintype.card I:ℤ))
  calc
    _ ≤ ∑ s ∈ (univ : Finset I).powerset, q s.card := by
      apply sum_le_sum
      intro s _
      rcases bit s with h|h <;> simp [q,h]
    _ = _ := by
      rw [sum_powerset]
      simp_rw [sum_powersetCard]
      simp [q]

#print axioms monotoneBound
end PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity
