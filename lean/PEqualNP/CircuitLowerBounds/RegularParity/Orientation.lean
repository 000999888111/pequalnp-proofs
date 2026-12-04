import PEqualNP.CircuitLowerBounds.RegularParity.Peak
import Mathlib.Data.Finset.SymmDiff

namespace PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity
open Finset
open scoped Classical symmDiff
variable {I : Type} [Fintype I] [DecidableEq I]

theorem ends (N s : Finset I) (i : I) (hs : i∉s) :
    (s ∆ N = if i∈N then insert i (s ∆ (N.erase i)) else s ∆ (N.erase i)) ∧
    (insert i s ∆ N = if i∈N then s ∆ (N.erase i) else insert i (s ∆ (N.erase i))) := by
  by_cases hn : i∈N <;> simp only [hn,ite_true,ite_false] <;>
    constructor <;> ext a <;> by_cases eq : a=i
    <;> first | (subst a; simp [Finset.mem_symmDiff,hs,hn]) | simp [Finset.mem_symmDiff,eq]

theorem changesFlip (N : Finset I) (f : Finset I → ℤ) :
    changes (fun s => f (s ∆ N))=changes f := by
  unfold changes
  apply sum_congr rfl
  intro i _
  let D := (univ.erase i).powerset
  let p := fun s : Finset I => s ∆ N.erase i
  have stays (s : Finset I) (hs : s∈D) : p s∈D := by
    apply mem_powerset.mpr
    intro a ha
    rcases mem_symmDiff.mp ha with ⟨ha,_⟩|⟨ha,_⟩
    · exact mem_powerset.mp hs ha
    · exact mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_univ _⟩
  apply sum_bij' (fun s _ => p s) (fun s _ => p s) stays stays (by intros; simp [p]) (by intros; simp [p])
  intro s hs
  obtain ⟨lo,hi⟩ := ends N s i (notMem_mono (mem_powerset.mp hs) (notMem_erase i univ))
  change |f (insert i s ∆ N)-f (s ∆ N)| = |f (insert i (p s))-f (p s)|
  rw [lo,hi]
  by_cases h : i∈N
  · simpa only [ite_eq_left h] using abs_sub_comm (f (p s)) (f (insert i (p s)))
  · simp only [ite_eq_right h,p]

theorem unateBound (f : Finset I → ℤ) (hn : 0<Fintype.card I) (N : Finset I)
    (neg : ∀ i∈N, ∀ s, f (insert i s)≤f s) (pos : ∀ i∉N, ∀ s, f s≤f (insert i s))
    (bit : ∀ s, f s=0 ∨ f s=1) :
    changes f ≤ (Fintype.card I : ℤ)*((Fintype.card I-1).choose ((Fintype.card I-1)/2) : ℤ) := by
  rw [←changesFlip N f]
  apply monotoneBound _ hn _ (fun s => bit _)
  intro i s
  by_cases hs : i∈s
  · simp [insert_eq_of_mem hs]
  obtain ⟨lo,hi⟩ := ends N s i hs
  rw [lo,hi]
  by_cases h : i∈N
  · simpa only [ite_eq_left h] using neg i h (s ∆ N.erase i)
  · simpa only [ite_eq_right h] using pos i h (s ∆ N.erase i)

noncomputable def gate (w : I → ℝ) (cut : ℝ) (s : Finset I) : ℤ := if cut≤∑ i ∈ s, w i then 1 else 0

theorem thresholdBound (w : I → ℝ) (cut : ℝ) (hn : 0<Fintype.card I) :
    changes (gate w cut) ≤ (Fintype.card I : ℤ)*((Fintype.card I-1).choose ((Fintype.card I-1)/2) : ℤ) := by
  let N := univ.filter (fun i => w i<0)
  apply unateBound _ hn N
  · intro i hi s
    have sign := (mem_filter.mp hi).2
    by_cases mem : i∈s
    · simp [insert_eq_of_mem mem]
    · simp only [gate,sum_insert mem]
      split_ifs <;> first | decide | linarith
  · intro i hi s
    have sign : 0≤w i := by simpa [N] using hi
    by_cases mem : i∈s
    · simp [insert_eq_of_mem mem]
    · simp only [gate,sum_insert mem]
      split_ifs <;> first | decide | linarith
  · intro s; unfold gate; split <;> simp

#print axioms thresholdBound
end PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity
