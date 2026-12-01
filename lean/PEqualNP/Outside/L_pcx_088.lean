import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_pcx_088 : (∀ (n : ℕ) (u u' v v' : Fin n → Bool), Even (hammingDist u v + hammingDist u v' + hammingDist u' v' + hammingDist u' v)) := by
  intro n u u' v v'
  simp only [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.even_sum
  intro i _
  cases u i <;> cases u' i <;> cases v i <;> cases v' i <;> decide
