import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_pcx_087 : (∀ (n : ℕ) (u u' v v' : Fin n → Bool), hammingDist u v ≤ hammingDist u v' + hammingDist u' v' + hammingDist u' v) := by
  intro n u u' v v'
  calc
    hammingDist u v ≤ hammingDist u u' + hammingDist u' v :=
      hammingDist_triangle u u' v
    _ ≤ hammingDist u v' + hammingDist u' v' + hammingDist u' v :=
      Nat.add_le_add_right (hammingDist_triangle_right u u' v') _
