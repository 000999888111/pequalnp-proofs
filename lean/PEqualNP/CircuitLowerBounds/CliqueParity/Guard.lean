import PEqualNP.CircuitLowerBounds.CliqueParity.LayerCounts
import PEqualNP.CircuitLowerBounds.CliqueWindow.Exponential

namespace PEqualNP.CircuitLowerBounds.CliqueParity

namespace ParityGuard
open Finset
open PEqualNP.CircuitLowerBounds.CliqueWindow.WindowParameters
open scoped Classical

theorem existsGuard (u : Nat) :
    ∃ G∈(PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer.edgeSet (Fin ((k u)^2))).powersetCard (((k u)^2).choose 2/2),
      ¬ PEqualNP.CircuitLowerBounds.CliqueWindow.ComplementTheta.low (PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer.rel G) (k u) ∧
      ¬ PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer.clan G (k u) := by
  classical
  let K := k u
  let D := K^2
  let m := D.choose 2/2
  have big : 256≤K := kbig u
  have kd : K≤D := by dsimp [D]; nlinarith
  have sq : 2*K≤D := by dsimp [D]; nlinarith
  have cap : D+K≤v u := by
    have cap' : D≤n u := Nat.pow_le_pow_right (show 0<K by omega) (by decide : 2≤4)
    unfold v; omega
  obtain ⟨hk,_,_,_,_⟩ := room u
  have rc := PEqualNP.CircuitLowerBounds.CliqueWindow.RivalTail.ratio (k:=K) (v:=D+K) (j:=K) (h:=h u) (le_refl _) (by omega) hk
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)).trans (margin u))
  have cost : (32*K)*D.choose K≤2^(K.choose 2) := by simpa using rc
  have ke : K=2*(2^(u+7)) := by dsimp [K,k]; rw [show u+8=(u+7)+1 by omega,Nat.pow_succ']
  have four : ∃ t, D=4*t := ⟨(2^(u+7))^2,by dsimp [D]; rw [ke]; ring⟩
  obtain ⟨s,sd⟩ := four
  have half : D.choose 2=2*m := by
    dsimp [m]; rw [Nat.choose_two_right]
    have id : D*(D-1) = 2*(2*(s*(D-1))) := by nth_rw 1 [sd]; ring
    rw [id,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have fits : K.choose 2≤m := by
    have le := Nat.choose_le_choose 2 sq
    rw [Nat.choose_two_right] at le
    have prod := Nat.mul_le_mul (show K≤2*K by omega) (show K-1≤2*K-1 by omega)
    have b := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K (show K-1≤2*K-1 by omega))
    rw [Nat.choose_two_right]
    have id : 2*K*(2*K-1)=2*(K*(2*K-1)) := by ring
    rw [id,Nat.mul_div_cancel_left _ (by decide : 0<2)] at le
    omega
  have non : Nonempty (Fin D) := ⟨⟨0,by omega⟩⟩
  let _ : Nonempty (Fin D) := non
  have count := PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer.count (V:=Fin D) m K (by simpa using half) (by simp [D]) fits
  simp only [Fintype.card_fin] at count
  have pos : 0<(D.choose 2).choose m := Nat.choose_pos (by omega)
  have bc := Nat.choose_pos kd
  have realGap : 2*D.choose K < 2^(K.choose 2) :=
    lt_of_lt_of_le ((Nat.mul_lt_mul_right (by omega : 0<D.choose K)).mpr (by omega)) cost
  have many : 0<(PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer.favorable (Fin D) m K).card := by
    by_contra! zero
    have eq := Nat.eq_zero_of_le_zero zero
    simp only [eq,Nat.mul_zero,Nat.zero_add] at count
    have impossible := Nat.mul_lt_mul_of_pos_right realGap pos
    rw [Nat.mul_assoc] at impossible
    omega
  obtain ⟨G,hit⟩ := card_pos.mp many
  exact ⟨G,(mem_filter.mp hit).1,(mem_filter.mp hit).2⟩

end ParityGuard

end PEqualNP.CircuitLowerBounds.CliqueParity
