import Mathlib.Data.Nat.Choose.Bounds
import PEqualNP.CircuitLowerBounds.CliqueWindow.ClauseCounts

namespace PEqualNP.CircuitLowerBounds.CliqueWindow

namespace WidthPower
open Finset PadBranchFloor
open scoped Classical

theorem power {a w n k r : ℕ} (kw : 0<k*w) (room : k*w*r≤n+1-k)
    (count : n.choose k≤a*w^k) : r^k≤a := by
  have h : (k*w*r)^k ≤ k.factorial*n.choose k := calc
    _ ≤ (n+1-k)^k := Nat.pow_le_pow_left room k
    _ ≤ n.descFactorial k := Nat.pow_sub_le_descFactorial n k
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose ..
  have upper := Nat.mul_le_mul (Nat.factorial_le_pow k) count
  have j := h.trans upper
  have l : (k*w*r)^k=(k*w)^k*r^k := Nat.mul_pow .. 
  have rr : k^k*(a*w^k)=(k*w)^k*a := by rw [Nat.mul_pow]; ac_rfl
  rw [l,rr] at j
  exact (Nat.mul_le_mul_left_iff (Nat.pow_pos kw)).mp j
end WidthPower

namespace WindowParameters
def k (u : Nat) := 2^(u+8)
def n (u : Nat) := (k u)^4
def v (u : Nat) := 80*n u
def unit (u : Nat) := 5*n u*(v u-1)
def h (u : Nat) := 2^(u+7)-1

theorem kbig (u : Nat) : 256≤k u := by
  change 2^8≤2^(u+8)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fitsExponent (u : Nat) : 12+6*(u+8)≤h u := by
  unfold h
  induction u with
  | zero => decide
  | succ u ih =>
    rw [show u+1+7=(u+7)+1 by omega,Nat.pow_succ]
    omega

theorem margin (u : Nat) : 32*k u*(k u*v u)≤2^(h u) := by
  have cost : 32*k u*(k u*v u) = 2560*(k u)^6 := by unfold v n; ring
  have pp : (k u)^6=2^(6*(u+8)) := by unfold k; rw [←Nat.pow_mul,Nat.mul_comm]
  calc
    _ = _ := cost
    _ ≤ 2^12*(k u)^6 := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(12+6*(u+8)) := by rw [pp,Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (fitsExponent u)

theorem room (u : Nat) :
    2*h u+1≤k u ∧ 32*k u≤2^(k u-1) ∧ k u≤n u ∧
    (v u).choose 2=8*unit u ∧
    (k u).choose 2+3*unit u+(16*n u).choose 2+(16*n u).choose 2 ≤ 4*unit u := by
  have large := kbig u
  have positive : 0<k u := by omega
  have kn : k u≤n u := by
    unfold n
    calc k u = k u^1 := (pow_one _).symm
         _ ≤ _ := Nat.pow_le_pow_right positive (by decide)
  have halfK : 2*h u+1≤k u := by
    unfold h k
    rw [show u+8=(u+7)+1 by omega,Nat.pow_succ 2 (u+7)]
    have hp := Nat.two_pow_pos (u+7); omega
  have evenV : (v u).choose 2=8*unit u := by
    rw [Nat.choose_two_right]
    have identity : v u*(v u-1) = (8*unit u)*2 := by unfold unit v; ring
    rw [identity,Nat.mul_div_cancel _ (by decide : 0<2)]
  have cv : k u*v u≥1 := Nat.mul_pos positive (by unfold v; omega)
  have upper := (Nat.le_mul_of_pos_right (32*k u) cv).trans (margin u)
  have cold := upper.trans (Nat.pow_le_pow_right (by decide : 0<2) (show h u≤k u-1 by omega))
  refine ⟨halfK,cold,kn,evenV,?_⟩
  let N := n u
  have nn : 1≤N := by dsimp [N]; omega
  have triangle : (16*N).choose 2 = 8*N*(16*N-1) := by
    rw [Nat.choose_two_right]
    have id : 16*N*(16*N-1)=(8*N*(16*N-1))*2 := by ring
    rw [id,Nat.mul_div_cancel _ (by decide : 0<2)]
  have bound : (16*N).choose 2≤128*(N*N) := by
    rw [triangle]
    calc
      _ ≤ 8*N*(16*N) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
  have cl : (k u).choose 2≤N*N := calc
    _ ≤ (k u)^2 := Nat.choose_le_pow _ _
    _ ≤ N^2 := Nat.pow_le_pow_left kn 2
    _ = _ := by ring
  have lower : 395*(N*N)≤unit u := calc
    _ = (5*N)*(79*N) := by ring
    _ ≤ (5*N)*(80*N-1) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := rfl
  change (k u).choose 2+3*unit u+(16*N).choose 2+(16*N).choose 2 ≤ 4*unit u
  omega

theorem price {a b : Nat} (u : Nat) (ha : a≤2^(k u)) (hb : b≤2^(k u)) :
    8*(a*b)*5^(8*k u)≤8^(8*k u) := by
  have large := kbig u
  have eight : 8≤2^(k u) := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤k u by omega)
  have prod := Nat.mul_le_mul eight (Nat.mul_le_mul ha hb)
  calc
    _ ≤ (2^(k u)*(2^(k u)*2^(k u)))*5^(8*k u) := Nat.mul_le_mul_right _ prod
    _ = (8*5^8)^(k u) := by rw [Nat.mul_pow,Nat.pow_mul]; simp only [show 8=2*(2*2) by decide,Nat.mul_pow]
    _ ≤ (8^8)^(k u) := Nat.pow_le_pow_left (by decide) _
    _ = _ := (Nat.pow_mul ..).symm

theorem impossible {a : Nat} (u : Nat) (ha : a≤2^(k u))
    (hard : (16*n u).choose (k u) ≤ 2*a*(8*k u)^(k u)) : False := by
  have large := kbig u
  have kp : 0<k u := by omega
  have k2 : k u*k u≤(k u)^4 := by
    calc _ = (k u)^2 := by ring
         _ ≤ _ := Nat.pow_le_pow_right kp (by decide)
  have k4 : 4*(k u)^2 ≤ (k u)^4 := by
    have sq : 4 ≤ (k u)^2 := by nlinarith
    have mult := Nat.mul_le_mul_right ((k u)^2) sq
    calc _ ≤ _ := mult
         _ = _ := by ring
  have kn := (room u).2.2.1
  have need : k u*(8*k u)*4 ≤ (16*n u)+1-k u := by
    have e : k u*(8*k u)*4=32*(k u)^2 := by ring
    change 4*(k u)^2≤n u at k4
    omega
  have up := WidthPower.power (a:=2*a) (w:=8*k u) (r:=4) (Nat.mul_pos kp (by omega)) need hard
  have more : 2*2^(k u)<4^(k u) := by
    rw [show (4:Nat)=2*2 by decide,Nat.mul_pow]
    exact Nat.mul_lt_mul_of_pos_right (show 2<2^(k u) by
      exact lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.two_pow_pos _)
  omega

end WindowParameters

namespace WindowExponential
open Finset HybridCapacity UniformCliqueLayer WindowParameters
open scoped Classical

-- An infinite family: at true half weight on v=80k^4 vertices, arbitrary
-- raw OR widths, all planted positives, and only the high-theta clique-free
-- negatives. The top fan-in or the maximum middle fan-in must exceed 2^k.
theorem fanIn (u a b : Nat) (bank : Fin a → Fin b → Finset (Finset (Fin (v u))))
    (legal : ∀ i j, bank i j⊆edgeSet (Fin (v u)))
    (positive : ∀ g∈(edgeSet (Fin (v u))).powersetCard ((v u).choose 2/2),
      clan g (k u) → accepts bank g)
    (negative : ∀ g∈favorable (Fin (v u)) ((v u).choose 2/2) (k u), ¬accepts bank g) :
    2^(k u)<a ∨ 2^(k u)<b := by
  classical
  by_contra! caps
  obtain ⟨hk,cold,kn,edges,space⟩ := room u
  have trueHalf : (v u).choose 2/2=4*unit u := by omega
  rw [trueHalf] at positive negative
  have base : 16*n u≤v u := by unfold v; omega
  let f : Fin (16*n u) ↪ Fin (v u) := ⟨Fin.castLE base,Fin.castLE_injective base⟩
  let A := (univ : Finset (Fin (16*n u))).map f
  have ac : A.card=16*n u := by simp [A]
  have large := kbig u
  let _ : Nonempty (Fin (16*n u)) := ⟨⟨0,by omega⟩⟩
  have th : (k u)^2≤16*n u := by
    have h : (k u)^2≤(k u)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    change (k u)^2≤n u at h
    omega
  have out := HybridUnrestricted.tradeoff A f (k:=k u) (m:=4*unit u) (r:=3*unit u)
    (d:=8*k u) (h:=h u) bank legal (by simpa only [Fintype.card_fin] using (show (v u).choose 2=2*(4*unit u) by omega))
    (by simpa using th) (by rw [ac]; omega) (by omega) (by omega)
    (by simpa only [ac,Fintype.card_fin] using space) (price u caps.1 caps.2) hk
    (by simpa using margin u) cold positive negative
  rw [ac] at out
  exact impossible u caps.1 out

end WindowExponential

end PEqualNP.CircuitLowerBounds.CliqueWindow
