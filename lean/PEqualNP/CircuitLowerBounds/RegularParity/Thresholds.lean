import PEqualNP.CircuitLowerBounds.RegularParity.Orientation
import PEqualNP.CircuitLowerBounds.CliqueUniversal.Geometry

namespace PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity
open Finset
open scoped Classical

theorem parityBank {m b : Nat} (hm : 0<m) (w : Fin b → Fin m → ℝ) (cut : Fin b → ℝ)
    (top : (Fin b → Bool) → Bool)
    (correct : ∀ s : Finset (Fin m), top (fun j => decide (cut j≤∑ i ∈ s, w j i))=true ↔ s.card%2=0) :
    2^(m-1) ≤ b*(m-1).choose ((m-1)/2) := by
  let g (j : Fin b) := gate (w j) (cut j)
  have lower (i : Fin m) (s : Finset (Fin m)) (hs : s∈(univ.erase i).powerset) :
      (1:ℤ)≤∑ j, |g j (insert i s)-g j s| := by
    have fresh := notMem_mono (mem_powerset.mp hs) (notMem_erase i univ)
    have diff : ∃ j, decide (cut j≤∑ k ∈ insert i s, w j k) ≠ decide (cut j≤∑ k ∈ s, w j k) := by
      by_contra! eq
      have opp := Iff.trans (correct (insert i s)).symm (Iff.trans (iff_of_eq (congrArg (fun z => top z=true) (funext eq))) (correct s))
      rw [card_insert_of_notMem fresh] at opp
      omega
    obtain ⟨j,h⟩ := diff
    have edge : (1:ℤ)≤|g j (insert i s)-g j s| := by
      dsimp [g,gate]
      by_cases a : cut j≤∑ k ∈ insert i s, w j k <;> by_cases b : cut j≤∑ k ∈ s, w j k <;> simp only [a,b,ite_true,ite_false,decide_true,decide_false] at h ⊢ <;> first | contradiction | decide
    exact edge.trans (single_le_sum (fun k _ => abs_nonneg (g k (insert i s)-g k s)) (mem_univ j))
  have total : (∑ i : Fin m, ∑ _s ∈ (univ.erase i).powerset, (1:ℤ)) = (m:ℤ)*(2:ℤ)^(m-1) := by
    simp [card_erase_of_mem]
  have bound : (m:ℤ)*(2:ℤ)^(m-1) ≤ (m:ℤ)*((b:ℤ)*((m-1).choose ((m-1)/2):ℤ)) := by
    calc
      _ = ∑ i : Fin m, ∑ _s ∈ (univ.erase i).powerset, (1:ℤ) := total.symm
      _ ≤ ∑ i : Fin m, ∑ s ∈ (univ.erase i).powerset, ∑ j, |g j (insert i s)-g j s| :=
        sum_le_sum (fun i _ => sum_le_sum (lower i))
      _ = ∑ j, changes (g j) := by
        unfold changes
        rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i => ∑ s ∈ (univ.erase i).powerset, |g j (insert i s)-g j s|)]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ ≤ ∑ _j : Fin b, (m:ℤ)*((m-1).choose ((m-1)/2):ℤ) := by
        apply sum_le_sum
        intro j _
        simpa [g] using thresholdBound (w j) (cut j) (by simpa using hm)
      _ = _ := by simp; ring
  have pos : (0:ℤ)<m := by exact_mod_cast hm
  exact_mod_cast (le_of_mul_le_mul_left bound pos)

#print axioms parityBank
end PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity

namespace PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity
open Finset
open scoped Classical

theorem literalForm {I : Type} [DecidableEq I] (p : Finset I → Prop) (d : ∀ s, Decidable (p s))
    (h : EdgeBalance97.signed p) (w : ℝ) :
    ∃ z : ℝ, ∃ a : I → ℝ, ∀ s, w * @ite ℝ (p s) (d s) 1 0=z+∑ i ∈ s, a i := by
  rcases h with yes|no|⟨i,pos⟩|⟨i,neg⟩
  · exact ⟨w,fun _ => 0,fun s => by simp [yes s]⟩
  · exact ⟨0,fun _ => 0,fun s => by simp [no s]⟩
  · refine ⟨0,fun k => if i=k then w else 0,fun s => ?_⟩
    by_cases mem : i∈s <;> simp [pos s,mem]
  · refine ⟨w,fun k => if i=k then -w else 0,fun s => ?_⟩
    by_cases mem : i∈s <;> simp [neg s,mem]

theorem literalBank {m b : Nat} (hm : 0<m) {E : Type} [Fintype E]
    (p : E → Finset (Fin m) → Prop) (d : ∀ e s, Decidable (p e s))
    (lit : ∀ e, EdgeBalance97.signed (p e))
    (w : Fin b → E → ℝ) (cut : Fin b → ℝ) (top : (Fin b → Bool) → Bool)
    (correct : ∀ s, top (fun j => decide (cut j ≤ ∑ e, w j e * @ite ℝ (p e s) (d e s) 1 0))=true ↔
      s.card%2=0) :
    2^(m-1) ≤ b*(m-1).choose ((m-1)/2) := by
  choose z a h using fun j e => literalForm (p e) (d e) (lit e) (w j e)
  apply parityBank hm (fun j i => ∑ e, a j e i) (fun j => cut j-∑ e, z j e) top
  intro s
  have eq (j) : decide (cut j-(∑ e, z j e)≤∑ i ∈ s, ∑ e, a j e i) =
      decide (cut j≤∑ e, w j e * @ite ℝ (p e s) (d e s) 1 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    simp_rw [h]
    rw [sum_add_distrib,sum_comm (s:=s) (t:=univ),sub_le_iff_le_add]
    rw [add_comm]
  simpa only [eq] using correct s

#print axioms literalBank
end PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity

namespace PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity
open Finset
open scoped Classical

abbrev edges (m : Nat) := (univ : Finset (Fin (4*m+1))).powersetCard 2

structure RegularParity (m : Nat) where
  graph : Finset (Fin m) → Finset (Finset (Fin (4*m+1)))
  layer : ∀ s, graph s∈(edges m).powersetCard ((4*m+1).choose 2/2)
  degree : ∀ s i, ((graph s).filter (fun e => i∈e)).card=2*m
  literal : ∀ e : ↥(edges m), EdgeBalance97.signed (fun s => e.val∈graph s)
  clique : ∀ s, (∃ t ∈ (univ : Finset (Fin (4*m+1))).powersetCard m, t.powersetCard 2 ⊆ graph s) ↔ s.card%2=0

theorem regularParityFloor (builder : ∀ m, 11≤m → RegularParity m) :
∀ (m : ℕ), 11 ≤ m →
  let n := 4*m+1
  let U := (Finset.univ : Finset (Fin n)).powersetCard 2
  ∀ (b : ℕ) (w : Fin b → ↥U → ℝ) (cut : Fin b → ℝ) (top : (Fin b → Bool) → Bool),
    (∀ g ∈ U.powersetCard (n.choose 2 / 2),
      (∀ x : Fin n, (g.filter (fun e => x∈e)).card = 2*m) →
      (top (fun j => decide (cut j ≤ ∑ e, w j e * (if e.val∈g then 1 else 0))) = true ↔
        ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, S.powersetCard 2 ⊆ g)) →
    2^(m-1) ≤ b * Nat.choose (m-1) ((m-1)/2) := by
  intro m hm n es b w cut top correct
  let G := builder m hm
  exact literalBank (E:=↥(edges m)) (by omega : 0<m)
    (fun e s => e.val∈G.graph s) (fun e s => Finset.decidableMem e.val (G.graph s))
    G.literal w cut top (fun s => (correct _ (G.layer s) (G.degree s)).trans (G.clique s))

#print axioms regularParityFloor
end PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity
