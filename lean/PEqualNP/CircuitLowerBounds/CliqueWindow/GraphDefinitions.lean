import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PEqualNP.CircuitLowerBounds.HalfLayerBranchCover

namespace PEqualNP.CircuitLowerBounds.CliqueWindow

namespace HybridCapacity
export PEqualNP.CircuitLowerBounds.HalfLayerBranchCover.HybridCapacity (offFamily accepts)
end HybridCapacity

namespace HalfLayerMass
export PEqualNP.CircuitLowerBounds.HalfLayerBranchCover.HalfLayerMass (fixedEdges)
open Finset

-- A complement permutation pairs every low-theta graph with a high-theta graph.
-- 'bad' can denote the presence of a k-clique.
theorem paired {G : Type} [DecidableEq G] (graphs : Finset G) (flip : G → G)
    (inj : Function.Injective flip) (closed : ∀ g∈graphs, flip g∈graphs)
    (high bad : G → Prop) [DecidablePred high] [DecidablePred bad]
    (pair : ∀ g∈graphs, high g ∨ high (flip g)) :
    graphs.card ≤ 2*((graphs.filter fun g => high g ∧ ¬bad g).card + (graphs.filter bad).card) := by
  classical
  have le := Finset.card_le_card_of_injOn (s:=graphs.filter fun g => ¬high g) (t:=graphs.filter high) flip
    (by intro g hg; obtain ⟨inG,low⟩ := Finset.mem_filter.mp hg
        exact Finset.mem_filter.mpr ⟨closed g inG,(pair g inG).resolve_left low⟩)
    (fun _ _ _ _ h => inj h)
  have total := Finset.card_filter_add_card_filter_not (s:=graphs) high
  have split := Finset.card_filter_add_card_filter_not (s:=graphs.filter high) bad
  have sub : ((graphs.filter high).filter bad).card ≤ (graphs.filter bad).card :=
    Finset.card_le_card (by intro g h; simp_all)
  have good : (graphs.filter high).filter (fun g => ¬bad g) = graphs.filter fun g => high g ∧ ¬bad g := by
    ext; simp [and_assoc]
  rw [good] at split
  omega
end HalfLayerMass

namespace ComplementTheta
open Finset
open scoped BigOperators
def inner {A : Type} [Fintype A] ( x y : A → ℝ) := ∑ a, x a * y a

-- Handle coordinates equal one. Dividing by the length recovers unit representations.
-- Adjacent vertices are orthogonal for theta(complement G).
def low {V : Type} (g : V → V → Prop) (k : ℝ) := ∃ t : ℝ, t<k ∧
  ∃ d : Nat, ∃ a : Fin d, ∃ u : V → Fin d → ℝ,
  (∀ i, u i a=1) ∧ (∀ i j, i≠j → g i j → inner (u i) (u j)=0) ∧ (∀ i, inner (u i) (u i)≤t)

private theorem tensor {A B : Type} [Fintype A] [Fintype B] (x y : A→ℝ) (z w : B→ℝ) :
    inner (fun p : A×B => x p.1*z p.2) (fun p => y p.1*w p.2) = inner x y * inner z w := by
  unfold inner
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

private theorem total {V A : Type} [Fintype V] [Fintype A] (w : V→A→ℝ) :
    (∑ a, (∑ i, w i a)^2) = ∑ i, ∑ j, inner (w i) (w j) := by
  unfold inner
  simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem pair {V : Type} [Fintype V] [Nonempty V] (g : V→V→Prop) (k : ℝ)
    (room : k^2 ≤ Fintype.card V) :
    ¬low g k ∨ ¬low (fun i j => i≠j ∧ ¬g i j) k := by
  classical
  by_cases h : low g k
  · right
    rintro ⟨s,sk,b,e,v,ev,ov,capv⟩
    obtain ⟨t,tk,a,d,u,du,ou,capu⟩ := h
    let w (i : V) (p : Fin a × Fin b) := u i p.1*v i p.2
    have off (i j : V) (dif : i≠j) : inner (w i) (w j)=0 := by
      dsimp only [w]
      rw [tensor]
      by_cases eg : g i j
      · rw [ou i j dif eg,zero_mul]
      · rw [ov i j dif ⟨dif,eg⟩,mul_zero]
    have pos {D : Type} [Fintype D] (x : D→ℝ) : 0 ≤ inner x x :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)
    have tpos : 0≤t := le_trans (pos _) (capu (Classical.arbitrary V))
    have spos : 0≤s := le_trans (pos _) (capv (Classical.arbitrary V))
    have diag (i : V) : inner (w i) (w i) ≤ t*s := by
      dsimp only [w]
      rw [tensor]; exact mul_le_mul (capu i) (capv i) (pos _) tpos
    have summ (i : V) : (∑ j, inner (w i) (w j))=inner (w i) (w i) :=
      Finset.sum_eq_single i (fun j _ ne => off i j ne.symm) (by simp)
    have upper : (∑ p, (∑ i, w i p)^2) ≤ Fintype.card V*(t*s) := by
      rw [total]
      simp_rw [summ]
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => diag i)
    have lower := Finset.single_le_sum (s:=Finset.univ) (f:=fun p => (∑ i, w i p)^2)
      (fun p _ => sq_nonneg _) (Finset.mem_univ (d,e))
    have hand : (∑ i, w i (d,e)) = Fintype.card V := by simp [w,du,ev]
    rw [hand] at lower
    have cardPos : (0:ℝ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
    have product : t*s<k*k := lt_of_le_of_lt (mul_le_mul_of_nonneg_right tk.le spos) (mul_lt_mul_of_pos_left sk (lt_of_le_of_lt tpos tk))
    have chain := le_trans lower upper
    rw [sq] at chain
    have nv := (mul_le_mul_iff_right₀ cardPos).mp chain
    nlinarith
  · exact Or.inl h

end ComplementTheta

namespace UniformCliqueLayer
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

def edgeSet (V : Type) [Fintype V] [DecidableEq V] := (univ : Finset V).powersetCard 2
def rel (g : Finset (Finset V)) (i j : V) := i≠j ∧ ({i,j} : Finset V)∈g
def clan (g : Finset (Finset V)) (k : Nat) := ∃ s ∈ (univ : Finset V).powersetCard k, s.powersetCard 2 ⊆ g

noncomputable def favorable (V : Type) [Fintype V] [DecidableEq V] (r k : Nat) := by
  classical
  exact ((edgeSet V).powersetCard r).filter fun g => ¬ComplementTheta.low (rel g) k ∧ ¬clan g k
end UniformCliqueLayer

namespace ThetaReserve
open Finset UniformCliqueLayer
open scoped Classical
variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] [Nonempty D]

omit [DecidableEq V] [Fintype V] [Fintype D] [Nonempty D] in
theorem liftBlock (f : D ↪ V) (g : V→V→Prop) (r : D→D→Prop) (k : ℝ)
    (keep : ∀ i j, r i j → g (f i) (f j)) (high : ¬ComplementTheta.low r k) :
    ¬ComplementTheta.low g k := by
  rintro ⟨t,tk,d,a,u,coord,orth,bound⟩
  exact high ⟨t,tk,d,a,fun i => u (f i),fun i => coord _,fun i j dif edge =>
    orth _ _ (fun eq => dif (f.injective eq)) (keep i j edge),fun i => bound _⟩

theorem half (f : D ↪ V) (k : Nat) {m : Nat} (room : k^2≤Fintype.card D)
    (size : (Fintype.card V).choose 2=2*m) :
    let gs := (edgeSet V).powersetCard m
    gs.card ≤ 2*(gs.filter (fun P => ¬ComplementTheta.low (fun i j : D => rel P (f i) (f j)) k)).card := by
  classical
  let U := edgeSet V
  let gs := U.powersetCard m
  let toggle (P : Finset (Finset V)) := (U\P) ∪ (P\U)
  have ucard : U.card=2*m := by simpa [U,edgeSet,card_powersetCard] using size
  have inv (P) : toggle (toggle P)=P := by ext e; by_cases h : e∈U <;> by_cases h' : e∈P <;> simp [toggle,h,h']
  have closed (P) (hp : P∈gs) : toggle P∈gs := by
    obtain ⟨pu,sz⟩ := mem_powersetCard.mp hp
    have z : P\U=∅ := sdiff_eq_empty_iff_subset.mpr pu
    simp only [toggle,z,union_empty]
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset pu,ucard,sz]; omega⟩
  let R := fun (P : Finset (Finset V)) (i j : D) => rel P (f i) (f j)
  have comp (P) : R (toggle P) = fun i j => i≠j ∧ ¬ R P i j := by
    funext i j
    apply propext
    by_cases h : i=j
    · simp [R,rel,h]
    · have dif : f i≠f j := fun eq => h (f.injective eq)
      have eg : ({f i,f j} : Finset V)∈U := by simp [U,edgeSet,card_pair dif]
      simp [R,rel,h,toggle,eg]
  have paired := HalfLayerMass.paired gs toggle (Function.LeftInverse.injective inv) closed
    (fun P => ¬ComplementTheta.low (R P) k) (fun _ => False) (by
      intro P _
      rw [comp]
      exact ComplementTheta.pair (R P) k (by exact_mod_cast room))
  simpa [gs,U,R] using paired
end ThetaReserve

end PEqualNP.CircuitLowerBounds.CliqueWindow
