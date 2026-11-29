import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs

namespace PEqualNP.Outside.L_meta_61193
open Finset
def window {c : ℕ} (l r : ℕ) : Finset (Fin c) := univ.filter (fun j => l ≤ j.val ∧ j.val < r)
def pref {c : ℕ} (a : Fin c → ℕ) (t : ℕ) := ∑ j ∈ window 0 t, a j

theorem split_window {c l r : ℕ} (h : l ≤ r) (a : Fin c → ℕ) :
    pref a r = pref a l + ∑ j ∈ window l r, a j := by
  have eq : window (c := c) 0 r = window 0 l ∪ window l r := by
    ext j
    simp [window]
    omega
  have hd : Disjoint (window (c := c) 0 l) (window l r) := by
    rw [Finset.disjoint_left]
    simp [window]
    omega
  unfold pref
  rw [eq, sum_union hd]

theorem pref_zero {c : ℕ} (a : Fin c → ℕ) : pref a 0 = 0 := by simp [pref, window]
theorem pref_full {c : ℕ} (a : Fin c → ℕ) : pref a c = ∑ j, a j := by simp [pref, window]
theorem pref_step {c : ℕ} (a : Fin c → ℕ) (j : Fin c) :
    pref a (j.val+1) = pref a j.val + a j := by
  have h : window j.val (j.val+1) = {j} := by
    ext z
    simp [window, Fin.ext_iff]
    omega
  rw [split_window (Nat.le_succ _) a,h,sum_singleton]

theorem from_steps {c : ℕ} (P : ℕ → ℕ) (a : Fin c → ℕ) (h0 : P 0 = 0)
    (hs : ∀ j : Fin c, P (j.val+1) = P j.val + a j) :
    ∀ t ≤ c, P t = pref a t := by
  intro t ht
  induction t with
  | zero => rw [h0,pref_zero]
  | succ t ih =>
    let j : Fin c := ⟨t, by omega⟩
    exact (hs j).trans ((congrArg (· + a j) (ih (by omega))).trans (pref_step a j).symm)

theorem phase_sum (n t : ℕ) (hn : 0 < n) :
    ∑ u : Fin n, (t+u.val)/n = t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction t with
  | zero =>
    apply Finset.sum_eq_zero
    intro i _
    exact Nat.div_eq_of_lt (by simpa only [Nat.zero_add] using i.isLt)
  | succ t ih =>
    rw [Fin.sum_univ_succ] at ih
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ] at ih
    simp only [Fin.val_castSucc,Fin.val_last]
    have hh : (t+1+m)/(m+1) = t/(m+1)+1 := by
      rw [show t+1+m=t+(m+1) by omega, Nat.add_div_right _ (by omega)]
    rw [hh]
    simp_rw [show ∀ u : Fin m, t+1+u.val=t+(u.val+1) by intro u; omega]
    simp only [Nat.succ_eq_add_one] at ih ⊢
    omega

def allot {n c : ℕ} (P : ℕ → ℕ) (j : Fin c) : Finset (Fin n) :=
  univ.filter fun u => (P j.val+u.val)/n < (P (j.val+1)+u.val)/n

theorem allot_spec {c n : ℕ} (hn : 0 < n) (P : ℕ → ℕ) (a : Fin c → ℕ)
    (ha : ∀ j, a j ≤ n) (hz : P 0 = 0)
    (hs : ∀ j : Fin c, P (j.val+1) = P j.val+a j) :
    (∀ j : Fin c, (allot (n:=n) P j).card = a j) ∧
    ∀ (u : Fin n) (l r : ℕ), l ≤ r → r ≤ c →
      ((window (c:=c) l r).filter (fun j => u ∈ allot P j)).card + (P l+u.val)/n =
        (P r+u.val)/n := by
  classical
  have diff (j : Fin c) (u : Fin n) :
      (if u ∈ allot P j then 1 else 0) + (P j.val+u.val)/n = (P (j.val+1)+u.val)/n := by
    have h1 : (P j.val+u.val)/n ≤ (P (j.val+1)+u.val)/n :=
      Nat.div_le_div_right (by rw [hs]; omega)
    have h2 : (P (j.val+1)+u.val)/n ≤ (P j.val+u.val)/n+1 := by
      rw [← Nat.add_div_right _ hn]
      apply Nat.div_le_div_right
      rw [hs]; have := ha j; omega
    simp only [allot, mem_filter, mem_univ, true_and]
    split <;> omega
  constructor
  · intro j
    have eq := Finset.sum_congr (s₁:=univ) (s₂:=univ) rfl (fun u _ => diff j u)
    rw [Finset.sum_add_distrib,phase_sum n _ hn,phase_sum n _ hn,hs] at eq
    simpa [allot] using (show (∑ u : Fin n, if u ∈ allot P j then 1 else 0) = a j by omega)
  · intro u l r hl hr
    let b : Fin c → ℕ := fun j => if u ∈ allot P j then 1 else 0
    let p : ℕ → ℕ := fun t => (P t + u.val)/n
    have h0 : p 0 = 0 := by simp [p,hz,Nat.div_eq_of_lt u.isLt]
    have ss (j : Fin c) : p (j.val+1) = p j.val + b j := by
      simpa [p,b,Nat.add_comm] using (diff j u).symm
    have e1 := from_steps p b h0 ss l (by omega)
    have e2 := from_steps p b h0 ss r hr
    rw [split_window hl b] at e2
    change _ + p l = p r
    rw [e1,e2,Nat.add_comm]
    congr 1
    simp [b]

section Dual
variable {c k : ℕ}
def freq (l r : Fin k → ℕ) (Q : Finset (Fin k)) (j : ℕ) :=
  (Q.filter fun i => l i ≤ j ∧ j < r i).card

def validP (cap : Fin c → ℕ) (l r d : Fin k → ℕ) (P : ℕ → ℕ) :=
  P 0 = 0 ∧ (∀ j : Fin c, P j.val ≤ P (j.val+1) ∧ P (j.val+1) ≤ P j.val + cap j) ∧
  ∀ i, P (l i) + d i ≤ P (r i)

def certified (cap : Fin c → ℕ) (l r d : Fin k → ℕ) (P : ℕ → ℕ) (v : ℕ) :=
  ∃ Q : Finset (Fin k), (∀ i ∈ Q, P (r i) = P (l i) + d i) ∧
    (∀ j : Fin c, j.val < v → P j.val < P (j.val+1) → 0 < freq l r Q j.val) ∧
    (∀ j : Fin c, P (j.val+1) < P j.val + cap j →
      freq l r Q j.val ≤ if j.val < v then 1 else 0)

theorem cert_zero (cap : Fin c → ℕ) (l r d : Fin k → ℕ) (P : ℕ → ℕ) :
    certified cap l r d P 0 := by
  refine ⟨∅, by simp, ?_, ?_⟩
  · intro j hj; omega
  · simp [freq]

theorem cert_forward {cap : Fin c → ℕ} {l r d : Fin k → ℕ} {P : ℕ → ℕ}
    (a : Fin c) (eq : P (a.val+1) = P a.val) :
    certified cap l r d P a.val → certified cap l r d P (a.val+1) := by
  rintro ⟨Q,ht,hp,hu⟩
  refine ⟨Q,ht,?_,?_⟩
  · intro j hj pos
    by_cases e : j.val = a.val
    · rw [e,eq] at pos; omega
    · exact hp j (by omega) pos
  · intro j h
    have := hu j h
    split_ifs at * <;> omega

theorem cert_backward {cap : Fin c → ℕ} {l r d : Fin k → ℕ} {P : ℕ → ℕ}
    (a : Fin c) (eq : P (a.val+1) = P a.val + cap a) :
    certified cap l r d P (a.val+1) → certified cap l r d P a.val := by
  rintro ⟨Q,ht,hp,hu⟩
  refine ⟨Q,ht,?_,?_⟩
  · intro j hj; exact hp j (by omega)
  · intro j h
    by_cases e : j = a
    · subst j; omega
    · have ne : j.val ≠ a.val := fun e' => e (Fin.ext e')
      have := hu j h
      split_ifs at * <;> omega

theorem cert_interval {cap : Fin c → ℕ} {l r d : Fin k → ℕ} {P : ℕ → ℕ}
    (i : Fin k) (hord : l i ≤ r i) (eq : P (r i) = P (l i) + d i) :
    certified cap l r d P (l i) → certified cap l r d P (r i) := by
  classical
  rintro ⟨Q,ht,hp,hu⟩
  refine ⟨insert i Q,?_,?_,?_⟩
  · intro t h; rcases mem_insert.mp h with rfl | h
    · exact eq
    · exact ht t h
  · intro j hj pos
    by_cases h : j.val < l i
    · exact (hp j h pos).trans_le (card_le_card (filter_subset_filter _ (subset_insert _ _)))
    · exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_insert_self _ _, by omega⟩⟩
  · intro j hs
    have old := hu j hs
    by_cases mem : i ∈ Q
    · rw [insert_eq_of_mem mem]
      split_ifs at * <;> omega
    · unfold freq at *
      by_cases h : l i ≤ j.val ∧ j.val < r i
      · simp [filter_insert, h, mem, show ¬j.val < l i by omega] at *
        omega
      · simp [filter_insert, h]
        split_ifs at * <;> omega

theorem choosePotential (cap : Fin c → ℕ) (l r d : Fin k → ℕ)
    (bd : ∀ i, l i ≤ r i ∧ r i ≤ c) (existsP : ∃ P, validP cap l r d P) :
    ∃ P, validP cap l r d P ∧ certified cap l r d P c := by
  classical
  let total (P : ℕ → ℕ) := ∑ t ∈ range (c+1), P t
  have ex : ∃ t, ∃ P, validP cap l r d P ∧ total P = t := by
    obtain ⟨P,h⟩ := existsP; exact ⟨_,P,h,rfl⟩
  obtain ⟨P,hP,hmin⟩ := Nat.find_spec ex
  refine ⟨P,hP,?_⟩
  let good := certified cap l r d P
  have g0 : good 0 := cert_zero .. 
  have fwd (j : Fin c) (e : P (j.val+1) = P j.val) : good j.val → good (j.val+1) :=
    cert_forward j e
  have bwd (j : Fin c) (e : P (j.val+1) = P j.val+cap j) : good (j.val+1) → good j.val :=
    cert_backward j e
  have jump (i : Fin k) (e : P (r i) = P (l i) + d i) : good (l i) → good (r i) :=
    cert_interval i (bd i).1 e
  have zero_good : ∀ t ≤ c, P t = 0 → good t := by
    intro t; induction t with
    | zero => exact fun _ _ => g0
    | succ t ih =>
      intro ht he
      let j : Fin c := ⟨t, by omega⟩
      have ord : P t ≤ P (t+1) := (hP.2.1 j).1
      exact fwd j (by change P (t+1) = P t; omega) (ih (by omega) (by omega))
  let U (t : ℕ) := if good t then P t else P t - 1
  have edge (a b m w : ℕ) (ha : a ≤ c)
      (ord : P a + m ≤ P b + w) (tight : P a + m = P b + w → good a → good b) :
      U a + m ≤ U b + w := by
    by_cases ga : good a <;> by_cases gb : good b <;> simp only [U, ga, gb, ite_true, ite_false]
    · exact ord
    · have ne : P a + m ≠ P b + w := fun e => gb (tight e ga)
      omega
    · omega
    · have nz : P a ≠ 0 := fun h => ga (zero_good a ha h)
      omega
  have ok : validP cap l r d U := by
    refine ⟨by simpa [U,g0] using hP.1,?_,?_⟩
    · intro j
      obtain ⟨lo,hi⟩ := hP.2.1 j
      constructor
      · simpa using edge j.val (j.val+1) 0 0 (by omega) (by omega) (fun e => fwd j (by omega))
      · simpa using edge (j.val+1) j.val 0 (cap j) (by omega) (by omega) (fun e => bwd j (by omega))
    · intro i
      simpa using edge (l i) (r i) (d i) 0 (by have := bd i; omega) (by have := hP.2.2 i; omega)
        (fun e => jump i (by omega))
  by_contra h
  have ng : ¬good c := h
  have nz : P c ≠ 0 := fun e => ng (zero_good c le_rfl e)
  have lt : total U < total P := by
    apply Finset.sum_lt_sum
    · intro t _; dsimp [U]; split <;> omega
    · exact ⟨c,mem_range.mpr (by omega), by simp [U,ng]; omega⟩
  have le := Nat.find_min' ex (show ∃ T, validP cap l r d T ∧ total T = total U from ⟨U,ok,rfl⟩)
  omega

end Dual
section Totals
variable {n c k : ℕ}

def eligible (cap : Fin c → ℕ) (l r demand : Fin k → ℕ) (T : Fin c → Finset (Fin n)) :=
  (∀ j, (T j).card ≤ cap j) ∧
  ∀ i u, demand i ≤ ((window (c:=c) (l i) (r i)).filter (fun j => u ∈ T j)).card

def value (cap : Fin c → ℕ) (l r d : Fin k → ℕ) (Q : Finset (Fin k)) : ℕ :=
  (∑ i ∈ Q, d i) - ∑ j : Fin c, cap j * (freq l r Q j.val - 1)

theorem count_names (S : Finset (Fin c)) (T : Fin c → Finset (Fin n)) :
    (∑ u : Fin n, (S.filter (fun j => u ∈ T j)).card) = ∑ j ∈ S, (T j).card := by
  classical
  calc
    _ = ∑ u : Fin n, ∑ j ∈ S, if u ∈ T j then 1 else 0 := by simp
    _ = ∑ j ∈ S, ∑ u : Fin n, if u ∈ T j then 1 else 0 := sum_comm
    _ = _ := by simp

theorem eligible_total {cap : Fin c → ℕ} {l r demand : Fin k → ℕ} {T : Fin c → Finset (Fin n)}
    (h : eligible cap l r demand T) (i : Fin k) :
    n * demand i ≤ ∑ j ∈ window (l i) (r i), (T j).card := by
  rw [← count_names]
  simpa using (Finset.sum_le_sum (s:=univ) (fun (u : Fin n) _ => h.2 i u))

theorem sum_windows (l r : Fin k → ℕ) (Q : Finset (Fin k)) (a : Fin c → ℕ) :
    (∑ i ∈ Q, ∑ j ∈ window (l i) (r i), a j) =
      ∑ j : Fin c, freq l r Q j.val * a j := by
  classical
  simp only [window,Finset.sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp [freq]

theorem fee_le (a b m : ℕ) (h : a ≤ b) : m*a ≤ a + b*(m-1) := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.add_comm _ a]
    simpa [Nat.mul_comm b] using Nat.add_le_add_left (Nat.mul_le_mul_left m h) a

theorem universal_bound {cap : Fin c → ℕ} {l r d : Fin k → ℕ} (Q : Finset (Fin k))
    (a : Fin c → ℕ) (ha : ∀ j, a j ≤ cap j)
    (hd : ∀ i, d i ≤ ∑ j ∈ window (l i) (r i), a j) :
    value cap l r d Q ≤ ∑ j, a j := by
  have eq := sum_windows l r Q a
  have h₁ := Finset.sum_le_sum (s:=Q) (fun i _ => hd i)
  have h₂ := Finset.sum_le_sum (s:=univ) (fun (j : Fin c) _ => fee_le (a j) (cap j) (freq l r Q j.val) (ha j))
  rw [Finset.sum_add_distrib] at h₂
  unfold value
  omega

theorem opt_loads (cap : Fin c → ℕ) (l r d : Fin k → ℕ) (bd : ∀ i, l i ≤ r i ∧ r i ≤ c)
    (possible : ∀ i, d i ≤ ∑ j ∈ window (l i) (r i), cap j) :
    ∃ (P : ℕ → ℕ) (a : Fin c → ℕ) (Q : Finset (Fin k)),
      validP cap l r d P ∧ (∀ j, a j ≤ cap j) ∧
      (∀ j : Fin c, P (j.val+1) = P j.val + a j) ∧ (∑ j, a j) = value cap l r d Q := by
  classical
  have start : validP cap l r d (pref cap) := by
    refine ⟨pref_zero _,?_,?_⟩
    · intro j; rw [pref_step]; omega
    · intro i; rw [split_window (bd i).1]; have := possible i; omega
  obtain ⟨P,hP,Q,ht,hpos,hsl⟩ := choosePotential cap l r d bd ⟨_,start⟩
  let a (j : Fin c) := P (j.val+1) - P j.val
  have ha (j : Fin c) : a j ≤ cap j := by dsimp [a]; have := hP.2.1 j; omega
  have hs (j : Fin c) : P (j.val+1) = P j.val + a j := by dsimp [a]; have := hP.2.1 j; omega
  refine ⟨P,a,Q,hP,ha,hs,?_⟩
  have weights (i : Fin k) (hi : i ∈ Q) : d i = ∑ j ∈ window (l i) (r i), a j := by
    have e := ht i hi
    rw [from_steps P a hP.1 hs (r i) (bd i).2,
      from_steps P a hP.1 hs (l i) ((bd i).1.trans (bd i).2),
      split_window (bd i).1 a] at e
    omega
  have point (j : Fin c) :
      freq l r Q j.val * a j = a j + cap j * (freq l r Q j.val - 1) := by
    by_cases z : freq l r Q j.val = 0
    · have h : a j = 0 := by
        by_contra nz
        have hc := hpos j j.isLt (by have := hs j; omega)
        omega
      simp [z,h]
    · by_cases one : freq l r Q j.val = 1
      · simp [one]
      · have af : a j = cap j := by
          by_contra ne
          have h := ha j
          have hh := hsl j (by have := hs j; omega)
          simp only [j.isLt, ite_true] at hh
          omega
        obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero z
        simp [hv,af,Nat.succ_mul,Nat.mul_comm,Nat.add_comm]
  have e := (sum_congr rfl weights).trans (sum_windows l r Q a)
  have q := sum_congr (s₁:=univ) rfl (fun j _ => point j)
  rw [sum_add_distrib] at q
  unfold value
  rw [e, q, Nat.add_sub_cancel]

theorem solve_interval (n c k : ℕ) (hn : 0 < n)
    (cap : Fin c → ℕ) (l r demand : Fin k → ℕ)
    (hc : ∀ j, cap j ≤ n) (bd : ∀ i, l i ≤ r i ∧ r i ≤ c) :
    let d := fun i => n * demand i
    let possible := ∀ i, d i ≤ ∑ j ∈ window (l i) (r i), cap j
    ((∃ T : Fin c → Finset (Fin n), eligible cap l r demand T) ↔ possible) ∧
    (possible → ∃ (T : Fin c → Finset (Fin n)) (Q : Finset (Fin k)),
      eligible cap l r demand T ∧ (∑ j, (T j).card) = value cap l r d Q ∧
      (∀ U : Fin c → Finset (Fin n), eligible cap l r demand U → (∑ j, (T j).card) ≤ ∑ j, (U j).card) ∧
      (∀ F, value cap l r d F ≤ value cap l r d Q)) := by
  classical
  dsimp only
  let d := fun i => n * demand i
  have main (poss : ∀ i, d i ≤ ∑ j ∈ window (l i) (r i), cap j) := opt_loads cap l r d bd poss
  have realize (P : ℕ → ℕ) (a : Fin c → ℕ) (hp : validP cap l r d P)
      (ha : ∀ j, a j ≤ cap j) (hs : ∀ j : Fin c, P (j.val+1) = P j.val + a j) :
      eligible cap l r demand (allot (n:=n) P) ∧ ∀ j : Fin c, (allot (n:=n) P j).card = a j := by
    obtain ⟨sz,ct⟩ := allot_spec hn P a (fun j => (ha j).trans (hc j)) hp.1 hs
    refine ⟨⟨fun j => (sz j).le.trans (ha j),?_⟩,sz⟩
    intro i u
    have eq := ct u (l i) (r i) (bd i).1 (bd i).2
    have b : (P (l i)+u.val)/n + demand i ≤ (P (r i)+u.val)/n := by
      rw [← Nat.add_mul_div_left _ _ hn]
      apply Nat.div_le_div_right
      have h := hp.2.2 i
      change P (l i) + n * demand i ≤ P (r i) at h
      omega
    omega
  constructor
  · constructor
    · rintro ⟨T,hT⟩ i
      exact (eligible_total hT i).trans (sum_le_sum (fun j _ => hT.1 j))
    · intro poss
      obtain ⟨P,a,Q,hp,ha,hs,_⟩ := main poss
      exact ⟨_,(realize P a hp ha hs).1⟩
  · intro poss
    obtain ⟨P,a,Q,hp,ha,hs,hval⟩ := main poss
    obtain ⟨good,sz⟩ := realize P a hp ha hs
    have costEq : (∑ j : Fin c, (allot (n:=n) P j).card) = value cap l r d Q :=
      (sum_congr rfl (fun j _ => sz j)).trans hval
    refine ⟨_,Q,good,costEq,?_,?_⟩
    · intro U hU
      rw [costEq]
      exact universal_bound Q _ hU.1 (eligible_total hU)
    · intro F
      rw [← costEq]
      exact universal_bound F _ good.1 (eligible_total good)
end Totals
end PEqualNP.Outside.L_meta_61193

theorem PEqualNP.Outside.L_meta_61193 : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ n c k : Nat, 0 < n → let N := Fin n
  let C := Fin c
  let I := Fin k
  ∀ (cap : C → Nat) (left right need : I → Nat),
    (∀ j, cap j ≤ n) → (∀ i, left i ≤ right i ∧ right i ≤ c) →
    let sight := fun i : I => Finset.univ.filter (fun j : C => left i ≤ j.val ∧ j.val < right i)
    let fits := fun (T : C → Finset N) => (∀ j, (T j).card ≤ cap j) ∧
      ∀ i u, need i ≤ ((sight i).filter (fun j => u ∈ T j)).card
    let cost := fun (T : C → Finset N) => ∑ j : C, (T j).card
    let score := fun (Q : Finset I) =>
      (∑ i ∈ Q, n * need i) -
      ∑ j : C, cap j * ((Q.filter (fun i => j ∈ sight i)).card - 1)
    let possible := ∀ i, n * need i ≤ ∑ j ∈ sight i, cap j
    ((∃ T, fits T) ↔ possible) ∧ (possible →
      ∃ (T : C → Finset N) (Q : Finset I), fits T ∧ cost T = score Q ∧
        (∀ U, fits U → cost T ≤ cost U) ∧ (∀ F, score F ≤ score Q))) := by
  classical
  dsimp only
  intro n c k hn cap l r demand hc bd
  have h := PEqualNP.Outside.L_meta_61193.solve_interval n c k hn cap l r demand hc bd
  simp only [PEqualNP.Outside.L_meta_61193.eligible, PEqualNP.Outside.L_meta_61193.value,
    PEqualNP.Outside.L_meta_61193.freq, PEqualNP.Outside.L_meta_61193.window,
    Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  convert! h using 0
  congr!
