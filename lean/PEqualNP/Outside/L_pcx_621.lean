import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_621

lemma step_difference (q k : ℕ) :
    ((q + 1 - k : ℕ) : ℤ) - ((q - k : ℕ) : ℤ) =
      if k ≤ q then 1 else 0 := by
  split_ifs <;> omega

lemma vertex_difference (a b p z : ℕ) :
    ((((p - a) + (p + z + 1 - (b + min p a)) : ℕ) : ℤ) -
      (((p - a) + (p + z - (b + min p a)) : ℕ) : ℤ)) -
    ((((p + 1 - a) + (p + z + 1 - (b + min (p + 1) a)) : ℕ) : ℤ) -
      (((p + 1 - a) + (p + z - (b + min (p + 1) a)) : ℕ) : ℤ)) =
      if p < a ∧ b = z then 1 else 0 := by
  push_cast
  have h₁ := step_difference (p + z) (b + min p a)
  have h₂ := step_difference (p + z) (b + min (p + 1) a)
  split_ifs at h₁ h₂ ⊢ <;> omega

lemma mixed_difference {α : Type*} (l : List α) (a b : α → ℕ) (p z : ℕ) :
    let C := fun p q => (l.map (fun v => (p - a v) + (q - (b v + min p (a v))))).sum
    ((C p (p + z + 1) : ℤ) - C p (p + z)) -
      ((C (p + 1) (p + z + 1) : ℤ) - C (p + 1) (p + z)) =
      ((l.countP (fun v => decide (p < a v ∧ b v = z))) : ℤ) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.countP_cons]
    have hv := vertex_difference (a v) (b v) p z
    dsimp only at ih ⊢
    split_ifs at hv ⊢ <;> simp_all <;> omega

def UnitHeight {α : Type*} (G : SimpleGraph α) (H : α → ℤ) : Prop :=
  ∀ v w, G.Adj v w → |H v - H w| = 1

lemma unitHeight_mod {α : Type*} {G : SimpleGraph α} {H : α → ℤ}
    (h : UnitHeight G H) : ∀ v w, G.Adj v w → H v % 3 ≠ H w % 3 := by
  intro v w hvw heq
  have hh := h v w hvw
  rw [abs_eq (by omega : (0 : ℤ) ≤ 1)] at hh
  rcases hh with hh | hh <;> omega

lemma remove_peak {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (H : α → ℤ) (x : α → ℕ)
    (hH : UnitHeight G H)
    (hx : UnitHeight G (fun v => H v + 2 * (x v : ℤ)))
    (hne : ∃ v, 0 < x v) :
    ∃ v, 0 < x v ∧ UnitHeight G
      (fun w => H w + 2 * ((Function.update x v (x v - 1)) w : ℤ)) := by
  classical
  let s := Finset.univ.filter (fun v => 0 < x v)
  have hs : s.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, by simp [s, hv]⟩
  obtain ⟨v, hv, hmax⟩ := s.exists_max_image (fun w => H w + 2 * (x w : ℤ)) hs
  have hvpos : 0 < x v := (Finset.mem_filter.mp hv).2
  refine ⟨v, hvpos, ?_⟩
  have peak : ∀ w, G.Adj v w → H w + 2 * (x w : ℤ) = H v + 2 * (x v : ℤ) - 1 := by
    intro w hadj
    have hh := hx v w hadj
    have hh₀ := hH v w hadj
    have hm : H w + 2 * (x w : ℤ) ≤ H v + 2 * (x v : ℤ) := by
      by_cases hw : 0 < x w
      · exact hmax w (by simp [s, hw])
      · have hwzero : x w = 0 := by omega
        simp only [hwzero, Nat.cast_zero, mul_zero, add_zero]
        have hbound := (abs_le.mp (le_of_eq hh₀)).1
        omega
    rw [abs_eq (by omega : (0 : ℤ) ≤ 1)] at hh
    rcases hh with hh | hh
    · dsimp only at hh
      omega
    · dsimp only at hh
      omega
  intro w z hwz
  by_cases hw : w = v
  · subst w
    have hz : z ≠ v := fun h => G.irrefl (h ▸ hwz)
    have hp := peak z hwz
    simp only [Function.update_self, Function.update_of_ne hz]
    have hvcast : ((x v - 1 : ℕ) : ℤ) = (x v : ℤ) - 1 := by omega
    rw [hvcast]
    have : H v + 2 * ((x v : ℤ) - 1) - (H z + 2 * (x z : ℤ)) = -1 := by omega
    rw [this]
    norm_num
  · by_cases hz : z = v
    · subst z
      have hp := peak w hwz.symm
      simp only [Function.update_self, Function.update_of_ne hw]
      have hvcast : ((x v - 1 : ℕ) : ℤ) = (x v : ℤ) - 1 := by omega
      rw [hvcast]
      have : H w + 2 * (x w : ℤ) - (H v + 2 * ((x v : ℤ) - 1)) = 1 := by omega
      rw [this]
      norm_num
    · simpa only [Function.update_of_ne hw, Function.update_of_ne hz] using hx w z hwz

lemma positive_schedule {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (H : α → ℤ) (x : α → ℕ)
    (hH : UnitHeight G H)
    (hx : UnitHeight G (fun v => H v + 2 * (x v : ℤ))) :
    ∃ u : List α, (∀ v, u.count v = x v) ∧
      u.length = ∑ v, x v ∧
      ∀ t ≤ u.length, UnitHeight G
        (fun v => H v + 2 * (((u.take t).count v : ℕ) : ℤ)) := by
  classical
  generalize hm : (∑ v, x v) = m
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    by_cases hz : ∀ v, x v = 0
    · refine ⟨[], ?_, ?_, ?_⟩
      · intro v; simp [hz]
      · simpa [hz] using hm
      · intro t ht; simpa using hH
    · have hne : ∃ v, 0 < x v := by push Not at hz; exact hz.imp fun v hv => Nat.pos_of_ne_zero hv
      obtain ⟨v, hv, hy⟩ := remove_peak G H x hH hx hne
      let y := Function.update x v (x v - 1)
      have hsum : (∑ w, y w) + 1 = ∑ w, x w := by
        have h₁ := Finset.sum_erase_add Finset.univ x (Finset.mem_univ v)
        have h₂ := Finset.sum_erase_add Finset.univ y (Finset.mem_univ v)
        have he : ∑ w ∈ Finset.univ.erase v, y w = ∑ w ∈ Finset.univ.erase v, x w := by
          apply Finset.sum_congr rfl
          intro w hw
          exact Function.update_of_ne (Finset.ne_of_mem_erase hw) _ _
        have hyv : y v = x v - 1 := Function.update_self _ _ _
        omega
      obtain ⟨u, hu, hlen, hprefix⟩ := ih (∑ w, y w) (by omega) y hy rfl
      refine ⟨u ++ [v], ?_, ?_, ?_⟩
      · intro w
        by_cases hw : w = v
        · subst w
          simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte, hu]
          dsimp [y]
          rw [Function.update_self]
          omega
        · simp [List.count_append, List.count_singleton, hu, y, hw, Ne.symm hw]
      · simp only [List.length_append, List.length_singleton, hlen]
        exact hsum.trans hm
      · intro t ht
        by_cases htu : t ≤ u.length
        · rw [List.take_append_of_le_length htu]
          exact hprefix t htu
        · have htfull : t = (u ++ [v]).length := by simp only [List.length_append, List.length_singleton] at ht ⊢; omega
          rw [htfull, List.take_length]
          have hc : ∀ w, (u ++ [v]).count w = x w := by
            intro w
            by_cases hw : w = v
            · subst w
              simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte, hu]
              dsimp [y]
              rw [Function.update_self]
              omega
            · simp [List.count_append, List.count_singleton, hu, y, hw, Ne.symm hw]
          simpa only [hc] using hx

lemma walk_height_data {α : Type*} {G : SimpleGraph α} {H : α → ℤ}
    (hH : UnitHeight G H) {u v : α} (p : G.Walk u v) :
    -(p.length : ℤ) ≤ H v - H u ∧ H v - H u ≤ (p.length : ℤ) ∧
      ((p.length : ℤ) + H v - H u) % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have hh := hH u w h
    rw [abs_eq (by omega : (0 : ℤ) ≤ 1)] at hh
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma distance_height_data {α : Type*} {G : SimpleGraph α} {H : α → ℤ}
    (hG : G.Connected) (hH : UnitHeight G H) (o v : α) :
    -(G.dist o v : ℤ) ≤ H v - H o ∧ H v - H o ≤ (G.dist o v : ℤ) ∧
      ((G.dist o v : ℤ) + H v - H o) % 2 = 0 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist o v
  simpa only [hp] using walk_height_data hH p

noncomputable def upDist {α : Type*} (G : SimpleGraph α) (H : α → ℤ) (o v : α) : ℕ :=
  (((G.dist o v : ℤ) + H v - H o) / 2).toNat

noncomputable def downDist {α : Type*} (G : SimpleGraph α) (H : α → ℤ) (o v : α) : ℕ :=
  G.dist o v - upDist G H o v

lemma coordinate_data {α : Type*} {G : SimpleGraph α} {H : α → ℤ}
    (hG : G.Connected) (hH : UnitHeight G H) (o v : α) :
    upDist G H o v + downDist G H o v = G.dist o v ∧
    (upDist G H o v : ℤ) - (downDist G H o v : ℤ) = H v - H o := by
  have hd := distance_height_data hG hH o v
  dsimp [upDist, downDist]
  omega

lemma coordinate_edge {α : Type*} {G : SimpleGraph α} {H : α → ℤ}
    (hG : G.Connected) (hH : UnitHeight G H) (o : α) {v w : α} (h : G.Adj v w) :
    (upDist G H o w = upDist G H o v + 1 ∧ downDist G H o w = downDist G H o v ∧ H w = H v + 1) ∨
    (upDist G H o v = upDist G H o w + 1 ∧ downDist G H o v = downDist G H o w ∧ H v = H w + 1) ∨
    (upDist G H o w = upDist G H o v ∧ downDist G H o w = downDist G H o v + 1 ∧ H v = H w + 1) ∨
    (upDist G H o w = upDist G H o v ∧ downDist G H o v = downDist G H o w + 1 ∧ H w = H v + 1) := by
  have hv := coordinate_data hG hH o v
  have hw := coordinate_data hG hH o w
  have hd := h.diff_dist_adj (u := o)
  have hh := hH v w h
  rw [abs_eq (by omega : (0 : ℤ) ≤ 1)] at hh
  omega

lemma up_target {α : Type*} {G : SimpleGraph α} {H : α → ℤ}
    (hG : G.Connected) (hH : UnitHeight G H) (o : α) (p : ℕ) :
    UnitHeight G (fun v => H v + 2 * ((p - upDist G H o v : ℕ) : ℤ)) := by
  intro v w h
  have he := coordinate_edge hG hH o h
  rcases he with ⟨ha, hb, hh⟩ | ⟨ha, hb, hh⟩ | ⟨ha, hb, hh⟩ | ⟨ha, hb, hh⟩
  all_goals
    apply (abs_eq (by omega : (0 : ℤ) ≤ 1)).mpr
    dsimp only
    omega

lemma two_block_target {α : Type*} {G : SimpleGraph α} {H : α → ℤ}
    (hG : G.Connected) (hH : UnitHeight G H) (o : α) (p q : ℕ) :
    UnitHeight G (fun v => H v + 2 * ((p - upDist G H o v : ℕ) : ℤ) -
      2 * ((q - (downDist G H o v + min p (upDist G H o v)) : ℕ) : ℤ)) := by
  intro v w h
  have he := coordinate_edge hG hH o h
  rcases he with ⟨ha, hb, hh⟩ | ⟨ha, hb, hh⟩ | ⟨ha, hb, hh⟩ | ⟨ha, hb, hh⟩
  all_goals
    apply (abs_eq (by omega : (0 : ℤ) ≤ 1)).mpr
    dsimp only
    omega

lemma unitHeight_neg {α : Type*} {G : SimpleGraph α} {H : α → ℤ}
    (h : UnitHeight G H) : UnitHeight G (fun v => -H v) := by
  intro v w hvw
  simpa only [neg_sub_neg, abs_sub_comm] using h v w hvw

def shift {α : Type*} [DecidableEq α] (u : List (α × Bool)) (v : α) : ℤ :=
  (u.map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum

lemma shift_append {α : Type*} [DecidableEq α] (u w : List (α × Bool)) (v : α) :
    shift (u ++ w) v = shift u v + shift w v := by
  simp [shift]

lemma shift_constant {α : Type*} [DecidableEq α] (u : List α) (v : α) (s : Bool) :
    shift (u.map (fun w => (w, s))) v = if s then (u.count v : ℤ) else -(u.count v : ℤ) := by
  induction u with
  | nil => simp [shift]
  | cons w u ih =>
    simp only [List.map_cons, shift, List.sum_cons] at ih ⊢
    by_cases hw : w = v
    · subst w; cases s <;> simp_all [List.count_cons, add_comm]
    · cases s <;> simp_all [List.count_cons, beq_iff_eq, Ne.symm hw]

lemma root_trace_constant {α : Type*} [DecidableEq α] (u : List α) (o : α) (s : Bool) :
    (((u.map (fun w => (w, s))).filter (fun e => e.1 == o)).map Prod.snd) =
      List.replicate (u.count o) s := by
  induction u with
  | nil => simp
  | cons w u ih =>
    by_cases hw : w = o
    · subst w
      simp [List.count_cons, ih, List.replicate_succ]
    · simp [List.count_cons, hw, ih, beq_iff_eq, Ne.symm hw]

lemma schedules_to_moves {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (H : α → ℤ) (o : α) (x y : α → ℕ)
    (hH : UnitHeight G H)
    (hx : UnitHeight G (fun v => H v + 2 * (x v : ℤ)))
    (hy : UnitHeight G (fun v => H v + 2 * (x v : ℤ) - 2 * (y v : ℤ))) :
    ∃ u : List (α × Bool),
      u.length = (∑ v, x v) + ∑ v, y v ∧
      (u.filter (fun e => e.1 == o)).map Prod.snd =
        List.replicate (x o) true ++ List.replicate (y o) false ∧
      ∀ t ≤ u.length, UnitHeight G (fun v => H v + 2 * shift (u.take t) v) := by
  obtain ⟨u, hu, hlen, hpref⟩ := positive_schedule G H x hH hx
  let K := fun v => -(H v + 2 * (x v : ℤ))
  have hK : UnitHeight G K := unitHeight_neg hx
  have hyK : UnitHeight G (fun v => K v + 2 * (y v : ℤ)) := by
    have hneg := unitHeight_neg hy
    convert hneg using 1 <;> dsimp [K] <;> congr 1 <;> funext v <;> ring
  obtain ⟨w, hw, hwlen, hwpref⟩ := positive_schedule G K y hK hyK
  refine ⟨u.map (fun v => (v, true)) ++ w.map (fun v => (v, false)), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map, hlen, hwlen]
  · simp only [List.filter_append, List.map_append, root_trace_constant, hu, hw]
  · intro t ht
    by_cases htu : t ≤ u.length
    · rw [List.take_append_of_le_length (by simpa using htu), ← List.map_take]
      have h := hpref t htu
      simpa only [shift_constant, ↓reduceIte] using h
    · have hle : u.length ≤ t := by omega
      rw [List.take_append, List.length_map, List.take_of_length_le (by simpa using hle), ← List.map_take]
      have htw : t - u.length ≤ w.length := by
        simp only [List.length_append, List.length_map] at ht
        omega
      have h := unitHeight_neg (hwpref (t - u.length) htw)
      have heq : (fun v => H v + 2 * shift
          (u.map (fun v => (v, true)) ++ (w.take (t - u.length)).map (fun v => (v, false))) v) =
          (fun v => -(K v + 2 * (((w.take (t - u.length)).count v : ℕ) : ℤ))) := by
        funext v
        simp only [shift_append, shift_constant, ↓reduceIte, hu]
        dsimp [K]
        ring
      rw [heq]
      exact h

lemma shift_cons {α : Type*} [DecidableEq α] (e : α × Bool) (u : List (α × Bool)) (v : α) :
    shift (e :: u) v = (if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0) + shift u v := by
  rfl

lemma shift_counts {α : Type*} [DecidableEq α] (u : List (α × Bool)) (v : α) :
    shift u v = (u.count (v, true) : ℤ) - (u.count (v, false) : ℤ) := by
  induction u with
  | nil => simp [shift]
  | cons e u ih =>
    obtain ⟨w, s⟩ := e
    rw [shift_cons, ih]
    by_cases hw : w = v
    · subst w; cases s <;> simp [List.count_cons] <;> omega
    · cases s <;> simp [List.count_cons, hw, Ne.symm hw, beq_iff_eq, Prod.mk.injEq]

lemma shift_trace {α : Type*} [DecidableEq α] (u : List (α × Bool)) (o : α) :
    shift u o = (((u.filter (fun e => e.1 == o)).map Prod.snd).map
      (fun s => if s then (1 : ℤ) else -1)).sum := by
  induction u with
  | nil => simp [shift]
  | cons e u ih =>
    rw [shift_cons]
    by_cases he : e.1 = o
    · simp [he, ih]
    · simp [he, ih]

lemma final_shift {α : Type*} [DecidableEq α] (u : List (α × Bool)) (o : α) (p q : ℕ)
    (h : (u.filter (fun e => e.1 == o)).map Prod.snd =
      List.replicate p true ++ List.replicate q false) :
    shift u o = (p : ℤ) - (q : ℤ) := by
  rw [shift_trace, h]
  simp
  ring

lemma root_peak {α : Type*} [DecidableEq α] (u : List (α × Bool)) (o : α) (p q : ℕ)
    (h : (u.filter (fun e => e.1 == o)).map Prod.snd =
      List.replicate p true ++ List.replicate q false) :
    ∃ t ≤ u.length, shift (u.take t) o = (p : ℤ) := by
  induction u generalizing p with
  | nil =>
    have hp : p = 0 := by
      have hl := congrArg List.length h
      simp only [List.filter_nil, List.map_nil, List.length_nil, List.length_append,
        List.length_replicate] at hl
      omega
    subst p
    exact ⟨0, by simp, by simp [shift]⟩
  | cons e u ih =>
    by_cases hp : p = 0
    · subst p; exact ⟨0, by simp, by simp [shift]⟩
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    by_cases he : e.1 = o
    · have hh : e.2 = true ∧ (u.filter (fun e => e.1 == o)).map Prod.snd =
          List.replicate p true ++ List.replicate q false := by
        simpa [he, List.replicate_succ] using h
      obtain ⟨t, ht, hs⟩ := ih p hh.2
      refine ⟨t + 1, by simpa using Nat.succ_le_succ ht, ?_⟩
      simp only [List.take_succ_cons, shift_cons, he, ↓reduceIte, hh.1, hs, Nat.cast_add, Nat.cast_one]
      omega
    · have hh : (u.filter (fun e => e.1 == o)).map Prod.snd =
          List.replicate (p + 1) true ++ List.replicate q false := by simpa [he] using h
      obtain ⟨t, ht, hs⟩ := ih (p + 1) hh
      refine ⟨t + 1, by simpa using Nat.succ_le_succ ht, ?_⟩
      simpa [List.take_succ_cons, shift_cons, he] using hs

lemma move_preserves_unit {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {H : α → ℤ} (hH : UnitHeight G H) (e : α × Bool)
    (hc : ∀ v w, G.Adj v w →
      (H v + 2 * (if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)) % 3 ≠
      (H w + 2 * (if e.1 = w then (if e.2 then (1 : ℤ) else -1) else 0)) % 3) :
    UnitHeight G (fun v => H v + 2 * (if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)) := by
  intro v w hvw
  have hh := hH v w hvw
  have hne := hc v w hvw
  have hdistinct : v ≠ w := hvw.ne
  rw [abs_eq (by omega : (0 : ℤ) ≤ 1)] at hh ⊢
  dsimp only
  split_ifs at hne ⊢ <;> cases hs : e.2 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at * <;> omega

lemma trace_lifts {α : Type*} [DecidableEq α] (G : SimpleGraph α) (H : α → ℤ)
    (hH : UnitHeight G H) (u : List (α × Bool))
    (hc : ∀ t ≤ u.length, ∀ v w, G.Adj v w →
      (H v + 2 * shift (u.take t) v) % 3 ≠ (H w + 2 * shift (u.take t) w) % 3) :
    ∀ t ≤ u.length, UnitHeight G (fun v => H v + 2 * shift (u.take t) v) := by
  intro t ht
  induction t with
  | zero => simpa [shift] using hH
  | succ t ih =>
    have ht' : t ≤ u.length := by omega
    have hprev := ih ht'
    have hlt : t < u.length := by omega
    have heq : u.take (t + 1) = u.take t ++ [u[t]] := List.take_succ_eq_append_getElem hlt
    have hc' := hc (t + 1) ht
    rw [heq] at hc' ⊢
    have hh := move_preserves_unit hprev u[t]
    have hfun : (fun v => H v + 2 * shift (u.take t ++ [u[t]]) v) =
        (fun v => (H v + 2 * shift (u.take t) v) +
          2 * (if (u[t]).1 = v then (if (u[t]).2 then (1 : ℤ) else -1) else 0)) := by
      funext v
      rw [shift_append]
      simp only [shift, List.map_singleton, List.sum_singleton]
      ring
    rw [hfun]
    apply hh
    intro v w hvw
    have h := hc' v w hvw
    have hv := congrFun hfun v
    have hw := congrFun hfun w
    rwa [hv, hw] at h

lemma shifted_bounds {α : Type*} {G : SimpleGraph α} {H : α → ℤ}
    (hG : G.Connected) (hH : UnitHeight G H) (o v : α) (f : α → ℤ)
    (hf : UnitHeight G (fun v => H v + 2 * f v)) :
    f o - (upDist G H o v : ℤ) ≤ f v ∧
      f v ≤ f o + (downDist G H o v : ℤ) := by
  have hd := distance_height_data hG hf o v
  have hv := coordinate_data hG hH o v
  omega

lemma count_take_le {α : Type*} [DecidableEq α] (u : List α) (e : α) (t : ℕ) :
    (u.take t).count e ≤ u.count e := by
  have h := congrArg (List.count e) (List.take_append_drop t u)
  simp only [List.count_append] at h
  omega

lemma vertex_lower_bound {α : Type*} [DecidableEq α] {G : SimpleGraph α} {H : α → ℤ}
    (hG : G.Connected) (hH : UnitHeight G H) (o : α) (p q : ℕ)
    (u : List (α × Bool))
    (htrace : (u.filter (fun e => e.1 == o)).map Prod.snd =
      List.replicate p true ++ List.replicate q false)
    (hc : ∀ t ≤ u.length, ∀ v w, G.Adj v w →
      (H v + 2 * shift (u.take t) v) % 3 ≠ (H w + 2 * shift (u.take t) w) % 3)
    (v : α) :
    (p - upDist G H o v) + (q - (downDist G H o v + min p (upDist G H o v))) ≤
      u.count (v, true) + u.count (v, false) := by
  have hunit := trace_lifts G H hH u hc
  obtain ⟨t, ht, hpeak⟩ := root_peak u o p q htrace
  have hp := shifted_bounds hG hH o v (shift (u.take t)) (hunit t ht)
  rw [hpeak] at hp
  have hf := shifted_bounds hG hH o v (shift u) (by simpa using hunit u.length (le_refl _))
  rw [final_shift u o p q htrace] at hf
  have hcount := count_take_le u (v, true) t
  rw [shift_counts] at hp hf
  omega

lemma length_eq_counts {α : Type*} [Fintype α] [DecidableEq α] (u : List (α × Bool)) :
    u.length = ∑ v, (u.count (v, true) + u.count (v, false)) := by
  have h := Multiset.sum_count_eq_card (s := Finset.univ) (m := (u : Multiset (α × Bool)))
    (by simp)
  simpa [Fintype.sum_prod_type, Fintype.sum_bool, add_comm] using h.symm

lemma total_lower_bound {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    (hG : G.Connected) (hH : UnitHeight G H) (o : Fin n) (p q : ℕ)
    (u : List (Fin n × Bool))
    (htrace : (u.filter (fun e => e.1 == o)).map Prod.snd =
      List.replicate p true ++ List.replicate q false)
    (hc : ∀ t ≤ u.length, ∀ v w, G.Adj v w →
      (H v + 2 * shift (u.take t) v) % 3 ≠ (H w + 2 * shift (u.take t) w) % 3) :
    ((List.finRange n).map (fun v => (p - upDist G H o v) +
      (q - (downDist G H o v + min p (upDist G H o v))))).sum ≤ u.length := by
  rw [← Fin.sum_univ_def, length_eq_counts]
  exact Finset.sum_le_sum (fun v hv => vertex_lower_bound hG hH o p q u htrace hc v)

lemma exists_shortest {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    (hG : G.Connected) (hH : UnitHeight G H) (o : Fin n) (p q : ℕ) :
    ∃ u : List (Fin n × Bool),
      u.length = ((List.finRange n).map (fun v => (p - upDist G H o v) +
        (q - (downDist G H o v + min p (upDist G H o v))))).sum ∧
      (u.filter (fun e => e.1 == o)).map Prod.snd =
        List.replicate p true ++ List.replicate q false ∧
      ∀ t ≤ u.length, ∀ v w, G.Adj v w →
        (H v + 2 * shift (u.take t) v) % 3 ≠ (H w + 2 * shift (u.take t) w) % 3 := by
  classical
  obtain ⟨u, hlen, htrace, hunit⟩ := schedules_to_moves G H o
    (fun v => p - upDist G H o v)
    (fun v => q - (downDist G H o v + min p (upDist G H o v)))
    hH (up_target hG hH o p) (two_block_target hG hH o p q)
  refine ⟨u, ?_, ?_, ?_⟩
  · simpa only [← Fin.sum_univ_def, Finset.sum_add_distrib] using hlen
  · simpa [upDist, downDist] using htrace
  · intro t ht
    exact unitHeight_mod (hunit t ht)

end PEqualNP.Outside.L_pcx_621

theorem PEqualNP.Outside.L_pcx_621 : (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ),
  G.Connected → (∀ v w, G.Adj v w → |H v-H w| = 1) →
  let a := fun v => (((G.dist o v : ℤ) + H v - H o) / 2).toNat
  let b := fun v => G.dist o v - a v
  let C := fun (p q : ℕ) => ((List.finRange n).map (fun v =>
    (p-a v) + (q-(b v+min p (a v))))).sum
  let delta := fun p q => (C p (q+1) : ℤ) - (C p q : ℤ)
  (∀ p q budget : ℕ,
    (∃ u : List (Fin n × Bool), u.length ≤ budget ∧
      (u.filter (fun e => e.1 == o)).map Prod.snd =
        List.replicate p true ++ List.replicate q false ∧
      ∀ t ≤ u.length,
        let c := fun v => (H v + 2 * ((u.take t).map (fun e =>
          if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum) % 3
        ∀ v w, G.Adj v w → c v ≠ c w) ↔ C p q ≤ budget) ∧
  ∀ p z : ℕ, delta p (p+z) - delta (p+1) (p+z) =
    (((List.finRange n).countP (fun v => decide (p < a v ∧ b v = z))) : ℤ)) := by
  classical
  intro n G o H hG hH
  dsimp only
  constructor
  · intro p q budget
    constructor
    · rintro ⟨u, hlen, htrace, hc⟩
      exact (PEqualNP.Outside.L_pcx_621.total_lower_bound hG hH o p q u htrace hc).trans hlen
    · intro hbudget
      obtain ⟨u, hlen, htrace, hc⟩ := PEqualNP.Outside.L_pcx_621.exists_shortest hG hH o p q
      exact ⟨u, hlen.trans_le hbudget, htrace, hc⟩
  · intro p z
    exact PEqualNP.Outside.L_pcx_621.mixed_difference (List.finRange n) _ _ p z
