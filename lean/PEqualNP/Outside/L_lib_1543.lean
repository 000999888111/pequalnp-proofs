import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1543_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

/-! ## Girth of the joined graph -/

section Girth
open SimpleGraph

theorem tri_isCycle {V : Type} {J : SimpleGraph V} {x y z : V} (h1 : J.Adj x y) (h2 : J.Adj y z)
    (h3 : J.Adj z x) : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).IsCycle := by
  have e1 := h1.ne
  have e2 := h2.ne
  have e3 := h3.ne
  rw [Walk.cons_isCycle_iff]
  simp [Walk.cons_isPath_iff, e1, e2, e3, e1.symm, e3.symm]

theorem quad_isCycle {V : Type} {J : SimpleGraph V} {x y z w : V} (h1 : J.Adj x y)
    (h2 : J.Adj y z) (h3 : J.Adj z w) (h4 : J.Adj w x) (hxz : x ≠ z) (hyw : y ≠ w) :
    (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).IsCycle := by
  have e1 := h1.ne
  have e2 := h2.ne
  have e3 := h3.ne
  have e4 := h4.ne
  rw [Walk.cons_isCycle_iff]
  simp [Walk.cons_isPath_iff, e1, e2, e3, e4, e1.symm, e4.symm, hxz, hxz.symm, hyw]

variable {n c : ℕ} {P : Finset (Fin n)} {cls : Fin n → Fin c} {I H G : SimpleGraph (Fin n)}

theorem toH (hI : ∀ u v, I.Adj u v → (u ∈ P ∧ v ∉ P) ∨ (v ∈ P ∧ u ∉ P))
    (hG : ∀ u v, G.Adj u v ↔ I.Adj u v ∨ H.Adj u v)
    {u v : Fin n} (hu : u ∉ P) (hv : v ∉ P) (h : G.Adj u v) : H.Adj u v := by
  rcases (hG u v).1 h with h' | h'
  · rcases hI u v h' with h'' | h''
    · exact absurd h''.1 hu
    · exact absurd h''.1 hv
  · exact h'

theorem tri_P (hI : ∀ u v, I.Adj u v → (u ∈ P ∧ v ∉ P) ∨ (v ∈ P ∧ u ∉ P))
    (hH : ∀ u v, H.Adj u v → u ∉ P ∧ v ∉ P ∧ cls u = cls v)
    (hP : ∀ p ∈ P, ∀ u v, I.Adj p u → I.Adj p v → cls u = cls v → u = v)
    (hG : ∀ u v, G.Adj u v ↔ I.Adj u v ∨ H.Adj u v)
    {x y z : Fin n} (hx : x ∈ P) (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj z x) : False := by
  have hxy : I.Adj x y := by
    rcases (hG x y).1 h1 with h | h
    · exact h
    · exact absurd hx (hH x y h).1
  have hxz : I.Adj x z := by
    rcases (hG z x).1 h3 with h | h
    · exact h.symm
    · exact absurd hx (hH z x h).2.1
  have hy : y ∉ P := by
    rcases hI x y hxy with h | h
    · exact h.2
    · exact absurd hx h.2
  have hz : z ∉ P := by
    rcases hI x z hxz with h | h
    · exact h.2
    · exact absurd hx h.2
  have hyz : H.Adj y z := toH hI hG hy hz h2
  exact h2.ne (hP x hx y z hxy hxz (hH y z hyz).2.2)

theorem tri_contra (hI : ∀ u v, I.Adj u v → (u ∈ P ∧ v ∉ P) ∨ (v ∈ P ∧ u ∉ P))
    (hH : ∀ u v, H.Adj u v → u ∉ P ∧ v ∉ P ∧ cls u = cls v)
    (hP : ∀ p ∈ P, ∀ u v, I.Adj p u → I.Adj p v → cls u = cls v → u = v)
    (gH : ∀ (v : Fin n) (p : H.Walk v v), p.IsCycle → 5 ≤ p.length)
    (hG : ∀ u v, G.Adj u v ↔ I.Adj u v ∨ H.Adj u v)
    {x y z : Fin n} (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj z x) : False := by
  by_cases hx : x ∈ P
  · exact tri_P hI hH hP hG hx h1 h2 h3
  by_cases hy : y ∈ P
  · exact tri_P hI hH hP hG hy h2 h3 h1
  by_cases hz : z ∈ P
  · exact tri_P hI hH hP hG hz h3 h1 h2
  have := gH x _ (tri_isCycle (toH hI hG hx hy h1) (toH hI hG hy hz h2) (toH hI hG hz hx h3))
  simp at this

theorem quad_P (hI : ∀ u v, I.Adj u v → (u ∈ P ∧ v ∉ P) ∨ (v ∈ P ∧ u ∉ P))
    (hH : ∀ u v, H.Adj u v → u ∉ P ∧ v ∉ P ∧ cls u = cls v)
    (hP : ∀ p ∈ P, ∀ u v, I.Adj p u → I.Adj p v → cls u = cls v → u = v)
    (gI : ∀ (v : Fin n) (p : I.Walk v v), p.IsCycle → 5 ≤ p.length)
    (hG : ∀ u v, G.Adj u v ↔ I.Adj u v ∨ H.Adj u v)
    {x y z w : Fin n} (hx : x ∈ P) (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj z w)
    (h4 : G.Adj w x) (hxz : x ≠ z) (hyw : y ≠ w) : False := by
  have hxy : I.Adj x y := by
    rcases (hG x y).1 h1 with h | h
    · exact h
    · exact absurd hx (hH x y h).1
  have hwx : I.Adj w x := by
    rcases (hG w x).1 h4 with h | h
    · exact h
    · exact absurd hx (hH w x h).2.1
  have hy : y ∉ P := by
    rcases hI x y hxy with h | h
    · exact h.2
    · exact absurd hx h.2
  have hw : w ∉ P := by
    rcases hI w x hwx with h | h
    · exact absurd hx h.2
    · exact h.2
  by_cases hz : z ∈ P
  · have hyz : I.Adj y z := by
      rcases (hG y z).1 h2 with h | h
      · exact h
      · exact absurd hz (hH y z h).2.1
    have hzw : I.Adj z w := by
      rcases (hG z w).1 h3 with h | h
      · exact h
      · exact absurd hz (hH z w h).1
    have := gI x _ (quad_isCycle hxy hyz hzw hwx hxz hyw)
    simp at this
  · have hyz := toH hI hG hy hz h2
    have hzw := toH hI hG hz hw h3
    exact hyw (hP x hx y w hxy hwx.symm ((hH y z hyz).2.2.trans (hH z w hzw).2.2))

theorem quad_contra (hI : ∀ u v, I.Adj u v → (u ∈ P ∧ v ∉ P) ∨ (v ∈ P ∧ u ∉ P))
    (hH : ∀ u v, H.Adj u v → u ∉ P ∧ v ∉ P ∧ cls u = cls v)
    (hP : ∀ p ∈ P, ∀ u v, I.Adj p u → I.Adj p v → cls u = cls v → u = v)
    (gI : ∀ (v : Fin n) (p : I.Walk v v), p.IsCycle → 5 ≤ p.length)
    (gH : ∀ (v : Fin n) (p : H.Walk v v), p.IsCycle → 5 ≤ p.length)
    (hG : ∀ u v, G.Adj u v ↔ I.Adj u v ∨ H.Adj u v)
    {x y z w : Fin n} (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj z w)
    (h4 : G.Adj w x) (hxz : x ≠ z) (hyw : y ≠ w) : False := by
  by_cases hx : x ∈ P
  · exact quad_P hI hH hP gI hG hx h1 h2 h3 h4 hxz hyw
  by_cases hy : y ∈ P
  · exact quad_P hI hH hP gI hG hy h2 h3 h4 h1 hyw hxz.symm
  by_cases hz : z ∈ P
  · exact quad_P hI hH hP gI hG hz h3 h4 h1 h2 hxz.symm hyw.symm
  by_cases hw : w ∈ P
  · exact quad_P hI hH hP gI hG hw h4 h1 h2 h3 hyw.symm hxz
  have := gH x _ (quad_isCycle (toH hI hG hx hy h1) (toH hI hG hy hz h2) (toH hI hG hz hw h3)
    (toH hI hG hw hx h4) hxz hyw)
  simp at this

theorem girth_join (hI : ∀ u v, I.Adj u v → (u ∈ P ∧ v ∉ P) ∨ (v ∈ P ∧ u ∉ P))
    (hH : ∀ u v, H.Adj u v → u ∉ P ∧ v ∉ P ∧ cls u = cls v)
    (hP : ∀ p ∈ P, ∀ u v, I.Adj p u → I.Adj p v → cls u = cls v → u = v)
    (gI : ∀ (v : Fin n) (p : I.Walk v v), p.IsCycle → 5 ≤ p.length)
    (gH : ∀ (v : Fin n) (p : H.Walk v v), p.IsCycle → 5 ≤ p.length)
    (hG : ∀ u v, G.Adj u v ↔ I.Adj u v ∨ H.Adj u v) :
    ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 5 ≤ p.length := by
  intro v p hc
  have h3 := hc.isCircuit.three_le_length
  by_contra hlt0
  have hlt : p.length < 5 := Nat.lt_of_not_le hlt0
  cases p with
  | nil => simp at h3
  | cons ha p =>
    cases p with
    | nil => simp at h3
    | cons hb p =>
      cases p with
      | nil => simp at h3
      | cons hc' p =>
        cases p with
        | nil => exact tri_contra hI hH hP gH hG ha hb hc'
        | cons hd p =>
          cases p with
          | nil =>
            have hnd := hc.support_nodup
            simp at hnd
            refine quad_contra hI hH hP gI gH hG ha hb hc' hd ?_ ?_
            · intro h
              subst h
              simp at hnd
            · intro h
              subst h
              simp at hnd
          | cons he p =>
            simp at hlt
            omega

end Girth

/-! ## Joining two detector circuits -/

section Circ

def stepF (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stepF x := rfl

theorem foldl_length (gs : List Gate) (x : List Bool) :
    (gs.foldl stepF x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [stepF, List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_getD_lt (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (gs.foldl stepF x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp only [stepF, List.length_append, List.length_singleton]; omega)]
    simp only [stepF]
    rw [List.getD_append _ _ _ _ hi]

def shiftW (n k w : ℕ) : ℕ := if w < n then w else w + k

def shiftG (n k : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (shiftW n k)⟩

theorem shift_spec (n k : ℕ) (x0 WA : List Bool) (hx0 : x0.length = n) (hWA : WA.length = n + k)
    (hagree : ∀ i < n, WA.getD i false = x0.getD i false) :
    ∀ gs : List Gate, (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n + j) →
      ∀ w < n + gs.length,
        ((gs.map (shiftG n k)).foldl stepF WA).getD (shiftW n k w) false =
          (gs.foldl stepF x0).getD w false := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ w hw
    simp only [List.length_nil, add_zero] at hw
    simp only [List.map_nil, List.foldl_nil]
    simp only [shiftW, hw, ↓reduceIte]
    exact hagree w hw
  | append_singleton gs g ih =>
    intro hrb w hw
    have hrb_pre : ∀ j < gs.length, ∀ u ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, u < n + j := by
      intro j hj u hu
      have h1 := hrb j (by simp only [List.length_append, List.length_singleton]; omega) u
      rw [List.getD_append _ _ _ _ hj] at h1
      exact h1 hu
    have hrb_last : ∀ u ∈ g.inputs, u < n + gs.length := by
      intro u hu
      have h1 := hrb gs.length (by simp) u
      rw [List.getD_append_right _ _ _ _ le_rfl] at h1
      simp only [Nat.sub_self, List.getD_cons_zero] at h1
      exact h1 hu
    have hlenL : ((gs.map (shiftG n k)).foldl stepF WA).length = n + k + gs.length := by
      rw [foldl_length, hWA, List.length_map]
    have hlenR : (gs.foldl stepF x0).length = n + gs.length := by
      rw [foldl_length, hx0]
    rw [List.map_append, List.foldl_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    simp only [List.length_append, List.length_singleton] at hw
    by_cases hw_pre : w < n + gs.length
    · have hsh : shiftW n k w < n + k + gs.length := by
        unfold shiftW
        split_ifs <;> omega
      simp only [stepF]
      rw [List.getD_append _ _ _ _ (by rw [hlenL]; exact hsh),
        List.getD_append _ _ _ _ (by rw [hlenR]; exact hw_pre)]
      exact ih hrb_pre w hw_pre
    · have hw_eq : w = n + gs.length := by omega
      subst hw_eq
      have hsh : shiftW n k (n + gs.length) = n + k + gs.length := by
        unfold shiftW
        split_ifs <;> omega
      simp only [stepF]
      rw [hsh, List.getD_append_right _ _ _ _ (by rw [hlenL]),
        List.getD_append_right _ _ _ _ (by rw [hlenR])]
      rw [hlenL, hlenR, Nat.sub_self, Nat.sub_self]
      simp only [List.getD_cons_zero, shiftG, List.map_map]
      congr 1
      refine List.map_congr_left (fun u hu => ?_)
      exact ih hrb_pre u (hrb_last u hu)

def joinC (n : ℕ) (A B : Circuit) : Circuit :=
  ⟨(A.gates ++ B.gates.map (shiftG n A.gates.length)) ++
      [⟨GateOp.or, [A.output, shiftW n A.gates.length B.output]⟩],
    n + A.gates.length + B.gates.length⟩

theorem joinC_size (n : ℕ) (A B : Circuit) : (joinC n A B).size = A.size + B.size + 1 := by
  simp only [joinC, Circuit.size, List.length_append, List.length_map, List.length_singleton]

theorem joinC_output (n : ℕ) (A B : Circuit) : (joinC n A B).output < n + (joinC n A B).size := by
  simp [joinC, Circuit.size]
  omega

theorem joinC_mono (n : ℕ) (A B : Circuit) (hA : Monotone2 A) (hB : Monotone2 B) :
    Monotone2 (joinC n A B) := by
  intro g hg
  simp only [joinC, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with (hg | ⟨g0, hg0, rfl⟩) | rfl
  · exact hA g hg
  · exact ⟨(hB g0 hg0).1, by simp [shiftG, (hB g0 hg0).2]⟩
  · exact ⟨by simp, by simp⟩

theorem joinC_reads (n : ℕ) (A B : Circuit) (hA : ReadsBack n A) (hB : ReadsBack n B)
    (hAo : A.output < n + A.size) (hBo : B.output < n + B.size) :
    ReadsBack n (joinC n A B) := by
  simp only [Circuit.size] at hAo hBo
  intro j hj i hi
  simp only [gateAt, joinC] at hj hi
  have hlen1 : (A.gates ++ B.gates.map (shiftG n A.gates.length)).length =
      A.gates.length + B.gates.length := by simp
  simp only [List.length_append, List.length_map, List.length_singleton] at hj
  by_cases h1 : j < A.gates.length + B.gates.length
  · rw [List.getD_append _ _ _ _ (by rw [hlen1]; exact h1)] at hi
    by_cases h2 : j < A.gates.length
    · rw [List.getD_append _ _ _ _ h2] at hi
      exact hA j h2 i hi
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      have hj2 : j - A.gates.length < B.gates.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hj2),
        List.getElem_map] at hi
      simp only [shiftG, List.mem_map] at hi
      obtain ⟨i0, hi0, rfl⟩ := hi
      have := hB (j - A.gates.length) hj2 i0
        (by rw [gateAt, List.getD_eq_getElem _ _ hj2]; exact hi0)
      unfold shiftW
      split_ifs <;> omega
  · have hj' : j = A.gates.length + B.gates.length := by omega
    subst hj'
    rw [List.getD_append_right _ _ _ _ (by rw [hlen1]), hlen1, Nat.sub_self] at hi
    simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · omega
    · unfold shiftW
      split_ifs <;> omega

theorem joinC_fun (n : ℕ) (A B : Circuit) (hB : ReadsBack n B)
    (hAo : A.output < n + A.size) (hBo : B.output < n + B.size) :
    circuitFun n (joinC n A B) = fun x => circuitFun n A x || circuitFun n B x := by
  simp only [Circuit.size] at hAo hBo
  funext x
  simp only [circuitFun, Circuit.eval, wires_eq]
  have hx0 : (List.ofFn x).length = n := by simp
  have hWA : (A.gates.foldl stepF (List.ofFn x)).length = n + A.gates.length := by
    rw [foldl_length, hx0]
  have hagree : ∀ i < n, (A.gates.foldl stepF (List.ofFn x)).getD i false =
      (List.ofFn x).getD i false := fun i hi => foldl_getD_lt _ _ _ (by omega)
  have hsp := shift_spec n A.gates.length (List.ofFn x) _ hx0 hWA hagree B.gates
    (fun j hj i hi => hB j hj i hi) B.output hBo
  have hpre := foldl_getD_lt (B.gates.map (shiftG n A.gates.length))
    (A.gates.foldl stepF (List.ofFn x)) A.output (by rw [hWA]; exact hAo)
  have hlenWB : ((B.gates.map (shiftG n A.gates.length)).foldl stepF
      (A.gates.foldl stepF (List.ofFn x))).length = n + A.gates.length + B.gates.length := by
    rw [foldl_length, hWA, List.length_map]
  simp only [joinC, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [stepF]
  rw [List.getD_append_right _ _ _ _ (by rw [hlenWB]), hlenWB, Nat.sub_self, List.getD_cons_zero]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false,
    id_eq]
  rw [hsp, hpre]

end Circ

/-! ## Independent sets -/

theorem part3 {n c : ℕ} [inst : ∀ Q : Prop, Decidable Q] (P : Finset (Fin n))
    (cls : Fin n → Fin c) (I H G : SimpleGraph (Fin n))
    (hG : ∀ u v, G.Adj u v ↔ I.Adj u v ∨ H.Adj u v) (b : Fin c → ℕ)
    (hb : ∀ i (T : Finset (Fin n)), (∀ v ∈ T, v ∉ P ∧ cls v = i) →
      (∀ u ∈ T, ∀ v ∈ T, ¬ H.Adj u v) → T.card ≤ b i)
    (S : Finset (Fin n)) (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    S.card ≤ (S ∩ P).card + ∑ i : Fin c,
        min (b i) ((Finset.univ.filter (fun v : Fin n =>
          v ∉ P ∧ cls v = i ∧ ∀ p ∈ S ∩ P, ¬ I.Adj p v)).card) := by
  have h1 : S.card = (S ∩ P).card + (S \ P).card := (Finset.card_inter_add_card_sdiff S P).symm
  have h2 : (S \ P).card = ∑ i : Fin c, ((S \ P).filter (fun v => cls v = i)).card :=
    Finset.card_eq_sum_card_fiberwise (by intro v _; simp)
  rw [h1, h2]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  apply le_min
  · apply hb i
    · intro v hv
      rw [Finset.mem_filter, Finset.mem_sdiff] at hv
      exact ⟨hv.1.2, hv.2⟩
    · intro u hu v hv huv
      rw [Finset.mem_filter, Finset.mem_sdiff] at hu hv
      exact hS u hu.1.1 v hv.1.1 ((hG u v).2 (Or.inr huv))
  · apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_filter, Finset.mem_sdiff] at hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hv.1.2, hv.2, ?_⟩
    intro p hp hpv
    rw [Finset.mem_inter] at hp
    exact hS p hp.1 v hv.1.1 ((hG p v).2 (Or.inl hpv))

end PEqualNP.Outside.L_lib_1543_aux

theorem PEqualNP.Outside.L_lib_1543 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n c : Nat) (P : Finset (Fin n)) (cls : Fin n → Fin c)
  (I H G : SimpleGraph (Fin n)),
  let girthFive := fun (J : SimpleGraph (Fin n)) =>
    ∀ (v : Fin n) (p : J.Walk v v), p.IsCycle → 5 ≤ p.length
  let detects := fun (J : SimpleGraph (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧ C.output < n+C.size ∧
    PEqualNP.MetaComplexity.circuitFun n C =
      (fun x : Fin n → Bool => decide (∃ u v, J.Adj u v ∧ x u = true ∧ x v = true))
  (∀ u v, I.Adj u v → (u ∈ P ∧ v ∉ P) ∨ (v ∈ P ∧ u ∉ P)) →
  (∀ u v, H.Adj u v → u ∉ P ∧ v ∉ P ∧ cls u = cls v) →
  (∀ p ∈ P, ∀ u v, I.Adj p u → I.Adj p v → cls u = cls v → u = v) →
  girthFive I → girthFive H → (∀ u v, G.Adj u v ↔ I.Adj u v ∨ H.Adj u v) →
  girthFive G ∧
  (∀ A B, detects I A → detects H B →
    ∃ C, detects G C ∧ C.size = A.size+B.size+1) ∧
  ∀ b : Fin c → Nat,
    (∀ i (T : Finset (Fin n)), (∀ v ∈ T, v ∉ P ∧ cls v = i) →
      (∀ u ∈ T, ∀ v ∈ T, ¬ H.Adj u v) → T.card ≤ b i) →
    ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      S.card ≤ (S ∩ P).card + ∑ i : Fin c,
        min (b i) ((Finset.univ.filter (fun v : Fin n =>
          v ∉ P ∧ cls v = i ∧ ∀ p ∈ S ∩ P, ¬ I.Adj p v)).card) := by
  intro n c P cls I H G
  dsimp only
  intro hI hH hP gI gH hG
  refine ⟨L_lib_1543_aux.girth_join hI hH hP gI gH hG, ?_, ?_⟩
  · intro A B hA hB
    obtain ⟨hAm, hAr, hAo, hAf⟩ := hA
    obtain ⟨hBm, hBr, hBo, hBf⟩ := hB
    refine ⟨L_lib_1543_aux.joinC n A B, ⟨L_lib_1543_aux.joinC_mono n A B hAm hBm, L_lib_1543_aux.joinC_reads n A B hAr hBr hAo hBo,
      L_lib_1543_aux.joinC_output n A B, ?_⟩, L_lib_1543_aux.joinC_size n A B⟩
    funext x
    have eA := congrFun hAf x
    have eB := congrFun hBf x
    rw [congrFun (L_lib_1543_aux.joinC_fun n A B hBr hAo hBo) x]
    rw [eA, eB, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨u, v, h, hu, hv⟩ | ⟨u, v, h, hu, hv⟩)
      · exact ⟨u, v, (hG u v).2 (Or.inl h), hu, hv⟩
      · exact ⟨u, v, (hG u v).2 (Or.inr h), hu, hv⟩
    · rintro ⟨u, v, h, hu, hv⟩
      rcases (hG u v).1 h with h | h
      · exact Or.inl ⟨u, v, h, hu, hv⟩
      · exact Or.inr ⟨u, v, h, hu, hv⟩
  · intro b hb S hS
    exact L_lib_1543_aux.part3 (inst := Classical.propDecidable) P cls I H G hG b hb S hS
