import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2020

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def stepF (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stepF x := rfl

theorem foldl_stepF_length (gs : List Gate) (l : List Bool) :
    (gs.foldl stepF l).length = l.length + gs.length := by
  induction gs generalizing l with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, stepF, List.length_append, List.length_cons,
      List.length_nil]; omega

theorem foldl_stepF_prefix (gs : List Gate) (l : List Bool) : l <+: gs.foldl stepF l := by
  induction gs generalizing l with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact (List.prefix_append l _).trans (ih _)

theorem getD_prefix {l l' : List Bool} (h : l <+: l') {i : ℕ} (hi : i < l.length) :
    l'.getD i false = l.getD i false := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

def val (C : Circuit) {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool :=
  (C.wires (List.ofFn x ++ [false, true])).getD i false

def rd (C : Circuit) (n i : ℕ) : List ℕ :=
  if n + 2 ≤ i then (gateAt C (i - (n + 2))).inputs else []

theorem val_low (C : Circuit) {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n + 2) :
    val C x i = (List.ofFn x ++ [false, true]).getD i false := by
  unfold val
  rw [wires_eq]
  exact getD_prefix (foldl_stepF_prefix _ _) (by simpa using hi)

theorem val_input (C : Circuit) {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    val C x i = x ⟨i, hi⟩ := by
  rw [val_low C x i (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < (List.ofFn x).length by
    simpa using hi), hi]

theorem val_const (C : Circuit) {n : ℕ} (x y : Fin n → Bool) (i : ℕ) (h1 : n ≤ i)
    (h2 : i < n + 2) : val C x i = val C y i := by
  rw [val_low C x i h2, val_low C y i h2]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simpa using h1), List.getElem?_append_right (by simpa using h1)]
  simp

theorem rd_lt (C : Circuit) (n : ℕ) (hRB : ReadsBack (n + 2) C) (i a : ℕ) (ha : a ∈ rd C n i) :
    a < i := by
  unfold rd at ha
  split_ifs at ha with h
  · by_cases hj : i - (n + 2) < C.gates.length
    · have := hRB _ hj a ha; omega
    · simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : C.gates.length ≤ i - (n+2))] at ha
  · simp at ha

theorem val_gate (C : Circuit) {n : ℕ} (hRB : ReadsBack (n + 2) C) (x : Fin n → Bool) (i : ℕ)
    (hi : n + 2 ≤ i) :
    val C x i = (gateAt C (i - (n + 2))).op.eval ((rd C n i).map (val C x)) := by
  have hrd : rd C n i = (gateAt C (i - (n + 2))).inputs := by simp [rd, hi]
  rw [hrd]
  set j := i - (n + 2) with hjdef
  have hij : i = (n + 2) + j := by omega
  set L := List.ofFn x ++ [false, true] with hL
  have hLl : L.length = n + 2 := by simp [hL]
  by_cases hj : j < C.gates.length
  · set gs := C.gates with hgs
    have hsplit : gs = gs.take j ++ gs[j] :: gs.drop (j + 1) := by simp
    set Pf := (gs.take j).foldl stepF L with hPf
    have hPl : Pf.length = n + 2 + j := by
      rw [hPf, foldl_stepF_length]; simp [hLl]; omega
    have hpre : (Pf ++ [gs[j].op.eval (gs[j].inputs.map fun i => Pf.getD i false)]) <+:
        gs.foldl stepF L := by
      conv_rhs => rw [hsplit]
      rw [List.foldl_append, List.foldl_cons]
      exact foldl_stepF_prefix _ _
    have hgate : gateAt C j = gs[j] := by
      simp only [gateAt, List.getD_eq_getElem?_getD]
      rw [← hgs, List.getElem?_eq_getElem hj]
      rfl
    rw [hgate]
    have hv : val C x i = gs[j].op.eval (gs[j].inputs.map fun i => Pf.getD i false) := by
      unfold val
      rw [wires_eq, ← hgs, getD_prefix hpre (by simp [hPl]; omega), hij, ← hPl]
      simp
    rw [hv]
    congr 1
    apply List.map_congr_left
    intro a ha
    have hlt : a < n + 2 + j := hRB j hj a (by rw [hgate]; exact ha)
    unfold val
    rw [wires_eq, ← hgs, getD_prefix ((List.prefix_append Pf _).trans hpre) (by omega)]
  · have hg : gateAt C j = ⟨GateOp.or, []⟩ := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : C.gates.length ≤ j)]
    rw [hg]
    simp only [GateOp.eval, List.map_nil, List.any_nil]
    unfold val
    rw [wires_eq]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by rw [foldl_stepF_length]; simp; omega)]
    rfl

theorem mix (C : Circuit) (n : ℕ) (hRB : ReadsBack (n + 2) C) (K P : Set ℕ)
    (hK : ∀ i ∈ K, ∀ a ∈ rd C n i, a ∈ K)
    (x y z : Fin n → Bool)
    (hy : ∀ j : Fin n, j.val ∈ K → j.val ∈ P → x j = y j)
    (hz : ∀ j : Fin n, j.val ∈ K → j.val ∉ P → x j = z j)
    (hcross : ∀ i ∈ K, ∀ a ∈ rd C n i, (a ∈ P ↔ i ∉ P) → val C y a = val C z a) :
    ∀ i ∈ K, (i ∈ P → val C x i = val C y i) ∧ (i ∉ P → val C x i = val C z i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hiK
  by_cases hin : i < n
  · rw [val_input C x i hin, val_input C y i hin, val_input C z i hin]
    exact ⟨hy ⟨i, hin⟩ hiK, hz ⟨i, hin⟩ hiK⟩
  by_cases hin2 : i < n + 2
  · exact ⟨fun _ => val_const C x y i (by omega) hin2, fun _ => val_const C x z i (by omega) hin2⟩
  have hge : n + 2 ≤ i := by omega
  rw [val_gate C hRB x i hge, val_gate C hRB y i hge, val_gate C hRB z i hge]
  have key : ∀ a ∈ rd C n i, (a ∈ P → val C x a = val C y a) ∧ (a ∉ P → val C x a = val C z a) :=
    fun a ha => ih a (rd_lt C n hRB i a ha) (hK i hiK a ha)
  constructor
  · intro hiP
    congr 1
    apply List.map_congr_left
    intro a ha
    by_cases haP : a ∈ P
    · exact (key a ha).1 haP
    · rw [(key a ha).2 haP]
      exact (hcross i hiK a ha (by tauto)).symm
  · intro hiP
    congr 1
    apply List.map_congr_left
    intro a ha
    by_cases haP : a ∈ P
    · rw [(key a ha).1 haP]
      exact hcross i hiK a ha (by tauto)
    · exact (key a ha).2 haP

theorem fool (C : Circuit) (n : ℕ) (hRB : ReadsBack (n + 2) C) (K P : Set ℕ)
    (hK : ∀ i ∈ K, ∀ a ∈ rd C n i, a ∈ K) (w : ℕ) (hw : w ∈ K)
    (Y N : Set (Fin n → Bool)) (hYw : ∀ u ∈ Y, val C u w = true)
    (hNw : ∀ v ∈ N, val C v w = false)
    (S : Finset (Fin n)) (hS : ∀ j : Fin n, j.val ∈ K → (j ∈ S ↔ j.val ∈ P))
    (h : ℕ) (z : Fin (2 ^ (h - 1) + 1) → (Fin n → Bool)) (hzY : ∀ i, z i ∈ Y)
    (hzN : ∀ i k, i ≠ k → (fun j => if j ∈ S then z i j else z k j) ∈ N)
    (X : Finset ℕ) (hX : ∀ i ∈ K, ∀ a ∈ rd C n i, (a ∈ P ↔ i ∉ P) → a ∈ X) :
    h ≤ X.card := by
  by_contra hlt
  push Not at hlt
  let T : Fin (2 ^ (h - 1) + 1) → (X → Bool) := fun i a => val C (z i) a.val
  have hcard : Fintype.card (X → Bool) < Fintype.card (Fin (2 ^ (h - 1) + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
    have : 2 ^ X.card ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨i, k, hik, hT⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard
  have hm := mix C n hRB K P hK (fun j => if j ∈ S then z i j else z k j) (z i) (z k)
    (fun j hjK hjP => by simp [(hS j hjK).2 hjP])
    (fun j hjK hjP => by simp [show j ∉ S from fun h => hjP ((hS j hjK).1 h)])
    (fun i' hi' a ha hc => by
      have := congrFun hT ⟨a, hX i' hi' a ha hc⟩
      simpa [T] using this)
    w hw
  have hN := hNw _ (hzN i k hik)
  by_cases hwP : w ∈ P
  · rw [hm.1 hwP, hYw _ (hzY i)] at hN; exact absurd hN (by simp)
  · rw [hm.2 hwP, hYw _ (hzY k)] at hN; exact absurd hN (by simp)

theorem sep (C : Circuit) (n : ℕ) (hRB : ReadsBack (n + 2) C) (K : Set ℕ)
    (hK : ∀ i ∈ K, ∀ a ∈ rd C n i, a ∈ K) (w : ℕ) (hw : w ∈ K)
    (Y N : Set (Fin n → Bool)) (hYw : ∀ u ∈ Y, val C u w = true)
    (hNw : ∀ v ∈ N, val C v w = false) :
    ∀ u ∈ Y, ∀ v ∈ N, ∃ j : Fin n, j.val ∈ K ∧ u j ≠ v j := by
  intro u hu v hv
  by_contra hne
  push Not at hne
  have hm := mix C n hRB K K hK v u u (fun j hjK _ => (hne j hjK).symm)
    (fun j hjK hn => absurd hjK hn) (fun _ _ _ _ _ => rfl) w hw
  have := hm.1 hw
  rw [hNw v hv, hYw u hu] at this
  exact absurd this (by simp)

section Skel
open Classical

structure Tr where
  V : Finset ℕ
  ins : ℕ → List ℕ
  w : ℕ
  n : ℕ
  B : ℕ

namespace Tr

variable (T : Tr)

structure Good : Prop where
  hw : T.w ∈ T.V
  hle : ∀ i ∈ T.V, i ≤ T.w
  hcl : ∀ a ∈ T.V, ∀ i ∈ T.ins a, i ∈ T.V ∧ i < a
  hrd : ∀ i ∈ T.V, i ≠ T.w → ∃ a, a ∈ T.V ∧ i ∈ T.ins a
  hfan : ∀ a ∈ T.V, (T.ins a).length ≤ 2
  hleaf : ∀ a ∈ T.V, a < T.n → T.ins a = []
  hB : 2 ≤ T.B

noncomputable def par (i : ℕ) : ℕ :=
  if h : ∃ a, a ∈ T.V ∧ i ∈ T.ins a then h.choose else 0

def wt (S : Finset ℕ) : ℕ := (S.filter (· < T.n)).card

def Q (c v : ℕ) : Prop := c ∈ T.V ∧ c ≠ T.w ∧ T.par c = v

noncomputable def RS (v : ℕ) : Finset ℕ :=
  insert v ((Finset.range v).biUnion (fun c =>
      if h : c < v then
        (if T.Q c v ∧ T.wt (RS c) < T.B then RS c else ∅)
      else ∅))
termination_by v
decreasing_by all_goals omega

def cut (v : ℕ) : Prop := T.B ≤ T.wt (T.RS v)

noncomputable def top (u : ℕ) : ℕ :=
  if h : u < T.w ∧ u < T.par u ∧ ¬ T.cut u then top (T.par u) else u
termination_by T.w - u
decreasing_by omega

def bd (G : Finset ℕ) : Finset ℕ :=
  T.V.filter (fun i => ∃ a ∈ T.V, i ∈ T.ins a ∧ (a ∈ G ↔ i ∉ G))

def P : Finset (ℕ × ℕ) := (T.V ×ˢ T.V).filter (fun e => e.2 ∈ T.ins e.1)

variable {T}

lemma par_spec (hG : T.Good) {i : ℕ} (hi : i ∈ T.V) (hw : i ≠ T.w) :
    T.par i ∈ T.V ∧ i ∈ T.ins (T.par i) ∧ i < T.par i := by
  have h := hG.hrd i hi hw
  have hs : T.par i ∈ T.V ∧ i ∈ T.ins (T.par i) := by
    unfold par; rw [dif_pos h]; exact h.choose_spec
  exact ⟨hs.1, hs.2, (hG.hcl _ hs.1 i hs.2).2⟩

lemma mem_RS {u v : ℕ} : u ∈ T.RS v ↔
    u = v ∨ ∃ c, c < v ∧ (T.Q c v ∧ T.wt (T.RS c) < T.B) ∧ u ∈ T.RS c := by
  rw [RS]
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨c, hc, hu⟩
    rw [dif_pos hc] at hu
    split_ifs at hu with hq
    · exact ⟨c, hc, hq, hu⟩
    · simp at hu
  · rintro ⟨c, hc, hq, hu⟩
    exact ⟨c, hc, by rw [dif_pos hc, if_pos hq]; exact hu⟩

lemma self_mem_RS (v : ℕ) : v ∈ T.RS v := mem_RS.2 (Or.inl rfl)

lemma RS_sub (v : ℕ) : ∀ c, c < v → (T.Q c v ∧ T.wt (T.RS c) < T.B) → T.RS c ⊆ T.RS v := by
  intro c hc hq u hu
  exact mem_RS.2 (Or.inr ⟨c, hc, hq, hu⟩)

lemma RS_subV : ∀ v, v ∈ T.V → T.RS v ⊆ T.V := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv u hu
    rcases mem_RS.1 hu with h | ⟨c, hc, hq, hu'⟩
    · exact h ▸ hv
    · exact ih c hc hq.1.1 hu'

lemma char (hG : T.Good) : ∀ v u, u ∈ T.RS v ↔
    u = v ∨ (u ∈ T.V ∧ u ≠ T.w ∧ ¬ T.cut u ∧ T.par u ∈ T.RS v) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro u
    constructor
    · intro hu
      rcases mem_RS.1 hu with h | ⟨c, hc, hq, hu'⟩
      · exact Or.inl h
      · right
        rcases (ih c hc u).1 hu' with h1 | ⟨h2, h3, h4, h5⟩
        · subst h1
          refine ⟨hq.1.1, hq.1.2.1, ?_, ?_⟩
          · unfold cut; omega
          · rw [hq.1.2.2]; exact self_mem_RS v
        · exact ⟨h2, h3, h4, RS_sub v c hc hq h5⟩
    · rintro (h | ⟨h2, h3, h4, h5⟩)
      · rw [h]; exact self_mem_RS v
      · rcases mem_RS.1 h5 with h6 | ⟨c, hc, hq, h7⟩
        · have hp := par_spec hG h2 h3
          have hlt : u < v := h6 ▸ hp.2.2
          have hq' : T.Q u v ∧ T.wt (T.RS u) < T.B := by
            refine ⟨⟨h2, h3, h6⟩, ?_⟩
            unfold cut at h4; omega
          exact RS_sub v u hlt hq' (self_mem_RS u)
        · have := (ih c hc u).2 (Or.inr ⟨h2, h3, h4, h7⟩)
          exact RS_sub v c hc hq this

lemma top_eq (hG : T.Good) {u : ℕ} (hu : u ∈ T.V) :
    T.top u = if T.cut u ∨ u = T.w then u else T.top (T.par u) := by
  rw [top]
  by_cases h : T.cut u ∨ u = T.w
  · rw [if_pos h, dif_neg]
    rintro ⟨h1, _, h3⟩
    rcases h with h | h
    · exact h3 h
    · omega
  · rw [if_neg h]
    push_neg at h
    have hp := par_spec hG hu h.2
    have hlt : u < T.w := lt_of_le_of_ne (hG.hle u hu) h.2
    rw [dif_pos ⟨hlt, hp.2.2, h.1⟩]

lemma top_mem (hG : T.Good) : ∀ u, u ∈ T.V → T.top u ∈ T.V ∧ (T.cut (T.top u) ∨ T.top u = T.w) := by
  intro u
  induction h : T.w - u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    intro hu
    rw [top_eq hG hu]
    split_ifs with hc
    · exact ⟨hu, hc⟩
    · push_neg at hc
      have hp := par_spec hG hu hc.2
      have hle := hG.hle _ hp.1
      exact ih (T.w - T.par u) (by omega) (T.par u) rfl hp.1

lemma top_iff (hG : T.Good) {x : ℕ} (hxw : T.cut x ∨ x = T.w) :
    ∀ u, u ∈ T.V → (T.top u = x ↔ u ∈ T.RS x) := by
  intro u
  induction h : T.w - u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    intro hu
    rw [top_eq hG hu]
    split_ifs with hc
    · constructor
      · rintro rfl; exact self_mem_RS u
      · intro hm
        rcases (char hG x u).1 hm with h1 | ⟨_, h3, h4, _⟩
        · exact h1
        · rcases hc with hc | hc
          · exact absurd hc h4
          · exact absurd hc h3
    · push_neg at hc
      have hp := par_spec hG hu hc.2
      have hle := hG.hle _ hp.1
      rw [ih (T.w - T.par u) (by omega) (T.par u) rfl hp.1, char hG x u]
      constructor
      · intro h; exact Or.inr ⟨hu, hc.2, hc.1, h⟩
      · rintro (h | ⟨_, _, _, h⟩)
        · subst h
          rcases hxw with h | h
          · exact absurd h hc.1
          · exact absurd h hc.2
        · exact h

lemma wt_le (S : Finset ℕ) : T.wt S ≤ S.card := Finset.card_filter_le _ _

lemma wt_RS_le (hG : T.Good) {v : ℕ} (hv : v ∈ T.V) : T.wt (T.RS v) ≤ 2 * T.B - 2 := by
  have hB := hG.hB
  set F := (Finset.range v).filter (fun c => T.Q c v ∧ T.wt (T.RS c) < T.B) with hF
  have hRS : T.RS v ⊆ insert v (F.biUnion T.RS) := by
    intro u hu
    rcases mem_RS.1 hu with h | ⟨c, hc, hq, hu'⟩
    · rw [h]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      exact ⟨c, by rw [hF, Finset.mem_filter, Finset.mem_range]; exact ⟨hc, hq⟩, hu'⟩
  have hFins : F ⊆ (T.ins v).toFinset := by
    intro c hc
    rw [hF, Finset.mem_filter] at hc
    obtain ⟨_, ⟨h1, h2, h3⟩, _⟩ := hc
    have hp := par_spec hG h1 h2
    rw [List.mem_toFinset, ← h3]; exact hp.2.1
  have hwt1 : T.wt (T.RS v) ≤ T.wt (insert v (F.biUnion T.RS)) := by
    unfold wt; exact Finset.card_le_card (Finset.filter_subset_filter _ hRS)
  have hwt2 : T.wt (insert v (F.biUnion T.RS)) ≤ 1 + T.wt (F.biUnion T.RS) := by
    unfold wt; rw [Finset.filter_insert]; split_ifs
    · have := Finset.card_insert_le v ((F.biUnion T.RS).filter (· < T.n)); omega
    · omega
  have hwt3 : T.wt (F.biUnion T.RS) ≤ ∑ c ∈ F, T.wt (T.RS c) := by
    unfold wt; rw [Finset.filter_biUnion]; exact Finset.card_biUnion_le
  have hwt4 : ∑ c ∈ F, T.wt (T.RS c) ≤ F.card * (T.B - 1) := by
    have : ∀ c ∈ F, T.wt (T.RS c) ≤ T.B - 1 := by
      intro c hc; rw [hF, Finset.mem_filter] at hc; omega
    calc ∑ c ∈ F, T.wt (T.RS c) ≤ ∑ _c ∈ F, (T.B - 1) := Finset.sum_le_sum this
      _ = F.card * (T.B - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hFc : F.card ≤ 2 :=
    le_trans (Finset.card_le_card hFins) (le_trans (List.toFinset_card_le _) (hG.hfan v hv))
  by_cases hvn : v < T.n
  · have hF0 : F = ∅ := by
      have : (T.ins v).toFinset = ∅ := by rw [hG.hleaf v hv hvn]; rfl
      exact Finset.subset_empty.1 (this ▸ hFins)
    have h0 : ∑ c ∈ F, T.wt (T.RS c) = 0 := by rw [hF0]; simp
    omega
  · have hwt2' : T.wt (insert v (F.biUnion T.RS)) ≤ T.wt (F.biUnion T.RS) := by
      unfold wt; rw [Finset.filter_insert, if_neg hvn]
    have : F.card * (T.B - 1) ≤ 2 * (T.B - 1) := Nat.mul_le_mul_right _ hFc
    omega

lemma top_par (hG : T.Good) {i : ℕ} (hi : i ∈ T.V) (hw : i ≠ T.w) (hc : ¬ T.cut i) :
    T.top i = T.top (T.par i) := by
  rw [top_eq hG hi, if_neg]; push_neg; exact ⟨hc, hw⟩

lemma wt_V_le (hG : T.Good) :
    T.wt T.V ≤ (T.V.filter T.cut).card * (2 * T.B - 2) + (T.B - 1) := by
  set X := T.V.filter T.cut with hX
  set X' := T.V.filter (fun x => T.cut x ∨ x = T.w) with hX'
  have hcov : T.V ⊆ X'.biUnion T.RS := by
    intro u hu
    rw [Finset.mem_biUnion]
    have ht := top_mem hG u hu
    exact ⟨T.top u, Finset.mem_filter.2 ht, (top_iff hG ht.2 u hu).1 rfl⟩
  have h1 : T.wt T.V ≤ ∑ x ∈ X', T.wt (T.RS x) := by
    calc T.wt T.V ≤ T.wt (X'.biUnion T.RS) := by
          unfold wt; exact Finset.card_le_card (Finset.filter_subset_filter _ hcov)
      _ ≤ ∑ x ∈ X', T.wt (T.RS x) := by
          unfold wt; rw [Finset.filter_biUnion]; exact Finset.card_biUnion_le
  have hsub : X' ⊆ insert T.w X := by
    intro x hx
    rw [hX', Finset.mem_filter] at hx
    rcases hx.2 with h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx.1, h⟩)
    · rw [h]; exact Finset.mem_insert_self _ _
  have h2 : ∑ x ∈ X', T.wt (T.RS x) ≤ ∑ x ∈ insert T.w X, T.wt (T.RS x) :=
    Finset.sum_le_sum_of_subset hsub
  have h3 : ∑ x ∈ X, T.wt (T.RS x) ≤ X.card * (2 * T.B - 2) := by
    calc ∑ x ∈ X, T.wt (T.RS x) ≤ ∑ _x ∈ X, (2 * T.B - 2) := by
          apply Finset.sum_le_sum
          intro x hx
          exact wt_RS_le hG (Finset.mem_filter.1 hx).1
      _ = X.card * (2 * T.B - 2) := by rw [Finset.sum_const, smul_eq_mul]
  by_cases hwX : T.w ∈ X
  · rw [Finset.insert_eq_of_mem hwX] at h2
    omega
  · rw [Finset.sum_insert hwX] at h2
    have : T.wt (T.RS T.w) < T.B := by
      have : ¬ T.cut T.w := fun hc => hwX (Finset.mem_filter.2 ⟨hG.hw, hc⟩)
      unfold cut at this; omega
    omega

lemma bd_le (hG : T.Good) {x : ℕ} (hx : T.cut x) :
    (T.bd (T.RS x)).card ≤ (T.P.filter (fun e => ¬ (T.top e.1 = x ↔ T.top e.2 = x))).card := by
  have hsub : T.bd (T.RS x) ⊆ (T.P.filter (fun e => ¬ (T.top e.1 = x ↔ T.top e.2 = x))).image Prod.snd := by
    intro i hi
    unfold bd at hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiV, a, haV, hia, hiff⟩ := hi
    rw [Finset.mem_image]
    refine ⟨(a, i), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · unfold P; rw [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨haV, hiV⟩, hia⟩
    · simp only
      rw [top_iff hG (Or.inl hx) a haV, top_iff hG (Or.inl hx) i hiV]
      tauto
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

lemma cross_sum (hG : T.Good) :
    ∑ x ∈ T.V.filter T.cut, (T.P.filter (fun e => ¬ (T.top e.1 = x ↔ T.top e.2 = x))).card
      ≤ 2 * (T.P.card + 1 - T.V.card) + 2 * (T.V.filter T.cut).card ∧ T.V.card ≤ T.P.card + 1 := by
  set X := T.V.filter T.cut with hX
  set Tt := (T.V.erase T.w).image (fun i => (T.par i, i)) with hTt
  have hTtP : Tt ⊆ T.P := by
    intro e he
    rw [hTt, Finset.mem_image] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [Finset.mem_erase] at hi
    have hp := par_spec hG hi.2 hi.1
    unfold P; rw [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hp.1, hi.2⟩, hp.2.1⟩
  have hTtc : Tt.card = T.V.card - 1 := by
    rw [hTt, Finset.card_image_of_injOn, Finset.card_erase_of_mem hG.hw]
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact hab.2
  have hVP : T.V.card ≤ T.P.card + 1 := by
    have := Finset.card_le_card hTtP; omega
  refine ⟨?_, hVP⟩

  have hswap : ∑ x ∈ X, (T.P.filter (fun e => ¬ (T.top e.1 = x ↔ T.top e.2 = x))).card
      = ∑ e ∈ T.P, (X.filter (fun x => ¬ (T.top e.1 = x ↔ T.top e.2 = x))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hpt : ∀ e ∈ T.P, (X.filter (fun x => ¬ (T.top e.1 = x ↔ T.top e.2 = x))).card
      ≤ 2 * (if T.top e.1 ≠ T.top e.2 then 1 else 0) := by
    intro e _
    by_cases heq : T.top e.1 = T.top e.2
    · rw [if_neg (not_not.2 heq)]
      have : X.filter (fun x => ¬ (T.top e.1 = x ↔ T.top e.2 = x)) = ∅ := by
        apply Finset.filter_false_of_mem
        intro x _; rw [heq]; tauto
      rw [this]; simp
    · rw [if_pos heq]
      have : X.filter (fun x => ¬ (T.top e.1 = x ↔ T.top e.2 = x)) ⊆ {T.top e.1, T.top e.2} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hc
        push_neg at hc
        exact hx.2 ⟨fun h => absurd h.symm hc.1, fun h => absurd h.symm hc.2⟩
      exact le_trans (Finset.card_le_card this) (by rw [mul_one]; exact Finset.card_le_two)
  have h1 : ∑ e ∈ T.P, (X.filter (fun x => ¬ (T.top e.1 = x ↔ T.top e.2 = x))).card
      ≤ 2 * (T.P.filter (fun e => T.top e.1 ≠ T.top e.2)).card := by
    calc _ ≤ ∑ e ∈ T.P, 2 * (if T.top e.1 ≠ T.top e.2 then 1 else 0) := Finset.sum_le_sum hpt
      _ = 2 * (T.P.filter (fun e => T.top e.1 ≠ T.top e.2)).card := by
          rw [← Finset.mul_sum, Finset.card_filter]
  have h2 : T.P.filter (fun e => T.top e.1 ≠ T.top e.2) ⊆ (T.P \ Tt) ∪ X.image (fun i => (T.par i, i)) := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_union]
    by_cases het : e ∈ Tt
    · right
      rw [hTt, Finset.mem_image] at het
      obtain ⟨i, hi, rfl⟩ := het
      rw [Finset.mem_erase] at hi
      rw [Finset.mem_image]
      refine ⟨i, ?_, rfl⟩
      rw [hX, Finset.mem_filter]
      refine ⟨hi.2, ?_⟩
      by_contra hc
      exact he.2 (top_par hG hi.2 hi.1 hc).symm
    · left; exact Finset.mem_sdiff.2 ⟨he.1, het⟩
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_union_le (T.P \ Tt) (X.image (fun i => (T.par i, i)))
  have h5 : (X.image (fun i => (T.par i, i))).card ≤ X.card := Finset.card_image_le
  have h6 : (T.P \ Tt).card = T.P.card - Tt.card := Finset.card_sdiff_of_subset hTtP
  omega

theorem skel (hG : T.Good) (h : ℕ)
    (hcross : ∀ G ⊆ T.V, T.B ≤ T.wt G → T.wt G ≤ 2 * T.B - 2 → h ≤ (T.bd G).card) :
    ∃ c, T.wt T.V ≤ c * (2 * T.B - 2) + (T.B - 1) ∧
      c * h ≤ 2 * (T.P.card + 1 - T.V.card) + 2 * c ∧ T.V.card ≤ T.P.card + 1 := by
  refine ⟨(T.V.filter T.cut).card, wt_V_le hG, ?_, (cross_sum hG).2⟩
  have hc : ∀ x ∈ T.V.filter T.cut, h ≤
      (T.P.filter (fun e => ¬ (T.top e.1 = x ↔ T.top e.2 = x))).card := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact le_trans (hcross _ (RS_subV x hx.1) hx.2 (wt_RS_le hG hx.1)) (bd_le hG hx.2)
  have := Finset.card_nsmul_le_sum _ _ _ hc
  rw [smul_eq_mul] at this
  exact le_trans this (cross_sum hG).1

end Tr

end Skel

section Glue
open Classical

def Rd (C : Circuit) (n : ℕ) : ℕ → ℕ → Prop := fun a b => a ∈ rd C n b

lemma rtg_le (C : Circuit) (n : ℕ) (hRB : ReadsBack (n + 2) C) {i w : ℕ}
    (h : Relation.ReflTransGen (Rd C n) i w) : i ≤ w := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (le_of_lt (rd_lt C n hRB _ _ hbc))

noncomputable def cone (C : Circuit) (n w : ℕ) : Finset ℕ :=
  (Finset.range (w + 1)).filter (fun i => Relation.ReflTransGen (Rd C n) i w)

lemma gateAt_big (C : Circuit) {j : ℕ} (hj : C.gates.length ≤ j) : gateAt C j = ⟨GateOp.or, []⟩ := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

lemma rd_len (C : Circuit) (n : ℕ) (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (a : ℕ) :
    (rd C n a).length ≤ 2 := by
  unfold rd
  split_ifs
  · by_cases hj : a - (n + 2) < C.gates.length
    · apply hfan
      simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    · rw [gateAt_big C (by omega)]; simp
  · simp

lemma rd_nil (C : Circuit) (n a : ℕ) (h : a < n + 2) : rd C n a = [] := by
  unfold rd; rw [if_neg (by omega)]

lemma rd_gate (C : Circuit) (n j : ℕ) : rd C n (n + 2 + j) = (gateAt C j).inputs := by
  unfold rd; rw [if_pos (by omega)]; congr 2; omega

lemma cone_good (C : Circuit) (n w B : ℕ) (hRB : ReadsBack (n + 2) C)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (hB : 2 ≤ B) :
    (⟨cone C n w, rd C n, w, n, B⟩ : Tr).Good where
  hw := by
    show w ∈ cone C n w
    simp only [cone, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Relation.ReflTransGen.refl⟩
  hle := by
    intro i hi
    change i ∈ cone C n w at hi
    simp only [cone, Finset.mem_filter, Finset.mem_range] at hi
    show i ≤ w
    omega
  hcl := by
    intro a ha i hi
    change a ∈ cone C n w at ha
    change i ∈ rd C n a at hi
    show i ∈ cone C n w ∧ i < a
    simp only [cone, Finset.mem_filter, Finset.mem_range] at ha ⊢
    have := rd_lt C n hRB a i hi
    exact ⟨⟨by omega, Relation.ReflTransGen.head hi ha.2⟩, this⟩
  hrd := by
    intro i hi hiw
    change i ∈ cone C n w at hi
    change i ≠ w at hiw
    show ∃ a, a ∈ cone C n w ∧ i ∈ rd C n a
    simp only [cone, Finset.mem_filter, Finset.mem_range] at hi ⊢
    rcases Relation.ReflTransGen.cases_head hi.2 with h | ⟨c, hic, hcw⟩
    · exact absurd h hiw
    · exact ⟨c, ⟨by have := rtg_le C n hRB hcw; omega, hcw⟩, hic⟩
  hfan := fun a _ => rd_len C n hfan a
  hleaf := fun a _ ha => rd_nil C n a (by change a < n at ha; omega)
  hB := hB

lemma card_fin_filter (n : ℕ) (G : Finset ℕ) :
    (Finset.univ.filter (fun j : Fin n => j.val ∈ G)).card = (G.filter (· < n)).card := by
  have : (Finset.univ.filter (fun j : Fin n => j.val ∈ G)).map Fin.valEmbedding = G.filter (· < n) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.2⟩
    · rintro ⟨hx, hxn⟩; exact ⟨⟨x, hxn⟩, hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this]

lemma P_card_eq (V : Finset ℕ) (ins : ℕ → List ℕ) :
    ((V ×ˢ V).filter (fun e => e.2 ∈ ins e.1)).card = ∑ i ∈ V, (V.filter (fun a => i ∈ ins a)).card := by
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.card_filter]

lemma P_card_le (V : Finset ℕ) (ins : ℕ → List ℕ) :
    ((V ×ˢ V).filter (fun e => e.2 ∈ ins e.1)).card ≤ ∑ a ∈ V, (ins a).length := by
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.card_filter]
  calc (V.filter (fun i => i ∈ ins a)).card ≤ (ins a).toFinset.card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_filter] at hi
        exact List.mem_toFinset.2 hi.2
    _ ≤ (ins a).length := List.toFinset_card_le _

lemma sum_map_range (gs : List Gate) (f : Gate → ℕ) :
    (gs.map f).sum = ∑ j ∈ Finset.range gs.length, f (gs.getD j ⟨GateOp.or, []⟩) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

lemma count_refs (C : Circuit) (i : ℕ) :
    (C.gates.flatMap (fun g => g.inputs)).count i =
      ∑ j ∈ Finset.range C.size, (gateAt C j).inputs.count i := by
  rw [List.count_flatMap, sum_map_range]
  rfl

lemma readers_le (C : Circuit) (n : ℕ) (V : Finset ℕ) (hV : ∀ a ∈ V, a < n + 2 + C.size) (i : ℕ) :
    (V.filter (fun a => i ∈ rd C n a)).card ≤ (C.gates.flatMap (fun g => g.inputs)).count i := by
  rw [count_refs, Finset.card_filter]
  calc ∑ a ∈ V, (if i ∈ rd C n a then 1 else 0) ≤ ∑ a ∈ V, (rd C n a).count i := by
        apply Finset.sum_le_sum
        intro a _
        split_ifs with h
        · exact List.count_pos_iff.2 h
        · exact Nat.zero_le _
    _ ≤ ∑ a ∈ Finset.range (n + 2 + C.size), (rd C n a).count i := by
        apply Finset.sum_le_sum_of_subset
        intro a ha; exact Finset.mem_range.2 (hV a ha)
    _ = ∑ j ∈ Finset.range C.size, (gateAt C j).inputs.count i := by
        rw [Finset.sum_range_add]
        have h0 : ∑ a ∈ Finset.range (n + 2), (rd C n a).count i = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          rw [rd_nil C n a (Finset.mem_range.1 ha)]; simp
        rw [h0, zero_add]
        apply Finset.sum_congr rfl
        intro j _
        rw [rd_gate]

lemma rep_bound (C : Circuit) (n w : ℕ) (V : Finset ℕ) (hw : w ∈ V)
    (hV : ∀ a ∈ V, a < n + 2 + C.size) (hle : ∀ a ∈ V, a ≤ w)
    (hcl : ∀ a ∈ V, ∀ i ∈ rd C n a, i < a)
    (hrd : ∀ i ∈ V, i ≠ w → ∃ a, a ∈ V ∧ i ∈ rd C n a) :
    ((V ×ˢ V).filter (fun e => e.2 ∈ rd C n e.1)).card + 1 - V.card ≤
      (C.gates.flatMap (fun g => g.inputs)).length -
        (C.gates.flatMap (fun g => g.inputs)).toFinset.card := by
  set refs := C.gates.flatMap (fun g => g.inputs) with hrefs
  rw [P_card_eq]
  have hrw : (V.filter (fun a => w ∈ rd C n a)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hwa
    have := hcl a ha w hwa
    have := hle a ha
    omega
  have hsplit : ∑ i ∈ V, (V.filter (fun a => i ∈ rd C n a)).card =
      ∑ i ∈ V.erase w, (V.filter (fun a => i ∈ rd C n a)).card := by
    rw [← Finset.sum_erase_add V _ hw, hrw, add_zero]
  rw [hsplit]
  set A := V.erase w with hA
  set U := refs.toFinset with hU
  have hAU : A ⊆ U := by
    intro i hi
    rw [hA, Finset.mem_erase] at hi
    obtain ⟨a, haV, hia⟩ := hrd i hi.2 hi.1
    have h1 : 1 ≤ (V.filter (fun a => i ∈ rd C n a)).card :=
      Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨haV, hia⟩⟩
    have h2 := readers_le C n V hV i
    rw [hU, List.mem_toFinset, ← List.count_pos_iff]
    exact lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one h1) h2
  have h1 : ∑ i ∈ A, (V.filter (fun a => i ∈ rd C n a)).card ≤ ∑ i ∈ A, refs.count i :=
    Finset.sum_le_sum (fun i _ => readers_le C n V hV i)
  have h2 : ∑ i ∈ U, refs.count i = refs.length := List.sum_toFinset_count_eq_length refs
  have h3 : ∑ i ∈ U \ A, refs.count i + ∑ i ∈ A, refs.count i = ∑ i ∈ U, refs.count i :=
    Finset.sum_sdiff hAU
  have h4 : (U \ A).card ≤ ∑ i ∈ U \ A, refs.count i := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_sdiff, hU, List.mem_toFinset] at hi
    exact List.count_pos_iff.2 hi.1
  have h5 : (U \ A).card = U.card - A.card := Finset.card_sdiff_of_subset hAU
  have h6 : A.card = V.card - 1 := Finset.card_erase_of_mem hw
  have h7 : U.card ≤ refs.length := List.toFinset_card_le refs
  have h8 : 1 ≤ V.card := Finset.card_pos.2 ⟨w, hw⟩
  have h9 : A.card ≤ U.card := Finset.card_le_card hAU
  omega

lemma size_bound (C : Circuit) (n : ℕ) (V : Finset ℕ) (hV : ∀ a ∈ V, a < n + 2 + C.size)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hVP : V.card ≤ ((V ×ˢ V).filter (fun e => e.2 ∈ rd C n e.1)).card + 1) :
    ((V ×ˢ V).filter (fun e => e.2 ∈ rd C n e.1)).card + 1 - V.card + (V.filter (· < n)).card
      ≤ C.size + 1 := by
  have hP := P_card_le V (rd C n)
  have hsum : ∑ a ∈ V, (rd C n a).length ≤ (V.filter (fun a => n + 2 ≤ a)).card * 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun a => n + 2 ≤ a)]
    have h0 : ∑ a ∈ V.filter (fun a => ¬ n + 2 ≤ a), (rd C n a).length = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [rd_nil C n a (by omega)]; rfl
    rw [h0, add_zero]
    calc ∑ a ∈ V.filter (fun a => n + 2 ≤ a), (rd C n a).length
        ≤ ∑ _a ∈ V.filter (fun a => n + 2 ≤ a), 2 := Finset.sum_le_sum (fun a _ => rd_len C n hfan a)
      _ = (V.filter (fun a => n + 2 ≤ a)).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
  have hcardV := Finset.card_filter_add_card_filter_not (s := V) (fun a => n + 2 ≤ a)
  have hk : (V.filter (· < n)).card ≤ (V.filter (fun a => ¬ n + 2 ≤ a)).card := by
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have hg : (V.filter (fun a => n + 2 ≤ a)).card ≤ C.size := by
    have : V.filter (fun a => n + 2 ≤ a) ⊆ Finset.Ico (n + 2) (n + 2 + C.size) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Ico]
      exact ⟨hx.2, hV x hx.1⟩
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega
  omega

lemma arith (m k c D h B rep s : ℕ) (hh : 2 ≤ h) (hB : 2 ≤ B) (hmk : m ≤ k)
    (h1 : k ≤ c * (2 * B - 2) + (B - 1)) (h2 : c * h ≤ 2 * D + 2 * c) (hA : D ≤ rep)
    (hBs : D + k ≤ s + 1) :
    (h - 2) * m ≤ (h - 2) * (B - 1) + 2 * (2 * B - 2) * rep ∧
    (h - 2 + 2 * (2 * B - 2)) * m ≤ (h - 2) * (B - 1) + 2 * (2 * B - 2) * (s + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, h = q + 2 := ⟨h - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 2 := ⟨B - 2, by omega⟩
  have e1 : q + 2 - 2 = q := by omega
  have e2 : 2 * (b + 2) - 2 = 2 * b + 2 := by omega
  have e3 : b + 2 - 1 = b + 1 := by omega
  rw [e2, e3] at h1
  rw [e1, e2, e3]
  have hcq : c * q ≤ 2 * D := by nlinarith
  have hk : q * k ≤ q * (b + 1) + (2 * b + 2) * (2 * D) := by
    calc q * k ≤ q * (c * (2 * b + 2) + (b + 1)) := Nat.mul_le_mul_left _ h1
      _ = q * (b + 1) + (2 * b + 2) * (c * q) := by ring
      _ ≤ q * (b + 1) + (2 * b + 2) * (2 * D) := by
          apply Nat.add_le_add_left; exact Nat.mul_le_mul_left _ hcq
  have hqm : q * m ≤ q * k := Nat.mul_le_mul_left _ hmk
  constructor
  · have : (2 * b + 2) * (2 * D) ≤ 2 * (2 * b + 2) * rep := by
      calc (2 * b + 2) * (2 * D) = 2 * (2 * b + 2) * D := by ring
        _ ≤ 2 * (2 * b + 2) * rep := Nat.mul_le_mul_left _ hA
    omega
  · have hm2 : (q + 2 * (2 * b + 2)) * m ≤ (q + 2 * (2 * b + 2)) * k := Nat.mul_le_mul_left _ hmk
    have : (q + 2 * (2 * b + 2)) * k = q * k + 2 * (2 * b + 2) * k := by ring
    have h5 : 2 * (2 * b + 2) * (D + k) ≤ 2 * (2 * b + 2) * (s + 1) := Nat.mul_le_mul_left _ hBs
    have h6 : 2 * (2 * b + 2) * (D + k) = (2 * b + 2) * (2 * D) + 2 * (2 * b + 2) * k := by ring
    omega

theorem main_thm : (∀ (n m B h : Nat) (Y N : Set (Fin n → Bool)), 2 ≤ B → 2 ≤ h →
  (∀ R : Finset (Fin n),
    (∀ u ∈ Y, ∀ v ∈ N, ∃ j ∈ R, u j ≠ v j) → m ≤ R.card) →
  (∀ S : Finset (Fin n), B ≤ S.card → S.card ≤ 2*B-2 →
    ∃ z : Fin (2^(h-1)+1) → (Fin n → Bool),
      (∀ i, z i ∈ Y) ∧ ∀ i k, i ≠ k →
        (fun j => if j ∈ S then z i j else z k j) ∈ N) →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C →
    (∃ w : Fin (n+2+C.size),
      let bit := fun (u : Fin n → Bool) => (C.wires (List.ofFn u ++ [false,true])).getD w.val false
      (∀ u ∈ Y, bit u = true) ∧ ∀ v ∈ N, bit v = false) →
    let refs := C.gates.flatMap (fun g => g.inputs)
    let d := 2*(2*B-2)
    (h-2)*m ≤ (h-2)*(B-1) + d*(refs.length-refs.toFinset.card) ∧
    (h-2+d)*m ≤ (h-2)*(B-1) + d*(C.size+1)) := by
  intro n m B h Y N hB hh hR hS C hfan hRB hw0 refs d
  obtain ⟨w, hw⟩ := hw0
  have hYw : ∀ u ∈ Y, val C u w.val = true := fun u hu => hw.1 u hu
  have hNw : ∀ v ∈ N, val C v w.val = false := fun v hv => hw.2 v hv
  have hG := cone_good C n w.val B hRB hfan hB
  have hK : ∀ i ∈ (↑(cone C n w.val) : Set ℕ), ∀ a ∈ rd C n i, a ∈ (↑(cone C n w.val) : Set ℕ) := by
    intro i hi a ha
    exact Finset.mem_coe.2 (hG.hcl i (Finset.mem_coe.1 hi) a ha).1
  have hwK : w.val ∈ (↑(cone C n w.val) : Set ℕ) := Finset.mem_coe.2 hG.hw
  have hcross : ∀ G ⊆ (⟨cone C n w.val, rd C n, w.val, n, B⟩ : Tr).V,
      (⟨cone C n w.val, rd C n, w.val, n, B⟩ : Tr).B ≤ (⟨cone C n w.val, rd C n, w.val, n, B⟩ : Tr).wt G →
      (⟨cone C n w.val, rd C n, w.val, n, B⟩ : Tr).wt G ≤ 2 * (⟨cone C n w.val, rd C n, w.val, n, B⟩ : Tr).B - 2 →
      h ≤ ((⟨cone C n w.val, rd C n, w.val, n, B⟩ : Tr).bd G).card := by
    intro G _ hlo hhi
    have hSc := card_fin_filter n G
    obtain ⟨z, hzY, hzN⟩ := hS (Finset.univ.filter (fun j : Fin n => j.val ∈ G))
      (by rw [hSc]; exact hlo) (by rw [hSc]; exact hhi)
    refine fool C n hRB (↑(cone C n w.val)) (↑G) hK w.val hwK Y N hYw hNw _ ?_ h z hzY hzN _ ?_
    · intro j _; simp
    · intro i hi a ha hc
      unfold Tr.bd
      rw [Finset.mem_filter]
      refine ⟨(hG.hcl i hi a ha).1, i, hi, ha, ?_⟩
      simp only [Finset.mem_coe] at hc
      tauto
  obtain ⟨c, h1, h2, h3⟩ := Tr.skel hG h hcross
  have hmk : m ≤ ((cone C n w.val).filter (· < n)).card := by
    have := hR (Finset.univ.filter (fun j : Fin n => j.val ∈ cone C n w.val)) (by
      intro u hu v hv
      obtain ⟨j, hj, hne⟩ := sep C n hRB (↑(cone C n w.val)) hK w.val hwK Y N hYw hNw u hu v hv
      exact ⟨j, by simpa using hj, hne⟩)
    rw [card_fin_filter] at this
    exact this
  have hVlt : ∀ a ∈ cone C n w.val, a < n + 2 + C.size :=
    fun a ha => lt_of_le_of_lt (hG.hle a ha) w.2
  have hA := rep_bound C n w.val (cone C n w.val) hG.hw hVlt hG.hle
    (fun a ha i hi => (hG.hcl a ha i hi).2) hG.hrd
  have hBs := size_bound C n (cone C n w.val) hVlt hfan h3
  exact arith m _ c _ h B _ C.size hh hB hmk h1 h2 hA hBs

end Glue

end PEqualNP.Outside.L_lib_2020

theorem PEqualNP.Outside.L_lib_2020 : (∀ (n m B h : Nat) (Y N : Set (Fin n → Bool)), 2 ≤ B → 2 ≤ h →
  (∀ R : Finset (Fin n),
    (∀ u ∈ Y, ∀ v ∈ N, ∃ j ∈ R, u j ≠ v j) → m ≤ R.card) →
  (∀ S : Finset (Fin n), B ≤ S.card → S.card ≤ 2*B-2 →
    ∃ z : Fin (2^(h-1)+1) → (Fin n → Bool),
      (∀ i, z i ∈ Y) ∧ ∀ i k, i ≠ k →
        (fun j => if j ∈ S then z i j else z k j) ∈ N) →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C →
    (∃ w : Fin (n+2+C.size),
      let bit := fun (u : Fin n → Bool) => (C.wires (List.ofFn u ++ [false,true])).getD w.val false
      (∀ u ∈ Y, bit u = true) ∧ ∀ v ∈ N, bit v = false) →
    let refs := C.gates.flatMap (fun g => g.inputs)
    let d := 2*(2*B-2)
    (h-2)*m ≤ (h-2)*(B-1) + d*(refs.length-refs.toFinset.card) ∧
    (h-2+d)*m ≤ (h-2)*(B-1) + d*(C.size+1)) := by
  exact PEqualNP.Outside.L_lib_2020.main_thm
