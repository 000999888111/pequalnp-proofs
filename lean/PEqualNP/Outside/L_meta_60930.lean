import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60930

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (k : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD k false = true ↔ k = u.val ∨ k = n + v.val := by
  unfold PEqualNP.Represents.oneEach
  by_cases hk : k < n
  · rw [List.getD_append _ _ _ _ (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD, hk]
    constructor
    · intro h; left; rw [← h]
    · rintro (h | h)
      · subst h; rfl
      · omega
  · rw [List.getD_append_right _ _ _ _ (by simpa using hk)]
    simp only [List.length_ofFn]
    have hu := u.isLt
    have hv := v.isLt
    by_cases h2 : k - n < m
    · simp [List.getD_eq_getElem?_getD, h2, Fin.ext_iff]
      omega
    · simp [List.getD_eq_getElem?_getD, h2]
      omega

theorem W_prefix (gs ex : List Gate) (x : List Bool) : ∃ t, W (gs ++ ex) x = W gs x ++ t := by
  induction ex using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (W (gs ++ ex) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_snoc, ht, List.append_assoc]

theorem W_stable (gs ex : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (W (gs ++ ex) x).getD j false = (W gs x).getD j false := by
  obtain ⟨t, ht⟩ := W_prefix gs ex x
  rw [ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hj)]

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) : (PEqualNP.Represents.oneEach u v).length = n + m := by
  simp [PEqualNP.Represents.oneEach]

def tab {Q : Type} (D : Q → Bool) (val : Q → ℕ → Bool) (w : ℕ) : Q → Bool := fun q => D q && val q w

def res {Q : Type} (D : Q → Bool) (f : Q → Bool) : Q → Bool := fun q => D q && f q

def Bad {Q : Type} (N : ℕ) (val : Q → ℕ → Bool) (D f : Q → Bool) : Prop :=
  f = D ∨ f = (fun _ => false) ∨ ∃ z, z < N ∧ f = tab D val z

def badB {Q : Type} [DecidableEq (Q → Bool)] (N : ℕ) (val : Q → ℕ → Bool) (D f : Q → Bool) : Bool :=
  decide (f = D) || (decide (f = fun _ => false) || (List.range N).any (fun z => decide (f = tab D val z)))

theorem badB_iff {Q : Type} [DecidableEq (Q → Bool)] (N : ℕ) (val : Q → ℕ → Bool) (D f : Q → Bool) :
    badB N val D f = true ↔ Bad N val D f := by
  simp [badB, Bad]

def Tset {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool) (D : Q → Bool) :
    Finset (Q → Bool) :=
  ((Finset.range s).image (fun k => tab D val (N + k))).filter (fun f => badB N val D f = false)

theorem mem_Tset {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool) (D f : Q → Bool) :
    f ∈ Tset N s val D ↔ (∃ k, k < s ∧ tab D val (N + k) = f) ∧ ¬ Bad N val D f := by
  unfold Tset
  rw [Finset.mem_filter, Finset.mem_image, ← badB_iff]
  simp

theorem Tset_card {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool) (D : Q → Bool) :
    (Tset N s val D).card ≤ s := by
  unfold Tset
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

theorem res_tab {Q : Type} (val : Q → ℕ → Bool) (D' D'' : Q → Bool)
    (hs : ∀ q, D'' q = true → D' q = true) (w : ℕ) : res D'' (tab D' val w) = tab D'' val w := by
  funext q
  simp only [res, tab]
  cases h : D'' q
  · simp
  · simp [hs q h]

theorem bad_res {Q : Type} (N : ℕ) (val : Q → ℕ → Bool) (D' D'' : Q → Bool)
    (hs : ∀ q, D'' q = true → D' q = true) (f : Q → Bool) (h : Bad N val D' f) :
    Bad N val D'' (res D'' f) := by
  rcases h with h | h | ⟨z, hz, h⟩
  · left
    funext q
    simp only [res, h]
    cases h2 : D'' q
    · simp
    · simp [hs q h2]
  · right; left
    funext q
    simp [res, h]
  · right; right
    exact ⟨z, hz, by rw [h, res_tab val D' D'' hs]⟩

theorem count {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool) (D' D'' : Q → Bool)
    (hs : ∀ q, D'' q = true → D' q = true) (K : Finset (Q → Bool)) (hK : K ⊆ Tset N s val D')
    (h : ∀ t ∈ K, Bad N val D'' (res D'' t) ∨ ∃ e ∈ Tset N s val D', e ∉ K ∧ res D'' e = res D'' t) :
    (Tset N s val D'').card + K.card ≤ (Tset N s val D').card := by
  have hsub : Tset N s val D'' ⊆ (Tset N s val D' \ K).image (res D'') := by
    intro f hf
    obtain ⟨⟨k, hk, rfl⟩, hg⟩ := (mem_Tset N s val D'' f).mp hf
    have h0 : tab D' val (N + k) ∈ Tset N s val D' :=
      (mem_Tset N s val D' _).mpr ⟨⟨k, hk, rfl⟩, fun hb => hg (by
        have := bad_res N val D' D'' hs _ hb
        rwa [res_tab val D' D'' hs] at this)⟩
    by_cases hin : tab D' val (N + k) ∈ K
    · rcases h _ hin with hb | ⟨e, he, heK, hee⟩
      · rw [res_tab val D' D'' hs] at hb
        exact absurd hb hg
      · exact Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he, heK⟩, by rw [hee, res_tab val D' D'' hs]⟩
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_sdiff.mpr ⟨h0, hin⟩, res_tab val D' D'' hs _⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ((Tset N s val D' \ K).image (res D'')).card ≤ (Tset N s val D' \ K).card := Finset.card_image_le
  have h3 := Finset.card_sdiff_of_subset hK
  have h4 := Finset.card_le_card hK
  omega

theorem tab_eq {Q : Type} (val : Q → ℕ → Bool) (D : Q → Bool) (c z : ℕ)
    (h : tab D val c = tab D val z) (q : Q) (hq : D q = true) : val q c = val q z := by
  have := congrFun h q
  simpa [tab, hq] using this

theorem lemA {Q : Type} (N s : ℕ) (val : Q → ℕ → Bool)
    (hform : ∀ w, N ≤ w → w < N + s → (∀ q, val q w = true) ∨ (∀ q, val q w = false) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a && val q b)) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a || val q b)))
    (D' D'' : Q → Bool) (hs : ∀ q, D'' q = true → D' q = true) (a b : Q)
    (ha : D' a = true) (hb : D' b = true) (z : ℕ)
    (hdead : ∀ q, D'' q = true → val q z = false)
    (hpin : ∀ y, y < N → y ≠ z → val a y = true → val b y = true)
    (nu : ℕ) (hnu : nu < N + s) (hnua : val a nu = true) (hnub : val b nu = false)
    (hnuz : tab D' val nu ≠ tab D' val z) :
    ∃ w, N ≤ w ∧ w < N + s ∧ ¬ Bad N val D' (tab D' val w) ∧ val a w = true ∧ val b w = false ∧
      (Bad N val D'' (tab D'' val w) ∨ ∃ d, N ≤ d ∧ d < N + s ∧ ¬ Bad N val D' (tab D' val d) ∧
        (val a d = true → val b d = true) ∧ tab D'' val d = tab D'' val w ∧
        ∀ q, D' q = true → val q w = (val q z || val q d)) := by
  classical
  have hex : ∃ w, val a w = true ∧ val b w = false ∧ tab D' val w ≠ tab D' val z := ⟨nu, hnua, hnub, hnuz⟩
  obtain ⟨hwa, hwb, hwz⟩ := Nat.find_spec hex
  have hmin : ∀ c, c < Nat.find hex → val a c = true → val b c = false → tab D' val c = tab D' val z := by
    intro c hc h1 h2
    by_contra h3
    exact Nat.find_min hex hc ⟨h1, h2, h3⟩
  have hle : Nat.find hex ≤ nu := Nat.find_min' hex ⟨hnua, hnub, hnuz⟩
  generalize Nat.find hex = w at hwa hwb hwz hmin hle
  have hwN : N ≤ w := by
    by_contra hlt
    have hne : w ≠ z := fun e => hwz (by rw [e])
    have := hpin w (by omega) hne hwa
    rw [hwb] at this
    exact absurd this (by simp)
  have hgood : ¬ Bad N val D' (tab D' val w) := by
    rintro (h | h | ⟨y, hy, h⟩)
    · have := congrFun h b
      simp [tab, hb, hwb] at this
    · have := congrFun h a
      simp [tab, ha, hwa] at this
    · by_cases hyz : y = z
      · exact hwz (by rw [h, hyz])
      · have h1 := tab_eq val D' w y h a ha
        have h2 := tab_eq val D' w y h b hb
        have := hpin y hy hyz (by rw [← h1]; exact hwa)
        rw [← h2, hwb] at this
        exact absurd this (by simp)
  refine ⟨w, hwN, by omega, hgood, hwa, hwb, ?_⟩
  have keyA : ∀ c d, c < w → (∀ q, val q w = (val q c && val q d)) → val b c = false →
      Bad N val D'' (tab D'' val w) := by
    intro c d hc hv hbc
    have hac : val a c = true := by
      have := hv a
      rw [hwa] at this
      cases h : val a c
      · rw [h] at this; simp at this
      · rfl
    have hcz := hmin c hc hac hbc
    right; left
    funext q
    simp only [tab]
    cases hq : D'' q
    · simp
    · have h1 := tab_eq val D' c z hcz q (hs q hq)
      rw [hv q, h1, hdead q hq]
      simp
  have keyO : ∀ c d, c < w → d < w → (∀ q, val q w = (val q c || val q d)) → val a c = true →
      (Bad N val D'' (tab D'' val w) ∨ ∃ d, N ≤ d ∧ d < N + s ∧ ¬ Bad N val D' (tab D' val d) ∧
        (val a d = true → val b d = true) ∧ tab D'' val d = tab D'' val w ∧
        ∀ q, D' q = true → val q w = (val q z || val q d)) := by
    intro c d hc hd hv hac
    have hb2 := hv b
    rw [hwb] at hb2
    have hbc : val b c = false := by
      cases h : val b c
      · rfl
      · rw [h] at hb2; simp at hb2
    have hbd : val b d = false := by
      cases h : val b d
      · rfl
      · rw [h] at hb2; simp at hb2
    have hcz := hmin c hc hac hbc
    have hform2 : ∀ q, D' q = true → val q w = (val q z || val q d) := by
      intro q hq
      rw [hv q, tab_eq val D' c z hcz q hq]
    have heq : tab D'' val d = tab D'' val w := by
      funext q
      simp only [tab]
      cases hq : D'' q
      · simp
      · rw [hform2 q (hs q hq), hdead q hq]
        simp
    by_cases hdN : d < N
    · left; right; right
      exact ⟨d, hdN, heq.symm⟩
    · by_cases hbad : Bad N val D' (tab D' val d)
      · left
        have := bad_res N val D' D'' hs _ hbad
        rwa [res_tab val D' D'' hs, heq] at this
      · right
        refine ⟨d, by omega, by omega, hbad, ?_, heq, hform2⟩
        intro had
        exfalso
        have hdz := hmin d hd had hbd
        apply hwz
        funext q
        simp only [tab]
        cases hq : D' q
        · simp
        · rw [hform2 q hq, tab_eq val D' d z hdz q hq]
          simp
  rcases hform w hwN (by omega) with h | h | ⟨c, d, hc, hd, hv⟩ | ⟨c, d, hc, hd, hv⟩
  · rw [h b] at hwb
    exact absurd hwb (by simp)
  · rw [h a] at hwa
    exact absurd hwa (by simp)
  · left
    have hb2 := hv b
    rw [hwb] at hb2
    cases hbc : val b c
    · exact keyA c d hc hv hbc
    · have hbd : val b d = false := by
        rw [hbc] at hb2
        simpa using hb2.symm
      exact keyA d c hd (fun q => by rw [hv q, Bool.and_comm]) hbd
  · have ha2 := hv a
    rw [hwa] at ha2
    cases hac : val a c
    · have had : val a d = true := by
        rw [hac] at ha2
        simpa using ha2.symm
      rcases keyO d c hd hc (fun q => by rw [hv q, Bool.or_comm]) had with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exact keyO c d hc hd hv hac

theorem lemA1 {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool)
    (hform : ∀ w, N ≤ w → w < N + s → (∀ q, val q w = true) ∨ (∀ q, val q w = false) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a && val q b)) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a || val q b)))
    (D' D'' : Q → Bool) (hs : ∀ q, D'' q = true → D' q = true) (a b : Q)
    (ha : D' a = true) (hb : D' b = true) (z : ℕ)
    (hdead : ∀ q, D'' q = true → val q z = false)
    (hpin : ∀ y, y < N → y ≠ z → val a y = true → val b y = true)
    (nu : ℕ) (hnu : nu < N + s) (hnua : val a nu = true) (hnub : val b nu = false)
    (hnuz : tab D' val nu ≠ tab D' val z) :
    (Tset N s val D'').card + 1 ≤ (Tset N s val D').card := by
  obtain ⟨w, hwN, hws, hgood, hwa, hwb, hrest⟩ :=
    lemA N s val hform D' D'' hs a b ha hb z hdead hpin nu hnu hnua hnub hnuz
  have hmem : tab D' val w ∈ Tset N s val D' :=
    (mem_Tset N s val D' _).mpr ⟨⟨w - N, by omega, by rw [Nat.add_sub_cancel' hwN]⟩, hgood⟩
  have := count N s val D' D'' hs {tab D' val w} (Finset.singleton_subset_iff.mpr hmem) (by
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    rcases hrest with h | ⟨d, hdN, hds, hdg, hdab, hdeq, _⟩
    · left; rwa [res_tab val D' D'' hs]
    · right
      refine ⟨tab D' val d, (mem_Tset N s val D' _).mpr ⟨⟨d - N, by omega, by rw [Nat.add_sub_cancel' hdN]⟩, hdg⟩, ?_, ?_⟩
      · rw [Finset.mem_singleton]
        intro e
        have h1 := tab_eq val D' d w e a ha
        have h2 := tab_eq val D' d w e b hb
        have := hdab (by rw [h1]; exact hwa)
        rw [h2, hwb] at this
        exact absurd this (by simp)
      · rw [res_tab val D' D'' hs, res_tab val D' D'' hs, hdeq])
  simpa using this

theorem lemB {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool)
    (hform : ∀ w, N ≤ w → w < N + s → (∀ q, val q w = true) ∨ (∀ q, val q w = false) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a && val q b)) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a || val q b)))
    (D' D'' : Q → Bool) (hs : ∀ q, D'' q = true → D' q = true) (a b : Q)
    (ha : D' a = true) (hb : D' b = true) (z : ℕ)
    (hdead : ∀ q, D'' q = true → val q z = false)
    (hpin : ∀ y, y < N → y ≠ z → val a y = true → val b y = true)
    (nu : ℕ) (hnu : nu < N + s) (hnua : val a nu = true) (hnub : val b nu = false)
    (hnuz : tab D' val nu ≠ tab D' val z)
    (pi : ℕ) (hpis : pi < N + s) (hpig : ¬ Bad N val D' (tab D' val pi))
    (hpiab : val a pi = true → val b pi = true)
    (hpibad : Bad N val D'' (tab D'' val pi))
    (hpiz : ∀ q, D' q = true → val q z = true → val q pi = true) :
    (Tset N s val D'').card + 2 ≤ (Tset N s val D').card := by
  obtain ⟨w, hwN, hws, hgood, hwa, hwb, hrest⟩ :=
    lemA N s val hform D' D'' hs a b ha hb z hdead hpin nu hnu hnua hnub hnuz
  have hpiN : N ≤ pi := by
    by_contra hlt
    exact hpig (Or.inr (Or.inr ⟨pi, by omega, rfl⟩))
  have hmem : tab D' val w ∈ Tset N s val D' :=
    (mem_Tset N s val D' _).mpr ⟨⟨w - N, by omega, by rw [Nat.add_sub_cancel' hwN]⟩, hgood⟩
  have hmemp : tab D' val pi ∈ Tset N s val D' :=
    (mem_Tset N s val D' _).mpr ⟨⟨pi - N, by omega, by rw [Nat.add_sub_cancel' hpiN]⟩, hpig⟩
  have hne : tab D' val pi ≠ tab D' val w := by
    intro e
    have h1 := tab_eq val D' pi w e a ha
    have h2 := tab_eq val D' pi w e b hb
    have := hpiab (by rw [h1]; exact hwa)
    rw [h2, hwb] at this
    exact absurd this (by simp)
  have := count N s val D' D'' hs {tab D' val pi, tab D' val w} (by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hmemp
      · exact hmem) (by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · left; rwa [res_tab val D' D'' hs]
    · rcases hrest with h | ⟨d, hdN, hds, hdg, hdab, hdeq, hdf⟩
      · left; rwa [res_tab val D' D'' hs]
      · right
        refine ⟨tab D' val d, (mem_Tset N s val D' _).mpr ⟨⟨d - N, by omega, by rw [Nat.add_sub_cancel' hdN]⟩, hdg⟩, ?_, ?_⟩
        · rw [Finset.mem_insert, Finset.mem_singleton]
          rintro (e | e)
          · apply hne
            funext q
            simp only [tab]
            cases hq : D' q
            · simp
            · rw [hdf q hq, tab_eq val D' d pi e q hq]
              cases hz : val q z
              · simp
              · simp [hpiz q hq hz]
          · have h1 := tab_eq val D' d w e a ha
            have h2 := tab_eq val D' d w e b hb
            have := hdab (by rw [h1]; exact hwa)
            rw [h2, hwb] at this
            exact absurd this (by simp)
        · rw [res_tab val D' D'' hs, res_tab val D' D'' hs, hdeq])
  rw [Finset.card_pair hne] at this
  exact this

theorem W_block (gs l : List Gate) (x : List Bool) (k : ℕ) (hk : k < l.length) :
    (W (gs ++ l) x).getD (x.length + gs.length + k) false =
      (l[k]).op.eval ((l[k]).inputs.map fun i => (W (gs ++ l.take k) x).getD i false) := by
  have e1 : l.take k ++ ([l[k]] ++ l.drop (k + 1)) = l := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hk]
    exact List.take_append_drop k l
  have e : gs ++ l = (gs ++ l.take k ++ [l[k]]) ++ l.drop (k + 1) := by
    conv_lhs => rw [← e1]
    simp [List.append_assoc]
  have hlen : (gs ++ l.take k).length = gs.length + k := by
    rw [List.length_append, List.length_take]; omega
  rw [e, W_stable _ _ x _ (by rw [List.length_append, hlen]; simp; omega), W_snoc,
    List.getD_append_right _ _ _ _ (by rw [W_length, hlen]; omega)]
  have e0 : x.length + gs.length + k - (W (gs ++ l.take k) x).length = 0 := by
    rw [W_length, hlen]; omega
  rw [e0, List.getD_cons_zero]

theorem gate_form (N : ℕ) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) (k : ℕ) (hk : k < gs.length) :
    (∀ x : List Bool, x.length = N → (W gs x).getD (N + k) false = true) ∨
    (∀ x : List Bool, x.length = N → (W gs x).getD (N + k) false = false) ∨
    (∃ a b, a < N + k ∧ b < N + k ∧ ∀ x : List Bool, x.length = N →
      (W gs x).getD (N + k) false = ((W gs x).getD a false && (W gs x).getD b false)) ∨
    (∃ a b, a < N + k ∧ b < N + k ∧ ∀ x : List Bool, x.length = N →
      (W gs x).getD (N + k) false = ((W gs x).getD a false || (W gs x).getD b false)) := by
  have hval : ∀ x : List Bool, x.length = N → (W gs x).getD (N + k) false =
      (gs[k]).op.eval ((gs[k]).inputs.map fun i => (W (gs.take k) x).getD i false) := by
    intro x hx
    have := W_block [] gs x k hk
    simpa [hx] using this
  have hlt : ∀ x : List Bool, x.length = N → ∀ i, i < N + k →
      (W (gs.take k) x)[i]?.getD false = (W gs x)[i]?.getD false := by
    intro x hx i hi
    have := W_stable (gs.take k) (gs.drop k) x i (by rw [hx, List.length_take]; omega)
    rw [List.take_append_drop] at this
    simpa [List.getD_eq_getElem?_getD] using this.symm
  have hge : ∀ x : List Bool, x.length = N → ∀ i, N + k ≤ i → (W (gs.take k) x)[i]?.getD false = false := by
    intro x hx i hi
    have := List.getD_eq_default (W (gs.take k) x) false (by rw [W_length, hx, List.length_take]; omega : (W (gs.take k) x).length ≤ i)
    simpa [List.getD_eq_getElem?_getD] using this
  obtain ⟨hop, hlen⟩ := hm gs[k] (List.getElem_mem hk)
  rcases hin : (gs[k]).inputs with _ | ⟨i, _ | ⟨j, _ | ⟨j2, tl⟩⟩⟩
  · rcases hop with ho | ho
    · left; intro x hx; rw [hval x hx, hin, ho]; simp [GateOp.eval]
    · right; left; intro x hx; rw [hval x hx, hin, ho]; simp [GateOp.eval]
  · by_cases hi : i < N + k
    · rcases hop with ho | ho
      · right; right; left
        exact ⟨i, i, hi, hi, fun x hx => by rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx i hi]⟩
      · right; right; right
        exact ⟨i, i, hi, hi, fun x hx => by rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx i hi]⟩
    · right; left; intro x hx
      rcases hop with ho | ho
      · rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx i (by omega)]
      · rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx i (by omega)]
  · by_cases hi : i < N + k
    · by_cases hj : j < N + k
      · rcases hop with ho | ho
        · right; right; left
          exact ⟨i, j, hi, hj, fun x hx => by
            rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx i hi, hlt x hx j hj]⟩
        · right; right; right
          exact ⟨i, j, hi, hj, fun x hx => by
            rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx i hi, hlt x hx j hj]⟩
      · rcases hop with ho | ho
        · right; left; intro x hx
          rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx j (by omega)]
        · right; right; right
          exact ⟨i, i, hi, hi, fun x hx => by
            rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx i hi, hge x hx j (by omega)]⟩
    · by_cases hj : j < N + k
      · rcases hop with ho | ho
        · right; left; intro x hx
          rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx i (by omega)]
        · right; right; right
          exact ⟨j, j, hj, hj, fun x hx => by
            rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx j hj, hge x hx i (by omega)]⟩
      · right; left; intro x hx
        rcases hop with ho | ho
        · rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx i (by omega)]
        · rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx i (by omega), hge x hx j (by omega)]
  · rw [hin] at hlen
    simp at hlen

theorem Tset_mono {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool) (D : Q → Bool) :
    Tset N s val D ⊆ Tset N (s + 1) val D := by
  intro f hf
  obtain ⟨⟨k, hk, hkf⟩, hg⟩ := (mem_Tset N s val D f).mp hf
  exact (mem_Tset N (s + 1) val D f).mpr ⟨⟨k, by omega, hkf⟩, hg⟩

theorem snoc_val (gs : List Gate) (op : GateOp) (ka kb : ℕ) (x : List Bool) :
    (W (gs ++ [⟨op, [ka, kb]⟩]) x).getD (x.length + gs.length) false =
      op.eval [(W gs x).getD ka false, (W gs x).getD kb false] := by
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length])]
  have e0 : x.length + gs.length - (W gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]
  rfl

theorem rebuild {Q : Type} [DecidableEq (Q → Bool)] (N N2 : ℕ) (val : Q → ℕ → Bool) (D : Q → Bool)
    (x2 : Q → List Bool) (hx2 : ∀ q, (x2 q).length = N2)
    (hpin : ∀ y, y < N → (∀ q, D q = true → val q y = false) ∨
      ∃ k, k < N2 ∧ ∀ q, D q = true → (x2 q).getD k false = val q y) :
    ∀ s : ℕ, (∀ w, N ≤ w → w < N + s → (∀ q, val q w = true) ∨ (∀ q, val q w = false) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a && val q b)) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a || val q b))) →
    ∃ gs2 : List Gate, gs2.length ≤ (Tset N s val D).card ∧
      (∀ g ∈ gs2, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∀ w, w < N + s → (∃ q, D q = true ∧ val q w = true) → (∃ q, D q = true ∧ val q w = false) →
        ∃ k, k < N2 + gs2.length ∧ ∀ q, D q = true → (W gs2 (x2 q)).getD k false = val q w := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨[], by simp, by simp, ?_⟩
    intro w hw ⟨q1, hq1, hv1⟩ _
    rcases hpin w (by omega) with h | ⟨k, hk, h⟩
    · rw [h q1 hq1] at hv1
      exact absurd hv1 (by simp)
    · exact ⟨k, by simpa using hk, fun q hq => by rw [W_nil]; exact h q hq⟩
  | succ s ih =>
    intro hform
    obtain ⟨gs2, hlen, hmono, hav⟩ := ih (fun w h1 h2 => hform w h1 (by omega))
    have hcard := Finset.card_le_card (Tset_mono N s val D)
    by_cases hA : (∃ k, k < N2 + gs2.length ∧ ∀ q, D q = true → (W gs2 (x2 q)).getD k false = val q (N + s)) ∨
        (∀ q, D q = true → val q (N + s) = true) ∨ (∀ q, D q = true → val q (N + s) = false)
    · refine ⟨gs2, by omega, hmono, ?_⟩
      intro w hw ⟨q1, hq1, hv1⟩ ⟨q0, hq0, hv0⟩
      by_cases hws : w < N + s
      · exact hav w hws ⟨q1, hq1, hv1⟩ ⟨q0, hq0, hv0⟩
      · have e : w = N + s := by omega
        subst e
        rcases hA with h | h | h
        · exact h
        · rw [h q0 hq0] at hv0
          exact absurd hv0 (by simp)
        · rw [h q1 hq1] at hv1
          exact absurd hv1 (by simp)
    · have hna : ¬ ∃ k, k < N2 + gs2.length ∧ ∀ q, D q = true → (W gs2 (x2 q)).getD k false = val q (N + s) :=
        fun h => hA (Or.inl h)
      obtain ⟨q0, hq0, hv0⟩ : ∃ q, D q = true ∧ val q (N + s) = false := by
        by_contra hno
        apply hA
        right; left
        intro q hq
        cases hv : val q (N + s)
        · exact absurd ⟨q, hq, hv⟩ hno
        · rfl
      obtain ⟨q1, hq1, hv1⟩ : ∃ q, D q = true ∧ val q (N + s) = true := by
        by_contra hno
        apply hA
        right; right
        intro q hq
        cases hv : val q (N + s)
        · rfl
        · exact absurd ⟨q, hq, hv⟩ hno
      have hsplit : ∀ c, c < N + s → (∃ k, k < N2 + gs2.length ∧ ∀ q, D q = true → (W gs2 (x2 q)).getD k false = val q c) ∨
          (∀ q, D q = true → val q c = true) ∨ (∀ q, D q = true → val q c = false) := by
        intro c hc
        by_cases h1 : ∃ q, D q = true ∧ val q c = true
        · by_cases h0 : ∃ q, D q = true ∧ val q c = false
          · exact Or.inl (hav c hc h1 h0)
          · right; left
            intro q hq
            cases hv : val q c
            · exact absurd ⟨q, hq, hv⟩ h0
            · rfl
        · right; right
          intro q hq
          cases hv : val q c
          · rfl
          · exact absurd ⟨q, hq, hv⟩ h1
      have hcopy : ∀ c, c < N + s → (∀ q, D q = true → val q c = val q (N + s)) → False := by
        intro c hc he
        rcases hsplit c hc with ⟨k, hk, h⟩ | h | h
        · exact hna ⟨k, hk, fun q hq => by rw [h q hq, he q hq]⟩
        · have := he q0 hq0
          rw [h q0 hq0, hv0] at this
          exact absurd this (by simp)
        · have := he q1 hq1
          rw [h q1 hq1, hv1] at this
          exact absurd this (by simp)
      have hnotin : tab D val (N + s) ∉ Tset N s val D := by
        intro hin
        obtain ⟨⟨k, hk, hkf⟩, _⟩ := (mem_Tset N s val D _).mp hin
        exact hcopy (N + k) (by omega) (fun q hq => tab_eq val D _ _ hkf q hq)
      have hin : tab D val (N + s) ∈ Tset N (s + 1) val D := by
        refine (mem_Tset N (s + 1) val D _).mpr ⟨⟨s, by omega, rfl⟩, ?_⟩
        rintro (h | h | ⟨z, hz, h⟩)
        · have := congrFun h q0
          simp [tab, hq0, hv0] at this
        · have := congrFun h q1
          simp [tab, hq1, hv1] at this
        · exact hcopy z (by omega) (fun q hq => (tab_eq val D _ _ h q hq).symm)
      have hcard2 : (Tset N s val D).card + 1 ≤ (Tset N (s + 1) val D).card := by
        have hsub : insert (tab D val (N + s)) (Tset N s val D) ⊆ Tset N (s + 1) val D := by
          intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact hin
          · exact Tset_mono N s val D hf
        have := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hnotin] at this
      have hadd : ∀ (op : GateOp) (ka kb a b : ℕ), (op = GateOp.and ∨ op = GateOp.or) →
          ka < N2 + gs2.length → kb < N2 + gs2.length →
          (∀ q, D q = true → (W gs2 (x2 q)).getD ka false = val q a) →
          (∀ q, D q = true → (W gs2 (x2 q)).getD kb false = val q b) →
          (∀ q, D q = true → val q (N + s) = op.eval [val q a, val q b]) →
          ∃ gs3 : List Gate, gs3.length ≤ (Tset N (s + 1) val D).card ∧
            (∀ g ∈ gs3, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
            ∀ w, w < N + (s + 1) → (∃ q, D q = true ∧ val q w = true) → (∃ q, D q = true ∧ val q w = false) →
              ∃ k, k < N2 + gs3.length ∧ ∀ q, D q = true → (W gs3 (x2 q)).getD k false = val q w := by
        intro op ka kb a b hop hka hkb ha hb hv
        refine ⟨gs2 ++ [⟨op, [ka, kb]⟩], by simp; omega, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · exact hmono g hg
          · rw [List.mem_singleton] at hg
            subst hg
            exact ⟨hop, by simp⟩
        · intro w hw h1 h0
          by_cases hws : w < N + s
          · obtain ⟨k, hk, h⟩ := hav w hws h1 h0
            refine ⟨k, by simp; omega, fun q hq => ?_⟩
            rw [W_stable gs2 _ (x2 q) k (by rw [hx2]; exact hk)]
            exact h q hq
          · have e : w = N + s := by omega
            subst e
            refine ⟨N2 + gs2.length, by simp, fun q hq => ?_⟩
            have := snoc_val gs2 op ka kb (x2 q)
            rw [hx2] at this
            rw [this, ha q hq, hb q hq, hv q hq]
      rcases hform (N + s) (by omega) (by omega) with h | h | ⟨a, b, ha, hb, hv⟩ | ⟨a, b, ha, hb, hv⟩
      · rw [h q0] at hv0
        exact absurd hv0 (by simp)
      · rw [h q1] at hv1
        exact absurd hv1 (by simp)
      · rcases hsplit a ha with ⟨ka, hka, hak⟩ | hat | haf
        · rcases hsplit b hb with ⟨kb, hkb, hbk⟩ | hbt | hbf
          · exact hadd GateOp.and ka kb a b (Or.inl rfl) hka hkb hak hbk (fun q _ => by rw [hv q]; simp [GateOp.eval])
          · exact (hcopy a ha (fun q hq => by rw [hv q, hbt q hq]; simp)).elim
          · have := hv q1
            rw [hv1, hbf q1 hq1] at this
            simp at this
        · exact (hcopy b hb (fun q hq => by rw [hv q, hat q hq]; simp)).elim
        · have := hv q1
          rw [hv1, haf q1 hq1] at this
          simp at this
      · rcases hsplit a ha with ⟨ka, hka, hak⟩ | hat | haf
        · rcases hsplit b hb with ⟨kb, hkb, hbk⟩ | hbt | hbf
          · exact hadd GateOp.or ka kb a b (Or.inr rfl) hka hkb hak hbk (fun q _ => by rw [hv q]; simp [GateOp.eval])
          · have := hv q0
            rw [hv0, hbt q0 hq0] at this
            simp at this
          · exact (hcopy a ha (fun q hq => by rw [hv q, hbf q hq]; simp)).elim
        · have := hv q0
          rw [hv0, hat q0 hq0] at this
          simp at this
        · exact (hcopy b hb (fun q hq => by rw [hv q, haf q hq]; simp)).elim

theorem main (n m : ℕ) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (T : Fin (n + 1) → Fin (m + 1) → Bool) (wP wM wH : ℕ)
    (hwP : wP < n + 1 + (m + 1) + gs.length) (hwM : wM < n + 1 + (m + 1) + gs.length)
    (hwH : wH < n + 1 + (m + 1) + gs.length)
    (vP : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD wP false = T i j)
    (vM : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD wM false = !T i j)
    (vH : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD wH false =
      decide (i = Fin.last n ∨ j = Fin.last m))
    (hT : T (Fin.last n) (Fin.last m) = true)
    (j0 : Fin m) (h2 : T (Fin.last n) j0.castSucc = false)
    (i1 i2 : Fin n) (j1 : Fin m) (h3 : T i1.castSucc j1.castSucc = true)
    (h4 : T i2.castSucc j1.castSucc = false) :
    ∃ gs2 : List Gate, gs2.length + 3 ≤ gs.length ∧
      (∀ g ∈ gs2, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∀ w, w < n + 1 + (m + 1) + gs.length →
        (∃ (i : Fin n) (j : Fin m), (W gs (PEqualNP.Represents.oneEach i.castSucc j.castSucc)).getD w false = true) →
        (∃ (i : Fin n) (j : Fin m), (W gs (PEqualNP.Represents.oneEach i.castSucc j.castSucc)).getD w false = false) →
        ∃ k, k < n + m + gs2.length ∧ ∀ (i : Fin n) (j : Fin m),
          (W gs2 (PEqualNP.Represents.oneEach i j)).getD k false =
            (W gs (PEqualNP.Represents.oneEach i.castSucc j.castSucc)).getD w false := by
  obtain ⟨val, hvaldef⟩ : ∃ val : Fin (n + 1) × Fin (m + 1) → ℕ → Bool,
      ∀ q w, val q w = (W gs (PEqualNP.Represents.oneEach q.1 q.2)).getD w false := ⟨_, fun _ _ => rfl⟩
  have hform : ∀ w, n + 1 + (m + 1) ≤ w → w < n + 1 + (m + 1) + gs.length →
      (∀ q, val q w = true) ∨ (∀ q, val q w = false) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a && val q b)) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a || val q b)) := by
    intro w h1 h2
    have := gate_form (n + 1 + (m + 1)) gs hm (w - (n + 1 + (m + 1))) (by omega)
    rw [Nat.add_sub_cancel' h1] at this
    rcases this with h | h | ⟨a, b, ha, hb, h⟩ | ⟨a, b, ha, hb, h⟩
    · exact Or.inl (fun q => by rw [hvaldef]; exact h _ (oneEach_len _ _))
    · exact Or.inr (Or.inl (fun q => by rw [hvaldef]; exact h _ (oneEach_len _ _)))
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, ha, hb, fun q => by
        rw [hvaldef, hvaldef, hvaldef]; exact h _ (oneEach_len _ _)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, ha, hb, fun q => by
        rw [hvaldef, hvaldef, hvaldef]; exact h _ (oneEach_len _ _)⟩))
  have hpin : ∀ (q : Fin (n + 1) × Fin (m + 1)) (y : ℕ), y < n + 1 + (m + 1) →
      (val q y = true ↔ y = q.1.val ∨ y = n + 1 + q.2.val) := by
    intro q y hy
    rw [hvaldef, W_input gs _ y (by rw [oneEach_len]; exact hy)]
    exact oneEach_getD _ _ _
  have hvP : ∀ q : Fin (n + 1) × Fin (m + 1), val q wP = T q.1 q.2 := fun q => by
    rw [hvaldef]; exact vP q.1 q.2
  have hvM : ∀ q : Fin (n + 1) × Fin (m + 1), val q wM = !T q.1 q.2 := fun q => by
    rw [hvaldef]; exact vM q.1 q.2
  have hvH : ∀ q : Fin (n + 1) × Fin (m + 1), val q wH = decide (q.1 = Fin.last n ∨ q.2 = Fin.last m) :=
    fun q => by rw [hvaldef]; exact vH q.1 q.2
  obtain ⟨D0, hD0⟩ : ∃ D0 : Fin (n + 1) × Fin (m + 1) → Bool, ∀ q, D0 q = true := ⟨fun _ => true, fun _ => rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1 : Fin (n + 1) × Fin (m + 1) → Bool, ∀ q, D1 q = true ↔ q.2.val ≠ m :=
    ⟨fun q => decide (q.2.val ≠ m), fun q => by simp⟩
  obtain ⟨D2, hD2⟩ : ∃ D2 : Fin (n + 1) × Fin (m + 1) → Bool, ∀ q, D2 q = true ↔ q.1.val ≠ n ∧ q.2.val ≠ m :=
    ⟨fun q => decide (q.1.val ≠ n ∧ q.2.val ≠ m), fun q => by simp⟩
  have hi1 := i1.isLt
  have hj0 := j0.isLt
  have step1 : (Tset (n + 1 + (m + 1)) gs.length val D1).card + 2 ≤
      (Tset (n + 1 + (m + 1)) gs.length val D0).card := by
    refine lemB (n + 1 + (m + 1)) gs.length val hform D0 D1 (fun q _ => hD0 q)
      (Fin.last n, Fin.last m) (Fin.last n, j0.castSucc) (hD0 _) (hD0 _) (n + 1 + m) ?_ ?_ wP hwP ?_ ?_ ?_
      wH hwH ?_ ?_ ?_ ?_
    · intro q hq
      rw [hD1] at hq
      by_contra hcon
      rw [Bool.not_eq_false] at hcon
      rcases (hpin q (n + 1 + m) (by omega)).mp hcon with h | h
      · have := q.1.isLt; omega
      · omega
    · intro y hy hyz hay
      rcases (hpin (Fin.last n, Fin.last m) y hy).mp hay with h | h
      · exact (hpin (Fin.last n, j0.castSucc) y hy).mpr (Or.inl h)
      · simp only [Fin.val_last] at h
        exact absurd h hyz
    · rw [hvP]; exact hT
    · rw [hvP]; exact h2
    · intro e
      have e1 := tab_eq val _ _ _ e (i1.castSucc, j1.castSucc) (hD0 _)
      rw [hvP] at e1
      simp only at e1
      rw [h3] at e1
      have hj1 := j1.isLt
      rcases (hpin (i1.castSucc, j1.castSucc) (n + 1 + m) (by omega)).mp e1.symm with h | h
      · simp at h
        omega
      · simp at h
        omega
    · rintro (e | e | ⟨y, hy, e⟩)
      · have e1 := congrFun e (i1.castSucc, j0.castSucc)
        simp only [tab, hD0, hvH, Bool.true_and, decide_eq_true_eq] at e1
        rcases e1 with e1 | e1
        · have := congrArg Fin.val e1
          simp at this
          omega
        · have := congrArg Fin.val e1
          simp at this
          omega
      · have e1 := congrFun e (Fin.last n, Fin.last m)
        simp [tab, hD0, hvH] at e1
      · have e1 := tab_eq val _ _ _ e (Fin.last n, j0.castSucc) (hD0 _)
        have e2 := tab_eq val _ _ _ e (i1.castSucc, Fin.last m) (hD0 _)
        rw [hvH] at e1 e2
        have e3 := (hpin (Fin.last n, j0.castSucc) y hy).mp (by rw [← e1]; simp)
        have e4 := (hpin (i1.castSucc, Fin.last m) y hy).mp (by rw [← e2]; simp)
        simp at e3 e4
        omega
    · intro _
      rw [hvH]; simp
    · right; right
      refine ⟨n, by omega, ?_⟩
      funext q
      simp only [tab]
      cases hq : D1 q
      · simp
      · rw [hD1] at hq
        simp only [Bool.true_and]
        rw [hvH]
        apply Bool.eq_iff_iff.mpr
        rw [hpin q _ (by omega), decide_eq_true_iff]
        constructor
        · rintro (e1 | e1)
          · exact Or.inl (by rw [e1]; simp)
          · exact absurd (by rw [e1]; simp) hq
        · rintro (e1 | e1)
          · exact Or.inl (Fin.ext (by simp; omega))
          · have := q.1.isLt; omega
    · intro q _ hz
      rw [hvH]
      rcases (hpin q (n + 1 + m) (by omega)).mp hz with h | h
      · have := q.1.isLt; omega
      · simp only [decide_eq_true_eq]
        exact Or.inr (Fin.ext (by simp; omega))
  have hrow : ∀ (nu : ℕ) (i : Fin n) (j : Fin m) (q' : Fin (n + 1) × Fin (m + 1)),
      nu < n + 1 + (m + 1) + gs.length → D1 q' = true →
      val (Fin.last n, j.castSucc) nu = true → val (i.castSucc, j.castSucc) nu = false →
      val q' nu ≠ val q' n →
      (Tset (n + 1 + (m + 1)) gs.length val D2).card + 1 ≤
        (Tset (n + 1 + (m + 1)) gs.length val D1).card := by
    intro nu i j q' hnu hq' hna hnb hne
    have hi := i.isLt
    have hj := j.isLt
    refine lemA1 (n + 1 + (m + 1)) gs.length val hform D1 D2 ?_
      (Fin.last n, j.castSucc) (i.castSucc, j.castSucc) ((hD1 _).mpr (by simp; omega))
      ((hD1 _).mpr (by simp; omega)) n ?_ ?_ nu hnu hna hnb ?_
    · intro q hq
      rw [hD2] at hq
      exact (hD1 q).mpr hq.2
    · intro q hq
      rw [hD2] at hq
      by_contra hcon
      rw [Bool.not_eq_false] at hcon
      rcases (hpin q n (by omega)).mp hcon with h | h
      · exact hq.1 h.symm
      · omega
    · intro y hy hyz hay
      rcases (hpin (Fin.last n, j.castSucc) y hy).mp hay with h | h
      · simp only [Fin.val_last] at h
        exact absurd h hyz
      · exact (hpin (i.castSucc, j.castSucc) y hy).mpr (Or.inr h)
    · intro e
      exact hne (tab_eq val _ _ _ e q' hq')
  have step2 : (Tset (n + 1 + (m + 1)) gs.length val D2).card + 1 ≤
      (Tset (n + 1 + (m + 1)) gs.length val D1).card := by
    have hi1 := i1.isLt
    have hi2 := i2.isLt
    have hj1 := j1.isLt
    cases hu : T (Fin.last n) j1.castSucc
    · refine hrow wM i1 j1 (i2.castSucc, j1.castSucc) hwM ((hD1 _).mpr (by simp; omega)) ?_ ?_ ?_
      · rw [hvM]; simp [hu]
      · rw [hvM]; simp [h3]
      · rw [hvM]
        simp only [h4, Bool.not_false]
        intro e
        rcases (hpin (i2.castSucc, j1.castSucc) n (by omega)).mp e.symm with h | h
        · simp at h; omega
        · omega
    · refine hrow wP i2 j1 (Fin.last n, j0.castSucc) hwP ((hD1 _).mpr (by simp; omega)) ?_ ?_ ?_
      · rw [hvP]; exact hu
      · rw [hvP]; exact h4
      · rw [hvP]
        simp only [h2]
        intro e
        have := (hpin (Fin.last n, j0.castSucc) n (by omega)).mpr (Or.inl (by simp))
        rw [← e] at this
        exact absurd this (by simp)
  have hcard0 := Tset_card (n + 1 + (m + 1)) gs.length val D0
  obtain ⟨x2, hx2def⟩ : ∃ x2 : Fin (n + 1) × Fin (m + 1) → List Bool, ∀ q, x2 q =
      if h : q.1.val < n ∧ q.2.val < m then
        PEqualNP.Represents.oneEach (⟨q.1.val, h.1⟩ : Fin n) (⟨q.2.val, h.2⟩ : Fin m)
      else List.replicate (n + m) false := ⟨_, fun _ => rfl⟩
  have hx2len : ∀ q, (x2 q).length = n + m := by
    intro q
    rw [hx2def]
    split
    · exact oneEach_len _ _
    · simp
  have hx2D : ∀ q, D2 q = true → ∀ k, ((x2 q).getD k false = true ↔ k = q.1.val ∨ k = n + q.2.val) := by
    intro q hq k
    rw [hD2] at hq
    have h : q.1.val < n ∧ q.2.val < m := ⟨by have := q.1.isLt; omega, by have := q.2.isLt; omega⟩
    rw [hx2def]
    split
    · exact oneEach_getD _ _ _
    · exact absurd h (by assumption)
  obtain ⟨gs2, hlen, hmono, hav⟩ := rebuild (n + 1 + (m + 1)) (n + m) val D2 x2 hx2len (by
    intro y hy
    by_cases hyn : y < n
    · right
      refine ⟨y, by omega, fun q hq => ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [hx2D q hq, hpin q y hy]
      rw [hD2] at hq
      have := q.1.isLt
      omega
    · by_cases hyn2 : y = n ∨ y = n + 1 + m
      · left
        intro q hq
        rw [hD2] at hq
        by_contra hcon
        rw [Bool.not_eq_false] at hcon
        have := (hpin q y hy).mp hcon
        have := q.1.isLt
        omega
      · right
        refine ⟨y - 1, by omega, fun q hq => ?_⟩
        apply Bool.eq_iff_iff.mpr
        rw [hx2D q hq, hpin q y hy]
        rw [hD2] at hq
        have := q.1.isLt
        omega) gs.length hform
  refine ⟨gs2, by omega, hmono, ?_⟩
  intro w hw ⟨i, j, hij⟩ ⟨i', j', hij'⟩
  have hDc : ∀ (i : Fin n) (j : Fin m), D2 (i.castSucc, j.castSucc) = true := by
    intro i j
    rw [hD2]
    have := i.isLt
    have := j.isLt
    simp
    omega
  obtain ⟨k, hk, h⟩ := hav w hw ⟨(i.castSucc, j.castSucc), hDc i j, by rw [hvaldef]; exact hij⟩
    ⟨(i'.castSucc, j'.castSucc), hDc i' j', by rw [hvaldef]; exact hij'⟩
  refine ⟨k, hk, fun a b => ?_⟩
  have := h (a.castSucc, b.castSucc) (hDc a b)
  rw [hvaldef, hx2def] at this
  simpa using this

end PEqualNP.Outside.L_meta_60930

theorem PEqualNP.Outside.L_meta_60930 :
let fits := fun {a b t : ℕ} (A : Fin a → Fin b → Bool)
    (W : Fin t → Fin a → Fin b → Bool) (s : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (neg : ℕ) (out : Fin t → ℕ),
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
    C.output < a + b + C.size ∧ neg < a + b + C.size ∧
    PEqualNP.Represents.Represents A C ∧
    PEqualNP.Represents.Represents (fun i j => !(A i j)) ⟨C.gates, neg⟩ ∧
    ∀ h, out h < a + b + C.size ∧
      PEqualNP.Represents.Represents (W h) ⟨C.gates, out h⟩
∀ (n m t s : ℕ) (A : Fin (n+1) → Fin (m+1) → Bool)
    (W : Fin t → Fin (n+1) → Fin (m+1) → Bool),
  let u := Fin.last n
  let v := Fin.last m
  let B := fun (i : Fin n) (j : Fin m) => A i.castSucc j.castSucc
  let keep := fun (h : Fin t) (i : Fin n) (j : Fin m) => W h i.castSucc j.castSucc
  let H := fun (i : Fin (n+1)) (j : Fin (m+1)) => decide (i = u ∨ j = v)
  let wants : Fin (t+1) → Fin (n+1) → Fin (m+1) → Bool := Fin.cases H W
  (∃ i : Fin n, A i.castSucc v ≠ A u v) →
  (∃ j : Fin m, A u j.castSucc ≠ A u v) →
  (∃ i i' j, B i j ≠ B i' j) → (∃ i j j', B i j ≠ B i j') →
  (∀ h, ∃ i j i' j', keep h i j ≠ keep h i' j') →
  fits A wants s → ∃ d : ℕ, fits B keep d ∧ d + 3 ≤ s := by
  intro fits n m t s A W u v B keep H wants h1 h2 h3 h4 h5
  rintro ⟨C, neg, out, hM, hsz, ho, hneg, hA, hN, hout⟩
  have hmono : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have := hM g hg
    exact ⟨by simpa using this.1, this.2⟩
  have hsz' : C.gates.length ≤ s := hsz
  obtain ⟨j0, hj0⟩ := h2
  obtain ⟨i1, i2, j1, h12⟩ := h3
  have key : ∃ gs2 : List PEqualNP.CircuitLowerBounds.Gate, gs2.length + 3 ≤ C.gates.length ∧
      (∀ g ∈ gs2, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∀ w, w < n + 1 + (m + 1) + C.gates.length →
        (∃ (i : Fin n) (j : Fin m), (PEqualNP.Outside.L_meta_60930.W C.gates
          (PEqualNP.Represents.oneEach i.castSucc j.castSucc)).getD w false = true) →
        (∃ (i : Fin n) (j : Fin m), (PEqualNP.Outside.L_meta_60930.W C.gates
          (PEqualNP.Represents.oneEach i.castSucc j.castSucc)).getD w false = false) →
        ∃ k, k < n + m + gs2.length ∧ ∀ (i : Fin n) (j : Fin m),
          (PEqualNP.Outside.L_meta_60930.W gs2 (PEqualNP.Represents.oneEach i j)).getD k false =
            (PEqualNP.Outside.L_meta_60930.W C.gates
              (PEqualNP.Represents.oneEach i.castSucc j.castSucc)).getD w false := by
    have vH : ∀ i j, (PEqualNP.Outside.L_meta_60930.W C.gates (PEqualNP.Represents.oneEach i j)).getD
        (out 0) false = decide (i = Fin.last n ∨ j = Fin.last m) := fun i j => (hout 0).2 i j
    cases hc : A (Fin.last n) (Fin.last m)
    · have e2 : A (Fin.last n) j0.castSucc = true := by
        cases h : A (Fin.last n) j0.castSucc
        · exact absurd (h.trans hc.symm) hj0
        · rfl
      cases h : A i1.castSucc j1.castSucc
      · have h' : A i2.castSucc j1.castSucc = true := by
          cases h'' : A i2.castSucc j1.castSucc
          · exact absurd (h.trans h''.symm) h12
          · rfl
        exact PEqualNP.Outside.L_meta_60930.main n m C.gates hmono (fun i j => !A i j) neg C.output (out 0)
          hneg ho (hout 0).1 (fun i j => hN i j) (fun i j => (hA i j).trans (Bool.not_not _).symm) vH
          (by simp [hc]) j0 (by simp [e2]) i1 i2 j1 (by simp [h]) (by simp [h'])
      · have h' : A i2.castSucc j1.castSucc = false := by
          cases h'' : A i2.castSucc j1.castSucc
          · rfl
          · exact absurd (h.trans h''.symm) h12
        exact PEqualNP.Outside.L_meta_60930.main n m C.gates hmono (fun i j => !A i j) neg C.output (out 0)
          hneg ho (hout 0).1 (fun i j => hN i j) (fun i j => (hA i j).trans (Bool.not_not _).symm) vH
          (by simp [hc]) j0 (by simp [e2]) i2 i1 j1 (by simp [h']) (by simp [h])
    · have e2 : A (Fin.last n) j0.castSucc = false := by
        cases h : A (Fin.last n) j0.castSucc
        · rfl
        · exact absurd (h.trans hc.symm) hj0
      cases h : A i1.castSucc j1.castSucc
      · have h' : A i2.castSucc j1.castSucc = true := by
          cases h'' : A i2.castSucc j1.castSucc
          · exact absurd (h.trans h''.symm) h12
          · rfl
        exact PEqualNP.Outside.L_meta_60930.main n m C.gates hmono A C.output neg (out 0)
          ho hneg (hout 0).1 (fun i j => hA i j) (fun i j => hN i j) vH hc j0 e2 i2 i1 j1 h' h
      · have h' : A i2.castSucc j1.castSucc = false := by
          cases h'' : A i2.castSucc j1.castSucc
          · rfl
          · exact absurd (h.trans h''.symm) h12
        exact PEqualNP.Outside.L_meta_60930.main n m C.gates hmono A C.output neg (out 0)
          ho hneg (hout 0).1 (fun i j => hA i j) (fun i j => hN i j) vH hc j0 e2 i1 i2 j1 h h'
  obtain ⟨gs2, hlen, hmono2, hav⟩ := key
  have hBt : ∃ (i : Fin n) (j : Fin m), A i.castSucc j.castSucc = true := by
    cases h : A i1.castSucc j1.castSucc
    · refine ⟨i2, j1, ?_⟩
      cases h'' : A i2.castSucc j1.castSucc
      · exact absurd (h.trans h''.symm) h12
      · rfl
    · exact ⟨i1, j1, h⟩
  have hBf : ∃ (i : Fin n) (j : Fin m), A i.castSucc j.castSucc = false := by
    cases h : A i1.castSucc j1.castSucc
    · exact ⟨i1, j1, h⟩
    · refine ⟨i2, j1, ?_⟩
      cases h'' : A i2.castSucc j1.castSucc
      · rfl
      · exact absurd (h.trans h''.symm) h12
  obtain ⟨it, jt, hBt⟩ := hBt
  obtain ⟨jf, jff, hBf⟩ := hBf
  obtain ⟨kA, hkA, hvA⟩ := hav C.output ho ⟨it, jt, (hA _ _).trans hBt⟩ ⟨jf, jff, (hA _ _).trans hBf⟩
  obtain ⟨kN, hkN, hvN⟩ := hav neg hneg ⟨jf, jff, (hN _ _).trans (by simp [hBf])⟩
    ⟨it, jt, (hN _ _).trans (by simp [hBt])⟩
  have hk : ∀ h : Fin t, ∃ k, k < n + m + gs2.length ∧ ∀ (i : Fin n) (j : Fin m),
      (PEqualNP.Outside.L_meta_60930.W gs2 (PEqualNP.Represents.oneEach i j)).getD k false =
        W h i.castSucc j.castSucc := by
    intro h
    have hw : ∀ i j, (PEqualNP.Outside.L_meta_60930.W C.gates (PEqualNP.Represents.oneEach i j)).getD
        (out h.succ) false = W h i j := fun i j => (hout h.succ).2 i j
    obtain ⟨a, b, a', b', hab⟩ := h5 h
    have hex : (∃ (i : Fin n) (j : Fin m), W h i.castSucc j.castSucc = true) ∧
        (∃ (i : Fin n) (j : Fin m), W h i.castSucc j.castSucc = false) := by
      cases hx : W h a.castSucc b.castSucc
      · refine ⟨⟨a', b', ?_⟩, ⟨a, b, hx⟩⟩
        cases hy : W h a'.castSucc b'.castSucc
        · exact absurd (hx.trans hy.symm) hab
        · rfl
      · refine ⟨⟨a, b, hx⟩, ⟨a', b', ?_⟩⟩
        cases hy : W h a'.castSucc b'.castSucc
        · rfl
        · exact absurd (hx.trans hy.symm) hab
    obtain ⟨⟨a1, b1, hx1⟩, ⟨a0, b0, hx0⟩⟩ := hex
    obtain ⟨k, hk, hv⟩ := hav (out h.succ) (hout h.succ).1 ⟨a1, b1, (hw _ _).trans hx1⟩
      ⟨a0, b0, (hw _ _).trans hx0⟩
    exact ⟨k, hk, fun i j => (hv i j).trans (hw _ _)⟩
  choose kk hkk hvk using hk
  refine ⟨gs2.length, ⟨⟨gs2, kA⟩, kN, kk, ?_, le_refl _, hkA, hkN, ?_, ?_, fun h => ⟨hkk h, ?_⟩⟩, by omega⟩
  · intro g hg
    have := hmono2 g hg
    exact ⟨by simpa using this.1, this.2⟩
  · intro i j
    exact (hvA i j).trans (hA _ _)
  · intro i j
    exact (hvN i j).trans (hN _ _)
  · intro i j
    exact hvk h i j
