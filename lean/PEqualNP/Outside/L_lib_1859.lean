import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1859_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

lemma wires_append_gate (gs : List Gate) (g : Gate) (out : ℕ) (x : List Bool) :
    (Circuit.mk (gs ++ [g]) out).wires x =
      (Circuit.mk gs out).wires x ++
        [g.op.eval (g.inputs.map (fun i => ((Circuit.mk gs out).wires x).getD i false))] := by
  simp [Circuit.wires, List.foldl_append]

lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_append_gate, List.length_append, List.length_singleton, ih, List.length_append, List.length_singleton]
    dsimp only; omega

lemma wires_prefix (gs1 gs2 : List Gate) (out : ℕ) (x : List Bool) (w : ℕ) (hw : w < x.length + gs1.length) :
    ((Circuit.mk (gs1 ++ gs2) out).wires x).getD w false = ((Circuit.mk gs1 out).wires x).getD w false := by
  induction gs2 using List.reverseRecOn with
  | nil => simp
  | append_singleton gs2 g ih =>
    rw [← List.append_assoc, wires_append_gate]
    have hlen : ((Circuit.mk (gs1 ++ gs2) out).wires x).length = x.length + (gs1 ++ gs2).length :=
      wires_length (Circuit.mk (gs1 ++ gs2) out) x
    have hw2 : w < ((Circuit.mk (gs1 ++ gs2) out).wires x).length := by
      rw [hlen, List.length_append]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hw2, ← List.getD_eq_getElem?_getD]
    exact ih

lemma wires_getD_input (C : Circuit) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (C.wires x).getD w false = x.getD w false := by
  rcases C with ⟨gs, out⟩
  have h := wires_prefix [] gs out x w (by simpa using hw)
  simpa [Circuit.wires] using h

lemma wires_getD_gate_rb (C : Circuit) (x : List Bool) (hRB : ReadsBack x.length C)
    (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map (fun i => (C.wires x).getD i false)) := by
  rcases C with ⟨gs, out⟩
  have hsplit : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    have h1 := List.take_append_drop j gs
    have h2 : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    simpa [List.append_assoc] using h1.symm
  have htake_len : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hgate : gateAt ⟨gs, out⟩ j = gs[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, hj]
  have hpre := wires_prefix (gs.take j ++ [gs[j]]) (gs.drop (j + 1)) out x (x.length + j)
    (by simp [htake_len]; exact hj)
  rw [← hsplit] at hpre
  rw [hpre, wires_append_gate, hgate]
  have hlen : ((Circuit.mk (gs.take j) out).wires x).length = x.length + j := by
    rw [wires_length, htake_len]
  have hlast : (((Circuit.mk (gs.take j) out).wires x) ++
      [(gs[j]).op.eval ((gs[j]).inputs.map (fun i => ((Circuit.mk (gs.take j) out).wires x).getD i false))]).getD
      (x.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map (fun i => ((Circuit.mk (gs.take j) out).wires x).getD i false)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simp
  rw [hlast]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < x.length + j := by
    have := hRB j hj i
    rw [hgate] at this
    exact this hi
  have hpre2 := wires_prefix (gs.take j) ([gs[j]] ++ gs.drop (j + 1)) out x i (by rw [htake_len]; exact hi_lt)
  have hsplit2 : gs.take j ++ ([gs[j]] ++ gs.drop (j + 1)) = gs := by
    simpa [List.append_assoc] using hsplit.symm
  rw [hsplit2] at hpre2
  exact hpre2.symm

lemma gate_or_two (C : Circuit) (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (j : ℕ) (hj : j < C.gates.length) :
    (gateAt C j).op = GateOp.or ∧ ∃ w1 w2, (gateAt C j).inputs = [w1, w2] := by
  have hgmem : gateAt C j ∈ C.gates := by
    have : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
    rw [this]; exact List.getElem_mem hj
  obtain ⟨hop, hlen⟩ := hOr (gateAt C j) hgmem
  rcases h : (gateAt C j).inputs with _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩ <;> simp [h] at hlen
  exact ⟨hop, w1, w2, rfl⟩

def idxFn (k a : ℕ) : ℕ := if a % 2 = 0 then a / 2 else k + a / 2

lemma idxFn_lt (k a : ℕ) (ha : a < 2 * k) : idxFn k a < 2 * k := by
  dsimp only [idxFn]; split_ifs <;> omega

lemma idxFn_inj (k a b : ℕ) (ha : a < 2 * k) (hb : b < 2 * k) (heq : idxFn k a = idxFn k b) :
    a = b := by
  dsimp only [idxFn] at heq
  split_ifs at heq <;> omega

def evenTour (k a b : ℕ) : Prop :=
  a ≠ b ∧ ((idxFn k b + 2 * k - idxFn k a) % (2 * k) < k ∨
    ((idxFn k b + 2 * k - idxFn k a) % (2 * k) = k ∧ idxFn k a < k))

instance (k a b : ℕ) : Decidable (evenTour k a b) := by
  unfold evenTour; infer_instance

lemma evenTour_total (k a b : ℕ) (ha : a < 2 * k) (hb : b < 2 * k) (hne : a ≠ b) :
    evenTour k a b ∨ evenTour k b a := by
  have hia := idxFn_lt k a ha
  have hib := idxFn_lt k b hb
  have hne_i : idxFn k a ≠ idxFn k b := fun h => hne (idxFn_inj k a b ha hb h)
  have hsum : (idxFn k b + 2 * k - idxFn k a) % (2 * k) +
      (idxFn k a + 2 * k - idxFn k b) % (2 * k) = 2 * k := by
    by_cases hlt : idxFn k a < idxFn k b
    · have h1 : (idxFn k b + 2 * k - idxFn k a) % (2 * k) = idxFn k b - idxFn k a := by
        have : idxFn k b + 2 * k - idxFn k a = (idxFn k b - idxFn k a) + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (idxFn k a + 2 * k - idxFn k b) % (2 * k) = idxFn k a + 2 * k - idxFn k b :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have hgt : idxFn k b < idxFn k a := by omega
      have h1 : (idxFn k b + 2 * k - idxFn k a) % (2 * k) = idxFn k b + 2 * k - idxFn k a :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (idxFn k a + 2 * k - idxFn k b) % (2 * k) = idxFn k a - idxFn k b := by
        have : idxFn k a + 2 * k - idxFn k b = (idxFn k a - idxFn k b) + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  by_cases h1 : (idxFn k b + 2 * k - idxFn k a) % (2 * k) < k
  · left; exact ⟨hne, Or.inl h1⟩
  · by_cases h2 : (idxFn k b + 2 * k - idxFn k a) % (2 * k) = k
    · have h3 : (idxFn k a + 2 * k - idxFn k b) % (2 * k) = k := by omega
      by_cases hia_lt : idxFn k a < k
      · left; exact ⟨hne, Or.inr ⟨h2, hia_lt⟩⟩
      · have hib_lt : idxFn k b < k := by
          by_contra hnb
          have h1' : idxFn k b + 2 * k - idxFn k a < 2 * k ∨ idxFn k b + 2 * k - idxFn k a ≥ 2 * k := by omega
          rcases h1' with hlt' | hge'
          · rw [Nat.mod_eq_of_lt hlt'] at h2; omega
          · have : idxFn k b + 2 * k - idxFn k a = (idxFn k b - idxFn k a) + 2 * k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
        right; exact ⟨hne.symm, Or.inr ⟨h3, hib_lt⟩⟩
    · right; exact ⟨hne.symm, Or.inl (by omega)⟩

lemma evenTour_card (k a : ℕ) (ha : a < 2 * k) :
    ((Finset.range (2 * k)).filter (fun b => evenTour k a b)).card ≤
      if a % 2 = 0 then k else k - 1 := by
  let S := (Finset.range (2 * k)).filter (fun b => evenTour k a b)
  let bound := if a % 2 = 0 then k else k - 1
  let f : ℕ → ℕ := fun b => (idxFn k b + 2 * k - idxFn k a) % (2 * k)
  have hinj : Set.InjOn f S := by
    intro b1 hb1 b2 hb2 heq
    have hb1_lt : b1 < 2 * k := Finset.mem_range.mp (Finset.mem_filter.mp hb1).1
    have hb2_lt : b2 < 2 * k := Finset.mem_range.mp (Finset.mem_filter.mp hb2).1
    have hi1 := idxFn_lt k b1 hb1_lt
    have hi2 := idxFn_lt k b2 hb2_lt
    have hia := idxFn_lt k a ha
    have heq_i : idxFn k b1 = idxFn k b2 := by
      dsimp only [f] at heq
      have h1 : (idxFn k b1 + 2 * k - idxFn k a) % (2 * k) =
          if idxFn k a ≤ idxFn k b1 then idxFn k b1 - idxFn k a else idxFn k b1 + 2 * k - idxFn k a := by
        split_ifs with hle
        · have : idxFn k b1 + 2 * k - idxFn k a = (idxFn k b1 - idxFn k a) + 2 * k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have h2 : (idxFn k b2 + 2 * k - idxFn k a) % (2 * k) =
          if idxFn k a ≤ idxFn k b2 then idxFn k b2 - idxFn k a else idxFn k b2 + 2 * k - idxFn k a := by
        split_ifs with hle
        · have : idxFn k b2 + 2 * k - idxFn k a = (idxFn k b2 - idxFn k a) + 2 * k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at heq
      split_ifs at heq <;> omega
    exact idxFn_inj k b1 b2 hb1_lt hb2_lt heq_i
  have hsub : S.image f ⊆ Finset.Icc 1 bound := by
    intro d hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
    have hb_lt : b < 2 * k := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have htb : evenTour k a b := (Finset.mem_filter.mp hb).2
    have hne_i : idxFn k a ≠ idxFn k b := fun h => htb.1 (idxFn_inj k a b ha hb_lt h)
    have hia := idxFn_lt k a ha
    have hib := idxFn_lt k b hb_lt
    have hpos : 1 ≤ f b := by
      dsimp only [f]
      by_cases hle : idxFn k a ≤ idxFn k b
      · have : idxFn k b + 2 * k - idxFn k a = (idxFn k b - idxFn k a) + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hle_b : f b ≤ bound := by
      dsimp only [f, bound]
      rcases htb.2 with hlt | ⟨heq, hlt_a⟩
      · split_ifs <;> omega
      · have ha0 : a % 2 = 0 := by
          dsimp only [idxFn] at hlt_a; split_ifs at hlt_a with h0
          · exact h0
          · omega
        simp only [ha0, ite_true]; omega
    exact Finset.mem_Icc.mpr ⟨hpos, hle_b⟩
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 bound).card := Finset.card_le_card hsub
    _ = bound := by simp [Nat.card_Icc]

def circTour (t a b : ℕ) : Prop :=
  a ≠ b ∧ 1 ≤ (b + t - a) % t ∧ (b + t - a) % t ≤ t / 2

instance (t a b : ℕ) : Decidable (circTour t a b) := by
  unfold circTour; infer_instance

lemma circTour_total (t a b : ℕ) (ha : a < t) (hb : b < t) (hne : a ≠ b) :
    circTour t a b ∨ circTour t b a := by
  have h1 : (b + t - a) % t = if a ≤ b then b - a else b + t - a := by
    split_ifs with hle
    · have : b + t - a = (b - a) + t := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have h2 : (a + t - b) % t = if b ≤ a then a - b else a + t - b := by
    split_ifs with hle
    · have : a + t - b = (a - b) + t := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  by_cases hle : (b + t - a) % t ≤ t / 2
  · left; refine ⟨hne, ?_, hle⟩; rw [h1]; split_ifs <;> omega
  · right; refine ⟨hne.symm, ?_, ?_⟩
    · rw [h2]; split_ifs <;> omega
    · rw [h1] at hle; rw [h2]; split_ifs at hle ⊢ <;> omega

lemma circTour_card (t a : ℕ) (ha : a < t) :
    ((Finset.range t).filter (fun b => circTour t a b)).card ≤ t / 2 := by
  let S := (Finset.range t).filter (fun b => circTour t a b)
  let f : ℕ → ℕ := fun b => (b + t - a) % t
  have hinj : Set.InjOn f S := by
    intro b1 hb1 b2 hb2 heq
    have hb1_lt : b1 < t := Finset.mem_range.mp (Finset.mem_filter.mp hb1).1
    have hb2_lt : b2 < t := Finset.mem_range.mp (Finset.mem_filter.mp hb2).1
    dsimp only [f] at heq
    have h1 : (b1 + t - a) % t = if a ≤ b1 then b1 - a else b1 + t - a := by
      split_ifs with hle
      · have : b1 + t - a = (b1 - a) + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have h2 : (b2 + t - a) % t = if a ≤ b2 then b2 - a else b2 + t - a := by
      split_ifs with hle
      · have : b2 + t - a = (b2 - a) + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at heq
    split_ifs at heq <;> omega
  have hsub : S.image f ⊆ Finset.Icc 1 (t / 2) := by
    intro d hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
    have htb : circTour t a b := (Finset.mem_filter.mp hb).2
    exact Finset.mem_Icc.mpr ⟨htb.2.1, htb.2.2⟩
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (t / 2)).card := Finset.card_le_card hsub
    _ = t / 2 := by simp [Nat.card_Icc]

def embedEdge (n r m : ℕ) (hrm : 2 * (r + m) ≤ n) (A : Fin r → Finset (Fin m)) (u v : Fin n) : Prop :=
  let t := n - 2 * (r + m)
  let q := t / 2
  if u = v then True
  else if huX : u.val < 2 * r then
    if hvX : v.val < 2 * r then evenTour r u.val v.val
    else if hvY : v.val < 2 * (r + m) then
      let i : Fin r := ⟨u.val / 2, by omega⟩
      let j : Fin m := ⟨(v.val - 2 * r) / 2, by omega⟩
      if u.val % 2 = v.val % 2 then j ∉ A i else j ∈ A i
    else
      let k := v.val - 2 * (r + m)
      if k < 2 * q then (if u.val % 2 = 0 then k < q else q ≤ k)
      else u.val % 2 = 1
  else if huY : u.val < 2 * (r + m) then
    if hvX : v.val < 2 * r then
      let i : Fin r := ⟨v.val / 2, by omega⟩
      let j : Fin m := ⟨(u.val - 2 * r) / 2, by omega⟩
      if v.val % 2 = u.val % 2 then j ∈ A i else j ∉ A i
    else if hvY : v.val < 2 * (r + m) then
      evenTour m (u.val - 2 * r) (v.val - 2 * r)
    else
      let k := v.val - 2 * (r + m)
      if k < 2 * q then (if u.val % 2 = 0 then k < q else q ≤ k)
      else u.val % 2 = 1
  else
    if hvXY : v.val < 2 * (r + m) then
      let k := u.val - 2 * (r + m)
      if k < 2 * q then (if v.val % 2 = 0 then q ≤ k else k < q)
      else v.val % 2 = 0
    else
      circTour t (u.val - 2 * (r + m)) (v.val - 2 * (r + m))

instance (n r m : ℕ) (hrm : 2 * (r + m) ≤ n) (A : Fin r → Finset (Fin m)) (u v : Fin n) :
    Decidable (embedEdge n r m hrm A u v) := by
  unfold embedEdge; infer_instance

def embedMask (n r m : ℕ) (hrm : 2 * (r + m) ≤ n) (A : Fin r → Finset (Fin m))
    (_ : Bool) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => embedEdge n r m hrm A u v)

lemma embedMask_self (n r m : ℕ) (hrm : 2 * (r + m) ≤ n) (A : Fin r → Finset (Fin m))
    (b : Bool) (u : Fin n) : u ∈ embedMask n r m hrm A b u := by
  simp [embedMask, embedEdge]

lemma embedMask_fits (n r m : ℕ) (hrm : 2 * (r + m) ≤ n) (A : Fin r → Finset (Fin m)) :
    ∀ u v : Fin n, u ≠ v →
      ∃ j ∈ embedMask n r m hrm A false u,
        j ∈ embedMask n r m hrm A true v ∧ (j = u ↔ j ≠ v) := by
  intro u v huv
  have htot : embedEdge n r m hrm A u v ∨ embedEdge n r m hrm A v u := by
    unfold embedEdge
    simp only [huv, huv.symm, ite_false]
    by_cases huX : u.val < 2 * r <;> by_cases hvX : v.val < 2 * r
    · simp only [huX, hvX, dite_true]
      exact evenTour_total r u.val v.val huX hvX (fun h => huv (Fin.ext h))
    · by_cases hvY : v.val < 2 * (r + m)
      · simp only [huX, hvX, hvY, dite_true, dite_false]
        by_cases hp : u.val % 2 = v.val % 2 <;> simp only [hp, ite_true, ite_false]
        · exact Classical.em _ |> Or.symm
        · exact Classical.em _
      · simp only [huX, hvX, hvY, dite_true, dite_false, show u.val < 2 * (r + m) by omega]
        split_ifs <;> omega
    · by_cases huY : u.val < 2 * (r + m)
      · simp only [huX, hvX, huY, dite_true, dite_false]
        by_cases hp : v.val % 2 = u.val % 2 <;> simp only [hp, ite_true, ite_false]
        · exact Classical.em _
        · exact Classical.em _ |> Or.symm
      · simp only [huX, hvX, huY, dite_true, dite_false, show v.val < 2 * (r + m) by omega]
        split_ifs <;> omega
    · by_cases huY : u.val < 2 * (r + m) <;> by_cases hvY : v.val < 2 * (r + m)
      · simp only [huX, hvX, huY, hvY, dite_true, dite_false]
        exact evenTour_total m (u.val - 2 * r) (v.val - 2 * r) (by omega) (by omega) (fun h => huv (Fin.ext (by omega)))
      · simp only [huX, hvX, huY, hvY, dite_true, dite_false]
        split_ifs <;> omega
      · simp only [huX, hvX, huY, hvY, dite_true, dite_false]
        split_ifs <;> omega
      · simp only [huX, hvX, huY, hvY, dite_false]
        exact circTour_total (n - 2 * (r + m)) (u.val - 2 * (r + m)) (v.val - 2 * (r + m))
          (by omega) (by omega) (fun h => huv (Fin.ext (by omega)))
  rcases htot with huv_e | hvu_e
  · refine ⟨v, ?_, embedMask_self n r m hrm A true v, by simp [huv.symm]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_e⟩
  · refine ⟨u, embedMask_self n r m hrm A false u, ?_, by simp [huv]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu_e⟩

lemma embedMask_matrix (n r m : ℕ) (hrm : 2 * (r + m) ≤ n) (A : Fin r → Finset (Fin m))
    (i : Fin r) (j : Fin m) (x y : Fin n) (hx : x.val = 2 * i.val) (hy : y.val = 2 * (r + j.val) + 1) :
    y ∈ embedMask n r m hrm A false x ↔ j ∈ A i := by
  simp only [embedMask, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold embedEdge
  have hne : x ≠ y := fun h => by have := congrArg Fin.val h; omega
  have hxX : x.val < 2 * r := by omega
  have hyX : ¬ y.val < 2 * r := by omega
  have hyY : y.val < 2 * (r + m) := by omega
  have hmod : x.val % 2 ≠ y.val % 2 := by omega
  simp only [hne, ite_false, hxX, hyX, hyY, dite_true, dite_false, hmod]
  have hi : (⟨x.val / 2, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
  have hj : (⟨(y.val - 2 * r) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
  rw [hi, hj]

lemma embedMask_card (n h r m : ℕ) (hr : 0 < r) (hm : 0 < m) (hn2 : n < 2 ^ (h + 1)) (hrm : 2 * (r + m) ≤ n)
    (A : Fin r → Finset (Fin m)) (b : Bool) (u : Fin n) :
    (embedMask n r m hrm A b u).card ≤ 2 ^ h := by
  let t := n - 2 * (r + m)
  let q := t / 2
  have ht_def : t = n - 2 * (r + m) := rfl
  have hq_def : q = t / 2 := rfl
  have hbound : 1 + r + m + q ≤ 2 ^ h := by
    have : 2 * (r + m + q) ≤ n := by omega
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
    omega
  let S := embedMask n r m hrm A b u
  let SX := S.filter (fun v : Fin n => v ≠ u ∧ v.val < 2 * r)
  let SY := S.filter (fun v : Fin n => v ≠ u ∧ 2 * r ≤ v.val ∧ v.val < 2 * (r + m))
  let SZ := S.filter (fun v : Fin n => v ≠ u ∧ 2 * (r + m) ≤ v.val)
  have hcov : S ⊆ ({u} ∪ SX) ∪ (SY ∪ SZ) := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases hvu : v = u
    · left; left; exact hvu
    · by_cases h1 : v.val < 2 * r
      · left; right; exact Finset.mem_filter.mpr ⟨hv, hvu, h1⟩
      · by_cases h2 : v.val < 2 * (r + m)
        · right; left; exact Finset.mem_filter.mpr ⟨hv, hvu, by omega, h2⟩
        · right; right; exact Finset.mem_filter.mpr ⟨hv, hvu, by omega⟩
  have hcard_tot : S.card ≤ 1 + SX.card + SY.card + SZ.card := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le ({u} ∪ SX) (SY ∪ SZ)
    have h3 := Finset.card_union_le {u} SX
    have h4 := Finset.card_union_le SY SZ
    simp only [Finset.card_singleton] at h3
    omega
  have hZ_for_XY : u.val < 2 * (r + m) → SZ.card ≤ if u.val % 2 = 0 then q else q + (t % 2) := by
    intro huXY
    let f : Fin n → ℕ := fun v => v.val - 2 * (r + m)
    have hinj : Set.InjOn f SZ := by
      intro v1 hv1 v2 hv2 heq
      have h1 := (Finset.mem_filter.mp hv1).2.2
      have h2 := (Finset.mem_filter.mp hv2).2.2
      dsimp only [f] at heq; exact Fin.ext (by omega)
    by_cases hu0 : u.val % 2 = 0
    · simp only [hu0, ite_true]
      have hsub : SZ.image f ⊆ Finset.range q := by
        intro k hk
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
        have hmem := (Finset.mem_filter.mp hv).1
        have hne := (Finset.mem_filter.mp hv).2.1
        have hge := (Finset.mem_filter.mp hv).2.2
        have hedge : embedEdge n r m hrm A u v := (Finset.mem_filter.mp hmem).2
        unfold embedEdge at hedge
        simp only [hne.symm, ite_false] at hedge
        by_cases huX : u.val < 2 * r
        · simp only [huX, dite_true, show ¬ v.val < 2 * r by omega, show ¬ v.val < 2 * (r + m) by omega,
            dite_false, hu0, ite_true] at hedge
          split_ifs at hedge with hk2
          · exact Finset.mem_range.mpr hedge
        · simp only [huX, huXY, dite_true, show ¬ v.val < 2 * r by omega, show ¬ v.val < 2 * (r + m) by omega,
            dite_false, hu0, ite_true] at hedge
          split_ifs at hedge with hk2
          · exact Finset.mem_range.mpr hedge
      calc SZ.card = (SZ.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range q).card := Finset.card_le_card hsub
        _ = q := Finset.card_range q
    · simp only [hu0, ite_false]
      have hsub : SZ.image f ⊆ Finset.Ico q t := by
        intro k hk
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
        have hmem := (Finset.mem_filter.mp hv).1
        have hne := (Finset.mem_filter.mp hv).2.1
        have hge := (Finset.mem_filter.mp hv).2.2
        have hedge : embedEdge n r m hrm A u v := (Finset.mem_filter.mp hmem).2
        unfold embedEdge at hedge
        simp only [hne.symm, ite_false] at hedge
        have hlt_t : v.val - 2 * (r + m) < t := by omega
        by_cases huX : u.val < 2 * r
        · simp only [huX, dite_true, show ¬ v.val < 2 * r by omega, show ¬ v.val < 2 * (r + m) by omega,
            dite_false, hu0, ite_false] at hedge
          split_ifs at hedge with hk2
          · exact Finset.mem_Ico.mpr ⟨hedge, hlt_t⟩
          · exact Finset.mem_Ico.mpr ⟨by dsimp only [f]; omega, hlt_t⟩
        · simp only [huX, huXY, dite_true, show ¬ v.val < 2 * r by omega, show ¬ v.val < 2 * (r + m) by omega,
            dite_false, hu0, ite_false] at hedge
          split_ifs at hedge with hk2
          · exact Finset.mem_Ico.mpr ⟨hedge, hlt_t⟩
          · exact Finset.mem_Ico.mpr ⟨by dsimp only [f]; omega, hlt_t⟩
      calc SZ.card = (SZ.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ico q t).card := Finset.card_le_card hsub
        _ = t - q := Nat.card_Ico q t
        _ = q + t % 2 := by omega
  change S.card ≤ 2 ^ h
  by_cases huX : u.val < 2 * r
  · have hSX : SX.card ≤ if u.val % 2 = 0 then r else r - 1 := by
      have hsub : SX.image Fin.val ⊆ (Finset.range (2 * r)).filter (fun b => evenTour r u.val b) := by
        intro b hb
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
        have hmem := (Finset.mem_filter.mp hv).1
        have hne := (Finset.mem_filter.mp hv).2.1
        have hvX := (Finset.mem_filter.mp hv).2.2
        have hedge : embedEdge n r m hrm A u v := (Finset.mem_filter.mp hmem).2
        unfold embedEdge at hedge
        simp only [hne.symm, ite_false, huX, hvX, dite_true] at hedge
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvX, hedge⟩
      calc SX.card = (SX.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ ((Finset.range (2 * r)).filter (fun b => evenTour r u.val b)).card := Finset.card_le_card hsub
        _ ≤ if u.val % 2 = 0 then r else r - 1 := evenTour_card r u.val huX
    have hSY : SY.card ≤ m := by
      let f : Fin n → ℕ := fun v => (v.val - 2 * r) / 2
      have hinj : Set.InjOn f SY := by
        intro v1 hv1 v2 hv2 heq
        have hm1 := (Finset.mem_filter.mp hv1).1
        have hm2 := (Finset.mem_filter.mp hv2).1
        have hne1 := (Finset.mem_filter.mp hv1).2.1
        have hne2 := (Finset.mem_filter.mp hv2).2.1
        have hr1 := (Finset.mem_filter.mp hv1).2.2
        have hr2 := (Finset.mem_filter.mp hv2).2.2
        have he1 : embedEdge n r m hrm A u v1 := (Finset.mem_filter.mp hm1).2
        have he2 : embedEdge n r m hrm A u v2 := (Finset.mem_filter.mp hm2).2
        unfold embedEdge at he1 he2
        simp only [hne1.symm, hne2.symm, ite_false, huX, show ¬ v1.val < 2 * r by omega,
          show ¬ v2.val < 2 * r by omega, hr1.2, hr2.2, dite_true, dite_false] at he1 he2
        have hdiv : (v1.val - 2 * r) / 2 = (v2.val - 2 * r) / 2 := heq
        have hj_eq : (⟨(v1.val - 2 * r) / 2, by omega⟩ : Fin m) = ⟨(v2.val - 2 * r) / 2, by omega⟩ :=
          Fin.ext hdiv
        rw [hj_eq] at he1
        have hmod : v1.val % 2 = v2.val % 2 := by
          by_cases hp1 : u.val % 2 = v1.val % 2 <;> by_cases hp2 : u.val % 2 = v2.val % 2
          · omega
          · simp only [hp1, ite_true] at he1; simp only [hp2, ite_false] at he2; exact absurd he2 he1
          · simp only [hp1, ite_false] at he1; simp only [hp2, ite_true] at he2; exact absurd he1 he2
          · omega
        exact Fin.ext (by omega)
      have hsub : SY.image f ⊆ Finset.range m := by
        intro k hk; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
        have hr := (Finset.mem_filter.mp hv).2.2
        exact Finset.mem_range.mpr (by dsimp only [f]; omega)
      calc SY.card = (SY.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range m).card := Finset.card_le_card hsub
        _ = m := Finset.card_range m
    have hSZ := hZ_for_XY (by omega)
    split_ifs at hSX hSZ with h0 <;> omega
  · by_cases huY : u.val < 2 * (r + m)
    · have hSX : SX.card ≤ r := by
        let f : Fin n → ℕ := fun v => v.val / 2
        have hinj : Set.InjOn f SX := by
          intro v1 hv1 v2 hv2 heq
          have hm1 := (Finset.mem_filter.mp hv1).1
          have hm2 := (Finset.mem_filter.mp hv2).1
          have hne1 := (Finset.mem_filter.mp hv1).2.1
          have hne2 := (Finset.mem_filter.mp hv2).2.1
          have hr1 := (Finset.mem_filter.mp hv1).2.2
          have hr2 := (Finset.mem_filter.mp hv2).2.2
          have he1 : embedEdge n r m hrm A u v1 := (Finset.mem_filter.mp hm1).2
          have he2 : embedEdge n r m hrm A u v2 := (Finset.mem_filter.mp hm2).2
          unfold embedEdge at he1 he2
          simp only [hne1.symm, hne2.symm, ite_false, huX, huY, hr1, hr2, dite_true, dite_false] at he1 he2
          have hdiv : v1.val / 2 = v2.val / 2 := heq
          have hi_eq : (⟨v1.val / 2, by omega⟩ : Fin r) = ⟨v2.val / 2, by omega⟩ := Fin.ext hdiv
          rw [hi_eq] at he1
          have hmod : v1.val % 2 = v2.val % 2 := by
            by_cases hp1 : v1.val % 2 = u.val % 2 <;> by_cases hp2 : v2.val % 2 = u.val % 2
            · omega
            · simp only [hp1, ite_true] at he1; simp only [hp2, ite_false] at he2; exact absurd he1 he2
            · simp only [hp1, ite_false] at he1; simp only [hp2, ite_true] at he2; exact absurd he2 he1
            · omega
          exact Fin.ext (by omega)
        have hsub : SX.image f ⊆ Finset.range r := by
          intro k hk; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
          have hr := (Finset.mem_filter.mp hv).2.2
          exact Finset.mem_range.mpr (by dsimp only [f]; omega)
        calc SX.card = (SX.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range r).card := Finset.card_le_card hsub
          _ = r := Finset.card_range r
      have hSY : SY.card ≤ if u.val % 2 = 0 then m else m - 1 := by
        let f : Fin n → ℕ := fun v => v.val - 2 * r
        have hinj : Set.InjOn f SY := by
          intro v1 hv1 v2 hv2 heq
          have h1 := (Finset.mem_filter.mp hv1).2.2.1
          have h2 := (Finset.mem_filter.mp hv2).2.2.1
          dsimp only [f] at heq; exact Fin.ext (by omega)
        have hsub : SY.image f ⊆ (Finset.range (2 * m)).filter (fun b => evenTour m (u.val - 2 * r) b) := by
          intro b hb
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
          have hmem := (Finset.mem_filter.mp hv).1
          have hne := (Finset.mem_filter.mp hv).2.1
          have hrg := (Finset.mem_filter.mp hv).2.2
          have hedge : embedEdge n r m hrm A u v := (Finset.mem_filter.mp hmem).2
          unfold embedEdge at hedge
          simp only [hne.symm, ite_false, huX, huY, show ¬ v.val < 2 * r by omega, hrg.2, dite_true, dite_false] at hedge
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [f]; omega), hedge⟩
        have hmod : (u.val - 2 * r) % 2 = u.val % 2 := by omega
        calc SY.card = (SY.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.range (2 * m)).filter (fun b => evenTour m (u.val - 2 * r) b)).card := Finset.card_le_card hsub
          _ ≤ if (u.val - 2 * r) % 2 = 0 then m else m - 1 := evenTour_card m (u.val - 2 * r) (by omega)
          _ = if u.val % 2 = 0 then m else m - 1 := by rw [hmod]
      have hSZ := hZ_for_XY huY
      split_ifs at hSY hSZ with h0 <;> omega
    · have hSXY : SX.card + SY.card ≤ r + m := by
        let SXY := S.filter (fun v : Fin n => v ≠ u ∧ v.val < 2 * (r + m))
        have hdisj : Disjoint SX SY := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          have h1 := (Finset.mem_filter.mp hv1).2.2
          have h2 := (Finset.mem_filter.mp hv2).2.2.1; omega
        have hsub : SX ∪ SY ⊆ SXY := by
          intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · have h := Finset.mem_filter.mp hv1
            exact Finset.mem_filter.mpr ⟨h.1, h.2.1, by omega⟩
          · have h := Finset.mem_filter.mp hv2
            exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.2⟩
        let f : Fin n → ℕ := fun v => v.val / 2
        have hinj : Set.InjOn f SXY := by
          intro v1 hv1 v2 hv2 heq
          have hm1 := (Finset.mem_filter.mp hv1).1
          have hm2 := (Finset.mem_filter.mp hv2).1
          have hne1 := (Finset.mem_filter.mp hv1).2.1
          have hne2 := (Finset.mem_filter.mp hv2).2.1
          have hr1 := (Finset.mem_filter.mp hv1).2.2
          have hr2 := (Finset.mem_filter.mp hv2).2.2
          have he1 : embedEdge n r m hrm A u v1 := (Finset.mem_filter.mp hm1).2
          have he2 : embedEdge n r m hrm A u v2 := (Finset.mem_filter.mp hm2).2
          unfold embedEdge at he1 he2
          simp only [hne1.symm, hne2.symm, ite_false, huX, huY, hr1, hr2, dite_true, dite_false] at he1 he2
          have hdiv : v1.val / 2 = v2.val / 2 := heq
          have hmod : v1.val % 2 = v2.val % 2 := by
            split_ifs at he1 he2 <;> omega
          exact Fin.ext (by omega)
        have hsub_r : SXY.image f ⊆ Finset.range (r + m) := by
          intro k hk; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
          have hr := (Finset.mem_filter.mp hv).2.2
          exact Finset.mem_range.mpr (by dsimp only [f]; omega)
        calc SX.card + SY.card = (SX ∪ SY).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ SXY.card := Finset.card_le_card hsub
          _ = (SXY.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (r + m)).card := Finset.card_le_card hsub_r
          _ = r + m := Finset.card_range (r + m)
      have hSZ : SZ.card ≤ q := by
        let f : Fin n → ℕ := fun v => v.val - 2 * (r + m)
        have hinj : Set.InjOn f SZ := by
          intro v1 hv1 v2 hv2 heq
          have h1 := (Finset.mem_filter.mp hv1).2.2
          have h2 := (Finset.mem_filter.mp hv2).2.2
          dsimp only [f] at heq; exact Fin.ext (by omega)
        have hsub : SZ.image f ⊆ (Finset.range t).filter (fun b => circTour t (u.val - 2 * (r + m)) b) := by
          intro b hb
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
          have hmem := (Finset.mem_filter.mp hv).1
          have hne := (Finset.mem_filter.mp hv).2.1
          have hge := (Finset.mem_filter.mp hv).2.2
          have hedge : embedEdge n r m hrm A u v := (Finset.mem_filter.mp hmem).2
          unfold embedEdge at hedge
          simp only [hne.symm, ite_false, huX, huY, show ¬ v.val < 2 * (r + m) by omega, dite_false] at hedge
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [f]; omega), hedge⟩
        calc SZ.card = (SZ.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.range t).filter (fun b => circTour t (u.val - 2 * (r + m)) b)).card := Finset.card_le_card hsub
          _ ≤ t / 2 := circTour_card t (u.val - 2 * (r + m)) (by omega)
      omega

def buildTree (base : ℕ) (gs : List Gate) (lev : ℕ → ℕ) : List ℕ → List Gate × (ℕ → ℕ) × ℕ
  | [] => (gs, lev, 0)
  | [w] => (gs, lev, w)
  | w1 :: w2 :: rest =>
    let ws := w1 :: w2 :: rest
    let half := ws.length / 2
    let r1 := buildTree base gs lev (ws.take half)
    let r2 := buildTree base r1.1 r1.2.1 (ws.drop half)
    let nw := base + r2.1.length
    let g : Gate := { op := GateOp.or, inputs := [r1.2.2, r2.2.2] }
    let lev' := fun x => if x = nw then max (r2.2.1 r1.2.2) (r2.2.1 r2.2.2) + 1 else r2.2.1 x
    (r2.1 ++ [g], lev', nw)
termination_by ws => ws.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

lemma buildTree_spec (base h : ℕ) :
    ∀ (d : ℕ) (ws : List ℕ) (gs : List Gate) (lev : ℕ → ℕ),
      d ≤ h → ws ≠ [] → ws.length ≤ 2 ^ d →
      (∀ w ∈ ws, w < base ∧ lev w = 0) →
      ReadsBack base ⟨gs, 0⟩ →
      (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2) →
      (∀ w < base, lev w = 0) →
      (∀ j < gs.length, lev (base + j) ≤ h ∧
        ∀ w ∈ (gateAt ⟨gs, 0⟩ j).inputs, lev w < lev (base + j)) →
      let res := buildTree base gs lev ws
      (∃ extra, res.1 = gs ++ extra) ∧
      res.2.2 < base + res.1.length ∧
      res.2.1 res.2.2 ≤ d ∧
      ReadsBack base ⟨res.1, 0⟩ ∧
      (∀ g ∈ res.1, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ w < base + gs.length, res.2.1 w = lev w) ∧
      (∀ j < res.1.length, res.2.1 (base + j) ≤ h ∧
        ∀ w ∈ (gateAt ⟨res.1, 0⟩ j).inputs, res.2.1 w < res.2.1 (base + j)) ∧
      (∀ x : List Bool, x.length = base →
        ((Circuit.mk res.1 0).wires x).getD res.2.2 false =
          ws.any (fun w => x.getD w false)) := by
  intro d ws
  induction d generalizing ws with
  | zero =>
    intro gs lev hdh hne hlen hws hRB hOr hlev0 hlevg
    rcases ws with _ | ⟨w, _ | ⟨w2, rest⟩⟩
    · exact absurd rfl hne
    · rw [buildTree]; dsimp only
      have hw := hws w (by simp)
      refine ⟨⟨[], by simp⟩, by omega, by omega, hRB, hOr, fun _ _ => rfl, hlevg, ?_⟩
      intro x hx
      rw [wires_getD_input ⟨gs, 0⟩ x w (by omega)]
      simp
    · simp at hlen
  | succ d ih =>
    intro gs lev hdh hne hlen hws hRB hOr hlev0 hlevg
    rcases ws with _ | ⟨w1, _ | ⟨w2, rest⟩⟩
    · exact absurd rfl hne
    · rw [buildTree]; dsimp only
      have hw := hws w1 (by simp)
      refine ⟨⟨[], by simp⟩, by omega, by omega, hRB, hOr, fun _ _ => rfl, hlevg, ?_⟩
      intro x hx
      rw [wires_getD_input ⟨gs, 0⟩ x w1 (by omega)]
      simp
    · let ws := w1 :: w2 :: rest
      have hws_len : 2 ≤ ws.length := by simp [ws]
      let half := ws.length / 2
      have hhalf_def : half = ws.length / 2 := rfl
      have hhalf1 : 0 < half := by omega
      have hhalf2 : half < ws.length := by omega
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have hl1_ne : ws.take half ≠ [] := by
        intro he; have := congrArg List.length he; simp only [List.length_take, List.length_nil] at this; omega
      have hl2_ne : ws.drop half ≠ [] := by
        intro he; have := congrArg List.length he; simp only [List.length_drop, List.length_nil] at this; omega
      have hl1_len : (ws.take half).length ≤ 2 ^ d := by
        have hws_le : ws.length ≤ 2 ^ (d + 1) := hlen
        simp only [List.length_take]; omega
      have hl2_len : (ws.drop half).length ≤ 2 ^ d := by
        have hws_le : ws.length ≤ 2 ^ (d + 1) := hlen
        simp only [List.length_drop]; omega
      have hws1 : ∀ w ∈ ws.take half, w < base ∧ lev w = 0 := fun w hw => hws w (List.mem_of_mem_take hw)
      have hws2 : ∀ w ∈ ws.drop half, w < base ∧ lev w = 0 := fun w hw => hws w (List.mem_of_mem_drop hw)
      have h1 := ih (ws.take half) gs lev (by omega) hl1_ne hl1_len hws1 hRB hOr hlev0 hlevg
      rcases h1 with ⟨⟨ex1, hex1⟩, hw1_lt, hlev1_le, hRB1, hOr1, hlev1_eq, hlevg1, hev1⟩
      set r1 := buildTree base gs lev (ws.take half)
      have hlev1_0 : ∀ w < base, r1.2.1 w = 0 := fun w hw => by rw [hlev1_eq w (by omega), hlev0 w hw]
      have hws2' : ∀ w ∈ ws.drop half, w < base ∧ r1.2.1 w = 0 := fun w hw =>
        ⟨(hws2 w hw).1, hlev1_0 w (hws2 w hw).1⟩
      have h2 := ih (ws.drop half) r1.1 r1.2.1 (by omega) hl2_ne hl2_len hws2' hRB1 hOr1 hlev1_0 hlevg1
      rcases h2 with ⟨⟨ex2, hex2⟩, hw2_lt, hlev2_le, hRB2, hOr2, hlev2_eq, hlevg2, hev2⟩
      set r2 := buildTree base r1.1 r1.2.1 (ws.drop half)
      have hunf : buildTree base gs lev ws =
          (r2.1 ++ [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }],
           fun x => if x = base + r2.1.length then max (r2.2.1 r1.2.2) (r2.2.1 r2.2.2) + 1 else r2.2.1 x,
           base + r2.1.length) := by
        dsimp only [ws, half, r1, r2]; rw [buildTree]
      rw [hunf]
      dsimp only
      have hw1_lt2 : r1.2.2 < base + r2.1.length := by rw [hex2, List.length_append]; omega
      have hlev_r1 : r2.2.1 r1.2.2 = r1.2.1 r1.2.2 := hlev2_eq r1.2.2 hw1_lt
      have hRB_new : ReadsBack base ⟨r2.1 ++ [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }], 0⟩ := by
        intro j hj w hw
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < r2.1.length
        · have hgat : gateAt ⟨r2.1 ++ [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }], 0⟩ j = gateAt ⟨r2.1, 0⟩ j := by
            simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hgat] at hw; exact hRB2 j hlt w hw
        · have hjeq : j = r2.1.length := by omega
          subst hjeq
          have hgat : gateAt ⟨r2.1 ++ [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }], 0⟩ r2.1.length =
              { op := GateOp.or, inputs := [r1.2.2, r2.2.2] } := by
            simp [gateAt, List.getD_eq_getElem?_getD]
          rw [hgat] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
      refine ⟨⟨ex1 ++ ex2 ++ [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }], by
          rw [hex2, hex1]; simp [List.append_assoc]⟩, by simp, ?_, hRB_new, ?_, ?_, ?_, ?_⟩
      · simp only [ite_true, hlev_r1]; omega
      · intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact hOr2 g hg
        · simp
      · intro w hw
        have hne_nw : w ≠ base + r2.1.length := by rw [hex2, hex1]; simp only [List.length_append]; omega
        simp only [hne_nw, ite_false]
        rw [hlev2_eq w (by rw [hex1, List.length_append]; omega), hlev1_eq w hw]
      · intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < r2.1.length
        · have hne_nw : base + j ≠ base + r2.1.length := by omega
          have hgat : gateAt ⟨r2.1 ++ [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }], 0⟩ j = gateAt ⟨r2.1, 0⟩ j := by
            simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hgat]
          simp only [hne_nw, ite_false]
          refine ⟨(hlevg2 j hlt).1, fun w hw => ?_⟩
          have hw_lt : w < base + j := hRB2 j hlt w hw
          have hne_w : w ≠ base + r2.1.length := by omega
          simp only [hne_w, ite_false]
          exact (hlevg2 j hlt).2 w hw
        · have hjeq : j = r2.1.length := by omega
          subst hjeq
          have hgat : gateAt ⟨r2.1 ++ [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }], 0⟩ r2.1.length =
              { op := GateOp.or, inputs := [r1.2.2, r2.2.2] } := by
            simp [gateAt, List.getD_eq_getElem?_getD]
          rw [hgat]
          simp only [ite_true]
          refine ⟨by rw [hlev_r1]; omega, fun w hw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · have : r1.2.2 ≠ base + r2.1.length := by omega
            simp only [this, ite_false]; omega
          · have : r2.2.2 ≠ base + r2.1.length := by omega
            simp only [this, ite_false]; omega
      · intro x hx
        have hget := wires_getD_gate_rb ⟨r2.1 ++ [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }], 0⟩ x
          (by rw [hx]; exact hRB_new) r2.1.length (by simp)
        rw [hx] at hget
        have hgat : gateAt ⟨r2.1 ++ [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }], 0⟩ r2.1.length =
            { op := GateOp.or, inputs := [r1.2.2, r2.2.2] } := by
          simp [gateAt, List.getD_eq_getElem?_getD]
        rw [hgat] at hget
        rw [hget]
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
        have hp1 := wires_prefix r2.1 [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }] 0 x r1.2.2 (by rw [hx]; exact hw1_lt2)
        have hp2 := wires_prefix r2.1 [{ op := GateOp.or, inputs := [r1.2.2, r2.2.2] }] 0 x r2.2.2 (by rw [hx]; exact hw2_lt)
        have hp1' := wires_prefix r1.1 ex2 0 x r1.2.2 (by rw [hx]; exact hw1_lt)
        rw [← hex2] at hp1'
        rw [hp1, hp1', hp2, hev1 x hx, hev2 x hx]
        have happ : w1 :: w2 :: rest = ws.take half ++ ws.drop half := (List.take_append_drop half ws).symm
        rw [← List.any_append, ← happ]; simp

lemma exists_shallow_circuit (n h : ℕ) (M : Bool → Fin n → Finset (Fin n))
    (hM_eq : M false = M true)
    (hM_ne : ∀ i, (M false i).Nonempty)
    (hM_card : ∀ i, (M false i).card ≤ 2 ^ h) :
    ∃ C : Circuit,
      ReadsBack (2 * n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
        (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j) := by
  have hbuild : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (gs : List Gate) (lev : ℕ → ℕ),
        ReadsBack (2 * n) ⟨gs, 0⟩ ∧
        (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        (∀ w < 2 * n, lev w = 0) ∧
        (∀ j < gs.length, lev (2 * n + j) ≤ h ∧
          ∀ w ∈ (gateAt ⟨gs, 0⟩ j).inputs, lev w < lev (2 * n + j)) ∧
        (∀ i : Fin n, i.val < k → ∃ w < 2 * n + gs.length, ∀ l : Fin (2 * n),
          ((Circuit.mk gs 0).wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ M false i, l.val = 2 * j.val + (if j = i then 1 else 0))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], fun _ => 0, fun j hj => by simp at hj, fun g hg => by simp at hg,
        fun _ _ => rfl, fun j hj => by simp at hj, fun i hi => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨gs, lev, hRB, hOr, hlev0, hlevg, hprev⟩ := ih (by omega)
      let i0 : Fin n := ⟨k, by omega⟩
      let ws : List ℕ := ((M false i0).toList).map (fun j : Fin n => 2 * j.val + (if j = i0 then 1 else 0))
      have hws_ne : ws ≠ [] := by
        dsimp only [ws]
        intro he
        have hlen := congrArg List.length he
        simp only [List.length_map, Finset.length_toList, List.length_nil] at hlen
        have := (hM_ne i0).card_pos; omega
      have hws_len : ws.length ≤ 2 ^ h := by
        dsimp only [ws]; rw [List.length_map, Finset.length_toList]; exact hM_card i0
      have hws_in : ∀ w ∈ ws, w < 2 * n ∧ lev w = 0 := by
        intro w hw
        dsimp only [ws] at hw
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
        have hlt : 2 * j.val + (if j = i0 then 1 else 0) < 2 * n := by split_ifs <;> omega
        exact ⟨hlt, hlev0 _ hlt⟩
      have hbt := buildTree_spec (2 * n) h h ws gs lev (le_refl h) hws_ne hws_len hws_in hRB hOr hlev0 hlevg
      rcases hbt with ⟨⟨ex, hex⟩, hw_lt, _, hRB', hOr', hlev_eq, hlevg', hev⟩
      set res := buildTree (2 * n) gs lev ws
      refine ⟨res.1, res.2.1, hRB', hOr', fun w hw => by rw [hlev_eq w (by omega), hlev0 w hw], hlevg', ?_⟩
      intro i hi
      by_cases hik : i.val < k
      · obtain ⟨w, hw, hwev⟩ := hprev i hik
        refine ⟨w, by rw [hex, List.length_append]; omega, fun l => ?_⟩
        rw [hex, wires_prefix gs ex 0 _ w (by simp; omega)]
        exact hwev l
      · have hieq : i = i0 := Fin.ext (by dsimp only [i0]; omega)
        subst hieq
        refine ⟨res.2.2, hw_lt, fun l => ?_⟩
        rw [hev _ (by simp)]
        apply Bool.eq_iff_iff.mpr
        simp only [ws, List.any_eq_true, List.mem_map, Finset.mem_toList, decide_eq_true_eq]
        constructor
        · rintro ⟨w, ⟨j, hj, rfl⟩, hget⟩
          have hlt : 2 * j.val + (if j = i0 then 1 else 0) < 2 * n := by split_ifs <;> omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true, Option.getD_some,
            decide_eq_true_eq] at hget
          exact ⟨j, hj, (congrArg Fin.val hget).symm⟩
        · rintro ⟨j, hj, hl⟩
          refine ⟨2 * j.val + (if j = i0 then 1 else 0), ⟨j, hj, rfl⟩, ?_⟩
          have hlt : 2 * j.val + (if j = i0 then 1 else 0) < 2 * n := by split_ifs <;> omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true, Option.getD_some,
            decide_eq_true_eq]
          exact Fin.ext hl.symm
  obtain ⟨gs, lev, hRB, hOr, hlev0, hlevg, hall⟩ := hbuild n (le_refl n)
  refine ⟨⟨gs, 0⟩, hRB, hOr, ?_, lev, hlev0, hlevg⟩
  intro b i
  cases b
  · exact hall i i.isLt
  · have := hall i i.isLt
    rw [hM_eq] at this
    exact this

def restrictStep (n r m : ℕ) (C : Circuit) :
    ℕ → List Gate × (ℕ → Option ℕ) × (ℕ → ℕ)
  | 0 =>
    let mp : ℕ → Option ℕ := fun w =>
      if w < 2 * n ∧ w % 2 = 0 ∧ 2 * r ≤ w / 2 ∧ (w / 2) % 2 = 1 ∧ (w / 2 - 2 * r) / 2 < m then
        some ((w / 2 - 2 * r) / 2)
      else none
    ([], mp, fun _ => 0)
  | k + 1 =>
    let prev := restrictStep n r m C k
    let gsD := prev.1
    let mp := prev.2.1
    let levD := prev.2.2
    let g := gateAt C k
    let w1 := g.inputs.getD 0 0
    let w2 := g.inputs.getD 1 0
    match mp w1, mp w2 with
    | none, none =>
      (gsD, fun w => if w = 2 * n + k then none else mp w, levD)
    | some u1, none =>
      (gsD, fun w => if w = 2 * n + k then some u1 else mp w, levD)
    | none, some u2 =>
      (gsD, fun w => if w = 2 * n + k then some u2 else mp w, levD)
    | some u1, some u2 =>
      let nw := m + gsD.length
      let g' : Gate := { op := GateOp.or, inputs := [u1, u2] }
      (gsD ++ [g'],
       fun w => if w = 2 * n + k then some nw else mp w,
       fun x => if x = nw then max (levD u1) (levD u2) + 1 else levD x)

lemma restrictStep_spec (n r m d : ℕ) (hrm : 2 * (r + m) ≤ n) (C : Circuit)
    (hRB : ReadsBack (2 * n) C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : ℕ → ℕ) (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevg : ∀ j < C.gates.length, level (2 * n + j) ≤ d ∧
      ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) :
    ∀ k ≤ C.gates.length,
      let res := restrictStep n r m C k
      res.1.length ≤ k ∧
      ReadsBack m ⟨res.1, 0⟩ ∧
      (∀ g ∈ res.1, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ w < m, res.2.2 w = 0) ∧
      (∀ j < res.1.length, res.2.2 (m + j) ≤ d ∧
        ∀ w ∈ (gateAt ⟨res.1, 0⟩ j).inputs, res.2.2 w < res.2.2 (m + j)) ∧
      (∀ w < 2 * n + k,
        match res.2.1 w with
        | none => ∀ l : Fin m,
            let l' : Fin (2 * n) := ⟨2 * (2 * (r + l.val) + 1), by omega⟩
            (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l')))).getD w false = false
        | some u => u < m + res.1.length ∧ res.2.2 u ≤ level w ∧
            ∀ l : Fin m,
              let l' : Fin (2 * n) := ⟨2 * (2 * (r + l.val) + 1), by omega⟩
              ((Circuit.mk res.1 0).wires (List.ofFn (fun z : Fin m => decide (z = l)))).getD u false =
                (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l')))).getD w false) := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only [restrictStep]
    simp only [Nat.add_zero]
    refine ⟨le_refl 0, fun j hj => by simp at hj, fun g hg => by simp at hg,
      fun _ _ => trivial, fun j hj => by simp at hj, ?_⟩
    intro w hw
    split_ifs with hcond
    · refine ⟨by omega, by simp, fun l => ?_⟩
      rw [wires_getD_input ⟨[], 0⟩ _ _ (by simp; omega), wires_getD_input C _ _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, hcond.2.2.2.2, dite_true, Option.getD_some]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Fin.ext_iff]
      omega
    · intro l
      rw [wires_getD_input C _ _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some,
        decide_eq_false_iff_not, Fin.ext_iff]
      omega
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    set res := restrictStep n r m C k
    rcases hprev with ⟨hlen_k, hRB_k, hOr_k, hlev0_k, hlevg_k, hinv_k⟩
    have hk_lt : k < C.gates.length := by omega
    obtain ⟨hop, w1, w2, hinp⟩ := gate_or_two C hOr k hk_lt
    have hw1_lt : w1 < 2 * n + k := hRB k hk_lt w1 (by rw [hinp]; simp)
    have hw2_lt : w2 < 2 * n + k := hRB k hk_lt w2 (by rw [hinp]; simp)
    have hgw1 : (gateAt C k).inputs.getD 0 0 = w1 := by rw [hinp]; rfl
    have hgw2 : (gateAt C k).inputs.getD 1 0 = w2 := by rw [hinp]; rfl
    have hl1_lt : level w1 < level (2 * n + k) := (hlevg k hk_lt).2 w1 (by rw [hinp]; simp)
    have hl2_lt : level w2 < level (2 * n + k) := (hlevg k hk_lt).2 w2 (by rw [hinp]; simp)
    have hlk_le : level (2 * n + k) ≤ d := (hlevg k hk_lt).1
    have hgate_ev : ∀ l : Fin m,
        let l' : Fin (2 * n) := ⟨2 * (2 * (r + l.val) + 1), by omega⟩
        (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l')))).getD (2 * n + k) false =
          ((C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l')))).getD w1 false ||
           (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l')))).getD w2 false) := by
      intro l
      dsimp only
      let x := List.ofFn (fun z : Fin (2 * n) => decide (z = (⟨2 * (2 * (r + l.val) + 1), by omega⟩ : Fin (2 * n))))
      have hxlen : x.length = 2 * n := by simp [x]
      have hget := wires_getD_gate_rb C x (by rw [hxlen]; exact hRB) k hk_lt
      rw [hxlen] at hget
      dsimp only [x] at hget
      rw [hget, hop, hinp]
      simp [GateOp.eval]
    have h1 := hinv_k w1 hw1_lt
    have h2 := hinv_k w2 hw2_lt
    have hres_eq : restrictStep n r m C k = res := rfl
    dsimp only [restrictStep]
    rw [hres_eq, hgw1, hgw2]
    cases hmp1 : res.2.1 w1 with
    | none =>
      rw [hmp1] at h1
      cases hmp2 : res.2.1 w2 with
      | none =>
        rw [hmp2] at h2; dsimp only
        refine ⟨by omega, hRB_k, hOr_k, hlev0_k, hlevg_k, ?_⟩
        intro w hw
        by_cases hwk : w = 2 * n + k
        · subst hwk; simp only [ite_true]; intro l; rw [hgate_ev l, h1 l, h2 l]; rfl
        · simp only [hwk, ite_false]; exact hinv_k w (by omega)
      | some u2 =>
        rw [hmp2] at h2; dsimp only
        refine ⟨by omega, hRB_k, hOr_k, hlev0_k, hlevg_k, ?_⟩
        intro w hw
        by_cases hwk : w = 2 * n + k
        · subst hwk; simp only [ite_true]
          refine ⟨h2.1, by omega, fun l => ?_⟩
          rw [hgate_ev l, h1 l, Bool.false_or]; exact h2.2.2 l
        · simp only [hwk, ite_false]; exact hinv_k w (by omega)
    | some u1 =>
      rw [hmp1] at h1
      cases hmp2 : res.2.1 w2 with
      | none =>
        rw [hmp2] at h2; dsimp only
        refine ⟨by omega, hRB_k, hOr_k, hlev0_k, hlevg_k, ?_⟩
        intro w hw
        by_cases hwk : w = 2 * n + k
        · subst hwk; simp only [ite_true]
          refine ⟨h1.1, by omega, fun l => ?_⟩
          rw [hgate_ev l, h2 l, Bool.or_false]; exact h1.2.2 l
        · simp only [hwk, ite_false]; exact hinv_k w (by omega)
      | some u2 =>
        rw [hmp2] at h2; dsimp only
        let g' : Gate := { op := GateOp.or, inputs := [u1, u2] }
        have hRB_new : ReadsBack m ⟨res.1 ++ [g'], 0⟩ := by
          intro j hj w hw
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < res.1.length
          · have hgat : gateAt ⟨res.1 ++ [g'], 0⟩ j = gateAt ⟨res.1, 0⟩ j := by
              simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [hgat] at hw; exact hRB_k j hlt w hw
          · have hjeq : j = res.1.length := by omega
            subst hjeq
            have hgat : gateAt ⟨res.1 ++ [g'], 0⟩ res.1.length = g' := by
              simp [gateAt, List.getD_eq_getElem?_getD]
            rw [hgat] at hw
            simp only [g', List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact h1.1
            · exact h2.1
        refine ⟨by simp; omega, hRB_new, ?_, ?_, ?_, ?_⟩
        · intro g hg
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hOr_k g hg
          · simp
        · intro w hw
          have hne : w ≠ m + res.1.length := by omega
          simp only [hne, ite_false]; exact hlev0_k w hw
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < res.1.length
          · have hne : m + j ≠ m + res.1.length := by omega
            have hgat : gateAt ⟨res.1 ++ [g'], 0⟩ j = gateAt ⟨res.1, 0⟩ j := by
              simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [hgat]
            simp only [hne, ite_false]
            refine ⟨(hlevg_k j hlt).1, fun w hw => ?_⟩
            have hw_lt : w < m + j := hRB_k j hlt w hw
            have hne_w : w ≠ m + res.1.length := by omega
            simp only [hne_w, ite_false]
            exact (hlevg_k j hlt).2 w hw
          · have hjeq : j = res.1.length := by omega
            subst hjeq
            have hgat : gateAt ⟨res.1 ++ [g'], 0⟩ res.1.length = g' := by
              simp [gateAt, List.getD_eq_getElem?_getD]
            rw [hgat]
            simp only [ite_true]
            refine ⟨by omega, fun w hw => ?_⟩
            simp only [g', List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with hw1 | hw2
            · rw [hw1]; have : u1 ≠ m + res.1.length := by omega
              simp only [this, ite_false]; omega
            · rw [hw2]; have : u2 ≠ m + res.1.length := by omega
              simp only [this, ite_false]; omega
        · intro w hw
          by_cases hwk : w = 2 * n + k
          · subst hwk
            simp only [ite_true]
            refine ⟨by simp, by omega, fun l => ?_⟩
            let xD := List.ofFn (fun z : Fin m => decide (z = l))
            have hxD : xD.length = m := by simp [xD]
            have hget := wires_getD_gate_rb ⟨res.1 ++ [g'], 0⟩ xD (by rw [hxD]; exact hRB_new)
              res.1.length (by simp)
            rw [hxD] at hget
            have hgat : gateAt ⟨res.1 ++ [g'], 0⟩ res.1.length = g' := by
              simp [gateAt, List.getD_eq_getElem?_getD]
            rw [hgat] at hget
            dsimp only [xD] at hget
            rw [hget]
            simp only [g', List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
            have hp1 := wires_prefix res.1 [g'] 0 xD u1 (by rw [hxD]; exact h1.1)
            have hp2 := wires_prefix res.1 [g'] 0 xD u2 (by rw [hxD]; exact h2.1)
            dsimp only [xD] at hp1 hp2
            rw [hp1, hp2, h1.2.2 l, h2.2.2 l, hgate_ev l]
          · simp only [hwk, ite_false]
            have hprev_w := hinv_k w (by omega)
            cases hmpw : res.2.1 w with
            | none => rw [hmpw] at hprev_w; exact hprev_w
            | some u =>
              rw [hmpw] at hprev_w
              have hne_u : u ≠ m + res.1.length := by omega
              refine ⟨by simp; omega, by simp only [hne_u, ite_false]; exact hprev_w.2.1, fun l => ?_⟩
              have hp := wires_prefix res.1 [g'] 0 (List.ofFn (fun z : Fin m => decide (z = l))) u
                (by simp; exact hprev_w.1)
              rw [hp]
              exact hprev_w.2.2 l

lemma main_1859 (n h r m : ℕ) (hr : 0 < r) (hm : 0 < m) (hn2 : n < 2 ^ (h + 1)) (hrm : 2 * (r + m) ≤ n)
    (A : Fin r → Finset (Fin m)) (hAne : ∀ i, (A i).Nonempty) :
    let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
      ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
    let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : Circuit) =>
      ReadsBack (2 * n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
        (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))
    let shallow := fun (C : Circuit) (d : ℕ) =>
      ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ d ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)
    ∃ M : Bool → Fin n → Finset (Fin n), M false = M true ∧ fits M ∧
      (∀ (i : Fin r) (j : Fin m) (x y : Fin n),
        x.val = 2 * i.val → y.val = 2 * (r + j.val) + 1 → (y ∈ M false x ↔ j ∈ A i)) ∧
      (∃ C, makes M C ∧ shallow C h) ∧
      ∀ C d, makes M C → shallow C d → ∃ D : Circuit,
        D.size ≤ C.size ∧ ReadsBack m D ∧
        (∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        (∃ level : ℕ → ℕ, (∀ w < m, level w = 0) ∧
          ∀ j < D.size, level (m + j) ≤ d ∧
            ∀ w ∈ (gateAt D j).inputs, level w < level (m + j)) ∧
        ∀ i, ∃ w < m + D.size, ∀ l : Fin m,
          (D.wires (List.ofFn (fun z : Fin m => decide (z = l)))).getD w false =
            decide (l ∈ A i) := by
  let M := embedMask n r m hrm A
  refine ⟨M, rfl, embedMask_fits n r m hrm A, embedMask_matrix n r m hrm A, ?_, ?_⟩
  · obtain ⟨C, hRB, hOr, hMakes, lev, hlev0, hlevg⟩ :=
      exists_shallow_circuit n h M rfl
        (fun i => ⟨i, embedMask_self n r m hrm A false i⟩)
        (fun i => embedMask_card n h r m hr hm hn2 hrm A false i)
    exact ⟨C, ⟨hRB, hOr, hMakes⟩, ⟨lev, hlev0, hlevg⟩⟩
  · intro C d ⟨hRB, hOr, hMakes⟩ ⟨level, hlev0, hlevg⟩
    have hsp := restrictStep_spec n r m d hrm C hRB hOr level hlev0 hlevg C.gates.length (le_refl _)
    set res := restrictStep n r m C C.gates.length
    rcases hsp with ⟨hlen, hRB_D, hOr_D, hlev0_D, hlevg_D, hinv⟩
    refine ⟨⟨res.1, 0⟩, hlen, hRB_D, hOr_D, ⟨res.2.2, hlev0_D, hlevg_D⟩, ?_⟩
    intro i
    let xi : Fin n := ⟨2 * i.val, by omega⟩
    obtain ⟨w, hw, hwev⟩ := hMakes false xi
    have hinv_w := hinv w hw
    have hev_l : ∀ l : Fin m,
        let l' : Fin (2 * n) := ⟨2 * (2 * (r + l.val) + 1), by omega⟩
        (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l')))).getD w false = decide (l ∈ A i) := by
      intro l
      dsimp only
      rw [hwev ⟨2 * (2 * (r + l.val) + 1), by omega⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      let yl : Fin n := ⟨2 * (r + l.val) + 1, by omega⟩
      have hmat := embedMask_matrix n r m hrm A i l xi yl rfl rfl
      rw [← hmat]
      constructor
      · rintro ⟨j, hj, heq⟩
        have hj_eq : j = yl := by
          ext; dsimp only [yl]; split_ifs at heq with hji <;> omega
        subst hj_eq; exact hj
      · intro hyl
        refine ⟨yl, hyl, ?_⟩
        have hne : yl ≠ xi := fun h => by have := congrArg Fin.val h; dsimp only [yl, xi] at this; omega
        simp [hne, yl]
    cases hmpw : res.2.1 w with
    | none =>
      rw [hmpw] at hinv_w
      obtain ⟨l0, hl0⟩ := hAne i
      have h1 := hinv_w l0
      have h2 := hev_l l0
      dsimp only at h1 h2
      rw [h1] at h2
      simp [hl0] at h2
    | some u =>
      rw [hmpw] at hinv_w
      refine ⟨u, hinv_w.1, fun l => ?_⟩
      rw [hinv_w.2.2 l, hev_l l]

end PEqualNP.Outside.L_lib_1859_aux

theorem PEqualNP.Outside.L_lib_1859 : (∀ n : Nat, 3 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ h r m : Nat, 2 ≤ h → 2^h ≤ n → n < 2^(h+1) → 0 < r → 0 < m →
  2*(r+m) ≤ n → ∀ A : Fin r → Finset (Fin m), (∀ i, (A i).Nonempty) →
  ∃ M : Bool → Fin n → Finset (Fin n), M false = M true ∧ fits M ∧
    (∀ (i : Fin r) (j : Fin m) (x y : Fin n),
      x.val = 2*i.val → y.val = 2*(r+j.val)+1 → (y ∈ M false x ↔ j ∈ A i)) ∧
    (∃ C, makes M C ∧ shallow C h) ∧
    ∀ C d, makes M C → shallow C d → ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      D.size ≤ C.size ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack m D ∧
      (∀ g ∈ D.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
      (∃ level : Nat → Nat, (∀ w < m, level w = 0) ∧
        ∀ j < D.size, level (m+j) ≤ d ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt D j).inputs, level w < level (m+j)) ∧
      ∀ i, ∃ w < m+D.size, ∀ l : Fin m,
        (D.wires (List.ofFn (fun z : Fin m => decide (z = l)))).getD w false =
          decide (l ∈ A i)) := by
  intro n _ fits makes shallow h r m _ _ hn2 hr hm hrm A hAne
  exact PEqualNP.Outside.L_lib_1859_aux.main_1859 n h r m hr hm hn2 hrm A hAne
