import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1494_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

section Fold

variable {α : Type}

def sfold (F : List α → Gate → α) (init : List α) (gs : List Gate) : List α :=
  gs.foldl (fun W g => W ++ [F W g]) init

theorem sfold_length (F : List α → Gate → α) (init : List α) (gs : List Gate) :
    (sfold F init gs).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [sfold]
  | cons g rest ih =>
    simp only [sfold, List.foldl_cons] at ih ⊢
    rw [ih]
    simp
    omega

theorem sfold_old (F : List α → Gate → α) (init : List α) (gs : List Gate) (d : α) {j : ℕ}
    (hj : j < init.length) : (sfold F init gs).getD j d = init.getD j d := by
  induction gs generalizing init with
  | nil => rfl
  | cons g rest ih =>
    simp only [sfold, List.foldl_cons] at ih ⊢
    rw [ih (init ++ [F init g]) (by simp; omega)]
    exact List.getD_append _ _ _ _ hj

theorem sfold_append (F : List α → Gate → α) (init : List α) (gs1 gs2 : List Gate) :
    sfold F init (gs1 ++ gs2) = sfold F (sfold F init gs1) gs2 := by
  simp [sfold, List.foldl_append]

theorem sfold_at (F : List α → Gate → α) (init : List α) (gs : List Gate) (d : α) (m : ℕ)
    (hm : m < gs.length) :
    (sfold F init gs).getD (init.length + m) d = F (sfold F init (gs.take m)) gs[m] := by
  have hsplit : gs.take m ++ (gs[m] :: gs.drop (m+1)) = gs := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hlen := sfold_length F init (gs.take m)
  rw [List.length_take, min_eq_left hm.le] at hlen
  conv_lhs => rw [← hsplit]
  rw [sfold_append]
  show (sfold F (sfold F init (gs.take m) ++ [F (sfold F init (gs.take m)) gs[m]])
    (gs.drop (m+1))).getD (init.length + m) d = _
  rw [sfold_old _ _ _ _ (by simp [hlen])]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen])]
  simp [hlen]

theorem sfold_gate (F : List α → Gate → α) (d : α)
    (hloc : ∀ W1 W2 g, (∀ j ∈ g.inputs, W1.getD j d = W2.getD j d) → F W1 g = F W2 g)
    (init : List α) (gs : List Gate)
    (hreads : ∀ m (hm : m < gs.length), ∀ j ∈ gs[m].inputs, j < init.length + m)
    (m : ℕ) (hm : m < gs.length) :
    (sfold F init gs).getD (init.length + m) d = F (sfold F init gs) gs[m] := by
  rw [sfold_at F init gs d m hm]
  apply hloc
  intro j hj
  have hjl := hreads m hm j hj
  have hfull : sfold F init gs = sfold F (sfold F init (gs.take m)) (gs.drop m) := by
    rw [← sfold_append, List.take_append_drop]
  rw [hfull]
  exact (sfold_old F (sfold F init (gs.take m)) (gs.drop m) d
    (by rw [sfold_length, List.length_take, min_eq_left hm.le]; exact hjl)).symm

end Fold

theorem reads_get {n : ℕ} {D : Circuit} (hr : ReadsBack n D) :
    ∀ m (hm : m < D.gates.length), ∀ j ∈ D.gates[m].inputs, j < n + m := by
  intro m hm j hj
  apply hr m hm j
  show j ∈ (D.gates.getD m ⟨GateOp.or, []⟩).inputs
  rw [List.getD_eq_getElem _ _ hm]
  exact hj

theorem wires_eq (D : Circuit) (x : List Bool) :
    D.wires x = sfold (fun W g => g.op.eval (g.inputs.map fun i => W.getD i false)) x D.gates := rfl

theorem wires_old (D : Circuit) (x : List Bool) {i : Nat} (h : i < x.length) :
    (D.wires x).getD i false = x.getD i false := by
  rw [wires_eq]; exact sfold_old _ _ _ _ h

def isNot : GateOp → Bool
  | GateOp.not => true
  | _ => false

def isAnd : GateOp → Bool
  | GateOp.and => true
  | _ => false

def gval : GateOp → Bool → Bool → Bool
  | GateOp.not, a, _ => !a
  | GateOp.and, a, b => a && b
  | _, a, b => a || b

section Cyc

variable {m : Nat} {β : Type} [DecidableEq β] (ow : Fin m → β)

def nx (j : Fin m) : Fin m :=
  if h : (Finset.univ.filter (fun i => j < i ∧ ow i = ow j)).Nonempty then
    (Finset.univ.filter (fun i => j < i ∧ ow i = ow j)).min' h
  else (Finset.univ.filter (fun i => ow i = ow j)).min' ⟨j, by simp⟩

theorem nx_spec (j : Fin m) : ow (nx ow j) = ow j ∧
    ((∃ i, j < i ∧ ow i = ow j) → j < nx ow j ∧ ∀ i, j < i → ow i = ow j → nx ow j ≤ i) ∧
    ((¬∃ i, j < i ∧ ow i = ow j) → ∀ i, ow i = ow j → nx ow j ≤ i) := by
  unfold nx
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨hm.2, fun _ => ⟨hm.1, fun i hi hw => Finset.min'_le _ _ (by simp [hi, hw])⟩,
      fun hn => (hn ⟨_, hm⟩).elim⟩
  · have hm := Finset.min'_mem (Finset.univ.filter (fun i => ow i = ow j)) ⟨j, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨hm, fun ⟨i, hi⟩ => (h ⟨i, by simp [hi]⟩).elim,
      fun _ i hi => Finset.min'_le _ _ (by simp [hi])⟩

theorem nx_ne {a b : Fin m} (hab : a < b) : nx ow a ≠ nx ow b := by
  intro he
  obtain ⟨ha1, ha2, -⟩ := nx_spec ow a
  obtain ⟨hb1, hb2, hb3⟩ := nx_spec ow b
  have hw : ow b = ow a := by rw [← hb1, ← he, ha1]
  obtain ⟨ha4, ha5⟩ := ha2 ⟨b, hab, hw⟩
  have h1 := ha5 b hab hw
  by_cases hx : ∃ i, b < i ∧ ow i = ow b
  · have := (hb2 hx).1
    rw [← he] at this
    exact absurd h1 (not_le.2 this)
  · have := hb3 hx a hw.symm
    rw [← he] at this
    exact absurd ha4 (not_lt.2 this)

theorem nx_inj : Function.Injective (nx ow) := by
  intro a b he
  rcases lt_trichotomy a b with h | h | h
  · exact (nx_ne ow h he).elim
  · exact h
  · exact (nx_ne ow h he.symm).elim

theorem nx_const (σ : Fin m → Bool) (h : ∀ i, σ i = true → σ (nx ow i) = true) (i j : Fin m)
    (hij : ow i = ow j) : σ i = σ j := by
  obtain ⟨mn, hmn, hmin⟩ : ∃ mn, ow mn = ow i ∧ ∀ c, ow c = ow i → mn ≤ c :=
    ⟨(Finset.univ.filter (fun c => ow c = ow i)).min' ⟨i, by simp⟩,
     by simpa using Finset.min'_mem (Finset.univ.filter (fun c => ow c = ow i)) ⟨i, by simp⟩,
     fun c hc => Finset.min'_le _ _ (by simp [hc])⟩
  have hA : ∀ c, ow c = ow i → σ c = true → σ mn = true := by
    intro c hc hs
    let T := Finset.univ.filter (fun d => ow d = ow i ∧ σ d = true)
    have hT : T.Nonempty := ⟨c, by simp [T, hc, hs]⟩
    obtain ⟨d, hd, hdmax⟩ : ∃ d ∈ T, ∀ e ∈ T, e ≤ d :=
      ⟨T.max' hT, T.max'_mem hT, fun e he => T.le_max' e he⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hd hdmax
    obtain ⟨s1, s2, s3⟩ := nx_spec ow d
    have hn := h d hd.2
    by_cases hx : ∃ e, d < e ∧ ow e = ow d
    · have h1 := (s2 hx).1
      have := hdmax (nx ow d) ⟨by rw [s1, hd.1], hn⟩
      exact absurd h1 (not_lt.2 this)
    · have h2 := s3 hx mn (by rw [hmn, hd.1])
      have h3 := hmin (nx ow d) (by rw [s1, hd.1])
      rw [← le_antisymm h2 h3]
      exact hn
  have hB : σ mn = true → ∀ c, ow c = ow i → σ c = true := by
    intro hs c
    induction c using WellFoundedLT.induction with
    | _ c ih =>
    intro hc
    rcases eq_or_lt_of_le (hmin c hc) with he | hlt
    · rw [← he]; exact hs
    · let P := Finset.univ.filter (fun d => d < c ∧ ow d = ow i)
      have hP : P.Nonempty := ⟨mn, by simp [P, hlt, hmn]⟩
      obtain ⟨p, hp, hpmax⟩ : ∃ p ∈ P, ∀ e ∈ P, e ≤ p :=
        ⟨P.max' hP, P.max'_mem hP, fun e he => P.le_max' e he⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp hpmax
      obtain ⟨s1, s2, -⟩ := nx_spec ow p
      obtain ⟨t1, t2⟩ := s2 ⟨c, hp.1, by rw [hc, hp.2]⟩
      have hle := t2 c hp.1 (by rw [hc, hp.2])
      have heq : nx ow p = c := by
        rcases eq_or_lt_of_le hle with e | e
        · exact e
        · exact absurd t1 (not_lt.2 (hpmax _ ⟨e, by rw [s1, hp.2]⟩))
      rw [← heq]
      exact h p (ih p hp.1 hp.2)
  cases hi : σ i <;> cases hj : σ j
  · rfl
  · exact absurd (hB (hA j hij.symm hj) i rfl) (by simp [hi])
  · exact absurd (hB (hA i rfl hi) j hij.symm) (by simp [hj])
  · rfl

end Cyc

theorem memImg {m : Nat} {inst : DecidableEq (Fin m × Bool)} (f : Fin m → Bool) (u : Fin m × Bool) :
    u ∈ @Finset.image _ _ inst (fun j => (j, f j)) Finset.univ ↔ f u.1 = u.2 := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩; rfl
  · intro h; exact ⟨u.1, Finset.mem_univ _, by rw [h]⟩

theorem choice_sel {m : Nat} (Y : Finset (Fin m × Bool)) (h : ∀ j, (j,false) ∈ Y ∨ (j,true) ∈ Y)
    (hc : Y.card ≤ m) (f : Fin m → Bool) (hf : ∀ j, f j = true ↔ (j,true) ∈ Y)
    (u : Fin m × Bool) : u ∈ Y ↔ f u.1 = u.2 := by
  have hs : Finset.univ.image (fun j => (j, f j)) ⊆ Y := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨j, rfl⟩ := hv
    cases hj : f j
    · have := (h j).resolve_right (by rw [← hf, hj]; simp)
      exact this
    · exact (hf j).1 hj
  have he := Finset.eq_of_subset_of_card_le hs (by
    rw [Finset.card_image_of_injective _ (fun a b e => (Prod.ext_iff.1 e).1)]; simpa using hc)
  conv_lhs => rw [← he]
  exact memImg f u

section Main

variable (k : Nat) (D : Circuit)

def M : Nat := k+2+D.size+7*D.size

def B (w : Nat) : Fin (M k D) := ⟨w % M k D, Nat.mod_lt _ (by unfold M; omega)⟩

def P (t s : Nat) : Fin (M k D) := B k D (k+2+D.size+7*t+s)

def wa (t : Nat) : Nat :=
  (gateAt D t).inputs.getD 0 (if isAnd (gateAt D t).op then k+1 else k)

def wb (t : Nat) : Nat := (gateAt D t).inputs.getD 1 (wa k D t)

def own (j : Nat) : Nat :=
  if j < k+2+D.size then j else
    if (j-(k+2+D.size))%7 < 3 then k+2+(j-(k+2+D.size))/7
    else if (j-(k+2+D.size))%7 < 5 then wa k D ((j-(k+2+D.size))/7)
    else wb k D ((j-(k+2+D.size))/7)

def owner (j : Fin (M k D)) : Fin (k+2+D.size) :=
  ⟨own k D j % (k+2+D.size), Nat.mod_lt _ (by omega)⟩

def pe (t : Nat) : Bool := isAnd (gateAt D t).op

def KK (t q : Nat) : Finset (Fin (M k D) × Bool) :=
  if isNot (gateAt D t).op then
    (if q = 1 then {(P k D t 1,false),(P k D t 4,false)} else {(P k D t 0,true),(P k D t 3,true)})
  else if q = 0 then {(P k D t 0,!pe D t),(P k D t 3,pe D t)}
  else if q = 1 then {(P k D t 1,!pe D t),(P k D t 5,pe D t)}
  else {(P k D t 2,pe D t),(P k D t 4,!pe D t),(P k D t 6,!pe D t)}

def cl (t s : Nat) : Nat :=
  if isNot (gateAt D t).op then (if s = 1 ∨ s = 4 then 1 else 0)
  else if s = 0 ∨ s = 3 then 0 else if s = 1 ∨ s = 5 then 1 else 2

def U0 : Finset (Fin (M k D) × Bool) := {(B k D k, false)}

def U1 : Finset (Fin (M k D) × Bool) := {(B k D (k+1), true)}

def Lc (j : Fin (M k D)) : Finset (Fin (M k D) × Bool) :=
  if k+2+D.size ≤ j.val then
    KK k D ((j.val-(k+2+D.size))/7) (cl D ((j.val-(k+2+D.size))/7) ((j.val-(k+2+D.size))%7))
  else if j.val = k then U0 k D else U1 k D

def CH : Finset (Finset (Fin (M k D) × Bool)) :=
  Finset.univ.image (fun j => {(j,false),(j,true)})

def CY : Finset (Finset (Fin (M k D) × Bool)) :=
  Finset.univ.image (fun j => {(j,false),(nx (owner k D) j,true)})

def GT : Finset (Finset (Fin (M k D) × Bool)) :=
  (Finset.range D.size).biUnion (fun t => {KK k D t 0, KK k D t 1, KK k D t 2})

def UN : Finset (Finset (Fin (M k D) × Bool)) := {U0 k D, U1 k D}

def FF : Finset (Finset (Fin (M k D) × Bool)) := CH k D ∪ CY k D ∪ (GT k D ∪ UN k D)

theorem hBv (w : Nat) (h : w < k+2+D.size+7*D.size) : (B k D w).val = w := Nat.mod_eq_of_lt h

theorem getD_lt {xs : List Nat} {N d : Nat} (h : ∀ i ∈ xs, i < N) (hd : d < N) (j : Nat) :
    xs.getD j d < N := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : xs[j]? with
  | none => simpa
  | some a => simpa using h a (List.mem_of_getElem? hx)

variable {k D}

theorem wa_lt (hr : ReadsBack (k+2) D) {t : Nat} (ht : t < D.size) : wa k D t < k+2+t :=
  getD_lt (fun i hi => hr t ht i hi) (by split_ifs <;> omega) 0

theorem wb_lt (hr : ReadsBack (k+2) D) {t : Nat} (ht : t < D.size) : wb k D t < k+2+t :=
  getD_lt (fun i hi => hr t ht i hi) (wa_lt hr ht) 1

theorem own_lt (hr : ReadsBack (k+2) D) {j : Nat} (hj : j < M k D) : own k D j < k+2+D.size := by
  unfold M at hj
  unfold own
  split_ifs with h0
  · assumption
  all_goals have ht : (j-(k+2+D.size))/7 < D.size := by omega
  · omega
  · have := wa_lt hr ht; omega
  · have := wb_lt hr ht; omega

theorem hov (hr : ReadsBack (k+2) D) (j : Fin (M k D)) : (owner k D j).val = own k D j :=
  Nat.mod_eq_of_lt (own_lt hr j.2)

theorem hoBv (hr : ReadsBack (k+2) D) {w : Nat} (hw : w < k+2+D.size) :
    (owner k D (B k D w)).val = w := by
  rw [hov hr, hBv k D w (by omega)]
  simp [own, hw]

theorem owner_P (hr : ReadsBack (k+2) D) {t s : Nat} (ht : t < D.size) (hs : s < 7) :
    (owner k D (P k D t s)).val =
      if s < 3 then k+2+t else if s < 5 then wa k D t else wb k D t := by
  rw [hov hr, P, hBv k D _ (by omega)]
  have e1 : (k+2+D.size+7*t+s-(k+2+D.size))/7 = t := by omega
  have e2 : (k+2+D.size+7*t+s-(k+2+D.size))%7 = s := by omega
  unfold own
  rw [if_neg (by omega), e1, e2]

theorem Lc_P {t s : Nat} (ht : t < D.size) (hs : s < 7) : Lc k D (P k D t s) = KK k D t (cl D t s) := by
  have hv : (P k D t s).val = k+2+D.size+7*t+s := hBv k D _ (by omega)
  have e1 : (k+2+D.size+7*t+s-(k+2+D.size))/7 = t := by omega
  have e2 : (k+2+D.size+7*t+s-(k+2+D.size))%7 = s := by omega
  unfold Lc
  rw [hv, if_pos (by omega), e1, e2]

theorem loc_KK {t q : Nat} (ht : t < D.size) (u : Fin (M k D) × Bool) (hu : u ∈ KK k D t q) :
    Lc k D u.1 = KK k D t q := by
  have key : ∀ s, s < 7 → u.1 = P k D t s → KK k D t (cl D t s) = KK k D t q →
      Lc k D u.1 = KK k D t q := by
    intro s hs e1 e2; rw [e1, Lc_P ht hs, e2]
  by_cases h1 : isNot (gateAt D t).op = true
  · by_cases h2 : q = 1
    · rw [KK, if_pos h1, if_pos h2] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact key 1 (by norm_num) rfl (by simp [cl, h1, h2])
      · exact key 4 (by norm_num) rfl (by simp [cl, h1, h2])
    · rw [KK, if_pos h1, if_neg h2] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact key 0 (by norm_num) rfl (by simp [cl, KK, h1, h2])
      · exact key 3 (by norm_num) rfl (by simp [cl, KK, h1, h2])
  · by_cases h2 : q = 0
    · rw [KK, if_neg h1, if_pos h2] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact key 0 (by norm_num) rfl (by simp [cl, h1, h2])
      · exact key 3 (by norm_num) rfl (by simp [cl, h1, h2])
    · by_cases h3 : q = 1
      · rw [KK, if_neg h1, if_neg h2, if_pos h3] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact key 1 (by norm_num) rfl (by simp [cl, h1, h3])
        · exact key 5 (by norm_num) rfl (by simp [cl, h1, h3])
      · rw [KK, if_neg h1, if_neg h2, if_neg h3] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact key 2 (by norm_num) rfl (by simp [cl, KK, h1, h2, h3])
        · exact key 4 (by norm_num) rfl (by simp [cl, KK, h1, h2, h3])
        · exact key 6 (by norm_num) rfl (by simp [cl, KK, h1, h2, h3])

theorem loc (c : Finset (Fin (M k D) × Bool)) (hc : c ∈ GT k D ∪ UN k D) (u : Fin (M k D) × Bool)
    (hu : u ∈ c) : Lc k D u.1 = c := by
  simp only [GT, UN, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton] at hc
  rcases hc with ⟨t, ht, rfl | rfl | rfl⟩ | rfl | rfl
  · exact loc_KK ht u hu
  · exact loc_KK ht u hu
  · exact loc_KK ht u hu
  · simp only [U0, Finset.mem_singleton] at hu
    rw [hu]
    show Lc k D (B k D k) = U0 k D
    unfold Lc
    rw [hBv k D k (by omega), if_neg (by omega), if_pos rfl]
  · simp only [U1, Finset.mem_singleton] at hu
    rw [hu]
    show Lc k D (B k D (k+1)) = U1 k D
    unfold Lc
    rw [hBv k D (k+1) (by omega), if_neg (by omega), if_neg (by omega)]

theorem occ0 (hr : ReadsBack (k+2) D) (u : Fin (M k D) × Bool) :
    ((FF k D).filter (fun c => u ∈ c)).card ≤ 3 := by
  have h1 : ((CH k D).filter (fun c => u ∈ c)).card ≤ 1 := by
    refine Finset.card_le_one.2 ?_
    intro a ha b hb
    simp only [Finset.mem_filter, CH, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨⟨i, rfl⟩, hai⟩ := ha
    obtain ⟨⟨i', rfl⟩, hbi⟩ := hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hai hbi
    have e1 : u.1 = i := by rcases hai with rfl | rfl <;> rfl
    have e2 : u.1 = i' := by rcases hbi with rfl | rfl <;> rfl
    rw [← e1, ← e2]
  have h2 : ((CY k D).filter (fun c => u ∈ c)).card ≤ 1 := by
    refine Finset.card_le_one.2 ?_
    intro a ha b hb
    simp only [Finset.mem_filter, CY, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨⟨i, rfl⟩, hai⟩ := ha
    obtain ⟨⟨i', rfl⟩, hbi⟩ := hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hai hbi
    have : i = i' := by
      rcases hai with rfl | rfl <;> rcases hbi with h | h <;> simp only [Prod.mk.injEq] at h
      · exact h.1
      · exact absurd h.2 (by simp)
      · exact absurd h.2 (by simp)
      · exact nx_inj _ h.1
    rw [this]
  have h3 : ((GT k D ∪ UN k D).filter (fun c => u ∈ c)).card ≤ 1 := by
    refine Finset.card_le_one.2 ?_
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rw [← loc a ha.1 u ha.2, ← loc b hb.1 u hb.2]
  unfold FF
  rw [Finset.filter_union]
  have h4 : ((CH k D ∪ CY k D).filter (fun c => u ∈ c)).card ≤ 2 := by
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (by omega)
  exact (Finset.card_union_le _ _).trans (by omega)

theorem card_FF : (FF k D).card ≤ 2*M k D+3*D.size+2 := by
  have h1 : (CH k D).card ≤ M k D := Finset.card_image_le.trans (by simp)
  have h2 : (CY k D).card ≤ M k D := Finset.card_image_le.trans (by simp)
  have h3 : (GT k D).card ≤ 3*D.size := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum (fun t _ => Finset.card_le_three)).trans ?_
    simp [mul_comm]
  have h4 : (UN k D).card ≤ 2 := Finset.card_le_two
  have := Finset.card_union_le (CH k D ∪ CY k D) (GT k D ∪ UN k D)
  have := Finset.card_union_le (CH k D) (CY k D)
  have := Finset.card_union_le (GT k D) (UN k D)
  unfold FF
  omega

theorem sh2 {γ : Type} [DecidableEq γ] (a b : γ) : ({a,b} : Finset γ).Nonempty ∧ ({a,b} : Finset γ).card ≤ 3 :=
  ⟨Finset.insert_nonempty _ _, Finset.card_le_two.trans (by norm_num)⟩

theorem sh3 {γ : Type} [DecidableEq γ] (a b c : γ) :
    ({a,b,c} : Finset γ).Nonempty ∧ ({a,b,c} : Finset γ).card ≤ 3 :=
  ⟨Finset.insert_nonempty _ _, Finset.card_le_three⟩

theorem shape_KK (t q : Nat) : (KK k D t q).Nonempty ∧ (KK k D t q).card ≤ 3 := by
  unfold KK
  split_ifs
  · exact sh2 _ _
  · exact sh2 _ _
  · exact sh2 _ _
  · exact sh2 _ _
  · exact sh3 _ _ _

theorem shape_FF : ∀ c ∈ FF k D, c.Nonempty ∧ c.card ≤ 3 := by
  intro c hc
  simp only [FF, CH, CY, GT, UN, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | (⟨t, -, rfl | rfl | rfl⟩ | rfl | rfl))
  · exact sh2 _ _
  · exact sh2 _ _
  · exact shape_KK t 0
  · exact shape_KK t 1
  · exact shape_KK t 2
  · exact ⟨Finset.singleton_nonempty _, by simp [U0]⟩
  · exact ⟨Finset.singleton_nonempty _, by simp [U1]⟩

theorem sat_KK (ρ : Fin (M k D) → Bool) (t : Nat) (z a b : Bool)
    (hop : (gateAt D t).op = GateOp.and ∨ (gateAt D t).op = GateOp.or ∨ (gateAt D t).op = GateOp.not)
    (h0 : ρ (P k D t 0) = z) (h1 : ρ (P k D t 1) = z) (h2 : ρ (P k D t 2) = z)
    (h3 : ρ (P k D t 3) = a) (h4 : ρ (P k D t 4) = a) (h5 : ρ (P k D t 5) = b)
    (h6 : ρ (P k D t 6) = b) :
    ((∃ u ∈ KK k D t 0, ρ u.1 = u.2) ∧ (∃ u ∈ KK k D t 1, ρ u.1 = u.2) ∧
      (∃ u ∈ KK k D t 2, ρ u.1 = u.2)) ↔ z = gval (gateAt D t).op a b := by
  rcases hop with h | h | h <;> simp [KK, pe, gval, isNot, isAnd, h, h0, h1, h2, h3, h4, h5, h6] <;>
    cases z <;> cases a <;> cases b <;> simp

theorem gate_val (hf : PEqualNP.MetaComplexity.FanInTwo D) (hr : ReadsBack (k+2) D)
    (x : List Bool) (hx : x.length = k+2)
    (h0 : x.getD k false = false) (h1 : x.getD (k+1) false = true) {t : Nat} (ht : t < D.size) :
    (D.wires x).getD (k+2+t) false =
      gval (gateAt D t).op ((D.wires x).getD (wa k D t) false) ((D.wires x).getD (wb k D t) false) := by
  have hg : gateAt D t = D.gates[t] := List.getD_eq_getElem _ _ ht
  have e : (D.wires x).getD (x.length+t) false = (gateAt D t).op.eval
      ((gateAt D t).inputs.map fun i => (D.wires x).getD i false) := by
    rw [hg, wires_eq]
    exact sfold_gate _ false (fun W1 W2 g h => by
      show g.op.eval (g.inputs.map fun i => W1.getD i false) = g.op.eval (g.inputs.map fun i => W2.getD i false)
      rw [List.map_congr_left h]) x D.gates
      (by rw [hx]; exact reads_get hr) t ht
  rw [hx] at e
  rw [e]
  have v0 : (D.wires x).getD k false = false := by rw [wires_old D x (by omega)]; exact h0
  have v1 : (D.wires x).getD (k+1) false = true := by rw [wires_old D x (by omega)]; exact h1
  obtain ⟨hop, hlen⟩ := hf (gateAt D t) (by rw [hg]; exact List.getElem_mem ht)
  simp only [List.getD_eq_getElem?_getD] at v0 v1
  unfold wb wa
  generalize gateAt D t = g at hop hlen ⊢
  obtain ⟨o, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [GateOp.eval, gval, isAnd, v0, v1]
  · rcases hop with rfl | rfl | rfl <;> simp [GateOp.eval, gval, isAnd]
  · rcases hop with rfl | rfl | rfl <;> simp [GateOp.eval, gval, isAnd]
  · simp at hlen

theorem mem_FF_CH (j : Fin (M k D)) : ({(j,false),(j,true)} : Finset _) ∈ FF k D := by
  simp [FF, CH]

theorem mem_FF_CY (j : Fin (M k D)) : ({(j,false),(nx (owner k D) j,true)} : Finset _) ∈ FF k D := by
  simp [FF, CY]

theorem mem_FF_KK {t : Nat} (ht : t < D.size) :
    KK k D t 0 ∈ FF k D ∧ KK k D t 1 ∈ FF k D ∧ KK k D t 2 ∈ FF k D := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [FF, GT, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton] <;> exact Or.inr (Or.inl ⟨t, ht, by simp⟩)

theorem mem_FF_U : U0 k D ∈ FF k D ∧ U1 k D ∈ FF k D := by
  simp [FF, UN]

end Main

theorem main : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (h+2) D ∧ D.output < h+2+D.size
let pos := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => valid h D ∧ PEqualNP.NotBracket.notCount D=0
let bits := fun {k : Nat} (Y : Finset (Fin k)) =>
  List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false,true]
∀ (k : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit), valid k D →
  let l := k+2+D.size
  ∃ (m : Nat) (owner : Fin m → Fin l) (base : Fin l → Fin m)
    (F : Finset (Finset (Fin m × Bool))),
    m ≤ k+4+8*D.size ∧ (∀ j, owner (base j)=j) ∧ F.card ≤ 2*m+3*D.size+2 ∧
    (∀ c ∈ F, c.Nonempty ∧ c.card ≤ 3) ∧
    (∀ u : Fin m × Bool, (F.filter (fun c => u ∈ c)).card ≤ 3) ∧
    let code := fun (X : Finset (Fin k)) => (Finset.univ : Finset (Fin m)).image
      (fun j => (j,(D.wires (bits X)).getD (owner j).val false))
    let hit := fun (Y : Finset (Fin m × Bool)) => ∀ c ∈ F, ∃ u ∈ c, u ∈ Y
    Function.Injective code ∧
    (∀ Y : Finset (Fin m × Bool), Y.card ≤ m → (hit Y ↔ ∃ X, Y=code X)) ∧
    ∀ I : Finset (Fin m × Bool),
      (I.powerset.filter (fun Y => Y.card ≤ m ∧ hit Y)).card =
      ((Finset.univ : Finset (Finset (Fin k))).filter (fun X => code X ⊆ I)).card := by
  intro valid pos bits k D hv
  obtain ⟨hf, hr, -⟩ := hv
  have hoB : ∀ w : Fin (k+2+D.size), owner k D (B k D w) = w := fun w => Fin.ext (hoBv hr w.2)
  refine ⟨M k D, owner k D, fun w => B k D w, FF k D, by unfold M; omega, hoB, card_FF,
    shape_FF, fun u => by convert occ0 hr u, ?_⟩
  intro code hit
  have hbl : ∀ X : Finset (Fin k), (bits X).length = k+2 := by intro X; simp [bits]
  have hVin : ∀ (X : Finset (Fin k)) (w : Nat) (h : w < k),
      (D.wires (bits X)).getD w false = decide ((⟨w, h⟩ : Fin k) ∈ X) := by
    intro X w h
    rw [wires_old D _ (by rw [hbl]; omega)]
    simp [bits, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  have hb0 : ∀ X : Finset (Fin k), (bits X).getD k false = false := by
    intro X; simp [bits, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have hb1 : ∀ X : Finset (Fin k), (bits X).getD (k+1) false = true := by
    intro X; simp [bits, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have hV0 : ∀ X : Finset (Fin k), (D.wires (bits X)).getD k false = false := by
    intro X; rw [wires_old D _ (by rw [hbl]; omega)]; exact hb0 X
  have hV1 : ∀ X : Finset (Fin k), (D.wires (bits X)).getD (k+1) false = true := by
    intro X; rw [wires_old D _ (by rw [hbl]; omega)]; exact hb1 X
  have hVg : ∀ (X : Finset (Fin k)) (t : Nat), t < D.size →
      (D.wires (bits X)).getD (k+2+t) false = gval (gateAt D t).op
        ((D.wires (bits X)).getD (wa k D t) false) ((D.wires (bits X)).getD (wb k D t) false) :=
    fun X t ht => gate_val hf hr _ (hbl X) (hb0 X) (hb1 X) ht
  have hopL : ∀ t, t < D.size → (gateAt D t).op = GateOp.and ∨ (gateAt D t).op = GateOp.or ∨
      (gateAt D t).op = GateOp.not := by
    intro t ht
    have hg : gateAt D t = D.gates[t] := List.getD_eq_getElem _ _ ht
    have := (hf (gateAt D t) (by rw [hg]; exact List.getElem_mem ht)).1
    simpa using this
  have hz : ∀ t s, t < D.size → s < 3 → (owner k D (P k D t s)).val = k+2+t := by
    intro t s ht hs; rw [owner_P hr ht (by omega), if_pos hs]
  have ha : ∀ t s, t < D.size → 3 ≤ s → s < 5 → (owner k D (P k D t s)).val = wa k D t := by
    intro t s ht h1 h2; rw [owner_P hr ht (by omega), if_neg (by omega), if_pos h2]
  have hb : ∀ t s, t < D.size → 5 ≤ s → s < 7 → (owner k D (P k D t s)).val = wb k D t := by
    intro t s ht h1 h2; rw [owner_P hr ht (by omega), if_neg (by omega), if_neg (by omega)]
  have hsem : ∀ σ : Fin (M k D) → Bool, (∀ c ∈ FF k D, ∃ u ∈ c, σ u.1 = u.2) ↔
      ∃ X : Finset (Fin k), ∀ j, σ j = (D.wires (bits X)).getD (owner k D j).val false := by
    intro σ
    constructor
    · intro hs
      have hcy : ∀ i, σ i = true → σ (nx (owner k D) i) = true := by
        intro i hi
        obtain ⟨u, hu, hu'⟩ := hs _ (mem_FF_CY i)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · simp_all
        · exact hu'
      have hστ : ∀ j, σ j = σ (B k D (owner k D j).val) :=
        fun j => nx_const (owner k D) σ hcy _ _ (hoB _).symm
      have hu0 : σ (B k D k) = false := by
        obtain ⟨u, hu, hu'⟩ := hs _ mem_FF_U.1
        simp only [U0, Finset.mem_singleton] at hu
        subst hu; exact hu'
      have hu1 : σ (B k D (k+1)) = true := by
        obtain ⟨u, hu, hu'⟩ := hs _ mem_FF_U.2
        simp only [U1, Finset.mem_singleton] at hu
        subst hu; exact hu'
      have hτg : ∀ t, t < D.size → σ (B k D (k+2+t)) =
          gval (gateAt D t).op (σ (B k D (wa k D t))) (σ (B k D (wb k D t))) := by
        intro t ht
        obtain ⟨m0, m1, m2⟩ := mem_FF_KK (k := k) ht
        refine (sat_KK σ t _ _ _ (hopL t ht) ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 ⟨hs _ m0, hs _ m1, hs _ m2⟩
        · rw [hστ, hz t 0 ht (by norm_num)]
        · rw [hστ, hz t 1 ht (by norm_num)]
        · rw [hστ, hz t 2 ht (by norm_num)]
        · rw [hστ, ha t 3 ht (by norm_num) (by norm_num)]
        · rw [hστ, ha t 4 ht (by norm_num) (by norm_num)]
        · rw [hστ, hb t 5 ht (by norm_num) (by norm_num)]
        · rw [hστ, hb t 6 ht (by norm_num) (by norm_num)]
      refine ⟨Finset.univ.filter (fun i : Fin k => σ (B k D i) = true), ?_⟩
      have hind : ∀ w, w < k+2+D.size → σ (B k D w) = (D.wires (bits
          (Finset.univ.filter (fun i : Fin k => σ (B k D i) = true)))).getD w false := by
        intro w
        induction w using Nat.strong_induction_on with
        | _ w ih =>
        intro hw
        by_cases h1 : w < k
        · rw [hVin _ w h1]
          cases h : σ (B k D w) <;> simp [h]
        by_cases h2 : w = k
        · subst h2; rw [hV0, hu0]
        by_cases h3 : w = k+1
        · subst h3; rw [hV1, hu1]
        obtain ⟨t, rfl⟩ : ∃ t, w = k+2+t := ⟨w-(k+2), by omega⟩
        have ht : t < D.size := by omega
        rw [hτg t ht, hVg _ t ht, ih _ (wa_lt hr ht) (by have := wa_lt hr ht; omega),
          ih _ (wb_lt hr ht) (by have := wb_lt hr ht; omega)]
      intro j
      rw [hστ, hind _ (owner k D j).2]
    · rintro ⟨X, hX⟩ c hc
      simp only [FF, CH, CY, GT, UN, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hc
      have hgate : ∀ t, t < D.size → (∃ u ∈ KK k D t 0, σ u.1 = u.2) ∧ (∃ u ∈ KK k D t 1, σ u.1 = u.2) ∧
          (∃ u ∈ KK k D t 2, σ u.1 = u.2) := by
        intro t ht
        refine (sat_KK σ t _ _ _ (hopL t ht) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 (hVg X t ht)
        · rw [hX, hz t 0 ht (by norm_num)]
        · rw [hX, hz t 1 ht (by norm_num)]
        · rw [hX, hz t 2 ht (by norm_num)]
        · rw [hX, ha t 3 ht (by norm_num) (by norm_num)]
        · rw [hX, ha t 4 ht (by norm_num) (by norm_num)]
        · rw [hX, hb t 5 ht (by norm_num) (by norm_num)]
        · rw [hX, hb t 6 ht (by norm_num) (by norm_num)]
      rcases hc with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | (⟨t, ht, rfl | rfl | rfl⟩ | rfl | rfl))
      · cases h : σ j
        · exact ⟨(j,false), by simp, h⟩
        · exact ⟨(j,true), by simp, h⟩
      · cases h : σ j
        · exact ⟨(j,false), by simp, h⟩
        · refine ⟨(nx (owner k D) j, true), by simp, ?_⟩
          rw [hX, (nx_spec (owner k D) j).1, ← hX]; exact h
      · exact (hgate t ht).1
      · exact (hgate t ht).2.1
      · exact (hgate t ht).2.2
      · exact ⟨(B k D k, false), by simp [U0], by rw [hX, hoBv hr (by omega)]; exact hV0 X⟩
      · exact ⟨(B k D (k+1), true), by simp [U1], by rw [hX, hoBv hr (by omega)]; exact hV1 X⟩
  have hmemc : ∀ X u, u ∈ code X ↔ (D.wires (bits X)).getD (owner k D u.1).val false = u.2 :=
    fun X u => memImg (fun j => (D.wires (bits X)).getD (owner k D j).val false) u
  have hcard : ∀ X, (code X).card ≤ M k D := fun X => by
    convert (Finset.card_image_le (s := (Finset.univ : Finset (Fin (M k D))))
      (f := fun j => (j, (D.wires (bits X)).getD (owner k D j).val false))).trans
        (Finset.card_univ.trans (Fintype.card_fin _)).le
  have h2 : ∀ Y : Finset (Fin (M k D) × Bool), Y.card ≤ M k D → (hit Y ↔ ∃ X, Y = code X) := by
    intro Y hY
    constructor
    · intro hh
      have hch : ∀ j, (j,false) ∈ Y ∨ (j,true) ∈ Y := by
        intro j
        obtain ⟨u, hu, hu'⟩ := hh _ (mem_FF_CH j)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Or.inl hu'
        · exact Or.inr hu'
      have hm := choice_sel Y hch hY (fun j => decide ((j,true) ∈ Y)) (fun j => decide_eq_true_iff)
      obtain ⟨X, hX⟩ := (hsem (fun j => decide ((j,true) ∈ Y))).1 (by
        intro c hc
        obtain ⟨u, hu, hu'⟩ := hh c hc
        exact ⟨u, hu, (hm u).1 hu'⟩)
      refine ⟨X, Finset.ext fun u => ?_⟩
      rw [hm u, hmemc, ← hX]
    · rintro ⟨X, rfl⟩ c hc
      obtain ⟨u, hu, hu'⟩ := (hsem _).2 ⟨X, fun j => rfl⟩ c hc
      exact ⟨u, hu, (hmemc X u).2 hu'⟩
  have hinj : Function.Injective code := by
    intro X X' he
    ext i
    have h1 : (B k D i, (D.wires (bits X)).getD i false) ∈ code X :=
      (hmemc X _).2 (by rw [hoBv hr (by omega)])
    rw [he, hmemc, hoBv hr (by omega), hVin X' i i.2, hVin X i i.2] at h1
    by_cases a : i ∈ X <;> by_cases b : i ∈ X' <;> simp_all
  refine ⟨hinj, h2, fun I => ?_⟩
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext Y
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hYI, hY, hh⟩
    obtain ⟨X, rfl⟩ := (h2 Y hY).1 hh
    exact ⟨X, hYI, rfl⟩
  · rintro ⟨X, hXI, rfl⟩
    exact ⟨hXI, hcard X, (h2 _ (hcard X)).2 ⟨X, rfl⟩⟩

end PEqualNP.Outside.L_lib_1494_aux

theorem PEqualNP.Outside.L_lib_1494 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (h+2) D ∧ D.output < h+2+D.size
let pos := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => valid h D ∧ PEqualNP.NotBracket.notCount D=0
let bits := fun {k : Nat} (Y : Finset (Fin k)) =>
  List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false,true]
∀ (k : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit), valid k D →
  let l := k+2+D.size
  ∃ (m : Nat) (owner : Fin m → Fin l) (base : Fin l → Fin m)
    (F : Finset (Finset (Fin m × Bool))),
    m ≤ k+4+8*D.size ∧ (∀ j, owner (base j)=j) ∧ F.card ≤ 2*m+3*D.size+2 ∧
    (∀ c ∈ F, c.Nonempty ∧ c.card ≤ 3) ∧
    (∀ u : Fin m × Bool, (F.filter (fun c => u ∈ c)).card ≤ 3) ∧
    let code := fun (X : Finset (Fin k)) => (Finset.univ : Finset (Fin m)).image
      (fun j => (j,(D.wires (bits X)).getD (owner j).val false))
    let hit := fun (Y : Finset (Fin m × Bool)) => ∀ c ∈ F, ∃ u ∈ c, u ∈ Y
    Function.Injective code ∧
    (∀ Y : Finset (Fin m × Bool), Y.card ≤ m → (hit Y ↔ ∃ X, Y=code X)) ∧
    ∀ I : Finset (Fin m × Bool),
      (I.powerset.filter (fun Y => Y.card ≤ m ∧ hit Y)).card =
      ((Finset.univ : Finset (Finset (Fin k))).filter (fun X => code X ⊆ I)).card :=
  PEqualNP.Outside.L_lib_1494_aux.main
