import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138249_aux

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

theorem side_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k) (v w : Fin k → Bool)
    (h : ∀ j, j < i → v j = w j) : sideTrue U B F i v = sideTrue U B F i w := by
  unfold sideTrue
  apply decide_eq_decide.mpr
  constructor
  · rintro (h1 | ⟨j, hj, hji, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hji, by rw [← h j hji]; exact hv⟩
  · rintro (h1 | ⟨j, hj, hji, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hji, by rw [h j hji]; exact hv⟩

theorem fuel_any {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (m : ℕ) (i : Fin C.size), i.val = m → ∀ d e, m < d → m < e →
      C.gateValFuel U d i = C.gateValFuel U e i := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i him d e hd he
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have key : ∀ j : Fin C.size, j < i → C.gateValFuel U d' j = C.gateValFuel U e' j := by
      intro j hj
      have hjm : j.val < m := by rw [← him]; exact hj
      exact ih j.val hjm j rfl d' e' (by omega) (by omega)
    simp only [AndCountCircuit.gateValFuel]
    rw [side_congr U _ _ i _ _ key, side_congr U _ _ i _ _ key]

theorem gateVal_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have h1 : C.gateVal U i = C.gateValFuel U (i.val + 1) i :=
    fuel_any C U i.val i rfl _ _ i.isLt (Nat.lt_succ_self _)
  have key : ∀ j : Fin C.size, j < i → C.gateValFuel U i.val j = C.gateVal U j :=
    fun j hj => fuel_any C U j.val j rfl _ _ hj j.isLt
  rw [h1]
  simp only [AndCountCircuit.gateValFuel]
  rw [side_congr U _ _ i _ _ key, side_congr U _ _ i _ _ key]

theorem side_iff {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k) (v : Fin k → Bool) :
    sideTrue U B F i v = true ↔ (∃ x ∈ B, x ∈ U) ∨ ∃ j ∈ F, j < i ∧ v j = true := by
  unfold sideTrue
  exact decide_eq_true_iff

abbrev AC := AndCountCircuit 8

def gv (C : AC) (U : Finset (Fin 8)) (g : ℕ) : Bool :=
  if h : g < C.size then C.gateVal U ⟨g, h⟩ else false
def lvb (C : AC) (g v : ℕ) : Bool :=
  if h : g < C.size then (if hv : v < 8 then decide (⟨v, hv⟩ ∈ C.leftVars ⟨g, h⟩) else false) else false
def rvb (C : AC) (g v : ℕ) : Bool :=
  if h : g < C.size then (if hv : v < 8 then decide (⟨v, hv⟩ ∈ C.rightVars ⟨g, h⟩) else false) else false
def lgb (C : AC) (g j : ℕ) : Bool :=
  if h : g < C.size then (if hj : j < C.size then decide (⟨j, hj⟩ ∈ C.leftGates ⟨g, h⟩) else false) else false
def rgb (C : AC) (g j : ℕ) : Bool :=
  if h : g < C.size then (if hj : j < C.size then decide (⟨j, hj⟩ ∈ C.rightGates ⟨g, h⟩) else false) else false
def ogb (C : AC) (g : ℕ) : Bool :=
  if h : g < C.size then decide (⟨g, h⟩ ∈ C.outGates) else false
def ovb (C : AC) (v : ℕ) : Bool :=
  if hv : v < 8 then decide (⟨v, hv⟩ ∈ C.outVars) else false

def LW (C : AC) (U : Finset (Fin 8)) (g : ℕ) : Prop :=
  (∃ x : Fin 8, x ∈ U ∧ lvb C g x.val = true) ∨ ∃ j, j < g ∧ lgb C g j = true ∧ gv C U j = true
def RW (C : AC) (U : Finset (Fin 8)) (g : ℕ) : Prop :=
  (∃ x : Fin 8, x ∈ U ∧ rvb C g x.val = true) ∨ ∃ j, j < g ∧ rgb C g j = true ∧ gv C U j = true

theorem gv_iff (C : AC) (U : Finset (Fin 8)) (g : ℕ) : gv C U g = true ↔ LW C U g ∧ RW C U g := by
  unfold gv LW RW
  by_cases h : g < C.size
  · rw [dite_eq_left_of_eq_true (eq_true h), gateVal_eq, Bool.and_eq_true, side_iff, side_iff]
    constructor
    · rintro ⟨hl, hr⟩
      constructor
      · rcases hl with ⟨x, hx, hxU⟩ | ⟨j, hj, hji, hv⟩
        · exact Or.inl ⟨x, hxU, by simp [lvb, h, hx]⟩
        · exact Or.inr ⟨j.val, hji, by simp [lgb, h, hj], by simp [gv, hv]⟩
      · rcases hr with ⟨x, hx, hxU⟩ | ⟨j, hj, hji, hv⟩
        · exact Or.inl ⟨x, hxU, by simp [rvb, h, hx]⟩
        · exact Or.inr ⟨j.val, hji, by simp [rgb, h, hj], by simp [gv, hv]⟩
    · rintro ⟨hl, hr⟩
      constructor
      · rcases hl with ⟨x, hxU, hx⟩ | ⟨j, hjg, hj, hv⟩
        · exact Or.inl ⟨x, by simpa [lvb, h] using hx, hxU⟩
        · have hjs : j < C.size := by omega
          exact Or.inr ⟨⟨j, hjs⟩, by simpa [lgb, h, hjs] using hj, hjg, by simpa [gv, hjs] using hv⟩
      · rcases hr with ⟨x, hxU, hx⟩ | ⟨j, hjg, hj, hv⟩
        · exact Or.inl ⟨x, by simpa [rvb, h] using hx, hxU⟩
        · have hjs : j < C.size := by omega
          exact Or.inr ⟨⟨j, hjs⟩, by simpa [rgb, h, hjs] using hj, hjg, by simpa [gv, hjs] using hv⟩
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    constructor
    · intro hf; exact absurd hf (by simp)
    · rintro ⟨hl, _⟩
      rcases hl with ⟨x, _, hx⟩ | ⟨j, _, hj, _⟩
      · simp [lvb, h] at hx
      · simp [lgb, h] at hj

theorem eval_iff (C : AC) (U : Finset (Fin 8)) :
    C.eval U = true ↔ (∃ x : Fin 8, x ∈ U ∧ ovb C x.val = true) ∨ ∃ g, ogb C g = true ∧ gv C U g = true := by
  unfold AndCountCircuit.eval
  rw [decide_eq_true_iff]
  constructor
  · rintro (⟨x, hx, hxU⟩ | ⟨j, hj, hv⟩)
    · exact Or.inl ⟨x, hxU, by simp [ovb, hx]⟩
    · exact Or.inr ⟨j.val, by simp [ogb, hj], by simp [gv, hv]⟩
  · rintro (⟨x, hxU, hx⟩ | ⟨g, hg, hv⟩)
    · exact Or.inl ⟨x, by simpa [ovb] using hx, hxU⟩
    · by_cases h : g < C.size
      · exact Or.inr ⟨⟨g, h⟩, by simpa [ogb, h] using hg, by simpa [gv, h] using hv⟩
      · simp [ogb, h] at hg

inductive V
  | lv (g v : ℕ) | rv (g v : ℕ) | lg (g j : ℕ) | rg (g j : ℕ) | og (g : ℕ) | ov (v : ℕ) | val (i j g : ℕ)
  deriving DecidableEq

abbrev Lit := V × Bool
abbrev Cl := List Lit

def tset (mis : List (List (Fin 8))) (i j : ℕ) : Finset (Fin 8) :=
  if h : 0 < j ∧ j ≤ 8 then insert (⟨j - 1, by omega⟩ : Fin 8) (mis.getD i []).toFinset
  else (mis.getD i []).toFinset

def ulist (mis : List (List (Fin 8))) (i j : ℕ) : List ℕ :=
  (if 0 < j ∧ j ≤ 8 then [j - 1] else []) ++ (mis.getD i []).map (fun x => x.val)

theorem mem_tset (mis : List (List (Fin 8))) (i j : ℕ) (x : Fin 8) :
    x ∈ tset mis i j ↔ x.val ∈ ulist mis i j := by
  unfold tset ulist
  by_cases h : 0 < j ∧ j ≤ 8
  · rw [dite_eq_left_of_eq_true (eq_true h), if_pos h]
    constructor
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, rfl⟩)
    · intro hx
      rcases List.mem_append.mp hx with hx | hx
      · have hv : x.val = j - 1 := by simpa using hx
        exact Finset.mem_insert.mpr (Or.inl (Fin.ext hv))
      · obtain ⟨a, ha, hax⟩ := List.mem_map.mp hx
        have hax' : a = x := Fin.ext hax
        exact Finset.mem_insert.mpr (Or.inr (List.mem_toFinset.mpr (hax' ▸ ha)))
  · rw [dite_eq_right_of_eq_false (eq_false h), if_neg h]
    constructor
    · intro hx
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, rfl⟩)
    · intro hx
      rcases List.mem_append.mp hx with hx | hx
      · simp at hx
      · obtain ⟨a, ha, hax⟩ := List.mem_map.mp hx
        have hax' : a = x := Fin.ext hax
        exact List.mem_toFinset.mpr (hax' ▸ ha)

theorem ulist_fin (mis : List (List (Fin 8))) (i j w : ℕ) (hw : w ∈ ulist mis i j) :
    ∃ x : Fin 8, x.val = w ∧ x ∈ tset mis i j := by
  have hlt : w < 8 := by
    unfold ulist at hw
    rcases List.mem_append.mp hw with h | h
    · by_cases hj : 0 < j ∧ j ≤ 8
      · rw [if_pos hj] at h
        have : w = j - 1 := by simpa using h
        omega
      · rw [if_neg hj] at h
        simp at h
    · obtain ⟨a, _, hax⟩ := List.mem_map.mp h
      rw [← hax]; exact a.isLt
  exact ⟨⟨w, hlt⟩, rfl, (mem_tset mis i j ⟨w, hlt⟩).mpr hw⟩

def sig (C : AC) (mis : List (List (Fin 8))) : V → Bool
  | .lv g v => lvb C g v
  | .rv g v => rvb C g v
  | .lg g j => lgb C g j
  | .rg g j => rgb C g j
  | .og g => ogb C g
  | .ov v => ovb C v
  | .val i j g => gv C (tset mis i j) g

def lit (C : AC) (mis : List (List (Fin 8))) (l : Lit) : Bool := sig C mis l.1 == l.2
def csat (C : AC) (mis : List (List (Fin 8))) (c : Cl) : Prop := ∃ l ∈ c, lit C mis l = true

def neg (l : Lit) : Lit := (l.1, !l.2)

theorem lit_neg (C : AC) (mis : List (List (Fin 8))) (l : Lit) : lit C mis (neg l) = !lit C mis l := by
  rcases l with ⟨v, b⟩
  simp only [lit, neg]
  cases sig C mis v <;> cases b <;> rfl

inductive Tag
  | a (left : Bool) (i j g mask : ℕ)
  | b (i j g wl wr : ℕ)
  | on (i g : ℕ)
  | onv (i v : ℕ)
  | op (i j mask : ℕ)

def sideV (left : Bool) (g v : ℕ) : V := if left then .lv g v else .rv g v
def sideG (left : Bool) (g h : ℕ) : V := if left then .lg g h else .rg g h
def svb (left : Bool) (C : AC) (g v : ℕ) : Bool := if left then lvb C g v else rvb C g v
def sgb (left : Bool) (C : AC) (g h : ℕ) : Bool := if left then lgb C g h else rgb C g h

theorem sig_sideV (C : AC) (mis : List (List (Fin 8))) (left : Bool) (g v : ℕ) :
    sig C mis (sideV left g v) = svb left C g v := by cases left <;> rfl
theorem sig_sideG (C : AC) (mis : List (List (Fin 8))) (left : Bool) (g h : ℕ) :
    sig C mis (sideG left g h) = sgb left C g h := by cases left <;> rfl

def SW (left : Bool) (C : AC) (U : Finset (Fin 8)) (g : ℕ) : Prop :=
  (∃ x : Fin 8, x ∈ U ∧ svb left C g x.val = true) ∨ ∃ j, j < g ∧ sgb left C g j = true ∧ gv C U j = true

theorem gv_iff' (C : AC) (U : Finset (Fin 8)) (g : ℕ) :
    gv C U g = true ↔ SW true C U g ∧ SW false C U g := gv_iff C U g

def wit (mis : List (List (Fin 8))) (left : Bool) (i j g w : ℕ) : Option Cl :=
  if w < 8 then (if w ∈ ulist mis i j then some [(sideV left g w, false)] else none)
  else (if w - 8 < g then some [(sideG left g (w - 8), false), (V.val i j (w - 8), false)] else none)

def decode (A : ℕ) (mis : List (List (Fin 8))) : Tag → Option Cl
  | .a left i j g mask =>
      some ((V.val i j g, false) :: ((ulist mis i j).map (fun v => (sideV left g v, true)) ++
        (List.range g).map (fun h => if mask.testBit h then (sideG left g h, true) else (V.val i j h, true))))
  | .b i j g wl wr =>
      match wit mis true i j g wl, wit mis false i j g wr with
      | some x, some y => some (x ++ y ++ [(V.val i j g, true)])
      | _, _ => none
  | .on i g => if i < mis.length then some [(V.og g, false), (V.val i 0 g, false)] else none
  | .onv i v => if i < mis.length ∧ v ∈ ulist mis i 0 then some [(V.ov v, false)] else none
  | .op i j mask =>
      if i < mis.length ∧ 0 < j ∧ j ≤ 8 ∧ (j - 1) ∉ ulist mis i 0 then
        some ((ulist mis i j).map (fun v => (V.ov v, true)) ++
          (List.range A).map (fun g => if mask.testBit g then (V.og g, true) else (V.val i j g, true)))
      else none

theorem lit_true (C : AC) (mis : List (List (Fin 8))) (v : V) : lit C mis (v, true) = sig C mis v := by
  simp [lit]
theorem lit_false (C : AC) (mis : List (List (Fin 8))) (v : V) : lit C mis (v, false) = !sig C mis v := by
  simp only [lit]; cases sig C mis v <;> rfl

theorem wit_sound (C : AC) (mis : List (List (Fin 8))) (left : Bool) (i j g w : ℕ) (x : Cl)
    (h : wit mis left i j g w = some x) : csat C mis x ∨ SW left C (tset mis i j) g := by
  unfold wit at h
  by_cases hw : w < 8
  · rw [if_pos hw] at h
    by_cases hm : w ∈ ulist mis i j
    · rw [if_pos hm] at h
      have hx : x = [(sideV left g w, false)] := (Option.some.inj h).symm
      subst hx
      by_cases hb : svb left C g w = true
      · obtain ⟨y, hy, hyU⟩ := ulist_fin mis i j w hm
        exact Or.inr (Or.inl ⟨y, hyU, by rw [hy]; exact hb⟩)
      · refine Or.inl ⟨(sideV left g w, false), by simp, ?_⟩
        rw [lit_false, sig_sideV]; simpa using hb
    · rw [if_neg hm] at h; cases h
  · rw [if_neg hw] at h
    by_cases hg : w - 8 < g
    · rw [if_pos hg] at h
      have hx : x = [(sideG left g (w - 8), false), (V.val i j (w - 8), false)] := (Option.some.inj h).symm
      subst hx
      by_cases hb : sgb left C g (w - 8) = true
      · by_cases hv : gv C (tset mis i j) (w - 8) = true
        · exact Or.inr (Or.inr ⟨w - 8, hg, hb, hv⟩)
        · refine Or.inl ⟨(V.val i j (w - 8), false), by simp, ?_⟩
          rw [lit_false]; simpa [sig] using hv
      · refine Or.inl ⟨(sideG left g (w - 8), false), by simp, ?_⟩
        rw [lit_false, sig_sideG]; simpa using hb
    · rw [if_neg hg] at h; cases h

theorem a_sound (C : AC) (mis : List (List (Fin 8))) (left : Bool) (i j g mask : ℕ)
    (hsw : gv C (tset mis i j) g = true → SW left C (tset mis i j) g) :
    csat C mis ((V.val i j g, false) :: ((ulist mis i j).map (fun v => (sideV left g v, true)) ++
        (List.range g).map (fun h => if mask.testBit h then (sideG left g h, true) else (V.val i j h, true)))) := by
  by_cases hv : gv C (tset mis i j) g = true
  · rcases hsw hv with ⟨x, hxU, hx⟩ | ⟨h, hlt, hb, hgv⟩
    · refine ⟨(sideV left g x.val, true), ?_, ?_⟩
      · apply List.mem_cons_of_mem
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨x.val, (mem_tset mis i j x).mp hxU, rfl⟩
      · rw [lit_true, sig_sideV]; exact hx
    · refine ⟨if mask.testBit h then (sideG left g h, true) else (V.val i j h, true), ?_, ?_⟩
      · apply List.mem_cons_of_mem
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨h, List.mem_range.mpr hlt, rfl⟩
      · by_cases hm : mask.testBit h = true
        · rw [if_pos hm, lit_true, sig_sideG]; exact hb
        · rw [if_neg hm, lit_true]; exact hgv
  · refine ⟨(V.val i j g, false), by simp, ?_⟩
    rw [lit_false]; simpa [sig] using hv

theorem decode_sound (C : AC) (A : ℕ) (mis : List (List (Fin 8))) (hsize : C.size ≤ A)
    (hneg : ∀ i, i < mis.length → C.eval (tset mis i 0) = false)
    (hpos : ∀ i j, i < mis.length → 0 < j → j ≤ 8 → (j - 1) ∉ ulist mis i 0 → C.eval (tset mis i j) = true) :
    ∀ (t : Tag) (c : Cl), decode A mis t = some c → csat C mis c := by
  intro t c h
  cases t with
  | a left i j g mask =>
    have hc : c = _ := (Option.some.inj h).symm
    subst hc
    apply a_sound
    intro hv
    cases left
    · exact ((gv_iff' C _ g).mp hv).2
    · exact ((gv_iff' C _ g).mp hv).1
  | b i j g wl wr =>
    simp only [decode] at h
    cases hx : wit mis true i j g wl with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : wit mis false i j g wr with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        have hc : c = x ++ y ++ [(V.val i j g, true)] := (Option.some.inj h).symm
        subst hc
        rcases wit_sound C mis true i j g wl x hx with ⟨l, hl, hlt⟩ | hL
        · exact ⟨l, by simp [hl], hlt⟩
        · rcases wit_sound C mis false i j g wr y hy with ⟨l, hl, hlt⟩ | hR
          · exact ⟨l, by simp [hl], hlt⟩
          · refine ⟨(V.val i j g, true), by simp, ?_⟩
            rw [lit_true]
            exact (gv_iff' C _ g).mpr ⟨hL, hR⟩
  | on i g =>
    simp only [decode] at h
    by_cases hi : i < mis.length
    · rw [if_pos hi] at h
      have hc : c = [(V.og g, false), (V.val i 0 g, false)] := (Option.some.inj h).symm
      subst hc
      have he := hneg i hi
      by_cases ho : ogb C g = true
      · by_cases hv : gv C (tset mis i 0) g = true
        · have : C.eval (tset mis i 0) = true := (eval_iff C _).mpr (Or.inr ⟨g, ho, hv⟩)
          rw [he] at this; cases this
        · refine ⟨(V.val i 0 g, false), by simp, ?_⟩
          rw [lit_false]; simpa [sig] using hv
      · refine ⟨(V.og g, false), by simp, ?_⟩
        rw [lit_false]; simpa [sig] using ho
    · rw [if_neg hi] at h; cases h
  | onv i v =>
    simp only [decode] at h
    by_cases hi : i < mis.length ∧ v ∈ ulist mis i 0
    · rw [if_pos hi] at h
      have hc : c = [(V.ov v, false)] := (Option.some.inj h).symm
      subst hc
      have he := hneg i hi.1
      by_cases ho : ovb C v = true
      · obtain ⟨y, hy, hyU⟩ := ulist_fin mis i 0 v hi.2
        have : C.eval (tset mis i 0) = true := (eval_iff C _).mpr (Or.inl ⟨y, hyU, by rw [hy]; exact ho⟩)
        rw [he] at this; cases this
      · refine ⟨(V.ov v, false), by simp, ?_⟩
        rw [lit_false]; simpa [sig] using ho
    · rw [if_neg hi] at h; cases h
  | op i j mask =>
    simp only [decode] at h
    by_cases hi : i < mis.length ∧ 0 < j ∧ j ≤ 8 ∧ (j - 1) ∉ ulist mis i 0
    · rw [if_pos hi] at h
      have hc : c = _ := (Option.some.inj h).symm
      subst hc
      have he := hpos i j hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
      rcases (eval_iff C _).mp he with ⟨x, hxU, hx⟩ | ⟨g, hg, hv⟩
      · refine ⟨(V.ov x.val, true), ?_, ?_⟩
        · apply List.mem_append_left
          exact List.mem_map.mpr ⟨x.val, (mem_tset mis i j x).mp hxU, rfl⟩
        · rw [lit_true]; exact hx
      · have hgs : g < C.size := by
          by_contra hn
          simp [ogb, hn] at hg
        refine ⟨if mask.testBit g then (V.og g, true) else (V.val i j g, true), ?_, ?_⟩
        · apply List.mem_append_right
          exact List.mem_map.mpr ⟨g, List.mem_range.mpr (by omega), rfl⟩
        · by_cases hm : mask.testBit g = true
          · rw [if_pos hm, lit_true]; exact hg
          · rw [if_neg hm, lit_true]; exact hv
    · rw [if_neg hi] at h; cases h

def encV : V → ℕ
  | .lv g v => g * 8 + v
  | .rv g v => 32 + (g * 8 + v)
  | .lg g j => 64 + (g * 4 + j)
  | .rg g j => 80 + (g * 4 + j)
  | .og g => 96 + g
  | .ov v => 100 + v
  | .val i j g => 108 + (4 * (9 * i + j) + g)

def okV : V → Bool
  | .lv g v => decide (g < 4) && decide (v < 8)
  | .rv g v => decide (g < 4) && decide (v < 8)
  | .lg g j => decide (g < 4) && decide (j < 4)
  | .rg g j => decide (g < 4) && decide (j < 4)
  | .og g => decide (g < 4)
  | .ov v => decide (v < 8)
  | .val _ j g => decide (g < 4) && decide (j < 9)

def decV (m : ℕ) : V :=
  if m < 32 then V.lv (m / 8) (m % 8)
  else if m < 64 then V.rv ((m - 32) / 8) ((m - 32) % 8)
  else if m < 80 then V.lg ((m - 64) / 4) ((m - 64) % 4)
  else if m < 96 then V.rg ((m - 80) / 4) ((m - 80) % 4)
  else if m < 100 then V.og (m - 96)
  else if m < 108 then V.ov (m - 100)
  else V.val ((m - 108) / 4 / 9) ((m - 108) / 4 % 9) ((m - 108) % 4)

theorem decV_encV (v : V) (h : okV v = true) : decV (encV v) = v := by
  cases v with
  | lv g w =>
    have hg : g < 4 ∧ w < 8 := by simpa [okV] using h
    have h0 : g * 8 + w < 32 := by omega
    have h1 : (g * 8 + w) / 8 = g := by omega
    have h2 : (g * 8 + w) % 8 = w := by omega
    simp [decV, encV, h0, h1, h2] <;> omega
  | rv g w =>
    have hg : g < 4 ∧ w < 8 := by simpa [okV] using h
    have h0 : ¬ (32 + (g * 8 + w) < 32) := by omega
    have h0' : 32 + (g * 8 + w) < 64 := by omega
    have h1 : (32 + (g * 8 + w) - 32) / 8 = g := by omega
    have h2 : (32 + (g * 8 + w) - 32) % 8 = w := by omega
    simp [decV, encV, h0, h0', h1, h2] <;> omega
  | lg g w =>
    have hg : g < 4 ∧ w < 4 := by simpa [okV] using h
    have a1 : ¬ (64 + (g * 4 + w) < 32) := by omega
    have a2 : ¬ (64 + (g * 4 + w) < 64) := by omega
    have a3 : 64 + (g * 4 + w) < 80 := by omega
    have h1 : (64 + (g * 4 + w) - 64) / 4 = g := by omega
    have h2 : (64 + (g * 4 + w) - 64) % 4 = w := by omega
    simp [decV, encV, a1, a2, a3, h1, h2] <;> omega
  | rg g w =>
    have hg : g < 4 ∧ w < 4 := by simpa [okV] using h
    have a1 : ¬ (80 + (g * 4 + w) < 32) := by omega
    have a2 : ¬ (80 + (g * 4 + w) < 64) := by omega
    have a3 : ¬ (80 + (g * 4 + w) < 80) := by omega
    have a4 : 80 + (g * 4 + w) < 96 := by omega
    have h1 : (80 + (g * 4 + w) - 80) / 4 = g := by omega
    have h2 : (80 + (g * 4 + w) - 80) % 4 = w := by omega
    simp [decV, encV, a1, a2, a3, a4, h1, h2] <;> omega
  | og g =>
    have hg : g < 4 := by simpa [okV] using h
    have a1 : ¬ (96 + g < 32) := by omega
    have a2 : ¬ (96 + g < 64) := by omega
    have a3 : ¬ (96 + g < 80) := by omega
    have a4 : ¬ (96 + g < 96) := by omega
    have a5 : 96 + g < 100 := by omega
    simp [decV, encV, a1, a2, a3, a4, a5] <;> omega
  | ov w =>
    have hw : w < 8 := by simpa [okV] using h
    have a1 : ¬ (100 + w < 32) := by omega
    have a2 : ¬ (100 + w < 64) := by omega
    have a3 : ¬ (100 + w < 80) := by omega
    have a4 : ¬ (100 + w < 96) := by omega
    have a5 : ¬ (100 + w < 100) := by omega
    have a6 : 100 + w < 108 := by omega
    simp [decV, encV, a1, a2, a3, a4, a5, a6] <;> omega
  | val i j g =>
    have hgj : g < 4 ∧ j < 9 := by simpa [okV] using h
    obtain ⟨hg, hj⟩ := hgj
    have a1 : ¬ (108 + (4 * (9 * i + j) + g) < 32) := by omega
    have a2 : ¬ (108 + (4 * (9 * i + j) + g) < 64) := by omega
    have a3 : ¬ (108 + (4 * (9 * i + j) + g) < 80) := by omega
    have a4 : ¬ (108 + (4 * (9 * i + j) + g) < 96) := by omega
    have a5 : ¬ (108 + (4 * (9 * i + j) + g) < 100) := by omega
    have a6 : ¬ (108 + (4 * (9 * i + j) + g) < 108) := by omega
    have h1 : (108 + (4 * (9 * i + j) + g) - 108) / 4 / 9 = i := by omega
    have h2 : (108 + (4 * (9 * i + j) + g) - 108) / 4 % 9 = j := by omega
    have h3 : (108 + (4 * (9 * i + j) + g) - 108) % 4 = g := by omega
    simp [decV, encV, a1, a2, a3, a4, a5, a6, h1, h2, h3] <;> omega

def enc (l : Lit) : ℕ := 2 * encV l.1 + (if l.2 then 0 else 1)
def dl (x : ℕ) : Lit := (decV (x / 2), x % 2 == 0)
def negc (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1

theorem dl_enc (l : Lit) (h : okV l.1 = true) : dl (enc l) = l := by
  rcases l with ⟨v, b⟩
  cases b
  · have h1 : (2 * encV v + 1) / 2 = encV v := by omega
    have h2 : (2 * encV v + 1) % 2 = 1 := by omega
    simp [dl, enc, h1, h2, decV_encV v h]
  · have h1 : (2 * encV v + 0) / 2 = encV v := by omega
    have h2 : (2 * encV v + 0) % 2 = 0 := by omega
    simp [dl, enc, h1, h2, decV_encV v h]

theorem dl_negc (x : ℕ) : dl (negc x) = neg (dl x) := by
  unfold dl negc neg
  by_cases hx : x % 2 = 0
  · have h1 : (x + 1) / 2 = x / 2 := by omega
    have h2 : (x + 1) % 2 = 1 := by omega
    simp [hx, h1, h2]
  · have h1 : (x - 1) / 2 = x / 2 := by omega
    have h2 : (x - 1) % 2 = 0 := by omega
    have h3 : x % 2 = 1 := by omega
    simp [hx, h1, h2, h3]

def csc (C : AC) (mis : List (List (Fin 8))) (c : List ℕ) : Prop := ∃ x ∈ c, lit C mis (dl x) = true

def maskOf : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x ||| maskOf xs

theorem maskOf_iff : ∀ (l : List ℕ) (x : ℕ), (maskOf l).testBit x = true ↔ x ∈ l := by
  intro l
  induction l with
  | nil => intro x; simp [maskOf]
  | cons y ys ih =>
    intro x
    simp only [maskOf, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

inductive Tr
  | leaf
  | node (c : Option (List ℕ)) (l r : Tr)

def tget : ℕ → Tr → ℕ → Option (List ℕ)
  | 0, t, _ => match t with
    | .leaf => none
    | .node c _ _ => c
  | f + 1, t, k => match t with
    | .leaf => none
    | .node _ l r => if k % 2 = 0 then tget f l (k / 2) else tget f r (k / 2)

def tins : ℕ → Tr → ℕ → List ℕ → Tr
  | 0, t, _, x => match t with
    | .leaf => .node (some x) .leaf .leaf
    | .node _ l r => .node (some x) l r
  | f + 1, t, k, x => match t with
    | .leaf => if k % 2 = 0 then .node none (tins f .leaf (k / 2) x) .leaf else .node none .leaf (tins f .leaf (k / 2) x)
    | .node c l r => if k % 2 = 0 then .node c (tins f l (k / 2) x) r else .node c l (tins f r (k / 2) x)

def allT (P : List ℕ → Prop) : Tr → Prop
  | .leaf => True
  | .node c l r => (∀ x, c = some x → P x) ∧ allT P l ∧ allT P r

theorem tget_all (P : List ℕ → Prop) : ∀ (f : ℕ) (t : Tr) (k : ℕ) (x : List ℕ), allT P t → tget f t k = some x → P x := by
  intro f
  induction f with
  | zero =>
    intro t k x ht h
    cases t with
    | leaf => simp [tget] at h
    | node c l r => exact ht.1 x (by simpa [tget] using h)
  | succ f ih =>
    intro t k x ht h
    cases t with
    | leaf => simp [tget] at h
    | node c l r =>
      by_cases hk : k % 2 = 0
      · have h' : tget f l (k / 2) = some x := by simpa [tget, hk] using h
        exact ih l (k / 2) x ht.2.1 h'
      · have h' : tget f r (k / 2) = some x := by simpa [tget, hk] using h
        exact ih r (k / 2) x ht.2.2 h'

theorem tins_all (P : List ℕ → Prop) : ∀ (f : ℕ) (t : Tr) (k : ℕ) (x : List ℕ), allT P t → P x → allT P (tins f t k x) := by
  intro f
  induction f with
  | zero =>
    intro t k x ht hx
    cases t with
    | leaf => exact ⟨fun y hy => (by cases hy; exact hx), trivial, trivial⟩
    | node c l r => exact ⟨fun y hy => (by cases hy; exact hx), ht.2.1, ht.2.2⟩
  | succ f ih =>
    intro t k x ht hx
    cases t with
    | leaf =>
      by_cases hk : k % 2 = 0
      · simp only [tins, hk, if_true]
        exact ⟨fun y hy => (by cases hy), ih .leaf (k / 2) x trivial hx, trivial⟩
      · simp only [tins, hk, if_false]
        exact ⟨fun y hy => (by cases hy), trivial, ih .leaf (k / 2) x trivial hx⟩
    | node c l r =>
      by_cases hk : k % 2 = 0
      · simp only [tins, hk, if_true]
        exact ⟨ht.1, ih l (k / 2) x ht.2.1 hx, ht.2.2⟩
      · simp only [tins, hk, if_false]
        exact ⟨ht.1, ht.2.1, ih r (k / 2) x ht.2.2 hx⟩

def remF (F : ℕ) : List ℕ → List ℕ
  | [] => []
  | l :: ls => if F.testBit l = true then remF F ls else l :: remF F ls

theorem remF_mem (C : AC) (mis : List (List (Fin 8))) (F : ℕ) (hF : ∀ x, F.testBit x = true → lit C mis (dl x) = false) :
    ∀ (cl : List ℕ) (x : ℕ), x ∈ cl → lit C mis (dl x) = true → x ∈ remF F cl := by
  intro cl
  induction cl with
  | nil => intro x hx _; cases hx
  | cons l ls ih =>
    intro x hx hlt
    by_cases hm : F.testBit l = true
    · rw [remF, if_pos hm]
      rcases List.mem_cons.mp hx with rfl | hx
      · have h2 := hF _ hm
        rw [hlt] at h2
        cases h2
      · exact ih x hx hlt
    · rw [remF, if_neg hm]
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (ih x hx hlt)

def rupm (D : ℕ) (t : Tr) : ℕ → List ℕ → Bool
  | _, [] => false
  | F, h :: hs =>
    match tget D t h with
    | none => false
    | some cl =>
      match remF F cl with
      | [] => true
      | [u] => rupm D t (F ||| 2 ^ negc u) hs
      | _ => false

theorem rupm_sound (C : AC) (mis : List (List (Fin 8))) (D : ℕ) (t : Tr) (ht : allT (csc C mis) t) :
    ∀ (hints : List ℕ) (F : ℕ), (∀ x, F.testBit x = true → lit C mis (dl x) = false) →
      rupm D t F hints = true → False := by
  intro hints
  induction hints with
  | nil => intro F _ h; simp [rupm] at h
  | cons h hs' ih =>
    intro F hF hr
    rw [rupm] at hr
    cases hget : tget D t h with
    | none => rw [hget] at hr; cases hr
    | some cl =>
      rw [hget] at hr
      obtain ⟨x, hx, hxt⟩ := tget_all (csc C mis) D t h cl ht hget
      have hmem : x ∈ remF F cl := remF_mem C mis F hF cl x hx hxt
      have hr' : (match remF F cl with
          | [] => true
          | [u] => rupm D t (F ||| 2 ^ negc u) hs'
          | _ => false) = true := hr
      generalize remF F cl = f at hr' hmem
      cases f with
      | nil => cases hmem
      | cons u f' =>
        cases f' with
        | nil =>
          have hu : x = u := by simpa using hmem
          subst hu
          refine ih (F ||| 2 ^ negc x) ?_ hr'
          intro y hy
          rw [Nat.testBit_or, Bool.or_eq_true] at hy
          rcases hy with hy | hy
          · exact hF y hy
          · have hyx : negc x = y := by simpa [Nat.testBit_two_pow] using hy
            rw [← hyx, dl_negc, lit_neg, hxt]; rfl
        | cons w f'' => cases hr'

def buildT (D : ℕ) : List (List ℕ) → ℕ → Tr → Tr
  | [], _, t => t
  | c :: cs, n, t => buildT D cs (n + 1) (tins D t n c)

theorem buildT_all (C : AC) (mis : List (List (Fin 8))) (D : ℕ) :
    ∀ (base : List (List ℕ)) (n : ℕ) (t : Tr), (∀ c ∈ base, csc C mis c) → allT (csc C mis) t →
      allT (csc C mis) (buildT D base n t) := by
  intro base
  induction base with
  | nil => intro n t _ ht; exact ht
  | cons c cs ih =>
    intro n t hb ht
    exact ih (n + 1) _ (fun d hd => hb d (List.mem_cons_of_mem _ hd))
      (tins_all (csc C mis) D t n c ht (hb c (by simp)))

def allOk : Cl → Bool
  | [] => true
  | l :: ls => okV l.1 && allOk ls

def encAll : Cl → List ℕ
  | [] => []
  | l :: ls => enc l :: encAll ls

theorem encAll_sound (C : AC) (mis : List (List (Fin 8))) : ∀ (c : Cl), allOk c = true → csat C mis c → csc C mis (encAll c) := by
  intro c
  induction c with
  | nil => intro _ h; obtain ⟨l, hl, _⟩ := h; cases hl
  | cons l ls ih =>
    intro hok h
    simp only [allOk, Bool.and_eq_true] at hok
    obtain ⟨l0, hl0, hlt⟩ := h
    rcases List.mem_cons.mp hl0 with rfl | hl0
    · exact ⟨enc l0, by simp [encAll], by rw [dl_enc l0 hok.1]; exact hlt⟩
    · obtain ⟨x, hx, hxt⟩ := ih hok.2 ⟨l0, hl0, hlt⟩
      exact ⟨x, by simp [encAll, hx], hxt⟩

def decAll (A : ℕ) (mis : List (List (Fin 8))) : List Tag → Option (List (List ℕ))
  | [] => some []
  | t :: ts =>
    match decode A mis t, decAll A mis ts with
    | some c, some cs => if allOk c = true then some (encAll c :: cs) else none
    | _, _ => none

theorem decAll_sound (C : AC) (A : ℕ) (mis : List (List (Fin 8)))
    (hd : ∀ (t : Tag) (c : Cl), decode A mis t = some c → csat C mis c) :
    ∀ (tags : List Tag) (base : List (List ℕ)), decAll A mis tags = some base → ∀ c ∈ base, csc C mis c := by
  intro tags
  induction tags with
  | nil =>
    intro base h c hc
    have hb : base = [] := (Option.some.inj h).symm
    subst hb; cases hc
  | cons t ts ih =>
    intro base h c hc
    rw [decAll] at h
    cases h1 : decode A mis t with
    | none => rw [h1] at h; cases h
    | some c1 =>
      cases h2 : decAll A mis ts with
      | none => rw [h1, h2] at h; cases h
      | some cs =>
        rw [h1, h2] at h
        have h' : (if allOk c1 = true then some (encAll c1 :: cs) else none) = some base := h
        by_cases hok : allOk c1 = true
        · rw [if_pos hok] at h'
          have hb : base = encAll c1 :: cs := (Option.some.inj h').symm
          subst hb
          rcases List.mem_cons.mp hc with rfl | hc
          · exact encAll_sound C mis c1 hok (hd t c1 h1)
          · exact ih cs h2 c hc
        · rw [if_neg hok] at h'; cases h'

def insAll (D : ℕ) : Tr → ℕ → List (List ℕ × List ℕ) → Tr
  | t, _, [] => t
  | t, n, (c, _) :: rest => insAll D (tins D t n c) (n + 1) rest

def chk (D : ℕ) : Tr → ℕ → List (List ℕ × List ℕ) → Bool
  | _, _, [] => true
  | t, n, (c, hs) :: rest => rupm D t (maskOf c) hs && chk D (tins D t n c) (n + 1) rest

theorem chk_sound (C : AC) (mis : List (List (Fin 8))) (D : ℕ) :
    ∀ (steps : List (List ℕ × List ℕ)) (t : Tr) (n : ℕ), allT (csc C mis) t → chk D t n steps = true →
      allT (csc C mis) (insAll D t n steps) := by
  intro steps
  induction steps with
  | nil => intro t n ht _; exact ht
  | cons st rest ih =>
    intro t n ht h
    obtain ⟨c, hints⟩ := st
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨hr, hrest⟩ := h
    have hc : csc C mis c := by
      by_contra hnc
      apply rupm_sound C mis D t ht hints (maskOf c) ?_ hr
      intro x hx
      have hxc : x ∈ c := (maskOf_iff c x).mp hx
      cases hl : lit C mis (dl x) with
      | false => rfl
      | true => exact absurd ⟨x, hxc, hl⟩ hnc
    exact ih (tins D t n c) (n + 1) (tins_all (csc C mis) D t n c ht hc) hrest

def baseT (A : ℕ) (mis : List (List (Fin 8))) (tags : List Tag) : Tr :=
  match decAll A mis tags with
  | none => .leaf
  | some base => buildT 14 base 0 .leaf

theorem baseT_all (C : AC) (A : ℕ) (mis : List (List (Fin 8))) (tags : List Tag) (hsize : C.size ≤ A)
    (hneg : ∀ i, i < mis.length → C.eval (tset mis i 0) = false)
    (hpos : ∀ i j, i < mis.length → 0 < j → j ≤ 8 → (j - 1) ∉ ulist mis i 0 → C.eval (tset mis i j) = true) :
    allT (csc C mis) (baseT A mis tags) := by
  unfold baseT
  cases hd : decAll A mis tags with
  | none => trivial
  | some base =>
    exact buildT_all C mis 14 base 0 .leaf
      (decAll_sound C A mis (decode_sound C A mis hsize hneg hpos) tags base hd) trivial

def nilAt (t : Tr) (e : ℕ) : Bool :=
  match tget 14 t e with
  | some [] => true
  | _ => false

theorem getD_mem (mis : List (List (Fin 8))) : ∀ (i : ℕ), i < mis.length → mis.getD i [] ∈ mis := by
  induction mis with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ k =>
      rw [List.getD_cons_succ]
      exact List.mem_cons_of_mem _ (ih k (by simpa using hi))

theorem refute (adj : Fin 8 → Fin 8 → Prop) (A : ℕ) (mis : List (List (Fin 8))) (T : Tr) (e : ℕ)
    (hmis : ∀ I ∈ mis, (∀ a ∈ I.toFinset, ∀ b ∈ I.toFinset, ¬ adj a b) ∧
      (∀ u : Fin 8, u ∉ I.toFinset → ∃ a ∈ I.toFinset, adj u a))
    (hT : ∀ C : AC, C.size ≤ A → (∀ i, i < mis.length → C.eval (tset mis i 0) = false) →
      (∀ i j, i < mis.length → 0 < j → j ≤ 8 → (j - 1) ∉ ulist mis i 0 → C.eval (tset mis i j) = true) →
      allT (csc C mis) T)
    (he : nilAt T e = true) :
    ¬ ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ A ∧
      ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) →
        C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true := by
  rintro ⟨C, _, hsize, hC⟩
  have hneg : ∀ i, i < mis.length → C.eval (tset mis i 0) = false := by
    intro i hi
    have hI := hmis (mis.getD i []) (getD_mem mis i hi)
    have ht : tset mis i 0 = (mis.getD i []).toFinset := by simp [tset]
    rw [ht]; exact (hC _ hI).1
  have hpos : ∀ i j, i < mis.length → 0 < j → j ≤ 8 → (j - 1) ∉ ulist mis i 0 → C.eval (tset mis i j) = true := by
    intro i j hi h0 h8 hnot
    have hI := hmis (mis.getD i []) (getD_mem mis i hi)
    have ht : tset mis i j = insert (⟨j - 1, by omega⟩ : Fin 8) (mis.getD i []).toFinset := by
      unfold tset
      rw [dite_eq_left_of_eq_true (eq_true ⟨h0, h8⟩)]
    rw [ht]
    apply (hC _ hI).2
    intro hmem
    apply hnot
    have h3 : (⟨j - 1, by omega⟩ : Fin 8) ∈ tset mis i 0 := by simpa [tset] using hmem
    exact (mem_tset mis i 0 _).mp h3
  have hall := hT C hsize hneg hpos
  unfold nilAt at he
  cases hg : tget 14 T e with
  | none => rw [hg] at he; cases he
  | some c =>
    cases c with
    | nil =>
      obtain ⟨x, hx, _⟩ := tget_all (csc C mis) 14 T e [] hall hg
      cases hx
    | cons y ys => rw [hg] at he; cases he

def misList : List (List (Fin 8)) := [[0, 2, 3, 4], [1, 2, 3, 4], [0, 3, 5], [1, 3, 5], [0, 4, 6], [1, 4, 6], [2, 7]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tagList : List Tag := [
  .b 0 0 0 0 0, .b 0 0 0 0 2, .b 0 0 0 0 3, .b 0 0 0 0 4, .b 0 0 0 2 0, .b 0 0 0 2 3, .b 0 0 0 2 4, .b 0 0 0 3 0,
  .b 0 0 0 3 2, .b 0 0 0 3 3, .b 0 0 0 3 4, .b 0 0 0 4 0, .b 0 0 0 4 2, .b 0 0 0 4 3, .b 0 0 0 4 4, .b 0 0 1 0 0,
  .b 0 0 1 0 2, .b 0 0 1 0 3, .b 0 0 1 0 4, .b 0 0 1 0 8, .b 0 0 1 2 0, .b 0 0 1 2 2, .b 0 0 1 2 3, .b 0 0 1 2 4,
  .b 0 0 1 2 8, .b 0 0 1 3 0, .b 0 0 1 3 2, .b 0 0 1 3 3, .b 0 0 1 3 4, .b 0 0 1 3 8, .b 0 0 1 4 0, .b 0 0 1 4 2,
  .b 0 0 1 4 3, .b 0 0 1 4 4, .b 0 0 1 4 8, .b 0 0 1 8 0, .b 0 0 1 8 2, .b 0 0 1 8 3, .b 0 0 1 8 4, .b 0 0 1 8 8,
  .b 0 0 2 0 0, .b 0 0 2 0 2, .b 0 0 2 0 3, .b 0 0 2 0 4, .b 0 0 2 0 8, .b 0 0 2 0 9, .b 0 0 2 2 0, .b 0 0 2 2 2,
  .b 0 0 2 2 3, .b 0 0 2 2 4, .b 0 0 2 2 8, .b 0 0 2 2 9, .b 0 0 2 3 0, .b 0 0 2 3 2, .b 0 0 2 3 3, .b 0 0 2 3 4,
  .b 0 0 2 3 8, .b 0 0 2 3 9, .b 0 0 2 4 0, .b 0 0 2 4 2, .b 0 0 2 4 3, .b 0 0 2 4 4, .b 0 0 2 4 8, .b 0 0 2 4 9,
  .b 0 0 2 8 0, .b 0 0 2 8 2, .b 0 0 2 8 3, .b 0 0 2 8 4, .b 0 0 2 8 8, .b 0 0 2 8 9, .b 0 0 2 9 0, .b 0 0 2 9 2,
  .b 0 0 2 9 3, .b 0 0 2 9 4, .b 0 0 2 9 8, .b 0 0 2 9 9, .on 0 0, .on 0 1, .on 0 2, .onv 0 0,
  .onv 0 2, .onv 0 3, .onv 0 4, .a true 0 2 0 0, .a false 0 2 0 0, .a true 0 2 1 0, .a true 0 2 1 1, .a false 0 2 1 0,
  .a false 0 2 1 1, .a true 0 2 2 0, .a true 0 2 2 1, .a true 0 2 2 2, .a true 0 2 2 3, .a false 0 2 2 0, .a false 0 2 2 1, .a false 0 2 2 2,
  .a false 0 2 2 3, .op 0 2 0, .op 0 2 1, .op 0 2 2, .op 0 2 3, .op 0 2 4, .op 0 2 5, .op 0 2 6,
  .a true 0 6 1 1, .a false 0 6 1 1, .a true 0 6 2 1, .a true 0 6 2 3, .a false 0 6 2 1, .a false 0 6 2 3, .op 0 6 1, .op 0 6 3,
  .a false 0 7 0 0, .a true 0 7 1 0, .a true 0 7 1 1, .a false 0 7 1 1, .a true 0 7 2 1, .a false 0 7 2 1, .op 0 7 1, .op 0 7 3,
  .a true 0 8 2 3, .op 0 8 3, .b 1 0 0 1 1, .b 1 0 0 1 2, .b 1 0 0 1 3, .b 1 0 0 1 4, .b 1 0 0 2 1, .b 1 0 0 2 2,
  .b 1 0 0 2 3, .b 1 0 0 2 4, .b 1 0 0 3 1, .b 1 0 0 3 2, .b 1 0 0 3 3, .b 1 0 0 3 4, .b 1 0 0 4 1, .b 1 0 0 4 2,
  .b 1 0 0 4 3, .b 1 0 0 4 4, .b 1 0 1 1 1, .b 1 0 1 1 2, .b 1 0 1 1 3, .b 1 0 1 1 4, .b 1 0 1 1 8, .b 1 0 1 2 1,
  .b 1 0 1 2 2, .b 1 0 1 2 3, .b 1 0 1 2 4, .b 1 0 1 2 8, .b 1 0 1 3 1, .b 1 0 1 3 2, .b 1 0 1 3 3, .b 1 0 1 3 4,
  .b 1 0 1 3 8, .b 1 0 1 4 1, .b 1 0 1 4 2, .b 1 0 1 4 3, .b 1 0 1 4 4, .b 1 0 1 4 8, .b 1 0 1 8 1, .b 1 0 1 8 2,
  .b 1 0 1 8 3, .b 1 0 1 8 4, .b 1 0 1 8 8, .b 1 0 2 1 1, .b 1 0 2 1 2, .b 1 0 2 1 3, .b 1 0 2 1 4, .b 1 0 2 1 8,
  .b 1 0 2 1 9, .b 1 0 2 2 1, .b 1 0 2 2 8, .b 1 0 2 2 9, .b 1 0 2 3 1, .b 1 0 2 3 8, .b 1 0 2 3 9, .b 1 0 2 4 1,
  .b 1 0 2 4 8, .b 1 0 2 4 9, .b 1 0 2 8 1, .b 1 0 2 8 2, .b 1 0 2 8 3, .b 1 0 2 8 4, .b 1 0 2 8 8, .b 1 0 2 8 9,
  .b 1 0 2 9 1, .b 1 0 2 9 2, .b 1 0 2 9 3, .b 1 0 2 9 4, .b 1 0 2 9 8, .b 1 0 2 9 9, .on 1 0, .on 1 1,
  .on 1 2, .onv 1 1, .a true 1 1 0 0, .a false 1 1 0 0, .a true 1 1 1 0, .a true 1 1 1 1, .a false 1 1 1 0, .a false 1 1 1 1,
  .a true 1 1 2 0, .a true 1 1 2 1, .a true 1 1 2 2, .a true 1 1 2 3, .a false 1 1 2 0, .a false 1 1 2 1, .a false 1 1 2 2, .a false 1 1 2 3,
  .op 1 1 0, .op 1 1 1, .op 1 1 3, .op 1 1 5, .a false 1 6 1 1, .a true 1 6 2 1, .a true 1 6 2 3, .a false 1 6 2 1,
  .op 1 6 1, .op 1 6 3, .a false 1 7 1 1, .a false 1 7 2 1, .a false 1 7 2 3, .op 1 7 1, .op 1 7 3, .b 2 0 0 0 0,
  .b 2 0 0 0 3, .b 2 0 0 0 5, .b 2 0 0 3 0, .b 2 0 0 3 3, .b 2 0 0 3 5, .b 2 0 0 5 0, .b 2 0 0 5 3, .b 2 0 0 5 5,
  .b 2 0 1 0 0, .b 2 0 1 0 3, .b 2 0 1 0 5, .b 2 0 1 0 8, .b 2 0 1 3 0, .b 2 0 1 3 3, .b 2 0 1 3 5, .b 2 0 1 3 8,
  .b 2 0 1 5 0, .b 2 0 1 5 3, .b 2 0 1 5 5, .b 2 0 1 5 8, .b 2 0 1 8 0, .b 2 0 1 8 3, .b 2 0 1 8 5, .b 2 0 1 8 8,
  .b 2 0 2 0 3, .b 2 0 2 0 5, .b 2 0 2 0 8, .b 2 0 2 0 9, .b 2 0 2 3 3, .b 2 0 2 3 5, .b 2 0 2 3 8, .b 2 0 2 3 9,
  .b 2 0 2 5 0, .b 2 0 2 5 3, .b 2 0 2 5 5, .b 2 0 2 5 8, .b 2 0 2 5 9, .b 2 0 2 8 0, .b 2 0 2 8 3, .b 2 0 2 8 5,
  .b 2 0 2 8 8, .b 2 0 2 8 9, .b 2 0 2 9 0, .b 2 0 2 9 3, .b 2 0 2 9 5, .b 2 0 2 9 8, .b 2 0 2 9 9, .on 2 0,
  .on 2 1, .on 2 2, .onv 2 5, .a true 2 2 0 0, .a false 2 2 0 0, .a true 2 2 1 0, .a true 2 2 1 1, .a false 2 2 1 0,
  .a false 2 2 1 1, .a true 2 2 2 0, .a true 2 2 2 1, .a true 2 2 2 2, .a true 2 2 2 3, .a false 2 2 2 0, .a false 2 2 2 1, .a false 2 2 2 2,
  .a false 2 2 2 3, .op 2 2 0, .op 2 2 1, .op 2 2 2, .op 2 2 3, .op 2 2 5, .a true 2 3 0 0, .a false 2 3 0 0,
  .a true 2 3 1 0, .a true 2 3 1 1, .a false 2 3 1 0, .a false 2 3 1 1, .a true 2 3 2 0, .a true 2 3 2 1, .a true 2 3 2 3, .a false 2 3 2 0,
  .a false 2 3 2 1, .a false 2 3 2 2, .a false 2 3 2 3, .op 2 3 0, .op 2 3 1, .op 2 3 3, .op 2 3 5, .a true 2 5 0 0,
  .a false 2 5 0 0, .a true 2 5 1 0, .a true 2 5 1 1, .a false 2 5 1 0, .a false 2 5 1 1, .a true 2 5 2 0, .a true 2 5 2 1, .a true 2 5 2 2,
  .a true 2 5 2 3, .a false 2 5 2 0, .a false 2 5 2 1, .a false 2 5 2 2, .a false 2 5 2 3, .op 2 5 0, .op 2 5 1, .op 2 5 2,
  .op 2 5 3, .op 2 5 5, .op 2 5 6, .op 2 5 7, .a true 2 7 2 3, .op 2 7 3, .b 3 0 0 1 1, .b 3 0 0 1 3,
  .b 3 0 0 1 5, .b 3 0 0 3 1, .b 3 0 0 3 3, .b 3 0 0 3 5, .b 3 0 0 5 1, .b 3 0 0 5 3, .b 3 0 0 5 5, .b 3 0 1 1 1,
  .b 3 0 1 1 3, .b 3 0 1 1 5, .b 3 0 1 1 8, .b 3 0 1 3 1, .b 3 0 1 3 3, .b 3 0 1 3 5, .b 3 0 1 3 8, .b 3 0 1 5 1,
  .b 3 0 1 5 3, .b 3 0 1 5 5, .b 3 0 1 5 8, .b 3 0 1 8 1, .b 3 0 1 8 3, .b 3 0 1 8 5, .b 3 0 1 8 8, .b 3 0 2 1 1,
  .b 3 0 2 1 5, .b 3 0 2 1 8, .b 3 0 2 1 9, .b 3 0 2 3 8, .b 3 0 2 3 9, .b 3 0 2 5 1, .b 3 0 2 5 3, .b 3 0 2 5 5,
  .b 3 0 2 5 8, .b 3 0 2 5 9, .b 3 0 2 8 1, .b 3 0 2 8 3, .b 3 0 2 8 5, .b 3 0 2 8 8, .b 3 0 2 8 9, .b 3 0 2 9 1,
  .b 3 0 2 9 3, .b 3 0 2 9 5, .b 3 0 2 9 8, .b 3 0 2 9 9, .on 3 0, .on 3 1, .on 3 2, .a false 3 1 0 0,
  .a true 3 1 1 1, .a false 3 1 1 1, .a true 3 1 2 1, .a true 3 1 2 2, .a true 3 1 2 3, .a false 3 1 2 1, .op 3 1 1, .op 3 1 3,
  .a true 3 3 0 0, .a false 3 3 0 0, .a true 3 3 1 0, .a true 3 3 1 1, .a false 3 3 1 0, .a false 3 3 1 1, .a true 3 3 2 0, .a true 3 3 2 1,
  .a true 3 3 2 2, .a true 3 3 2 3, .a false 3 3 2 0, .a false 3 3 2 1, .a false 3 3 2 2, .a false 3 3 2 3, .op 3 3 0, .op 3 3 1,
  .op 3 3 3, .op 3 3 5, .a true 3 5 0 0, .a false 3 5 0 0, .a true 3 5 1 0, .a true 3 5 1 1, .a false 3 5 1 0, .a false 3 5 1 1,
  .a true 3 5 2 0, .a true 3 5 2 1, .a true 3 5 2 2, .a true 3 5 2 3, .a false 3 5 2 0, .a false 3 5 2 1, .a false 3 5 2 2, .a false 3 5 2 3,
  .op 3 5 0, .op 3 5 1, .op 3 5 2, .op 3 5 3, .op 3 5 4, .op 3 5 5, .a false 3 7 1 1, .a true 3 7 2 1,
  .a false 3 7 2 1, .op 3 7 1, .op 3 7 3, .b 4 0 0 0 4, .b 4 0 0 0 6, .b 4 0 0 4 0, .b 4 0 0 4 4, .b 4 0 0 4 6,
  .b 4 0 0 6 0, .b 4 0 0 6 4, .b 4 0 1 0 0, .b 4 0 1 0 4, .b 4 0 1 0 6, .b 4 0 1 0 8, .b 4 0 1 4 0, .b 4 0 1 4 6,
  .b 4 0 1 4 8, .b 4 0 1 6 0, .b 4 0 1 6 4, .b 4 0 1 6 6, .b 4 0 1 6 8, .b 4 0 1 8 0, .b 4 0 1 8 4, .b 4 0 1 8 6,
  .b 4 0 1 8 8, .b 4 0 2 0 0, .b 4 0 2 0 6, .b 4 0 2 0 8, .b 4 0 2 0 9, .b 4 0 2 4 6, .b 4 0 2 4 9, .b 4 0 2 6 0,
  .b 4 0 2 6 4, .b 4 0 2 6 6, .b 4 0 2 6 8, .b 4 0 2 6 9, .b 4 0 2 8 0, .b 4 0 2 8 4, .b 4 0 2 8 6, .b 4 0 2 8 8,
  .b 4 0 2 8 9, .b 4 0 2 9 0, .b 4 0 2 9 4, .b 4 0 2 9 6, .b 4 0 2 9 8, .b 4 0 2 9 9, .on 4 0, .on 4 1,
  .on 4 2, .onv 4 6, .a true 4 2 0 0, .a false 4 2 0 0, .a true 4 2 1 0, .a true 4 2 1 1, .a false 4 2 1 0, .a false 4 2 1 1,
  .a true 4 2 2 0, .a true 4 2 2 1, .a true 4 2 2 2, .a true 4 2 2 3, .a false 4 2 2 0, .a false 4 2 2 1, .a false 4 2 2 2, .op 4 2 1,
  .op 4 2 2, .op 4 2 3, .a true 4 3 0 0, .a false 4 3 0 0, .a true 4 3 1 0, .a true 4 3 1 1, .a false 4 3 1 0, .a false 4 3 1 1,
  .a true 4 3 2 1, .a true 4 3 2 2, .a true 4 3 2 3, .a false 4 3 2 0, .a false 4 3 2 1, .a false 4 3 2 3, .op 4 3 1, .op 4 3 3,
  .a true 4 4 0 0, .a false 4 4 0 0, .a true 4 4 1 0, .a true 4 4 1 1, .a false 4 4 1 0, .a false 4 4 1 1, .a true 4 4 2 0, .a true 4 4 2 1,
  .a true 4 4 2 2, .a true 4 4 2 3, .a false 4 4 2 0, .a false 4 4 2 1, .a false 4 4 2 2, .a false 4 4 2 3, .op 4 4 0, .op 4 4 1,
  .op 4 4 2, .op 4 4 3, .op 4 4 5, .a true 4 6 2 3, .op 4 6 3, .b 5 0 0 1 1, .b 5 0 0 1 4, .b 5 0 0 1 6,
  .b 5 0 0 4 1, .b 5 0 0 4 4, .b 5 0 0 4 6, .b 5 0 0 6 1, .b 5 0 0 6 4, .b 5 0 0 6 6, .b 5 0 1 1 1, .b 5 0 1 1 4,
  .b 5 0 1 1 6, .b 5 0 1 1 8, .b 5 0 1 4 1, .b 5 0 1 4 4, .b 5 0 1 4 6, .b 5 0 1 4 8, .b 5 0 1 6 1, .b 5 0 1 6 4,
  .b 5 0 1 6 6, .b 5 0 1 6 8, .b 5 0 1 8 1, .b 5 0 1 8 4, .b 5 0 1 8 6, .b 5 0 1 8 8, .b 5 0 2 1 4, .b 5 0 2 1 6,
  .b 5 0 2 1 8, .b 5 0 2 1 9, .b 5 0 2 4 8, .b 5 0 2 4 9, .b 5 0 2 6 1, .b 5 0 2 6 6, .b 5 0 2 6 8, .b 5 0 2 6 9,
  .b 5 0 2 8 1, .b 5 0 2 8 4, .b 5 0 2 8 6, .b 5 0 2 8 8, .b 5 0 2 8 9, .b 5 0 2 9 1, .b 5 0 2 9 4, .b 5 0 2 9 6,
  .b 5 0 2 9 8, .b 5 0 2 9 9, .on 5 0, .on 5 1, .on 5 2, .a true 5 1 1 1, .a false 5 1 1 1, .a true 5 1 2 1,
  .a false 5 1 2 1, .op 5 1 1, .op 5 1 3, .a true 5 3 0 0, .a false 5 3 0 0, .a true 5 3 1 0, .a true 5 3 1 1, .a false 5 3 1 0,
  .a false 5 3 1 1, .a true 5 3 2 0, .a true 5 3 2 1, .a true 5 3 2 2, .a true 5 3 2 3, .a false 5 3 2 0, .a false 5 3 2 1, .a false 5 3 2 2,
  .a false 5 3 2 3, .op 5 3 0, .op 5 3 1, .op 5 3 2, .op 5 3 3, .op 5 3 4, .op 5 3 5, .a true 5 4 0 0,
  .a false 5 4 0 0, .a true 5 4 1 0, .a true 5 4 1 1, .a false 5 4 1 0, .a false 5 4 1 1, .a true 5 4 2 0, .a true 5 4 2 1, .a true 5 4 2 2,
  .a true 5 4 2 3, .a false 5 4 2 0, .a false 5 4 2 1, .a false 5 4 2 2, .a false 5 4 2 3, .op 5 4 0, .op 5 4 1, .op 5 4 2,
  .op 5 4 3, .op 5 4 5, .a false 5 6 1 1, .a true 5 6 2 1, .a false 5 6 2 1, .op 5 6 3, .a false 5 8 2 3, .op 5 8 3,
  .b 6 0 0 2 2, .b 6 0 0 2 7, .b 6 0 0 7 2, .b 6 0 0 7 7, .b 6 0 1 2 2, .b 6 0 1 2 7, .b 6 0 1 2 8, .b 6 0 1 7 2,
  .b 6 0 1 7 7, .b 6 0 1 7 8, .b 6 0 1 8 2, .b 6 0 1 8 7, .b 6 0 1 8 8, .b 6 0 2 2 2, .b 6 0 2 2 7, .b 6 0 2 2 8,
  .b 6 0 2 2 9, .b 6 0 2 7 2, .b 6 0 2 7 7, .b 6 0 2 7 8, .b 6 0 2 7 9, .b 6 0 2 8 2, .b 6 0 2 8 7, .b 6 0 2 8 8,
  .b 6 0 2 8 9, .b 6 0 2 9 2, .b 6 0 2 9 7, .b 6 0 2 9 8, .b 6 0 2 9 9, .on 6 0, .on 6 1, .on 6 2,
  .onv 6 7, .a true 6 1 1 1, .a false 6 1 1 1, .a true 6 1 2 1, .a false 6 1 2 1, .op 6 1 1, .op 6 1 3, .a true 6 2 1 1,
  .a false 6 2 1 1, .a true 6 2 2 1, .a true 6 2 2 3, .a false 6 2 2 1, .a false 6 2 2 3, .op 6 2 1, .op 6 2 3, .a true 6 4 0 0,
  .a false 6 4 0 0, .a true 6 4 1 0, .a true 6 4 1 1, .a false 6 4 1 0, .a false 6 4 1 1, .a true 6 4 2 0, .a true 6 4 2 1, .a true 6 4 2 2,
  .a true 6 4 2 3, .a false 6 4 2 0, .a false 6 4 2 1, .a false 6 4 2 2, .a false 6 4 2 3, .op 6 4 0, .op 6 4 1, .op 6 4 2,
  .op 6 4 3, .op 6 4 4, .a true 6 5 0 0, .a false 6 5 0 0, .a true 6 5 1 0, .a true 6 5 1 1, .a false 6 5 1 0, .a false 6 5 1 1,
  .a true 6 5 2 0, .a true 6 5 2 1, .a false 6 5 2 0, .a false 6 5 2 1, .a false 6 5 2 3, .op 6 5 0, .op 6 5 1, .op 6 5 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s0 : List (List ℕ × List ℕ) := [
  ([137,217,169,218],[39]), ([145,217,177,220],[68]), ([147,219,179,220],[75]), ([202,232,234,236],[79,80,81,82,97]), ([202,192,234,236],[79,80,81,82,98]),
  ([202,232,194,236],[79,80,81,82,99]), ([202,192,194,236],[79,80,81,82,100]), ([202,232,234,196],[79,80,81,82,101]), ([202,192,234,196],[79,80,81,82,102]), ([202,232,194,196],[79,80,81,82,103]),
  ([210,192,266,268],[79,80,81,82,110]), ([210,192,194,268],[79,80,81,82,111]), ([212,192,274,276],[79,80,81,82,118]), ([212,192,194,276],[79,80,81,82,119]), ([214,192,194,284],[79,80,81,82,121]),
  ([137,289,169,290],[162]), ([145,289,177,292],[182]), ([147,291,179,292],[189]), ([296,298,300],[79,193,80,81,82,208]), ([192,298,300],[79,193,80,81,82,209]),
  ([192,194,300],[79,193,80,81,82,210]), ([192,298,196],[79,193,80,81,82,211]), ([210,192,338,340],[193,80,81,82,216]), ([210,192,194,340],[193,80,81,82,217]), ([212,192,346,348],[193,80,81,82,221]),
  ([212,192,194,348],[193,80,81,82,222]), ([137,361,169,362],[247]), ([145,361,177,364],[264]), ([147,363,179,364],[270]), ([376,378,380],[193,79,81,274,289]),
  ([192,378,380],[193,79,81,274,290]), ([376,194,380],[193,79,81,274,291]), ([192,194,380],[193,79,81,274,292]), ([192,378,196],[193,79,81,274,293]), ([384,386,388],[80,79,81,274,307]),
  ([192,386,388],[80,79,81,274,308]), ([192,194,388],[80,79,81,274,309]), ([192,386,196],[80,79,81,274,310]), ([400,402,404],[82,79,81,274,325]), ([192,402,404],[82,79,81,274,326]),
  ([400,194,404],[82,79,81,274,327]), ([192,194,404],[82,79,81,274,328]), ([192,402,196],[82,79,81,274,329]), ([400,194,196],[82,79,81,274,330]), ([192,194,196],[82,79,81,274,331]),
  ([212,192,194,420],[79,81,274,333]), ([137,433,169,434],[358]), ([145,433,177,436],[373]), ([147,435,179,436],[379]), ([192,442,444],[79,193,81,274,390]),
  ([192,194,444],[79,193,81,274,391]), ([456,458,460],[80,193,81,274,406]), ([192,458,460],[80,193,81,274,407]), ([192,194,460],[80,193,81,274,408]), ([192,458,196],[80,193,81,274,409]),
  ([472,474,476],[82,193,81,274,424]), ([192,474,476],[82,193,81,274,425]), ([472,194,476],[82,193,81,274,426]), ([192,194,476],[82,193,81,274,427]), ([472,474,196],[82,193,81,274,428]),
  ([192,474,196],[82,193,81,274,429]), ([212,192,490,492],[193,81,274,433]), ([212,192,194,492],[193,81,274,434]), ([137,505,169,506],[456]), ([145,505,177,508],[471]),
  ([147,507,179,508],[477]), ([192,522,524],[193,79,82,481,495]), ([520,194,524],[193,79,82,481,496]), ([192,194,524],[193,79,82,481,497]), ([192,530,532],[80,79,82,481,510]),
  ([192,194,532],[80,79,82,481,511]), ([536,538,540],[81,79,82,481,526]), ([192,538,540],[81,79,82,481,527]), ([536,194,540],[81,79,82,481,528]), ([192,194,540],[81,79,82,481,529]),
  ([192,538,196],[81,79,82,481,530]), ([192,194,556],[274,79,82,481,532]), ([137,577,169,578],[557]), ([145,577,177,580],[571]), ([147,579,179,580],[577]),
  ([192,586,588],[79,193,82,481,585]), ([192,194,588],[79,193,82,481,586]), ([600,602,604],[80,193,82,481,601]), ([192,602,604],[80,193,82,481,602]), ([600,194,604],[80,193,82,481,603]),
  ([192,194,604],[80,193,82,481,604]), ([600,602,196],[80,193,82,481,605]), ([192,602,196],[80,193,82,481,606]), ([608,610,612],[81,193,82,481,621]), ([192,610,612],[81,193,82,481,622]),
  ([608,194,612],[81,193,82,481,623]), ([192,194,612],[81,193,82,481,624]), ([192,610,196],[81,193,82,481,625]), ([192,194,628],[274,193,82,481,629]), ([214,192,194,644],[193,82,481,631]),
  ([137,649,169,650],[644]), ([145,649,177,652],[655]), ([147,651,179,652],[660]), ([192,658,660],[79,80,664,669]), ([192,194,660],[79,80,664,670]),
  ([192,666,668],[193,80,664,677]), ([192,194,668],[193,80,664,678]), ([680,682,684],[81,80,664,693]), ([192,682,684],[81,80,664,694]), ([680,194,684],[81,80,664,695]),
  ([192,194,684],[81,80,664,696]), ([680,682,196],[81,80,664,697]), ([688,690,692],[82,80,664,709]), ([192,690,692],[82,80,664,710]), ([192,194,692],[82,80,664,711]),
  ([19,92,603,600,84,290],[138,141,591]), ([19,603,600,84,195],[579,191,544,822]), ([288,69,14,681],[131,127,679]), ([7,377,360,216,288],[7,130,132,228,276]), ([288,78,14,681],[824,680,128,132,679]),
  ([83,18,136,603,195],[579,191,143,153,550,590]), ([65,8,6,401,360,216],[0,229,311]), ([3,576,601,288],[122,123,125,535,588]), ([8,74,70,4,2,6,401,385,360,216,233],[828,83,1,295]), ([11,377,360,432],[230,231,340,229,276]),
  ([73,576,601,288],[829,129,137,540,587]), ([648,72,15,689],[634,635,699]), ([4,576,601,14,288,681,689],[832,824,679,698,130,538,588]), ([83,603,289,18,195],[191,158,827]), ([7,473,216,432],[9,10,337,339,411]),
  ([85,299,289,18,290,218],[16,21,26,31,159,197]), ([85,24,235,232,20,18,218],[16,26,85]), ([23,84,235,232,195],[191,77,25,27,28,148,87]), ([109,589,586,505,197],[580,480,458,461,465,559,470,583]), ([35,458,456,197],[763,382,192,163,164,165,360,402]),
  ([45,520,525,522,108,197],[580,480,463,464,564,492]), ([37,108,274,217,220],[481,76,724,46,47,48,49,50,117]), ([39,389,386,384,197],[273,78,52,53,54,253,303]), ([41,605,602,600,197],[480,192,78,59,61,175,461,597]), ([87,22,235,24,20,218,18,217],[17,37,86]),
  ([39,234,217,197],[193,76,716,192,78,52,53,54,55,56,172,94]), ([177,44,38,274,217,220],[481,76,724,44,50,62,713,116]), ([102,98,100,176,44,490,458,234,217,197],[193,481,847,76,773,764,716,382,273,78,403,258,360,431,64,67,94]), ([103,44,602,217,197],[76,795,192,78,48,60,165,66,594]), ([648,689,681,601,576,288],[832,833,826,834,633]),
  ([651,649,144,36,177,38,192,652],[651,662,659,817,688]), ([658,32,144,36,46,192],[810,667]), ([7,72,233,288,360],[131,130,132,226,84]), ([682,38,144,36,46,192],[815,686]), ([538,536,96,108,104,102,192],[784,522]),
  ([67,601,2,576,288],[126,134,539,587]), ([196,81,22,136,16,24,192],[754,756,314,272,240]), ([95,683,650,22,136],[640,637,682]), ([38,169,649,652,177,22,136,192],[808,647,651,855,852,641,638,682]), ([1,216,233,66,72],[0,1,2,84])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s1 : List (List ℕ × List ℕ) := [
  ([69,0,216,233,288,2,6],[12,127,83]), ([216,233,576,601,288,2,6],[857,832,861,862,588,538,83,128,4,84]), ([610,98,108,608,102,104,192],[801,617]), ([19,92,290,608,611],[140,141,138,611]), ([217,177,234,402,34],[193,76,754,716,78,847,50,44,62,713,90]),
  ([3,401,377,473,432,360,216],[836,334,335,336,411,276,14,828]), ([43,192,216,177,474,378,402,98,102,104],[754,382,273,768,742,751,256,258,259,368,420,285,321,836,831,867,410,275,13,14,11,225,312]), ([400,106,402,96,102,104],[321,750]), ([232,96,98,234,34,102,104],[193,719,715,78,93,41,47,53,59,89]), ([378,376,96,102,106,98],[285,741]),
  ([27,195,379,376],[381,272,240,241,242,351,279]), ([17,539,536,195],[479,77,15,17,18,444,516]), ([19,475,289,195],[381,191,140,141,138,345,142,415]), ([23,195,379,376],[272,191,77,25,27,148,238,279]), ([602,44,36,600,40,34],[794,593]),
  ([195,19,603,600],[191,823,139]), ([681,70,68,648,6,4],[680,679,635]), ([47,102,682,680],[818,663,814,649,650,689]), ([37,102,682,680],[818,663,78,814,47,646,689]), ([384,386,39,197],[844,746]),
  ([179,81,384,387,197,39],[273,78,57,255,20,25,15,240,296]), ([400,178,194,106,104,102,96],[752,323]), ([232,178,194,98,100,104,102,96],[193,717,95]), ([2,4,6,0,288,216,233],[862,83,13,14,11,134,84]), ([472,194,178,106,98,104,102],[769,422]),
  ([376,194,178,106,98,102,96],[743,287]), ([194,388,178,106,98,100,104,102,96],[883,884,748,76,190,271,380,886,887,836,831,867,275,410,3,861,134]), ([81,384,387,197,39],[273,253,192,172,78,53,55,54,52,882,305,888,77,272,20,25,15,240,296]), ([17,195,80,384,387],[272,77,16,17,234,298]), ([289,85,195,197,39],[191,139,77,192,172,78,53,55,54,52,190,173,837,731,205]),
  ([600,36,605,602,98,100,104,197],[580,480,597,845,465,559,876]), ([232,34,22,16,24,20,18,98,104,102,96],[85,870]), ([288,233,67,216,0],[122,130,126,885]), ([197,289,85,96,18,104,98,102,39],[190,78,192,273,53,253,173,891,744,732,288,205,57,174,837]), ([219,220,96,104,39,98,102,232],[53,77,57,884]),
  ([219,96,104,39,98,102,232],[193,77,896,721,78]), ([25,196,84,218,232],[193,721,191,719,30,32,33,153,87]), ([21,196,84,218,232],[193,721,191,719,22,146,20,143,87]), ([192,288,26,83,18,67,20,24,578,22,196],[122,550,766,799,395,589,554,857]), ([600,28,18,20,24,196],[589,798]),
  ([288,67,26,83,18,20,24,578,22,196],[550,901,122,900,857,578]), ([289,83,18,195,196],[190,835,799]), ([11,72,360,401],[229,230,231,312]), ([9,72,576,216,537,288],[538,136,11,513]), ([192,83,17,18,20,24,22,195,196,84],[903,579,550,901,381,351,272,234,77,15,18,17,749,754,766,772,787,299,315,395,412,873,19,235,355,554,836,832,829,904,905,410]),
  ([472,26,18,24,22,196],[412,771]), ([9,576,66,288,601],[832,538,135,588]), ([11,473,72,360,66],[230,231,411]), ([18,196,84,232],[193,721,77,899,898,579,381,719,839,85,17,18,15,87,351,550,901,903,902,906,76,271,380,578,832,829,907,908,909,836,410]), ([472,90,82,88,86,196],[414,771]),
  ([193,3,473],[190,380,122,124,125,336,411]), ([3,81,19,24,22,195,196,84],[191,140,141,138,381,345,911,77,15,579,544,912,766,772,799,858,397,874,591,789,829]), ([600,19,195,196,84],[823,798]), ([577,90,82,88,86,19,578,196],[578,545,772,415]), ([289,19,195,196],[190,874,772]),
  ([361,16,81,24,362,22,196],[271,244,858]), ([196,84,232],[193,719,721,839,77,191,272,381,579,898,910,140,141,138,345,87,15,911,913,914,915,916,857,832,908,917,909,410,132,228,411]), ([7,288,360,72,473,66],[132,228,411]), ([33,102,402,400,197],[273,78,40,43,249,869]), ([41,349,346,577,197],[580,480,192,78,59,60,61,175,461,562,219]),
  ([105,40,613,610,577,197],[580,480,192,78,166,55,464,569,614]), ([103,40,405,402,400,197],[273,78,42,54,257,317]), ([105,602,600,197],[794,845,480,192,78,166,49,464,593]), ([107,32,40,405,402,400,364],[253,258,317]), ([97,400,40,405,402,197],[923,920,273,78,52,256,317]),
  ([105,40,602,289,197],[190,795,480,192,78,166,181,49,464,594]), ([400,104,40,405,402,197],[273,923,926,920,869,925]), ([3,432,72,473,66],[335,336,411]), ([432,8,360,72,473,10,66],[929,410,338,228,411]), ([107,40,405,402,433,197],[382,273,249,253,258,372,318]),
  ([177,40,433,338,289,197],[274,190,734,382,192,170,363,167,728,368,213]), ([99,40,602,289,197],[190,795,580,192,163,169,564,178,594]), ([41,602,289,197],[190,795,480,192,78,59,61,175,176,461,598]), ([103,40,338,289,197],[274,190,734,273,192,78,48,54,165,257,180,213]), ([683,136,168,22,86,650,84],[859,684]),
  ([43,176,405,402,104,364],[256,257,258,322]), ([35,98,176,605,602,104,197],[580,192,164,559,598]), ([39,176,269,266,104,197],[273,78,52,54,53,253,108]), ([37,176,685,682,197],[663,78,47,48,646,690]), ([35,176,605,602,104,197],[192,163,938]),
  ([681,648,70,68,6],[680,878,633]), ([37,680,682,220],[48,880]), ([38,680,36,144,685,389,682,386,197],[273,78,685,879,42,257,301]), ([577,36,144,177,605,602,40,580],[566,560,594]), ([232,100,102,96,39,19,194,80,104,292],[193,172,717,884,93,174,141,138,140,139,87]),
  ([193,576,601,288,233],[832,829,76,271,863,854]), ([13,521,504,66,576,72],[541,440,483]), ([521,504,576,72,288,601],[829,857,908,948,587,482,127,436,588]), ([39,104,234,232,34,197],[192,78,52,54,172,870]), ([104,234,232,237,109,40,197],[480,458,580,559,192,78,950,89,46,48,169,870]),
  ([236,234,232],[193,715]), ([236,234,192],[193,716]), ([236,232,194],[193,717]), ([236,194,192],[193,718]), ([196,234,232],[193,719]),
  ([234,192,196],[193,720]), ([196,194,232],[193,721]), ([268,266,192],[274,722]), ([268,194,192],[274,723]), ([276,194,192],[481,725]),
  ([284,194,192],[664,726]), ([340,194,192],[274,735]), ([348,346,192],[481,736]), ([348,194,192],[481,737]), ([420,194,192],[481,757]),
  ([492,490,192],[481,773]), ([492,194,192],[481,774]), ([644,194,192],[664,806]), ([234,232,38,36,40,32,34],[952,89]), ([147,87,235,232,105,197],[192,78,73,187,17,22,27,32,140,85]),
  ([85,195,235,232],[191,77,16,26,21,31,139,85]), ([87,195,235,232],[972,839,191,77,17,22,32,140,85]), ([89,195,235,232],[972,839,191,77,141,23,18,33,85]), ([531,216,65,506,218,17,84],[0,4,11,444,15,18,502,503,498,445,440]), ([536,146,44,38,32,40,92,80,88,86],[516,520,783]),
  ([600,44,36,40,34,28,20,24,18],[876,589]), ([603,3,601,195,83,18],[579,835,827,829,554]), ([577,602,146,44,36,40,34,105,580],[578,569,795,596]), ([649,102,685,682,100,145,652],[654,808,690]), ([691,24,88,688,20,650,84],[702,700,640]),
  ([683,680,86,20,650,22,84],[681,683,640]), ([473,8,432,360,66,72],[909,930]), ([232,32,36,38,34,40,80,84,82,88,86],[970,87]), ([71,0,288,233,216,4],[124,132,885]), ([680,684,650,22,84,86],[814,683,982,637]),
  ([169,683,649,22,650],[638,807,641,682]), ([683,680,22,650,84,86],[683,982,637]), ([234,192,34,32,40,144,36,38],[953,90]), ([400,402,103,197,40],[923,750]), ([400,26,16,24,103,197,22],[78,60,313,990]),
  ([105,147,82,88,84,19,600,197],[580,924,574,591,544]), ([579,178,147,605,600,104,100,580],[573,575,599]), ([602,34,40,605,600,104,100,36,197],[580,892,564,876]), ([99,579,34,40,600,36,580],[579,796,564,573,595]), ([147,579,600,104,100,580],[579,796,791,993]),
  ([579,34,40,600,104,100,36,197],[580,480,579,796,995,996,595,465,567,599]), ([71,288,216,233],[128,2,985]), ([7,360,288,233],[133,854]), ([69,6,288,216,233],[1,123,862]), ([5,66,68,288,216,233],[998,129,4,84]),
  ([6,70,648,681],[942,632,634,679]), ([472,90,86,477,106,102,88,82,98,104],[420,414]), ([400,24,22,16,362,33,88,197],[78,42,920,313,240,241,242,315]), ([608,108,192,98,104,86,102,88,82,92],[864,611]), ([3,576,177,435,609,436,292,477],[535,533,534,608,124,335,173,728,167,176,378,368,419]),
  ([107,34,144,146,32,364,381],[253,258,284]), ([361,32,34,144,146,177,364,381],[259,254,284]), ([97,34,144,146,364,220,461],[46,52,256,401]), ([376,16,26,22,18,96,106,98,102],[871,277]), ([83,290,434,459,456],[148,138,143,351,394])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s2 : List (List ℕ × List ℕ) := [
  ([87,290,434,459,456],[140,145,150,352,394]), ([234,98,232,104,100,96,102],[952,93]), ([27,35,33,197,376,102],[78,40,273,249,192,163,871,382,872,887,362,251,351,352,353,240,279]), ([456,84,90,82,86,197,35],[841,396]), ([473,10,8,6,432,576],[410,533,534,929]),
  ([472,82,104,88,106,102,90,86,98],[1003,414,767]), ([600,92,290,108,104,100,98,19],[139,822,794,597]), ([11,72,66,432,473],[341,342,411]), ([361,28,16,20,24,81,362,197,96,33],[480,458,78,43,41,273,271,250,244,501,781,508]), ([433,88,82,434,86,106,104,436,98,19,35,102],[345,380,361,346,415,768,421]),
  ([8,10,72,432,360,473],[983,334,337,410]), ([289,90,88,82,290,86,106,104,292,98,19,35,102],[190,167,142,415,768,421]), ([577,90,578,86,106,104,580,98,19,35,102],[543,542,578,545,560,415,768,421]), ([9,68,288,216,233],[998,137,134,11,84]), ([66,64,6,288,216,233],[1000,1025,998,1001,84,125,3,83]),
  ([194,196],[756,958,755,76,190,271,999,998,1000,1025,828,1026,894,3,225,312]), ([196,22,19],[1027,77,191,272,381,579,916,140,139,141,138,345,918,914,911,915,947,832,829,749,766,857,397,908,346,983,1019,235,243,738,1016,297,836,24]), ([195,98,108,106,104,100,580,436,292,19,35,102],[191,381,579,140,141,138,345,544,1021,1017,1023,1024,1018,832,829,857,908,1019,1016,132,339,411]), ([432,473,2,72,288,66,8],[1019,410,132,339,411]), ([433,290,86,194,98,106,104,100,436,19,96,35,102],[138,141,380,361,1021,955,362,96]),
  ([290,86,2,72,288,66,8,194,98,106,104,100,436,19,96,35,102],[141,138,1031,1030,1017,886,345,362]), ([178,2,72,288,66,8,194,98,106,104,100,436,96,35,102],[886,888,1030,306,361]), ([2,72,288,66,8,194,98,106,104,100,436,292,19,96,35,102],[1033,362,168,344,1032]), ([290,3,72,66,194,98,106,104,100,436,19,96,35,102],[140,141,138,1031,929,1017,886,345,362]), ([72,288,102,66,8,194,98,106,104,100,436,292,19,96,35],[1034,1035,168,886,888,929,306,361]),
  ([178,6,4,2,73,8,194,98,197,96,33,102],[273,249,78,43,41,888,884,306,83,44,3]), ([288,66,8,98,197,19,96,35,33,102],[192,382,580,78,41,43,273,249,480,458,1029,1036,125,129,133,1037,362,168,561,345,344,544,1024,1018,832]), ([289,194,98,106,104,100,436,292,19,96,35,102],[190,167,955,96,362,168,345,344,343,141,1023]), ([290,6,2,67,8,194,98,106,104,100,436,19,96,35,102],[140,141,138,1031,340,410,1017,886,345,362]), ([8,98,197,19,96,35,33,102],[192,382,78,41,43,273,249,580,480,458,1029,1039,1038,122,130,126,1040,168,883,886,888,1037,410,306,904,250]),
  ([178,9,288,194,98,197,96,33,102],[135,273,249,78,43,41,888,884,306,1025,44]), ([98,197,19,96,35,33,102],[480,458,273,249,78,43,41,580,382,192,1029,1039,1041,134,1042,362,168,561,345,344,544,1024,1018,908]), ([197,19,96,35,33,102],[192,1043,163]), ([19,96,102,35,33],[1044,1027,1028,77,191,272,381,579,916,27,28,25,26,148,238,911,918,914,915,947,832,829,857,957,908,88,1030,346]), ([433,23,196],[1027,272,238,191,148,77,28,27,381,380,350,772,415]),
  ([217,23,196],[1027,272,238,191,148,77,28,27,76,29,772,415]), ([66,288,8,216,432,233,473],[836,1026,0,4,83,125,929]), ([288,8,216,432,233,473],[836,1048,122,340,410]), ([289,23,196],[1027,272,238,191,148,77,28,27,190,152,772,415]), ([23,196],[1027,272,191,77,27,28,26,148,238,911,918,1046,1047,836,1050,1000,1049,1025]),
  ([232,196],[1027,918,956,972]), ([9,216,90,82,86,196,18],[1052,1051,1027,579,191,77,14,13,12,11,1025,84,190,536,733,766,804,837,397,157,727,553,610]), ([289,216,473,90,82,86,196,18],[1053,1051,1027,579,381,272,191,77,190,957,733,745,766,772,799,837,397,157,727,147,86,413,590,235,872,354,553,831,836,1016]), ([216,90,88,82,86,196,18],[911,1052,1051,1027,579,479,381,272,191,1053,1054,1049,380,745,766,772,799,415,758,354,395,278,413,144,444,235,549,591,999,829,863]), ([90,88,82,86,196,18],[1051,1027,77,1055,76,733,772,415,24,19,34,712,197]),
  ([217,88,82,86,196,18],[1027,272,1056,234,381,353,1051,77,76,957,745,278,36,712,35,88]), ([93,360,432,137,377,403,216,16,26,196,18],[831,1052,1051,1027,579,548,556,907,313,836,867,1016,275,14,536,861]), ([192,88,82,86,196,18],[1057,1027,272,1056,234,381,353,1052,1051,662,191,745,754,804,277,278,357,246,1058,612,727,807,998,999,1000,1002,1025,818,1049,988,907,154]), ([88,82,86,196,18],[1052,1051,1027,662,381,191,1056,353,1057,1059,190,271,380,661,998,999,1000,1002,1025,818,1049,988,907,154]), ([193,601,233],[190,578,947]),
  ([216,576,288,297,601,233],[829,857,832,998,863,131,7,195]), ([89,196,18],[1052,1051,1027,579,191,77,547,551,18,146,901,1061,957,733,86,196,161,555,1062,38]), ([83,196,18],[1052,1051,1027,579,381,191,153,143,903,351,550,901,902,907,1061,766,799,395,978,355,554,832,908,1030]), ([235,288,196,18],[1027,191,1063,1064,1060,155,1051,381,352,907,77,17,145,1052,272,846,86,245,356,999,1049,1000,1025]), ([288,196,18],[1027,191,1063,1064,1060,155,1051,381,352,907,1052,1065,957,76,271,380,999,1049,1000,1025]),
  ([196,18],[1027,191,381,1051,1063,1064,1060,145,352,1066,190,160,766,395]), ([458,176,192,106,98,100,102],[764,403]), ([400,88,80,90,86,197,33,102],[920,315]), ([474,176,192,106,98,104,102],[768,421]), ([75,432,360,377],[831,228,225,336,275]),
  ([70,72,432,360,401,473,377],[1071,831,411,312,334,337,223,275]), ([71,432,360,377],[831,338,335,224,275]), ([298,176,192,98,104,100,96,102],[731,205]), ([179,17,27,299,289,18,35,33,102],[1067,1014,78,41,192,163,273,249,190,167,1068,43,480,382,362,168,45,251,460,352,353,351,837,15,18,397,1017,1069,243,354,445,19,831,1073,836,867,1072,410,438]), ([24,136,22,20,289,96,35,33,102],[1045,1067,78,41,192,163,273,249,190,167,1068,395,1014,43,1074,480,458,197,1075,288,600,324,744,795,751,77,191,272,381,579,835,590,17,837,15,18,242,397,315,1017,243,354,19,553,831,1073,836,1016,1072,14]),
  ([378,176,192,106,98,96,102],[742,286]), ([579,176,192,106,98,580,96,35,102],[579,561,744,288]), ([610,176,192,108,98,104,102],[801,618]), ([363,176,192,98,364,96,33,102],[249,272,251,744,288]), ([291,289,106,292,96,35,102],[167,190,163,191,168,744,288]),
  ([169,22,20,289,96,35,33,102],[1045,1067,192,273,249,1081,727,157,1076]), ([25,168,290,611,578],[547,546,548,155,612]), ([179,137,168,22,289,96,35,33,102],[1045,1067,580,192,163,273,249,190,167,1078,78,43,480,458,1079,1081,1083,161,1080,1070,158,160,415,234,1004,612,556,246,41,1074,382,362,45,460,837,199,353,357,455,35,412,1010,1073,831,836,1072,1016,438]), ([22,20,289,96,35,33,102],[1045,1067,192,273,249,1081,163,190,167,1080,78,43,480,458,1079,580,1078,41,1074,1070,1068,1082,1083,1076,160,158,161,415,234,246,1004,1084,159,199,242,1010,288,394,412,744,77,381,35,357,836,867,1073,831,392,1072,6]), ([23,290,362,459,289],[148,150,149,238,152,397]),
  ([289,96,35,33,102],[1045,1067,273,249,192,163,78,43,41,190,167,1068,1074,1080,1081,1086,1085,146,144,143,145,147,199,20,77,45,744,288]), ([192,290,176,21,168,106,98,220,96,33,102],[145,143,144,146,43,41,1074,199,20,77,45,744,288]), ([602,36,600,98,104,100,197],[794,892]), ([474,472,106,98,104,102],[767,420]), ([363,472,98,104,364,33,102],[249,272,251,886]),
  ([472,93,86,82,88,22,18,35,33,102],[1067,273,249,192,163,78,43,580,1017,1090,1091,242,412,548,579,561,886]), ([233,473,193,288],[380,76,836,1049,1000,1025]), ([232,290,21,98,220,96,33,102],[145,143,144,146,43,41,1013,87,20,77,45,884]), ([290,176,22,21,168,96,35,33,102],[1087,1045,1067,480,458,273,249,192,163,78,43,41,146,144,143,145,1088,578,1094,947,1093,1092,592,794,597]), ([176,22,21,168,96,35,33,102],[1045,1067,273,249,192,163,78,43,41,1095,191,168,888,306]),
  ([291,177,96,35,33,102],[1045,1067,382,361,78,44,1087,273,249,192,163,43,41,191,168,1042,886,884,1049]), ([385,10,74,68,6,70,216],[295,0,4,294]), ([601,6,233,576,216,288],[829,863]), ([22,21,168,96,35,33,102],[1087,1045,1067,480,458,192,163,78,43,41,580,382,273,1096,250,44,560,361,1097,146,144,143,145,1094,999,1000,1025,1049,1092,592,1099,794,597]), ([600,602,108,98,104,100],[794,597]),
  ([472,86,82,88,23,98,104,364,33,102],[249,1091,1017,238]), ([290,233,21,168,96,35,33,102],[1100,1087,1045,1067,273,249,192,163,78,43,382,146,143,145,1102,1093,1088,44,361,836,1049,1000,1025]), ([290,21,168,96,35,33,102],[1045,1067,192,163,78,1094,1103]), ([291,96,35,33,102],[1045,1067,273,249,192,163,78,43,41,191,168,1097,888,306]), ([216,576,601,233,288],[829,857,832,998,1099,131,7,84]),
  ([23,86,82,472,290,98,104,364,33,102],[151,1102]), ([22,472,217,24,235,379,475,195,20,168,18],[381,272,77,412,846,242,240,351,280]), ([472,217,24,235,379,475,195,20,168,290,98,18,33,102],[1067,78,43,273,1108,148,150,151,1102]), ([23,299,218,168,290],[148,150,151,149,25,199]), ([88,82,86,433,24,611,475,603,195,20,168,18],[479,381,612,415,451,357,590]),
  ([89,217,24,603,195,20,18],[579,77,551,38,590]), ([576,22,235,611,379,475,603,601,233,195,20,168,290,288,98,18,33,102],[579,1083,381,77,829,832,857,908,1106,1109,1030,846,1112,1111,827,355]), ([83,577,603,195,18],[579,827,554]), ([137,577,22,387,611,603,233,195,20,168,288,106,98,18,96,102],[1114,579,381,272,77,555,556,592,612,16,36,241,245,356,1010,998,296,999,1071,831,1000,1098]), ([601,233,178,176,20,168,290,288,98,18,96,33,102],[1067,78,43,41,273,249,306,888,579,479,272,77,96,480,458,600,1061,795,1068,1070,1074,1077,1079,953,747,1083,1110,1113,1114,1115,395,197,241,18,444,612]),
  ([192,82,603,600,195,176,20,168,290,108,98,104,18,96,102],[579,479,1079,1083,589,451,449,450,487,493,778]), ([27,88,475,82,362,168],[241,242,415]), ([23,88,472,82,290,98,104,364,33,102],[150,1102]), ([88,472,82,603,195,168,290,98,18,33,102],[1067,78,43,273,249,1090,579,272,1118,1119,412,548,154,592]), ([89,603,600,578,20,18],[547,551,589]),
  ([82,603,600,233,195,176,20,168,290,288,98,18,96,33,102],[579,1121,1067,480,458,78,43,1117,1120,1093]), ([233,178,176,20,168,290,288,98,18,96,33,102],[1067,78,43,41,273,249,306,888,579,480,458,600,1116,794,1122,153,550,589]), ([472,26,24,22,106,98,104,18,102],[1090,412]), ([72,473,576,432,360,216,537,401,288],[905,904,1022]), ([83,22,84,88,86,235,232,506,434,362,540,388,20,168,290,288,98,18,33,102],[1067,273,249,78,43,153,351,85,232,234,444,299,1069,517,747,783,76,271,380,478,578,1124,836,1125,137,435,441,512]),
  ([178,176,20,168,290,288,98,18,96,33,102],[1067,480,458,273,249,78,43,41,306,525,888,77,272,381,479,1123,1013,973,974,972,839,1126,87,15,30,85]), ([232,16,22,24,20,98,104,100,18,96,102],[1013,85]), ([81,86,88,22,24,506,362,218,434,176,20,168,288,98,18,96,33,102],[1067,273,249,78,43,41,15,240,449,1020,1124,1128,999,1093,1068,1070,395,35,1000,1025,1049,355,357,415]), ([473,82,401,16,233,80,86,88,22,24,362,218,434,176,168,288,106,98,104,100,18,96,102],[1093,1070,1074,1077,1118,413,415,199,277,357,246,36,1073,1049,1072,14]), ([82,401,102,16,233,80,86,88,22,24,362,218,434,176,168,288,106,98,104,100,18,96],[1130,1090,1124,1118]),
  ([360,432,576,377,473,401,233,288],[999,831,1073,1016,1072,537]), ([16,233,80,86,88,22,24,578,362,218,434,176,20,168,288,98,18,96,33,102],[1067,273,249,78,43,41,1004,1131,351,1124,1010,1093,1068,395,554,355,1132,246,316,322,751]), ([233,86,88,22,24,578,506,362,218,434,176,20,168,288,98,18,96,33,102],[1129,1067,480,458,273,249,78,43,41,1133,234,444,16,316,322,751,578,947,1093,1101,591,1124,351]), ([86,88,22,24,578,434,176,20,168,290,288,98,18,96,33,102],[1067,480,1127,460,273,251,78,45,458,249,43,41,1129,1134,1013,838,1128,87,234,444,299,517,304,523,1126]), ([88,22,24,578,434,176,20,168,290,288,98,18,96,33,102],[1067,273,1127,251,78,45,249,43,41,1135,241,233,1124,1010,1004,1128,1093,1068,395,245,356,37,1073,1049,1072,137]),
  ([600,28,24,20,108,98,104,100,18],[1101,589]), ([22,24,578,434,176,20,168,290,288,98,18,96,33,102],[1067,78,1127,45,480,458,43,41,1136,551,18,1128,1137,1061,1074,196,197,555,38,1062]), ([23,218,176,168,290,288,98,104,100,364,96,33,102],[148,150,151,149,25,1102,1110,88,1074,1013,1093]), ([176,168,96,35,33,102],[1105,1104,1087,1045,1067,480,458,192,163,78,43,41,580,382,273,1127,362,45,561,1139,1138,547,546,548,155,154,1083,30,88,592,1079,1013,1101,578,947]), ([233,25,168,96,35,33,102],[1105,154,156,153,155,1045,1067,382,1140,361,580,560,78,44,273,250,1087,480,458,192,163,43,41,999,1106,1000,1101,1025,592,1049,1119,1092]),
  ([25,168,96,35,33,102],[1105,1045,1067,192,163,78,43,41,155,153,156,154,1141,1013,87,30,77,45,884]), ([219,232,98,220,96,33,102],[43,41,77,45,884]), ([81,218,232,24,20,98,104,100,18,96,102],[25,15,1128]), ([195,22,83,24,432,576,360,20,288,108,106,98,104,100,18,102],[381,579,351,550,1124,1137,829,832,857,908,983]), ([83,232,24,432,576,360,20,290,288,108,106,104,100,18,96,35,102],[1067,192,163,580,382,148,1145,884,362,561,351,550,1124,1137,829,832,857,908,983]),
  ([87,218,232,24,20,290,98,104,100,18,96,102],[150,17,1128]), ([232,168,96,35,33,102],[1142,1045,1067,382,1140,361,580,560,273,250,1105,1104,1087,480,458,249,192,163,78,43,41,1013,1143,1144,838,1146,1147,88,151,18,1128]), ([579,472,106,98,104,580,35,102],[579,561,886]), ([168,96,35,33,102],[1105,1087,1045,1067,480,458,273,249,192,163,78,43,41,580,382,1104,1140,250,44,560,361,1142,1148,999,1106,1000,1137,1025,1049,1090,1091,1149,550,551,1119,1118,1124]), ([24,578,472,600,20,88,290,98,18,33,102],[1067,273,78,43,1091,480,458,249,41,1137,550,1119,1124,241,242,1017]),
  ([472,600,20,88,96,35,33,102],[1045,1067,78,41,43,192,163,480,458,1101,1105,273,249,580,1149,1151,153,154,548,591]), ([25,578,603,600,88,290],[153,154,548,591]), ([362,377,27,576,473,432,88,233,169,288,197,33,102],[241,242,240,243,1069,1132]), ([363,600,108,98,104,100,364,33],[272,251,796,599]), ([27,576,362,473,432,88,233,96,35,33,102],[1150,1087,1045,1067,1014,1154]),
  ([361,26,22,362,192,20,169,98,18,33,102],[1067,273,249,78,41,250,738,1068,395]), ([377,6,360,576,473,432,288],[1073,1071,831,1016,537,134,411]), ([578,600,432,20,88,233,96,35,33,102],[1045,1067,273,78,41,43,192,163,480,458,1155,1087,1152,1093,1101,1150,1105,249,1153,1137,553,550,552,591,149,1156,1157,999,1158,871,1010,233,232,234,279]), ([600,432,20,88,233,96,35,33,102],[1045,1067,480,458,192,163,78,43,41,580,1159,579,561,796,599]), ([579,192,432,233,96,35,33,102],[1087,1045,1067,273,249,192,163,78,43,580,579,561,1078,1149,887,883,250,560,1132])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s3 : List (List ℕ × List ℕ) := [
  ([194,178,192,432,233,288,98,197,96,33,102],[273,249,78,43,41,886,748,1042,306,1049,44]), ([177,473,432,233,288,364,220,33],[250,44,999,1049,1000,1025]), ([217,299,218,20,169,18],[29,712,19,34,197]), ([177,601,233,288,580,220,35,33],[44,560,1106]), ([602,176,192,108,98,104,100],[598,795]),
  ([576,601,20,233,96,35,33,102],[1045,1067,78,41,43,192,163,1061,580,1087,1165,1074,1150,273,249,382,1106,829,832,1164,857,77,45,908,1033]), ([432,20,88,233,96,35,33,102],[1150,1087,1045,1067,480,458,192,163,78,43,41,580,1160,1061,1161,1165,1166,1167,789,553,590,549]), ([577,603,578,20,169,18],[789,553,549,590]), ([435,600,108,98,104,100,436,35],[381,362,796,599]), ([20,88,233,96,35,33,102],[1150,1105,1045,1067,480,458,273,249,192,163,78,43,41,580,382,1168,380,361,1068,1078,1166,1169,1167,1153,1137,550,552,591,149,1170,758,354,395]),
  ([433,434,603,600,88,169,290,106,104,18,96,35,102],[1067,192,163,580,382,380,361,350,758,354,1070,1078,413,1153]), ([23,379,576,432,362,86,82,88,233,169,288,98,197,33,102],[78,43,273,236,238,1102,239,1069,279,1132]), ([192,176,578,26,576,600,88,233,96,35,33,102],[1105,1171,143,1045,1067,78,41,43,192,163,480,458,1101,144,591,552,1153,273,249,1150,382,1170,1172,1155,145,1087,1077,1079,1173,1092,610,738,999,1158,1010,232,234,279]), ([472,93,86,82,88,96,35,33,102],[1105,1045,1067,192,163,78,43,273,1119,1092]), ([576,600,88,233,96,35,33,102],[1045,1067,78,43,273,249,1105,1150,41,192,163,480,458,1101,382,1170,1172,1087,1171,143,145,144,591,1175,1093,1161,1163,1155,1156,1174]),
  ([600,88,233,96,35,33,102],[1105,1171,145,143,144,1150,1087,1045,1067,480,458,273,249,192,163,78,43,41,382,1101,1155,1170,591,1172,1175,1093,1163,1077,1079,1161,1153,552,1176,789,610,236,238,239,1069,1015,279,999,1073,831,1072,125,129,392]), ([23,432,473,88,233,96,35,33,102],[1045,1067,273,192,163,1177,1061,78,580,1087,1165,1080,249,1077,1105,1171,145,143,144,1150,236,238,239,1069,1015,279,999,1073,831,1072,125,129,392]), ([137,601,233,96,35,33,102],[1045,1067,580,192,163,273,249,1061,78,1087,1165,1078,1150,43,41,382,789,1106,829,832,712,857,77,45,908,1033]), ([25,601,233,96,35,33,102],[1045,1067,580,192,163,273,249,1061,78,1087,1165,1078,1150,43,41,382,549,1106,829,832,34,857,77,45,908,1033]), ([576,88,233,96,35,33,102],[1177,1171,1150,1087,1045,1067,273,249,192,163,78,43,41,382,1106,829,832,24,857,77,45,908,1033]),
  ([435,176,192,106,98,436,96,35,102],[381,362,744,288]), ([88,233,96,35,33,102],[1150,1105,1087,1045,1067,480,458,273,249,192,163,78,43,580,382,1171,143,145,1177,1061,1165,1079,1078,1179,1180,1181,553,610,1182,1102,1178,350]), ([601,233,96,35,33,102],[1105,1183,146,1150,1087,1045,1067,480,458,273,249,192,163,78,43,41,580,1061,1165,1167,1078,1166,1169]), ([233,96,35,33,102],[1105,1045,1067,480,458,192,163,78,43,41,580,1183,146,1184,1101,1121,579,561,796,599]), ([579,232,98,104,100,580,96,35,102],[579,561,884]),
  ([600,578,218,20,232,290,108,98,104,100,18,96,102],[1013,1101,1121,1153,838,1144,1147,1137,87,550]), ([195,137,83,24,576,20,232,169,290,288,108,106,104,100,18,96,35,102],[1067,192,163,148,1128,272,381,235,758,1146]), ([24,88,603,218,20,232,169,290,288,108,106,104,100,18,96,35,102],[1067,192,163,580,1186,1187,1169,829,857,908,832,1013,382,838,1144,1147,87,148,550,590,1188,884,362,351,758,1124,1030]), ([88,603,218,20,232,169,290,288,108,106,104,100,18,96,35,102],[1067,192,163,1013,1189,155,153,154,30,87]), ([89,218,20,232,290,98,104,100,18,96,102],[151,156,18,1128]),
  ([576,401,473,360,601,288],[829,832,857,904,908,919,410]), ([577,602,108,98,104,100,580,35],[578,560,1166]), ([433,602,108,98,104,100,436,35],[380,361,1166]), ([24,362,218,20,232,169,290,288,108,106,104,100,18,96,35,102],[1067,382,192,163,1191,1190,1194,580,1193,1013,838,1144,1147,87,148,1128,1146,235]), ([96,35,102,33],[1045,1067,78,192,273,382,480,580,41,43,163,249,458,1087,1105,1150,1185,1013,1094,1143,1186,1187,1191,1190,1193,829,832,857,908,1194,1030,1091,1195,155,153,154,30,87]),
  ([196],[1051,1067,1028]), ([221],[1197,78]), ([293],[1197,192]), ([365],[1197,273]), ([437],[1197,382]),
  ([509],[1197,480]), ([581],[1197,580]), ([653],[1197,663]), ([472,218,169,288,290,88,19,20,98,233,33,102],[1202,1200,1201,1203,1198,138,140,40,1196,458,249,43,41,1091,1107,1017,345,242,234,381,886,769,760,369,364,418,563,544,545,1018,1106,1061,712,44,748,297,304]), ([601,362,576,473,218,169,288,88,233,33,102],[1200,1198,1197,1093,249,43,40,1106,712,44,34,29,19,1004,1192,243,314,322,751]),
  ([176,22,650,37,24,28,16,685,541,362,218,169,288,84,86,233,33,102],[1198,1202,1197,458,43,40,523,940,515,987,988,712,738,998,999,1002]), ([177,40,179,146,477,473,169,288,19,233,34,33],[1198,1200,1201,1163,346,374,363,368,419]), ([362,576,473,218,169,288,290,88,19,98,233,33,102],[1200,1198,1202,1203,1204,1197,1201,1093,138,139,140,40,1196,458,249,43,41,1206,1101,1018,823,544,770,786,817,797,996,599,460,563,444,451,447,997,648,1208,1077,1207,1173,346,374,369,364,419]), ([576,473,218,169,288,290,88,19,98,233,33,102],[1202,1200,1198,1093,458,43,41,40,1209,1080,1155,44,1106]), ([363,579,577,192,288,98,233,33,102],[1198,1200,1197,1203,1201,579,770,40,1196,251,1080,1162,576,790,562,363,368,419]),
  ([177,579,577,473,288,233,34,33],[1203,1198,1200,1201,1093,579,803,576,566,790,562,1163,616,363]), ([216,432,473,288,233],[836,1049,1000,1025]), ([218,169,288,290,88,19,20,98,233,33,102],[1200,1198,1202,1203,1204,1197,1201,138,139,140,40,1196,458,249,43,41,1205,1093,1210,545,579,748,782,803,817,797,1211,1212,1077,306,304,508,460,563,567,791,572,596,616,648,940,364,345,346,1213,712,34,29,19,501,297,987,988,449,243,279,999,1073,1002]), ([169,288,290,88,19,20,98,233,33,102],[1202,1198,1197,1200,1201,1203,40,1196,458,249,43,41,1214,77,45,886,888,883,1093,306,770,797,1162,250,599,346,363,759,368,1192,378,419,562]), ([219,288,98,233,33,102],[1197,1200,1198,249,43,41,40,77,45,888,883,1042,305,306,250,44,999,998,1000,828,1026,295,894,225]),
  ([194,178,177,288,98,233,33,102],[1200,1198,44,250,999,1000,1025,998,249,43,41,40,888,883,305,828,1026,295,894,225]), ([195,177,168,288,290,88,19,98,233,33,102],[1202,1198,1200,1197,1201,1203,44,138,139,140,40,1196,458,249,43,41,381,579,345,544,1017,1018,218,612,1093,1163,1106,964,921,801,363,759,566,614]), ([41,179,177,288,290,19,98,233,33],[1202,1198,1203,44,458,43,41,563,562,544,1106,1018]), ([473,40,194,177,168,288,290,88,19,233,34,33],[1198,1200,1201,138,140,1093,1163,770,363,759,368,419,417,378,415,345]), ([177,168,288,290,88,19,98,233,33,102],[1200,1198,1201,138,140,40,1196,249,43,1218,1217,1219,1220,1017,769,345,369,364,760,418]),
  ([477,38,40,194,179,288,290,88,19,20,98,233,33,102],[1198,1200,1201,251,40,41,43,1215,1216,1221,1139,138,139,140,1196,249,421,415,1118,345,234,369,760,419,418,374,1093,1213,748,1074,304,199,297,35]), ([476,194,288,233],[770,769,1093]), ([92,176,168,290,88,19,98,233,33],[1198,1202,138,139,458,43,41,1018,592,1061,1166]), ([288,290,88,19,20,98,233,33,102],[1198,1200,1201,1203,138,140,249,43,1215,1221,1224,544,579,1223,421,415,345,423,364,563,1222]), ([8,576,432,401,216,360,473,233],[836,1016,904,6,534,3,83]),
  ([176,290,88,19,20,98,233,33,102],[1200,1198,1202,1197,1201,1203,1225,142,190,138,139,140,40,1196,458,249,43,41,1224,1080,1068,1070,1074,544,1118,1086,397,874,199,345,234,748,770,782,803,306,304,508,45,460,563,567,791,369,364,297,30,451,616,418,246,35,1004,500,374,572,1226,12,14,11,538,499]), ([179,613,579,40,144,38,34],[1203,567,791,616]), ([146,473,377,178,685,477,40,36,144,38,177,33,102],[1200,1198,1201,1204,44,250,40,1196,41,419,688,368,650,651,836,1073,691,1002]), ([432,576,385,401,473,377,216,360,233],[836,1073,1071,831,1226,1098,12]), ([579,177,168,289,82,84,86,88,19,98,233,33,102],[1200,1198,1199,1203,1201,1197,176,170,728,173,44,250,190,40,1196,249,43,41,579,748,770,803,817,1228,887,886,883,305,1229,576,1230,378,932,345,212]),
  ([433,147,177,168,289,82,84,86,88,19],[1199,1201,1197,176,378,932,345,212]), ([9,576,216,233],[12,536,13,14,11,84]), ([473,432,576,216,360,233],[1233,836,1016,340,909,6,534,3,83]), ([472,178,289,19,98,33,102],[1198,1200,249,43,1090,886,874]), ([433,177,168,289,82,84,86,88,19,34],[1199,1201,1197,176,728,173,190,368,932,1232,212,419,345,770,381]),
  ([290,88,19,20,98,233,33,102],[1200,1198,1199,1203,1201,40,1196,249,43,140,139,138,1225,190,142,1227,250,44,173,728,170,176,1231,544,592,795,945,1236,1234,1090,1017,1235,874,345,760,770,369,419]), ([472,291,88,19,98,33,102],[1200,1198,1199,1201,191,40,1196,249,43,886,769,729,174,177,418,369,345,344,343,1017]), ([476,194,233],[770,1223,190]), ([193,473,233],[190,1093]), ([377,6,401,576,360,504,473,432],[1073,831,1072,1016,438]),
  ([9,601,576,216],[12,536,14,538,588]), ([601,401,576,216,360,504,473,432],[836,1242,1016,904,6,441,534,587]), ([1,64,537,504,360,216],[3,224,436,513]), ([6,537,401,504,360,8,576,216],[828,1244,311,512,904,540]), ([537,401,216,504,360,8,576],[1245,227,10,7,228,312]),
  ([179,579,32,525,577],[1203,561,563,567,572,791,491]), ([579,32,108,194,37,577],[1198,1203,578,780,786,49,48,46,1247,525,560,790,566,562,576,491]), ([6,504,401,360,216,537,8],[828,1244,311,512,904,441]), ([7,401,360,216],[227,10,7,228,312]), ([72,64,6,401,360,8],[904,311,224,225,312]),
  ([137,80,506,523,578,577,505],[454,775,455,554,487]), ([84,86,80,22,659,683,650,70,6],[988,1002,987,666,936,643]), ([85,289,299,218,290],[139,837]), ([87,232,218,290,98,104,102,100,96],[140,145,155,1147]), ([682,37,685,70,6],[1198,1197,1204,943,940,1002,647]),
  ([35,98,102,96,298,176,301],[1199,164,166,205]), ([41,98,102,96,298,176,301],[1198,59,61,205]), ([97,146,557,505],[1198,1200,1202,40,58,463,256,468,531]), ([169,136,587,506,578,577,505],[545,553,549,445,581]), ([97,33],[1198,40]),
  ([101,33],[1198,41]), ([105,33],[1198,43]), ([177,217,33],[1198,44]), ([219,33,179],[1198,45]), ([37,97],[1198,46]),
  ([37,103],[1198,48]), ([37,105],[1198,49]), ([177,217,37],[1198,50]), ([219,37,179],[1198,51]), ([97,39],[1198,52]),
  ([101,39],[1198,53]), ([103,39],[1198,54]), ([39,105],[1198,55]), ([39,177,217],[1198,56]), ([219,39,179],[1198,57]),
  ([41,97],[1198,58]), ([41,101],[1198,59]), ([41,103],[1198,60]), ([41,105],[1198,61]), ([177,217,41],[1198,62]),
  ([41,219,179],[1198,63]), ([217,97,145],[1198,64]), ([101,217,145],[1198,65]), ([217,103,145],[1198,66]), ([105,217,145],[1198,67]),
  ([177,217,145],[1198,713]), ([219,179,217,145],[1198,69]), ([147,97,219],[1198,70]), ([101,147,219],[1198,71]), ([103,147,219],[1198,72]),
  ([105,147,219],[1198,73]), ([147,177,219,217],[1198,74]), ([147,219,179],[1198,714]), ([99,35],[1199,163]), ([101,35],[1199,164]),
  ([35,103],[1199,165]), ([289,35,177],[1199,167]), ([291,35,179],[1199,168]), ([37,99],[1199,169]), ([177,289,37],[1199,170]),
  ([291,37,179],[1199,171]), ([99,39],[1199,172]), ([39,289,177],[1199,173]), ([39,291,179],[1199,174]), ([41,99],[1199,175]),
  ([41,289,177],[1199,176]), ([41,291,179],[1199,177]), ([289,145,99],[1199,178]), ([101,289,145],[1199,179]), ([289,103,145],[1199,180])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s4 : List (List ℕ × List ℕ) := [
  ([105,289,145],[1199,181]), ([289,145,177],[1199,728]), ([291,289,179,145],[1199,183]), ([291,147,99],[1199,184]), ([101,147,291],[1199,185]),
  ([291,103,147],[1199,186]), ([105,147,291],[1199,187]), ([147,291,177,289],[1199,188]), ([147,291,179],[1199,729]), ([103,33],[1200,248]),
  ([107,33],[1200,249]), ([177,361,33],[1200,250]), ([363,33,179],[1200,251]), ([39,103],[1200,252]), ([107,39],[1200,253]),
  ([39,177,361],[1200,254]), ([363,39,179],[1200,255]), ([43,97],[1200,256]), ([43,103],[1200,257]), ([43,107],[1200,258]),
  ([177,361,43],[1200,259]), ([363,43,179],[1200,260]), ([361,97,145],[1200,261]), ([361,103,145],[1200,262]), ([107,361,145],[1200,263]),
  ([177,361,145],[1200,739]), ([361,363,179,145],[1200,265]), ([363,147,97],[1200,266]), ([363,103,147],[1200,267]), ([107,363,147],[1200,268]),
  ([147,361,177,363],[1200,269]), ([147,363,179],[1200,740]), ([99,35],[1201,359]), ([107,35],[1201,360]), ([433,177,35],[1201,361]),
  ([435,35,179],[1201,362]), ([39,433,177],[1201,363]), ([39,435,179],[1201,364]), ([43,99],[1201,365]), ([43,103],[1201,366]),
  ([43,107],[1201,367]), ([43,433,177],[1201,368]), ([435,43,179],[1201,369]), ([433,145,99],[1201,370]), ([433,103,145],[1201,371]),
  ([107,433,145],[1201,372]), ([433,145,177],[1201,759]), ([433,435,179,145],[1201,374]), ([435,99,147],[1201,375]), ([435,103,147],[1201,376]),
  ([107,147,435],[1201,377]), ([435,147,177,433],[1201,378]), ([147,435,179],[1201,760]), ([97,33],[1202,457]), ([109,33],[1202,458]),
  ([177,33,505],[1202,459]), ([507,33,179],[1202,460]), ([41,109],[1202,461]), ([41,507,179],[1202,462]), ([97,45],[1202,463]),
  ([105,45],[1202,464]), ([109,45],[1202,465]), ([177,45,505],[1202,466]), ([507,45,179],[1202,467]), ([97,145,505],[1202,468]),
  ([105,145,505],[1202,469]), ([109,145,505],[1202,470]), ([177,145,505],[1202,776]), ([507,145,505,179],[1202,472]), ([507,147,97],[1202,473]),
  ([507,105,147],[1202,474]), ([507,147,109],[1202,475]), ([147,507,177,505],[1202,476]), ([507,147,179],[1202,777]), ([105,35],[1203,558]),
  ([109,35],[1203,559]), ([177,35,577],[1203,560]), ([35,579,179],[1203,561]), ([41,177,577],[1203,562]), ([41,579,179],[1203,563]),
  ([99,45],[1203,564]), ([109,45],[1203,565]), ([45,177,577],[1203,566]), ([45,579,179],[1203,567]), ([99,145,577],[1203,568]),
  ([105,145,577],[1203,569]), ([109,145,577],[1203,570]), ([177,145,577],[1203,790]), ([145,579,577,179],[1203,572]), ([99,579,147],[1203,573]),
  ([105,147,579],[1203,574]), ([579,109,147],[1203,575]), ([147,579,177,577],[1203,576]), ([147,579,179],[1203,791]), ([37,101],[1204,645]),
  ([37,111],[1204,646]), ([649,177,37],[1204,647]), ([651,37,179],[1204,648]), ([101,47],[1204,649]), ([111,47],[1204,650]),
  ([649,47,177],[1204,651]), ([47,651,179],[1204,652]), ([649,101,145],[1204,653]), ([649,111,145],[1204,654]), ([649,145,177],[1204,808]),
  ([649,651,145,179],[1204,656]), ([651,101,147],[1204,657]), ([651,111,147],[1204,658]), ([649,651,177,147],[1204,659]), ([651,147,179],[1204,809]),
  ([586,109,505,589],[1197,840]), ([458,456,35],[1197,841]), ([522,520,108,45,525],[1197,842]), ([274,37,217,108],[1198,843]), ([384,386,39],[1197,881]),
  ([602,600,41,605],[1197,845]), ([234,217,39],[1197,847]), ([274,44,217,38,177],[1198,848]), ([490,234,98,102,44,100,458,176,217],[1197,849]), ([602,44,103,217],[1197,850]),
  ([651,649,38,36,177,144,192],[1204,852]), ([649,136,177,38,22,169,192],[1204,860]), ([384,387,39,81],[1197,889]), ([85,39,96,18,104,98,102,289],[1197,895]), ([610,105,40,577,613],[1197,922]),
  ([402,103,400,40],[1197,990]), ([602,105,600],[1197,924]), ([402,107,40,32,400,405],[1200,925]), ([402,400,40,405,97],[1197,926]), ([602,105,40,289],[1197,927]),
  ([402,400,40,104,405],[1197,928]), ([107,433,40,405,402],[1197,931]), ([338,433,289,40,177],[1197,932]), ([602,289,40,99],[1197,933]), ([602,289,41],[1197,934]),
  ([338,289,40,103],[1197,935]), ([402,43,176,405,104],[1200,937]), ([39,266,176,269,104],[1197,939]), ([682,176,685,37],[1197,940]), ([602,35,605,176,104],[1197,941]),
  ([682,680,37],[1198,943]), ([682,386,36,389,680,38,144,685],[1197,944]), ([602,40,177,144,577,605,36],[1203,945]), ([19,232,102,104,100,80,194,96,39],[1199,946]), ([234,232,104,39,34],[1197,950]),
  ([232,109,104,237,234,40],[1197,951]), ([147,87,235,232,105],[1197,971]), ([105,602,44,577,146,40,34,36],[1203,979]), ([649,682,102,685,100,145],[1204,980]), ([26,400,16,24,103,22],[1197,991])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s5 : List (List ℕ × List ℕ) := [
  ([105,19,82,88,84,147,600],[1197,992]), ([602,600,40,34,36,605,104,100],[1197,994]), ([600,579,34,40,99,36],[1203,995]), ([147,600,579,104,100],[1203,996]), ([600,579,36,40,34,104,100],[1197,997]),
  ([400,88,24,362,22,33,16],[1197,1004]), ([3,177,576,435,609,477],[1201,1199,1006]), ([107,34,32,144,146,381],[1200,1007]), ([361,32,34,144,146,177,381],[1200,1008]), ([34,144,97,146,461],[1200,1198,1009]),
  ([456,35,84,82,86,90],[1197,1015]), ([28,361,16,20,24,81,362,96,33],[1197,1020]), ([433,35,82,434,86,88,104,98,106,19,102],[1201,1021]), ([195,19,108,106,104,100,98,35,102],[1203,1201,1199,1029]), ([66,35,8,288,2,72,194,98,106,104,100,96,178,102],[1201,1033]),
  ([400,80,88,90,86,33,102],[1197,1069]), ([363,33,192,98,96,176,102],[1200,1080]), ([291,289,106,96,35,102],[1199,1081]), ([21,106,176,192,168,290,98,96,33,102],[1198,1088]), ([602,600,36,98,104,100],[1197,1089]),
  ([472,33,86,82,88,98,104,23,102],[1200,1102]), ([472,35,106,98,104,579,102],[1203,1149]), ([435,600,108,98,104,100,35],[1201,1170]), ([602,35,108,98,104,100,577],[1203,1193]), ([433,602,108,98,104,100,35],[1201,1194]),
  ([87,136,299,218,22,290],[140,145,155,17,197]), ([83,86,168,136,650,218,235,232,38,108,104,98,578,145,176,22,290,36,685,70,192,6],[153,138,143,550,838,590,936,1166,1410,1414,685,1002]), ([89,20,299,24,136,218,22,290],[141,18,197]), ([101,146,145,36,685,70,6],[1272,1410,1414,687,1002]), ([81,24,539,506,22,505],[442,453,449,515]),
  ([81,539,506,22,505],[446,1491]), ([17,86,168,80,539,506],[443,444,517]), ([24,16,403,475,362,168,136,539,22,506,578],[515,314,550,450,1118]), ([105,613,610,577],[1280,1436]), ([145,610,104,102,176,577],[578,1396,1398,1079]),
  ([25,86,299,290,168,80],[153,156,154,199]), ([99,291,577],[578,191,770,1295,1303,1306,1350,1396,1315,419]), ([146,34,38,40,144,291,104,96,102,176,80,587,22,506,578,505,577],[1498,578,191,955,817,811,803,780,770,419,616,1331,1373,423,493,1302,1252,688,92,1260,1410,1411,1413,1265,690,668,859,666,21,639,682]), ([147,98,237,291,104,96,102,176],[1320,1316,96]), ([22,505,146,34,38,40,144,291,577],[578,191,803,616,1498,770,419,1330,1394,1372,1331,423,1375,1228,765,1471,786,1373,523,793,584,1499,1492]),
  ([505,146,34,38,40,144,291,577],[578,191,770,419,1330,765,1471,803,616,1372,1498,1394,817,1331,423,1302,688,1410,1074,955,92,1265,1375,1228,1333,1354,793,1373,584,780,493,1501,27,28,26,347,236,199,1252,1260]), ([23,387,235,299,218,33,362,434,379,104,102,98],[27,28,26,347,349,236,1482,87,199,279,298,1477,350,239,29,1073,1071,1250,1072,867,14,6,830]), ([169,22,578,611,577],[545,789,553,549,610]), ([136,80,168,22,659,683,218,650],[859,666,21,639,682]), ([80,168,22,659,683,218,650,578,523,577],[1505,556,555,554,487]),
  ([146,34,38,40,144,291,577],[578,191,955,817,811,805,803,765,780,786,753,770,748,1498,419,1471,616,1330,1331,1373,1372,1394,423,1070,1077,628,322,493,523,618,1302,1354,1333,1228,1375,688,92,1410,1411,1413,1265,1074,94,304,690,668,1502,1503,1504,1506,20,15,30,449,240,1494,1473,514,313,35,556,555,554,1250,626,1249,345,357,13,14,277,412,1072]), ([85,683,650,6,70,20,137,22],[639,642,681,1002]), ([37,6,70,177,102,100,178,685],[1407,1408,691,1002]), ([650,85,36,6,70,20,137,22,102,38,144,192],[642,1508,1002,855,879]), ([19,611,578,434,168],[544,542,344,543,612]),
  ([81,136,18,299,218,22],[20,15,30,197]), ([93,136,18,611,578,22],[548,552,610]), ([88,92,80,136,539,523,578,218,168,22],[487,517,546,550,17,515]), ([92,80,22,136,539,523,578,218,168],[1514,33,18,551,515]), ([136,539,523,18,611,578,299,218,168,22],[1512,1513,1515]),
  ([33,288,177,102,104,100,178,237,98,194],[1261,1217,95]), ([137,475,627,403,275,506,539,523,432,578,473,362,218,168,22,577],[556,555,554,626,487,1118,234,246,20,30,35,449,1492,313,836,113,514,1249,12,13,14,11,439,112]), ([216,360,432,401,377,473],[1073,1072,831,836,867,14,410]), ([137,217,218,168,578,523,577],[556,555,554,35,487]), ([610,44,40,144,38,34,192],[801,614]),
  ([83,18,611,578,434,136],[347,546,550,610]), ([89,218,18,611,578,217],[28,33,551,38,610]), ([105,237,234,38,34,40,144],[1263,1268,90]), ([109,525,522,34,40,144],[1393,1366,489]), ([538,108,104,96,102,176,192],[784,523]),
  ([402,106,104,96,102,176,192],[751,322]), ([288,601,521,504,576],[949,832]), ([18,168,217,218,290,506,578,603,299,539,611,523],[1110,1083,1523,1516,37,35,36,1520,1493,517,199,552,455,143,158,589,484,1528]), ([168,217,523,218,290,506,578,603,299,539,611],[1529,544,542,543,140,612]), ([217,218,290,506,578,603,299,37,539,611,108,523],[1425,1530,29,24,34,19,1164,712,1504,114,544,542,543,142,139,822,452,449,486,1528]),
  ([435,179,32,40,144,192],[381,1354,1349,1364,753,320]), ([377,360,66,2,288,432,216],[825,1073,831,1071,275,276,223]), ([680,37,650,22,84,86],[1452,988]), ([37,648,650,22,20,24,176,601,84,288,86,88,576,41],[1280,1278,1407,1534,851,981,819,707]), ([69,648,681,288],[634,824]),
  ([648,601,576,681,288],[829,857,908,832,1536,588,541,587,128,633,680]), ([103,40,474,472],[767,1273,1297,1330,416]), ([99,40,474,472],[767,1295,1303,1350,416]), ([100,176,682,649,192,105,102],[815,1274,1268,690,1460,1411,855]), ([22,650,649,192,105,102,169],[807,641,638,1274,1268,682,1433,1540,1410,1414,855]),
  ([218,23,601,576,105,40,88,84,82,86,169,288],[1274,1268,1263,1386,25,29,984,1106]), ([102,650,86,84,601,576,22,192,105,169,288],[1274,1268,1541,1537,988,986,685,879]), ([25,82,88,195,86,601,576,105,40,169,288],[191,77,1274,1268,1263,1386,30,34,154,1106,984]), ([472,18,24,82,88,103,195,86,40],[381,272,1538,414,349,242,412]), ([18,24,82,88,103,195,86,8,66,72,2,105,40,169,288],[1351,381,1274,1386,1545,1030,380,354,758,350,1356,413,768,417]),
  ([82,88,103,195,86,601,576,105,40,169,288],[381,829,857,908,832,1544,1546,345,346,1030,1538,414]), ([192,102,22,20,650,86,601,576,105,169,288],[1274,1268,1541,1543,1537,639,681,879,814,685]), ([102,83,195,86,601,576,105,40,169,288],[191,153,148,143,138,662,77,1274,1268,1263,1386,1548,661,1061,1537,970,838,988,986,879,685]), ([472,103,24,22,26,18,40],[412,1538]), ([83,195,86,601,576,105,40,169,288],[381,191,579,829,857,908,832,1274,1386,1372,138,351,148,153,1549,1550,1030,380,355,1356,1522,1521]),
  ([232,89,195,105,40],[1274,1268,1263,1386,970,974]), ([103,195,86,601,576,105,40,169,288],[1551,191,1372,1547,141,146,156,1552,1106,1431,1112]), ([89,195,86,601,576,105,40,169,288],[1553,662,191,146,151,1552,1548,1061]), ([233,102,650,218,86,601,576,105,169,288],[1106,1061,24,29,1548]), ([195,86,601,576,105,40,169,288],[1274,1268,1263,1386,77,662,1551,1553,1554,1555,970,972,1542,1543,661,1537,988,986,879,685]),
  ([682,685,680,102,105],[1274,1268,879,685]), ([85,218,290,235,232],[139,21,154,838]), ([650,22,84,102,86,601,576,105,169,288],[1280,1556,1543,661,1537,816,988,1557]), ([24,18,20,472,434,218,362,232,103,84,22,86,105],[1386,1268,1274,1280,1263,970,1550,85,240,351,18,984]), ([25,290,218,232,84,86,105],[1274,1268,1263,1280,1386,30,156,153,984]),
  ([19,475,472,434,578,86],[345,542,543,414]), ([21,290,218,232,84,86,105],[1274,1268,1263,1280,1386,20,146,143,984]), ([433,147,83,18,103,105],[1361,1402,1274,1280,1386,1372,380,355,1356,1522,1521]), ([577,434,578,83,18,105],[1274,1280,1386,1372,578,554,1397,1522,1521]), ([288,576,432,601,473],[829,832,857,908,1030]),
  ([147,24,18,20,103,218,232,84,22,86,105],[1268,1386,1274,1280,1263,970,85,18,15,984,1372,1340,1318,1402,1361,550,1560,977,1564,1565,1566,1441,158,590]), ([289,195,83,18,105],[1280,1441,835]), ([24,18,20,103,218,232,84,22,86,105],[1386,1268,1274,1280,1263,970,1372,85,18,15,984,1567,91,954,272,579,381,550,1560,1565,977,1568,1566,380,355,1356,1522,1521]), ([291,103,232,105],[1274,1268,1263,1280,1386,191,1317,954,91]), ([473,576,288,401,92,601,434,82,88,19,103,86,105],[1274,1280,1386,1372,1192,1566,271,1335,346,1521,612]),
  ([472,434,578,19,103,86,40],[1538,1562]), ([577,578,82,88,19,86,105],[544,1274,1280,1386,1372,578,545,1397,612,1521]), ([147,16,81,19,24,290,103,84,22,86,105],[138,141,1274,1280,1386,1372,1340,1402,1361,1462,240,544,1461,1572,1573,1571,190,1311,142,1521,612]), ([289,92,19,290,103,86,105],[138,141,1274,1280,1386,1372,190,1311,142,1521,612]), ([19,103,218,232,84,22,86,105],[1570,1561,1274,1268,1263,1280,1386,141,138,984,15,1574,91,954,272,579,381,240,544,1573,1572,1461,1575,1571,822,1438]),
  ([103,218,232,84,22,86,105],[1570,1561,1576,1563,1569]), ([682,145,192,576,601,288,102,105],[815,1557,1537,1414,1460]), ([683,168,576,650,601,288,84,22,86],[936,988,684,1537,643]), ([192,682,538,576,146,601,288,102,105],[1274,1263,1280,1372,784,1578,521]), ([146,92,601,578,288,80,88,18,102,232,84,22,86,105],[1268,1386,1263,1274,1280,984,91,954,381,662,1565,1559,517,1579,1580,661,1537,986,1557]),
  ([682,680,102,105],[814,1557]), ([193,576,26,147,601,288,18,24,102,84,22,86,105],[829,857,908,832,1274,1280,1386,271,76,380,661,983,1533,1537,412,767,1539,416,1352,1329,1582,988,662,1421,887]), ([680,683,147,102,84,22,86],[988,662,1418,1421,1419,816,691]), ([651,649,192,147,102],[662,1418,1421,1419,1420,817,692]), ([683,192,576,147,601,288,102,84,22,86,105],[1584,1537,1585,1559,1579]),
  ([434,147,601,578,288,83,18,24,102,84,22,86,105],[1274,1268,351,1565,1583,1586,1582,1578,1537,855,1410,1412,1540]), ([576,681,194,147,92,601,288,80,88,102,84,22,86,105],[1274,1263,1280,1372,1537,661,1585,1586,786,1559,1578,519,517]), ([577,578,83,18,24,22,105],[550,1274,1280,1386,1372,578,554,1397,610,1521]), ([194,147,576,105,92,601,288,80,88,102,84,22,86],[1588,1582,1584]), ([92,601,578,288,80,88,18,24,102,232,84,22,86,105],[1268,1386,1263,1274,1280,984,1589,1581,1587,381,1590]),
  ([232,194,146,105],[1274,1268,1263,1280,1386,91,954]), ([600,194,146,105],[1268,1280,1386,1372,595,796]), ([194,146,105],[1274,1268,1263,1280,1386,1372,1592,1593,1061,732,780,203,490,1397,1377,1312,1528]), ([576,288,601,233,146,105],[1061,1594,191,479,579,77,1274,1268,1263,1280,1386,1372,1106,1286,989,1521,491,203,596,521,778,731,795,784,1530,1556,34,24,29,140,846]), ([87,299,603,577,288,192,233,92,195,105],[1274,1268,1386,1280,1263,1397,989,662,381,191,579,272,77,140,22,241,150,155,1487,1565,846,1169,555,356,245,998,592,1213,999,1550,1510]),
  ([22,86,539,299,523,611,577,92,195,105],[381,579,77,1504,1511,1565,1516,612,555]), ([288,601,233,92,146,105],[1061,1594,662,381,191,579,272,77,1274,1268,1263,1280,1386,1372,1595,1397,1459,1521,491,203,521,778,731,784,1596,1597,1110,148,151,149,350,239,545,1169,549,29,1213,999,637,638,998,1545,1002,1582,683]), ([23,299,289,195],[191,77,1110,152]), ([87,299,289,195],[1599,191,77,160,1487]), ([168,136,22,539,299,523,611,195],[381,579,77,1511,1516]),
  ([680,102,86,22,84,650,105],[1582,988]), ([70,432,681,648,297,64,216],[1002,10,337,8,195]), ([376,98,96,106,102,90,80,82,86],[871,279]), ([71,377,0,8,521,360,504,537,576],[230,227,275,512,534,533,948]), ([136,539,531,299,523,289,192,601,92,195,105],[1599,1386,1274,1372,1280,1312,1521,1600,1597,191,77,1254,1441,662,479,272,1263,1601,142,157,147,835,197,1512,1489,1164,234,975,873,445,235,198,486,1242,1244,1246,315,750,1437,318,1439,1440,1541,1350,1602,1604,1605,1002,10,8,195,680,539,533,633,587]),
  ([601,233,92,146,105],[1594,191,1274,1268,1263,1280,1386,1372,1061,1598,1312,1521,491,203,506,521,778,731,781,784,1600,1606,161,727,158,612]), ([6,102,70,137,20,85,22,650,105],[642,1002,1508,1582]), ([7,70,216,297,288],[10,8,7,130,195]), ([88,168,82,86,299,600,233,92,195,105],[191,77,1110,1438,877,662,579,1274,1280,1386,1372,612,592,1153,21,837,16,197,196,36,998,1609,1608,1545,1213,1093,1356,1521]), ([89,603,600,195],[877,191,579,146,1121])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s6 : List (List ℕ × List ℕ) := [
  ([87,103,216,137,288,22,24,18,233,195,40],[381,272,241,356,1550,1213]), ([20,299,600,233,92,195,105],[191,1438,579,1611,1153,877,662,381,77,1280,589,550,591,149,837,16,197,196,36,998,1609,1608,1612,1610,1545,758,1213]), ([21,603,600,92,195],[1611,191,77,143,21,591]), ([103,234,288,86,82,24,88,18,233,195,105],[1274,1268,1263,1280,1386,1545,1093,989,1286,1356,1213]), ([289,298,146,105],[1274,1268,1263,1280,1386,190,1312,731,203]),
  ([193,288,22,30,82,20,24,88,18,233,195,105],[272,1280,271,76,661,1093,999,998,1002,681,1582,1545,1550,241]), ([103,216,145,288,22,82,24,88,18,233,195,40],[272,1356,1213,1545,1550,241]), ([233,92,146,105],[1594,662,191,579,1274,1268,1263,1280,1386,1607,1438,877,1611,1153,1614,589,1613,550,591,639,149,1616,1617,731,202,203,1286,998,1609,1618,1608,682,815,1582,1490,1002,1460]), ([600,20,24,84,88,92,195,105],[579,1438,591,877,589,550]), ([18,232,92,195,105],[1280,1552,1386,1268,1274,1263,970,972,973,191,77,1561,1563,1620,839,1577,579,85,15,984,1591,1568]),
  ([169,576,19,601,86,195,105],[191,1280,142,1556]), ([92,146,105],[1594,662,381,191,579,77,1274,1268,1263,1280,1386,1372,1619,970,973,1552,972,839,1577,1561,1563,1602,1620,1621,138,1573,1622,1511,592,1441,1579,1537,661,1521,1578]), ([232,146,105],[1594,479,1623,444,579,548,544,191,77,1274,1268,1263,1280,1386,970,973,972,839,1563,85]), ([682,377,43,681,102,360,216,297,144,192,105],[1274,1268,815,855,1410,1411,690,1412,1353,1073,1002,1603,7]), ([70,648,681,8,537,521,360,216,297,576,504],[1002,10,8,7,195,1244,539,533,482]),
  ([22,235,86,20,84,146,105],[1624,1280,1594,579,1623,552,548,1372,1386,1268,544,977,1061,479,444,662,191,272,77,1274,1263,86,455,556,1595,1312,1441,835,727,1616,161,491,521,88,196,778,784,240,35,244,484,514,1233,1246,1461,313,1602,751,1439,1440,320,1350,1010,1625,684,643,1626,224,1605]), ([235,86,20,84,146,105],[1280,1594,579,1623,552,548,1372,1386,1268,544,977,191,77,1627,148,151,25,88,152,1542,1459,1169]), ([145,601,146,105],[1624,1397,1312,1595]), ([20,84,146,105],[1624,1594,479,1623,444,579,552,548,544,1274,1268,1263,1280,1386,1372,977,1061,1629,491,203,989,778,731,1628,485,1600,556,1595]), ([289,84,146,105],[1594,77,1630,22,191,143,146,20,147,1616,199]),
  ([193,681,288,233],[271,76,661,999,998,1002]), ([168,84,146,105],[1631,1594,662,1630,637,77,22,191,143,146,20,1624,579,1623,548,544,1274,1268,1263,1280,1386,199,88,684,1615,1582,1632,731,989,815,202,1286,998,1609,1490,1002,1460]), ([681,216,648,288,233],[998,1536,1002,10,7,130,84]), ([84,146,105],[1624,1594,579,1623,548,544,662,381,191,77,1274,1280,1386,1372,1630,146,143,22,637,1631,1633,638,24,1634,683,1582,1545,1093,1213,758,350,1356,1513,1521]), ([146,105],[1274,1268,1263,1280,1386,1372,1594,77,579,479,191,1623,544,548,552,444,1624,1635,21,149,977,1061,1629,491,203,989,778,731,86,484,837,455,556,1528]),
  ([93,137,233,85,288,105],[1636,1292,36,1318,154,21,139,1402,1268,1280,1386,1372,552,556,977,1106]), ([298,192,144,105],[1274,1268,1263,1280,1386,731,201]), ([195,299,137,611,233,85,288,105],[1637,1636,1292,36,1318,154,149,21,139,1402,1280,381,662,639,642,1634,681,1582,1612,1613,1106,1504,1565,555,612]), ([103,87,81,168,577,275,523,539,629,405,477,137,144,85,105],[1636,1318,154,149,139,1292,1402,1382,1274,1263,1280,1386,1372,1351,1340,1361,417,318,627,240,356,1518,412]), ([102,685,6,70,192,144,85,105],[1636,1292,16,1318,139,154,149,21,1274,1268,1386,1280,1263,989,86,1510,1418,1421,1419,691,1585,1002]),
  ([577,103,275,523,539,629,405,477,92,137,611,144,85,105],[1636,1318,154,149,139,1402,1504,1589,555,487,612,1640]), ([192,144,233,85,288,105],[1636,1318,154,1292,16,149,21,139,1402,1382,1274,1268,1263,1280,1386,1372,989,1521,86,36,998,1637,1638,196,1609,1639,1223,753,786,780,805,817,961,797,519,489,116,594,1641,1351,1340,1361,417,1642,1106,977,1121,449,550,487,758,1213,1550,241,242,414]), ([103,82,88,472,85,105],[1636,1318,154,149,139,1280,1340,1550,1538,241,242,414]), ([651,685,102,680,147],[1418,1421,1419,691]), ([193,233,85,288,105],[1636,1318,154,149,1292,21,139,1402,1268,1280,1386,1372,1093,1061,1632,1438,977,1121,550,1644,1582,681,639,662,1645,816]),
  ([651,685,102,216,192,233,288,147],[1585,1645,1634]), ([649,650,102,145,192,85,105],[639,1636,1318,149,1292,21,642,1416,1414,682,1540]), ([650,102,233,85,288,105],[1646,1643,1286,1636,1318,149,1292,21,639,1648,1634,1582,681]), ([102,233,85,288,105],[1646,1643,1286,1636,1649,662,1647,817]), ([233,85,288,105],[1636,1318,154,1292,21,139,1402,1268,1280,1386,1372,1646,1643,1397,1286,1106,1438,977,1121,550,1650,1644,1356,1213]),
  ([85,288,105],[1636,1292,1318,1274,1268,1263,1280,1386,139,21,154,1651,970,838]), ([23,232,84,105],[1636,1386,1268,1274,1280,1263,970,1458,1292,1318,148,151,25,87]), ([18,232,288,105],[1636,1386,1268,1274,1280,1263,970,1458,1652,1292,1653,1577,1318,1563,1561,1402,1382,1372,85,18,15,444,984,1591,550,977]), ([192,232,288,105],[1636,1386,1268,1274,1280,1263,970,1458,1318,1654,141,1402,138,1573,1652,1462,544,1292,1653,1577,1372,1586,1578,1582,1521,1537,612,1585,1541]), ([232,288,105],[1652,1636,1292,1402,1318,1274,1268,1263,1280,1386,970,1458,1653,1577,1654,141,138,1462,1573,1655,661,1537,1582,1584]),
  ([576,601,86,22,102,288,105],[1656,1061,1652,1636,1274,1268,1586,1578,1582,855,1537,1410,1412,1540]), ([601,86,22,82,88,102,288,105],[1656,1652,1636,1292,1402,1274,1280,1386,1372,1061,1657,1397,1573,1521,1638,1504,199,612,1512,556]), ([577,192,93,18,22,105],[1636,1402,1274,1280,1386,1372,1397,556,1521,1513]), ([649,169,192,22,102,105],[1636,1585,1541]), ([680,86,22,102,84,105],[1636,1582,1584]),
  ([217,192,21,86,82,88,84,105],[1636,1292,20,1286,24,1638,199]), ([192,86,22,82,88,102,288,105],[1652,1661,1636,1292,1280,1658,1318,1402,1438,1153,1372,1386,1268,1462,591,552,977,20,1656,1662,1634,1585,1660,637,199,684,1638,815,1414,1460]), ([86,22,82,88,102,288,105],[1656,1652,1661,1663,1632]), ([600,87,82,88,84,105],[1636,1318,155,1292,22,140,1402,1268,1280,1386,1372,1438,977,591,552]), ([577,168,192,18,22,82,88,84,105],[1268,1280,1386,1372,1397,1659,592,795,594]),
  ([217,192,87,22,105],[1636,1318,155,1292,22,140,1274,1268,1263,1280,1386,1286,846,989]), ([22,82,88,102,288,105],[1656,1652,1636,1402,1318,1274,1280,1386,1372,1664,140,1665,1061,1667,1106,1397,1666,1521,1504]), ([602,144,192,105],[1268,1280,1386,1372,795,594]), ([651,192,216,102,233,288,147],[662,1647,817]), ([601,216,82,88,102,288,105],[1636,1292,1668,25,1318,150,1656,1652,1402,1274,1268,1263,1280,1386,1061,1106,1397,1573,989,88,1669,1169,1670,637,638,1634,1582,683]),
  ([680,94,86,102,84,105],[1582,683]), ([192,21,216,23,102,288,105],[1636,1318,150,1656,1652,1292,1670,637,1672,1634,638,1110,684,1638,815,1414,1460]), ([216,82,88,102,288,105],[1636,1318,1668,150,1656,1652,1402,1268,1280,1386,1372,1671,1462,1438,1153,591,552,977,1673,1632,1672,637,662,1645,816]), ([82,88,102,288,105],[1636,1292,1318,1668,1674,76,1286,29,1638,1110]), ([83,102,288,105],[1656,1636,1402,1318,1268,1280,1386,1372,138,143,148,153,550,1589,977,1061,1657,1106,1667]),
  ([217,192,89,105],[1636,1318,141,1292,1402,1274,1280,1386,1372,1286,1523,1521]), ([89,288,105],[1656,1636,1292,1402,1318,1268,1280,1386,1372,141,146,151,156,18,551,977,1061,1677,1106,1397,555,1638,197]), ([102,288,105],[1678,1676,1675]), ([22,18,577,192,82,288,105],[1386,1274,1372,1280,1397,1521,1678,1652,1636,1402,1504,1666]), ([23,299,216,82,288,105],[1636,1679,1361,1340,1678,1656,1292,1318,1280,150,238,1110,350,1213,1538,414]),
  ([577,192,216,82,288,105],[1636,1679,1361,1402,1274,1280,1386,1372,1397,1521,1638,1681,1504,1680,1511]), ([168,22,192,216,82,288,105],[1636,1292,1280,1656,1682,1106,1318,1678,1402,1438,1153,1372,1386,1268,1652,1462,591,552,977,20,1665,1679,1340,199,1638,1356,1213,1550,1538,1118]), ([472,22,24,86,18,82,362,103,88,40],[1550,1538,242,414]), ([22,192,216,82,288,105],[1652,1656,1682,1106,1678,1438,591,1636,1318,1402,1153,1665,1462,1679,1361,1340,1274,1280,1386,1372,1683,1684,1213,758,1356,1513,1521]), ([192,216,82,288,105],[1636,1679,1340,1678,1656,1652,1280,1682,1106,1665,1685,238,1681,1638,1356,1213,1538,414]),
  ([193,82,288,105],[1636,1679,1361,1340,1678,1656,1652,1402,1318,1280,1093,1061,1538,1462,1438,1665,414,1153,349,1684]), ([87,380,26,376],[743,741,875,191,77,140,17,277]), ([91,380,26,376,362],[743,741,875,381,345,234,277]), ([107,36,456,458],[763,1423,1326,1352,398]), ([193,681,601],[578,190,661,1537]),
  ([680,36,38,102,84,86,22,650],[988,986,879,685]), ([289,688,602,36,690,100],[819,1446,704,1441,1411,706]), ([402,40,602,400],[750,1437,1442,1679,1441]), ([296,41,100,298],[1280,1306,1277,1279,730,204]), ([1,66,504,609,216],[3,2,436,608]),
  ([9,66,288,504,609,576],[438,538,136,608]), ([7,297,288,216],[9,1609]), ([9,288,504,609,576],[134,1697]), ([2,4,8,6,297,504,609,576,216],[194,607,1696,539]), ([3,288,609,576],[124,535,534,533,608]),
  ([609,8,2,70,66,72,6,576],[608,607,541]), ([99,608,40,613,610,44],[1303,1344,613]), ([103,232,219,40],[77,954,1267,1297,1321,1325,1291,91]), ([179,34,32,232,291,219,40],[77,954,1302,1294,1276,91]), ([103,456,458],[763,1423,1267,1325,1351,398]),
  ([298,32,36,38,34,296,40],[730,200]), ([87,290,218,299,296],[22,27,17,32,140,196]), ([85,218,232,101,40,36,38,34],[1262,970,972,1558,954,1316,91]), ([291,232,101,40,36,38,34],[1262,191,1316,954,91]), ([6,681,80,22,84,86,650,101,36,38,70],[1410,1262,1002,661,1414,853,855,1253]),
  ([289,41,83,195],[191,138,1446,835]), ([608,102,108,192,98,104,28,24,18,22],[864,609]), ([137,473,7,83,195],[381,191,355,158,338,339,337,133,411]), ([361,458,103],[1351,1325,1297,1267,271,1335,764,399]), ([217,101,458,42,38,34,36],[76,1284,764,399]),
  ([400,602,40,90,80,86,88],[315,1694]), ([458,217,103],[1285,76,1351,1325,1297,1267,764,399]), ([21,195,235,217],[191,77,20,146,143,22,21,24,88]), ([169,22,195,235,217,136,18],[1719,77,34,19,86]), ([442,217,103],[1285,76,1351,1325,1321,1297,761,386]),
  ([81,20,218,235,136,18],[15,25,30,86]), ([91,20,362,459,136,18],[242,238,395]), ([169,195,235,217,136,18],[77,29,1720]), ([87,195,235,217,18],[1719,77,27,32,846]), ([195,443,459,235,217,136,18],[77,272,191,381,1719,1722,1723,1724,1725,385,148,351,395]),
  ([83,434,290,459,136,18],[143,148,351,395]), ([20,86,80,82,362,218,299,379,459,217,136,18],[1723,1164,280]), ([22,82,362,290,218,299,379,459,235,217,136,18],[1512,1487,1728,146,21,24,88]), ([82,362,18,290,218,299,379,459,235,217,136],[1729,29,1110]), ([217,136,103,18],[1351,1325,1321,1297,1279,1267,76,1285,989,1718,1721,1726,963,744,732,214,282,201,1291,1317,1361,1340,1727,1730]),
  ([288,401,473,233,169,22,443,434,362,216,136,6,18],[1213,1000,354,1025,384,235,828,1251,1026,3,894]), ([90,233,88,169,86,80,22,403,475,443,434,235,379,362,290,82,216,136,6,18],[279,414,315,1732,157,147,86,413,235,354,1519]), ([91,22,443,362,136,18],[242,234,384]), ([88,169,86,80,22,403,475,443,434,235,379,362,218,290,82,216,136,6,18],[1734,1733,1558,87]), ([89,22,299,218,290,136],[146,156,1489]),
  ([103,381,401,378,473,216],[1297,1321,1325,1351,282,281,1356,1335,1519]), ([361,443,169,22,362,136,18],[243,235,384]), ([232,88,86,80,235,218,290,82],[1558,87]), ([145,102,577,20,289,169,192,18],[1309,1312,1310,1313,1398,1166,1169,579,1400,803,620]), ([179,579,613,38,144],[1395,1391,1405,1389,616]),
  ([177,579,613,38,144,577,289],[1390,1298,1394,1404,616]), ([109,579,613,38,144],[1393,1387,1369,1403,616]), ([104,108,176,178,579,613,461,541,144,102],[620,525,1344,1401,1471]), ([108,176,102,178,579,613,461,541,144],[1744,1636,1402]), ([579,613,461,541,38,144,102,577,289],[1741,1742,1743,1745]),
  ([177,602,605,144,577,289],[1446,1301,1454]), ([194,38,102,577,20,289,169,192,22,18],[1740,786,765,803,797,1746,1169,1504,1446,1669,1445,1747,1451,1079,1521,1393]), ([38,102,577,20,289,169,192,22,18],[1740,1748,579,1169,1504,1446,795,1669,1445,1747,1451,1079,1521,1393]), ([401,90,577,360,20,289,432,169,192,80,86,473,22,82,216,18],[1519,279,741,1737,1749,1326,1271,1303,871]), ([102,402,577,20,289,169,192,22,18],[1749,1326,1271,1274,1304,1527]),
  ([90,577,360,20,289,432,169,192,88,80,86,473,22,82,216,18],[1750,315,1751,1279,1437]), ([363,400,192,103],[1351,1325,1321,1279,272,1340,753,319]), ([219,400,192,103],[1351,1325,1321,1279,77,1291,753,319]), ([290,82,218,362,360,432,473,216,20,235,289,169,577,18],[578,157,152,727,86,234,233,232,1752,18]), ([291,144,577,103],[1325,1297,1279,1317,1507]),
  ([400,17,20,136,235,192,18,103],[1279,1437,1753,1754,1722,18,234,233,315]), ([146,376,136,22,24,144,192,18,103],[1351,1325,1321,1297,1279,419,283,770,768,741,413,872]), ([458,144,192,103],[1351,1325,1297,1267,764,399]), ([360,432,473,216,20,289,169,577,18,103],[578,1325,1297,1279,1267,1321,1311,989,1756,727,152,157,86,1757,1759,1519,1758,1361,1291,1340,1727,1755]), ([363,144,192,103],[1351,1325,1297,1279,272,1340,770,419])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s7 : List (List ℕ × List ℕ) := [
  ([435,144,192,103],[1351,1325,1297,1279,381,1361,770,419]), ([472,17,82,362,22,24,192,18,103],[233,1351,1325,1297,1279,1684,18,77,1291,770,418]), ([20,289,169,577,18,103],[1311,1756,727,1731,578,1759,1762,1727,1761,152,157,1325,1297,1279,1267,1321,989,86,395,235,354,1763,1760]), ([289,169,577,18,103],[1311,1756,1764,147]), ([232,86,84,82,88,235,21,103],[1279,1704,87,20]),
  ([216,432,144,21,169,577,18,103],[1325,1297,578,1279,1267,1321,989,1756,146,143,144,145,1766,1761,1765,1351,1686,1213,998,1538,414,234,238,242,1684,549,579,963,744,780,803,797,214,282,1247,1743,1291,1401,1404,278,600,20,246,1410,1418,999,855,1711,988]), ([217,144,21,169,192,103],[1325,1297,1279,1267,1321,989,1351,24,1719,1291,770,419]), ([219,144,192,103],[1351,1325,1297,1279,77,1291,770,419]), ([476,22,136,26,169,577,18],[578,770,768,579,413,549]), ([144,21,169,577,18,103],[1765,578,1351,1325,1321,1297,1279,1267,989,1756,1761,1762,146,143,144,145,1766,1768,1767,354,758,350,1769,20,1770,417,413,549,579,744,753,762,282,318,386,1735,1738,999]),
  ([233,84,86,101,22,685,145,288,103],[1414,1410,1335,1285,1325,1267,998,999,1634,1490,685,1418,988]), ([218,101,22,685,145,21,288,103],[1325,1321,1297,1279,1267,20,22,23,21,1772,1710,143,970,87]), ([219,477,145,288,103],[1356,1285,1351,1325,1297,1279,1704,1291,1213,418]), ([472,24,22,88,86,477,21,18,103],[1351,1325,1297,1279,418,1317,1340,143,1684]), ([232,84,88,86,80,237,21,103],[1325,1321,1297,1279,1267,970,87,91,143,1317]),
  ([194,21,169,577,18,103],[1771,1399,1398,1396,1397,1356,1285,1765,578,1351,1325,1321,1297,1279,770,780,817,797,955,1774,20,22,23,21,1776,1213,1538,418,1317,1340,143,414,238,1773,1775,600,549,1247]), ([21,169,577,18,103],[1765,1325,1321,1297,1279,1267,1771,1285,1356,1777,77,579,191,20,22,23,21,549,143,1545,984,1213]), ([87,472,24,362,218,18,103],[1279,27,241,1550]), ([84,680,101,145,22,86,233,650,288,103],[1772,986]), ([82,472,233,195,169,577,18,103],[77,272,579,549,1779,789,1731,578,1778,1169,795,662,191,1765,1325,1321,1297,1279,1267,1686,1545,151,18,86,989,1396,1398,1399,598,1410,1414,1634,1780,639,681,815,685]),
  ([472,233,195,169,577,18,103],[579,549,381,191,1279,1781,148,351,1550]), ([433,136,434,20,169,192,18,103],[354,1356,350,395,1759]), ([233,195,169,577,18,103],[578,1778,381,579,789,1783,1731,1765,1782,1213]), ([680,685,46,22,84,86,650,103],[1325,1267,988,685]), ([71,457,6,360,288],[128,124,230,392]),
  ([195,169,577,18,103],[1778,1765,578,1325,1321,1297,1279,1267,77,272,579,191,381,662,549,1169,789,795,1731,1784,970,974,973,1558,1656,839,1722,86,984,1757,235,1727,1250,1706,1759,1396,1398,1399,598,1410,1786,1711,986,988,685]), ([101,22,147,84,86,680,685,103],[1410,1418,1785]), ([100,145,605,525,20,169,577,18,32],[1399,1398,1396,1397,578,1166,600,1169,1247]), ([82,90,84,86,88,80,432,216,288,103],[1325,1321,1297,1279,1267,984,1213,1538,414]), ([17,101,218,432,216,680,685,288,103],[1267,1325,1410,687,1340,1317,15,18,17,16,1788,148,238,1790]),
  ([23,362,434,290,218,432,216,288,103],[150,151,149,347,25,238,1790]), ([145,216,680,169,577,18,103],[578,1787,797,817,780,770,1778,1765,1325,1321,1297,1279,1267,1356,1774,1789,1410,685,687,1317,1361,1418,1340,1791,1792,681,639,1788,32,1779,1213,970,85]), ([87,22,379,299,218,434,362,290,216,169,18,103],[17,32,241,1779,1487,277,1461,758,245,1519]), ([232,16,86,22,218,290,235,20,18,103],[1325,1321,1297,1279,1267,1558,85,30,33,153,984]), ([25,86,22,147,218,680,605,685,169,577,103],[549,31,1402,1401,1404,1405,1403,1788,600]),
  ([16,22,216,680,169,577,18,103],[578,1787,817,797,1793,1769,963,1351,1325,1279,1297,1267,214,1756,1761,1762,732,1321,201,744,282,1794,1796,989,969,1778,1765,1795,998,86,196,789,1698,1402,1401,1404,1405,1403,630,600,1411,1419,1788,855,1508]), ([432,22,216,680,169,577,18,103],[578,1793,1761,1797,234,1769,16,18,15,1756,1762,1267,1787,732,1325,1321,1297,1279,201,744,1351,282,1794,963,214,1759,797,817,1765,1791,1790,1727,554,1402,1401,1404,1405,1403,600]), ([433,434,20,169,192,18,103],[758,1783]), ([216,680,169,577,18,103],[1778,1765,578,1793,1756,1761,1762,1769,1799,1792,1798]), ([217,169,192,18,103],[1285,1731,1769,712]),
  ([137,144,169,577,18,103],[578,1801,1756,1761,1762,1769,1267,1787,732,1325,1321,1297,1279,201,744,1351,282,1765,1778,1799,1792,1794,753,318,963,214,1759,989,1800,797,969,789,738,1402,1401,1404,1405,1403,630,600,1419,807,1634,1558,1795,15,18,234,984,315,1011,1250,1786,1711]), ([144,169,577,18,103],[578,1801,1787,770,732,744,1778,1765,1351,1325,1321,1297,1279,1267,989,1756,1759,1761,1762,1769,201,282,417,1799,1792,1794,1802,1722,1727,1723,1736,1739,414,1213]), ([87,22,235,232,218,20,18],[17,32,85]), ([169,577,18,103],[578,1325,1321,1297,1279,1267,1765,1778,1787,770,780,797,955,1801,1800,1803,1356,1335,1774,1789,1414,1634,970,1709,91,1710,1361,1340,1418,1792,1804,1795,15,18,87,153,351,1550,836,1711,136,124,230,410]), ([71,6,473,360,288],[136,124,230,410]),
  ([649,70,376,6,83,232,86,290,22,218,145,577,18,103],[1267,1297,1321,1279,1325,970,1399,1398,1396,1397,1805,578,1351,1414,1415,1166,1114,969,744,780,817,630,283,1247,1421,554,1488]), ([100,70,376,6,83,232,86,290,22,218,145,577,18,103],[1267,1297,1321,1279,1325,970,1399,1398,1396,1397,1805,578,1351,1166,1114,744,780,817,797,283,600,1247,1421,554,1488]), ([232,86,362,290,20,434,22,218,145,216,577,18,103],[1335,1356,1311,1805,578,1325,1321,1297,1279,1267,970,1558,1795,15,18,234,87,316,153,351,1437,1550,1250,1519,1806,1807,1002,1808,1791,817,986,662]), ([401,233,360,288,216],[999,1000,1025,828,1251,1026,3,894]), ([73,6,233,288,216],[3,125,6,885]),
  ([137,85,89,233,20,22,145,216,577,103],[1311,1335,999,1356,1213,998,1399,1398,1396,1397,578,1351,1325,1297,1279,1267,555,579,1400,969,770,817,630,418,1411,1415,1419,1634,1508,685]), ([47,669,666,176,98],[1410,1411,675]), ([30,136,6,70,20,22,176,98,145,192,18,103],[1325,1267,682,671,815,812,1813,685,1002,1414,1415,675]), ([651,472,176,108,98,104,192,103],[1351,1325,1297,1279,662,770,797,418,1418,1421,600]), ([83,472,290,434,22,18,103],[1279,153,351,1550]),
  ([31,100,82,650,6,70,86,22,176,98,145,168,192,103],[639,640,684,815,672,812,1813,675,1785,1415,1002]), ([666,84,100,650,233,86,22,176,98,145,216,192,103],[1311,812,1813,675,1415,1634,986,1785]), ([578,84,137,603,82,168,577],[555,556,592]), ([84,137,100,82,233,86,22,145,216,168,577,103],[578,1397,1398,1399,1396,1166,1311,1356,1213,1815,1818,672,643,1634,986,1785,1411,1819,579,1400,969,630]), ([100,82,233,86,362,290,20,22,145,216,577,18,103],[578,1397,1396,1398,1399,1311,1356,1213,1815,1335,999,998,1805,1279,1817,1814,1820,154,1812,1684]),
  ([86,362,290,20,434,22,218,145,216,577,18,103],[1399,1398,1396,1397,1335,1356,1311,578,1279,1809,998,1213,999,1815,1816,1821,1414,1634,1780,154,639,1684,1814,1812]), ([362,290,20,434,22,218,145,216,577,18,103],[1356,1311,1325,1321,1297,1279,1267,1822,32,1779,1213,970,1804]), ([363,145,216,192,103],[1335,1311,1325,1321,1297,1279,1267,272,1340,1753,955,1810,91]), ([21,290,22,218,176,108,98,104,145,216,168,192,103],[1356,1311,1325,1321,1297,1279,1267,20,22,23,21,143,984,1213,1815,637,684,672,815,1818,1773]), ([435,145,216,192,103],[1335,1356,1351,1325,1321,1297,1279,381,1361,744,770,753,283,418,319,1519]),
  ([290,22,218,145,216,577,18,103],[578,1826,1824,1399,1398,1396,1397,1805,1825,1823]), ([291,145,216,192,103],[1335,1356,1351,1325,1321,1297,1279,191,1317,744,770,753,283,418,319,1519]), ([218,145,216,577,18,103],[578,1828,1826,1824,1356,1311,1792,1827]), ([145,216,577,18,103],[578,1311,1829,77,1774,770]), ([20,232,22,387,218,362,290,235,168,18,103],[1558,1804,1795,15,234,299]),
  ([232,22,387,237,218,362,290,235,168,18,103],[1558,1831,20,22,23,1776]), ([21,82,218,235,168],[20,22,23,21,88]), ([25,86,299,218,290,168],[1497,30]), ([86,82,472,299,379,218,362,290,168,18,103],[1110,1279,1834,1550,240,242,280]), ([82,472,103,299,379,218,362,290,168,18],[1835,32,1779]),
  ([472,299,379,218,434,362,290,168,18,103],[1110,1816,1836]), ([87,433,22,299,218,434,290],[1487,356]), ([137,82,24,86,433,233,22,379,288,218,434,362,216,168,103],[357,280,15,240,244,1461,1810]), ([82,233,403,299,379,288,218,434,362,459,290,235,216,168,18,103],[1110,1837,1213,1838,1834,1833,1839,1722,1723,1489,316]), ([194,288,216,577,18,103],[578,1830,1769,1762,1761,1759,1756,1325,1297,1279,1267,1321,989,1805,1351,744,748,732,753,955,282,301,201,318,1110,1832,1837,1213,1840,355,1727]),
  ([136,86,299,218,434,459,290,235,168,18],[1834,1110,1512,1727,1736,1833,88,86,16]), ([474,144,192,103],[1351,1325,1297,1279,768,417]), ([86,82,299,288,216,577,18,103],[1805,1325,1297,578,1279,1267,1321,1830,989,1769,1833,1756,1110,1841,579,1843,1762,1761,1759,1834,1842,555,415,1118,234,246,1461,1795,1810]), ([82,299,288,216,577,18,103],[1830,1756,1805,578,1769,1110,1841,1325,1297,1279,1267,1321,989,1833,1844,32,1804,1487,1612]), ([83,578,434,459,290,577,18],[554,1727]),
  ([298,144,192,103],[1325,1321,1297,1279,1267,731,201]), ([136,299,218,434,459,290,235,168,18],[1110,1487,1842]), ([82,216,577,18,103],[1805,1325,1297,578,1279,1267,1321,1830,989,1756,1759,1762,1769,1847,1848,1110,1843,1761,1351,1845,837,160,161,1834,397,1684,1118,234,246,357,1461,1519,1689,281,277]), ([216,577,18,103],[1805,578,1325,1321,1297,1279,1267,1830,989,1756,1759,1762,1769,1847,1848,1849,158,554,1841,579]), ([577,18,103],[1351,1325,1321,1297,1279,1267,578,1805,1850,1285,1731,989,1756,1761,1762,1769,1847,36,37,35,38,1110,88,158,351,554,355,579,969,963,744,748,780,817,803,797,955,214,282,301,1247,1743,1402,1401,1404,1832,299,630,600,234,246,1419,1788,277,999,1073,1711]),
  ([194,217,432,473,26,24,288,22,218,168,137,290,18,103],[76,1285,1761,1325,1297,1279,1267,1321,989,35,37,36,1851,1351,744,748,955,282,301,1832,299,234,246,1461,277,1132]), ([217,432,473,26,83,22,218,168,137,290,18,103],[158,1851,1566,153,143,1325,1321,1297,1279,1267,76,1285,36,37,35,1852,579,662,1714,550,589,795,1669,1463,1410,855,853,1253,136,341,1016]), ([192,144,232,20,22,218,168,290,18,103],[1267,1297,1321,1279,1325,970,1351,1761,1831,747,301]), ([195,680,86,17,84,104,216,600,432,24,288,20,83,22,218,18,103],[1297,1279,1267,579,662,550,986,589,977,1791,1393,1392,1101]), ([680,86,17,84,104,216,600,432,24,288,20,83,22,218,18,103],[1297,1279,1267,1855,796,816,1791,1466,1463,550,589]),
  ([71,6,432,473,288,576],[136,341,1016]), ([83,22,218,168,434,137,290,18,103],[1851,1325,1321,1297,1279,1267,143,158,153,351,1816,355,1566,1853,1213,836,970,1656,1558,85,1804,1856,1857,1002,661,1854,1414,1466,550,589,795,1463]), ([232,82,22,218,168,290,18,103],[1325,1321,1297,1279,1267,970,1558,1833,1804,1795,15,18,87]), ([100,104,20,89,600,18,103],[1297,1279,1267,1466,1121,794,1463]), ([681,458,101,288,216,233,103],[1632,1634,1759,1414]),
  ([649,458,101,103],[661,1414,1759]), ([145,680,233,101,103,22,84,86,288],[1780,1772,662,816]), ([651,144,101,288,233,103],[1351,1325,1297,1279,662,1418,1223,419]), ([84,101,90,86,288,216,233,82,22,168,103],[1410,397,1861,1863,1864,986,1785]), ([144,85,101,6,20,288,216,233,22,137,103],[1410,998,1325,1267,1864,642,1508,1634,814,686]),
  ([682,680,46,103],[1325,1267,814,685]), ([86,472,288,216,218,168,434,137,290,299,18,103],[1279,1538,1110,1858,1859,1851,1106,998,1267,1834,1550,353,415,146,18,1678,196,1698,1860,1410,1865,1866,1414,1634,1867,1508,662,1418,816,1490]), ([472,288,216,218,168,434,137,290,299,18,103],[1110,1279,1868,32,352,1550]), ([288,216,218,168,434,137,290,299,18,103],[1110,1858,1859,1351,1325,1321,1297,1869,1213,1240,1356,1838,1761,1834,1839,282,742]), ([216,218,168,434,137,290,299,18,103],[1110,1858,1859,1851,1325,1321,1297,1279,1267,1870,190,1311,1447,837,160,161,989,1761,1834,88,212,1684,244,357,1234]),
  ([218,168,434,137,290,299,18,103],[1325,1321,1297,1279,1267,1110,1858,1871,76,1285,36,37,35,38,989,88]), ([219,103],[1351,1325,1297,1279,77,1704,1291,1239,419,1311,1774]), ([233,145,435,103],[1356,1285,1311,1361,381,1351,1325,1297,1279,1239,1213,418]), ([232,435,103],[1361,381,1325,1321,1297,1279,1267,954,91]), ([435,103],[1351,1325,1297,1279,381,1361,1875,1239,1874,419]),
  ([88,603,578,86,22,362,600,472,290,18,103],[1876,1816,1279,1684,1153]), ([100,104,86,22,362,605,600,472,290,18,103],[1297,1279,1267,1466,1463,1877,146,1860]), ([193,86,6,22,194,472,233,144,216,288,137,290,18,103],[1876,1816,1351,1297,1325,1279,1239,418,1340,1851,1106,796,1873,1687,1632,816,1878,1788,21,1866]), ([86,194,233,144,169,137,290,18,103],[727,1876,758,1873,712,1213,1351,1297,1325,1279,1239,418,1340,1792,1816,738,999,1851,1106,796,1879,817,1686,1878,1864,807,1634,1788,21,1866]), ([194,233,144,169,137,290,18,103],[727,1876,758,1873,712,1213,1351,1325,1297,1279,1239,418,1340,1880,32,1779]),
  ([87,22,195,233,216,288,137,18,103],[1873,1279,32,1612]), ([89,147,86,680,6,22,650,233,144,216,288,137,290,18,103],[1851,1106,146,1678,1860,1866,1788,986]), ([147,86,680,6,22,650,578,362,472,233,144,216,288,137,290,18,103],[1876,1816,1851,1106,1873,1297,1279,1267,1883,1684,1877,31,1438,794,1463,1788,986]), ([25,104,86,680,22,650,578,600,144,290,103],[1873,1325,1297,1279,1267,33,31,1153,988,986,794,1463,686,1410]), ([233,144,169,137,290,18,103],[1873,712,727,1876,758,1851,1325,1279,1267,1213,1106,1881,272,579,662,738,1792,807,999,1816,1634,1882,1884,1636,1885,1684,146,1860,1866,1410,986,688]),
  ([472,24,88,22,362,86,290,18,103],[1876,1279,1816,1684]), ([17,600,680,24,88,22,86,232,216,288,432,290,18,103],[1873,1267,1297,1321,1279,1325,970,1558,1656,15,87,143,1856]), ([21,88,86,232,290,103],[1873,1267,1297,1321,1279,1325,970,1558,143,1766]), ([195,22,86,232,169,137,290,18,103],[1873,1267,1297,1321,1279,1325,970,1558,712,727,1876,758,1851,662,974,807,1889,1795,15,87,153,1816,1714,1566,1857,1002,1888]), ([649,147,194,104,144,169,137,103],[1325,1267,661,807,821,1432,1418,1421,1419,708]),
  ([6,681,648,194,22,360,362,86,84,144,288,432,290,18,103],[1876,1351,1325,1321,1297,1002,1806,1786,1073,1816,1706,743,396,282,234,242,277]), ([681,648,194,360,362,86,84,144,216,288,432,290,18,103],[1873,1876,1792,1351,1325,1321,1297,1536,1892,9,836,228,337,825,1816,393,743,1706,282,396,234,242,277]), ([21,82,86,84,232,103],[1267,1297,1321,1279,1325,970,1873,23,1766]), ([82,22,86,232,290,18,103],[1873,1267,1297,1321,1279,1325,970,1558,1894,1795,15,18,87]), ([362,86,144,169,137,290,18,103],[1873,1267,1297,1321,1279,1325,1886,970,1558,727,1656,712,1876,758,1851,738,1792,1890,954,91,1891,1893,1895,143,153,1816,1795,1566,1856]),
  ([363,232,144,103],[1325,1321,1297,1279,1267,272,1340,954,92]), ([144,169,137,290,18,103],[1873,712,727,1876,758,1325,1321,1297,1279,1267,1886,970,1897,1792,1896,22,1804]), ([87,235,232,18,218],[22,27,1804]), ([22,232,169,137,290,18,103],[1873,1267,1297,1321,1279,1325,970,1899,1558,727,1656,1898,712,1876,758,1851,1890,1895,954,143,153,1816,91,1795,1566,836,1857,1856,1002,661,807,1414,1416,1415,821,1421,708]), ([232,169,137,290,18,103],[1876,1873,1325,1321,1297,1279,1267,970,1558,1899,1900,151,347,25,984]),
  ([23,86,475,472,290,434],[151,347,349,414]), ([105,82,216,288],[1687,1686]), ([100,25,88,104,600,290,103],[1297,1279,1267,1466,1153,794,1463]), ([88,86,472,233,145,216,288,290,18,103],[1876,1279,1538,1902,1816,1903,1851,1106,1873,414,353,1550,31,1904,1414,1863,1634]), ([86,472,233,145,216,288,137,290,18,103],[1279,1538,1335,999,1851,1106,998,1876,1351,1325,1297,1902,1816,1903,1905,146,1860,1410,1414,1634,1863,1867,1508,662,1418,1239,418]),
  ([137,290,299,18,103],[1876,1873,1279,1872,758,727,712,1898,1901,1213,1906,27,32,352,1550]), ([650,84,86,103,46,22,680],[1785,986]), ([472,288,22,290,299,18,103],[1907,1873,1487,1736,1512,1731,1851,1876,1325,1279,1267,1538,1816,1895,1903,414,998,1106,1905,353,1550,31,1904,198,1410,1864,1698,1711,1908]), ([233,100,288,22,290,299,18,103],[1909,1873,1907,1736,1731,1851,1876,1325,1321,1297,1279,1267,1213,1106,1240,1356,1759,989,1843,1727,1848,1903,354,1904,413]), ([432,232,680,473,288,86,88,22,216,290,18,103],[1267,1297,1321,1279,1325,970,1873,1889,1795,1895,153,1851,1566,1888])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s8 : List (List ℕ × List ℕ) := [
  ([232,680,473,288,86,88,22,136,290,18,103],[1731,1876,1895,1727,1911,380,1356,1759]), ([680,288,22,290,299,18,103],[1909,1907,1873,1487,1736,1731,1321,1267,1912,1213,1240,1910,1356,1410,1864,1908,853,639,21,16,665]), ([233,288,22,290,299,18,103],[1913,1909,1907,1731,1876,1873,1325,1321,1297,1279,1267,1213,1240,1910,1634,1356,989,1410,1864,1861,855,1848,987]), ([433,20,232,22,290,18,103],[1876,1873,380,1356,1799,1854]), ([288,22,290,299,18,103],[1907,1873,1487,1736,1731,1851,1876,1297,1279,1267,1909,1913,1914,1656,1895,1889,153,1727,1915,836,1857,1002,1566,1862,1466,550,590,794,1463]),
  ([22,290,299,18,103],[1907,1731,1851,1876,1873,1325,1321,1297,1279,1267,1736,1487,1916,190,1311,989,1759,1843,1761,1727,1848,1895,157,147,1887,413,1799,243,1234]), ([290,299,18,103],[1876,1873,1907,1731,1917,150,151,149,347,25,349,1110,152,350,1790]), ([233,473,216,291,103],[1317,191,1351,1325,1297,1279,1240,1239,1828,419]), ([232,291,103],[1317,191,1325,1321,1297,1279,1267,954,91]), ([291,103],[1351,1325,1297,1279,191,1317,1920,1239,418,419,1919,1285]),
  ([217,298,103],[76,1285,1847]), ([87,362,472,18,103],[1873,32,1779]), ([194,233,144,18,103],[1921,1918,1847,190,1632,1061,1093,380,1922,1876,1873,1351,1325,1297,1279,1239,796,816,418,1340,1792,1816,1903,1923,1878,1788,1410,1864,21,639,1867,681]), ([683,20,6,22,70,85,650],[1508,682,639]), ([233,144,18,103],[1279,1321,1297,1325,1267,1921,1918,1707,1922,1847,190,1698,380,1876,1873,1093,1061,1632,998,1924,272,579,662,1792,1923,1816,1903,1885,1887,146,1860,1410,1867,1908,1925]),
  ([144,18,103],[1921,1918,1922,1279,1321,1297,1325,1267,1707,1851,1876,1873,1847,190,380,661,1698,1926,970,1656,1558,1897,1899,1792,1895,143,153,1816,1795,1566,1857,1856,1002]), ([232,70,20,22,18,103],[1279,1321,1297,1325,1267,1921,1918,1707,1922,1927,1311,1698,1356,1851,1876,1873,970,1656,1804,1795,1895,18,153,1816,1911,1566,1002,1414,1466,550,589,794,1463]), ([86,233,20,84,22,18,103],[1927,1311,1921,1918,1922,1876,1851,1335,1356,1234,1816,1903,1106,1905,1860,1863,1414,1634]), ([233,20,84,22,18,103],[1927,1335,1311,1921,1918,1922,1876,1873,1810,1929,17,32,352,1461]), ([20,84,22,18,103],[1279,1321,1297,1325,1267,1921,1918,1707,1922,1927,1311,1698,1335,1876,1873,1930,970,1804,1928,1895,1806,1816]),
  ([84,22,18,103],[1927,1335,1356,1311,1921,1918,1922,1851,1873,1931,22,23,143,1894,1905,1234]), ([233,22,18,103],[1927,1311,1932,1652,1921,154,1873,16,21,1279,1321,1297,1325,1267,1918,1707,1922,1698,1335,1356,1851,1876,1351,1810,1234,998,1106,1461,1538,1816,353,352,414,1860,1410,1414,1002,1867,1925,662,1418,1239,418]), ([22,18,103],[1921,1873,1325,1321,1297,1279,1267,1932,1933,970,1558]), ([18,103],[1921,1876,1873,1918,1922,1927,1311,1356,1934,150,151,149,347,25,349,1790]), ([217,23,103],[1876,1935,345,1921,140,138,139,1873,1718,29,397]),
  ([289,103],[1876,1935,345,1921,140,138,141,139,1279,142,1447,212]), ([101,680,376,144,22,103],[1921,1935,140,139,1351,1325,1321,1297,1410,1908,662,1418,743,284]), ([144,6,473,458,22,432,104,103],[1937,1715,1706,1786,1921,1935,139,1297,1279,1267,1759,578,661,1566,1158,1002,1938,1466,544,822,794,1463]), ([100,600,104,103],[1921,1935,139,1297,1279,1267,1466,544,822,794,1463]), ([680,101,145,70,6,22,103],[1410,1921,1935,140,139,1267,1908,662,1418,816,1490]),
  ([101,145,103,70,6,22],[1941,1414,1002]), ([168,432,216,103],[1873,1921,1935,141,139,1876,345,140,138,1937,1790,25,1903,1279,415,397,1538,1706,1715,836,1786,1939,1942,1940,1566,578,1396,1398,1399,1166,592,544,579,1400,797,600]), ([577,145,100,169,104,19],[578,545,1396,1398,1399,579,1400,797,600]), ([472,103],[1876,1935,345,1921,140,138,141,1279,1538,414]), ([145,101,6,22,103],[1945,1937,1335,1942,1806]),
  ([577,6,232,169,81,104,103],[1873,25,15,20,1945,1937,1921,1935,140,139,1351,1325,1321,1297,1279,1267,578,545,579,954,797,817,969,748,780,91,1247,1340,1401,1404,1403,630,240,600,1411,1419,1788,1946,301,855,297,987,244,1002,1806]), ([649,144,101,169,22,103],[1410,1351,1325,1297,1279,1267,661,855,987,662,1418,770,419]), ([432,216,103],[1921,1935,138,1937,1903,1945,1876,345,140,141,139,1873,1351,1325,1297,1279,1790,15,25,30,1943,1213,836,1947,1566,1857,1940,1410,1946,1897,240,1461,1948,1002,1938,1908,1519,662,1418,271,770,419]), ([433,103],[1876,1935,345,1921,140,138,141,380,1356,346,1843,415]), ([651,101,103],[1950,1949,1285,76,1351,1325,1297,1279,662,1418,770,419]),
  ([70,101,103],[1921,1935,140,1950,1949,1936,1267,1285,76,1325,1410,855,139,1951,988,1876,345,138,1718,397,1948,1945,1937,1002,339,337,133,411]), ([71,103],[1950,1945,1937,338,136,124,341,410]), ([3,103],[1950,1945,1937,125,122,929]), ([195,103],[1953,1952,1950,1949,1873,1921,1935,140,1876,345,139,138,1718,397,24,34,1945,1937,141,579,544,545,1566,1940,1620]), ([103],[1267,1279,1297,1321,1325,1351,1873,1876,1921,1935,139,141,138,140,345,1937,1945,1950,1949,76,1285,1718,1936,1761,397,19,712,24,1953,1954,1955,744,748,753,282,301,318,297,243,240,984,279,315,1072,831,137,410,999]),
  ([38,96,34,70,6,613,533,685,144,579,605,600,100,104],[1956,1741,1743,599,509,1509,1306,1464]), ([41,461,613,541,144,579,577],[1956,1369,1390,1391,1745]), ([179,37,98,92,525,579,577,600,19,100,104],[1302,1247,1018,1366]), ([35,461,613,541,144,579,577],[1956,1387,1388,1389,1745]), ([178,98,96,613,237,144,579,605,600,100,288,473,432],[1956,1679,599,95,96,1743,1213,1275]),
  ([177,360,681,39,37,288,473,432],[1275,1408,836,1806,1002]), ([24,681,28,16,81,650,33,362,39,218,96,37,269,685,100,288,20,169,473,432],[1956,240,25,1407,1679,1473,1962,1449,690,104,987,712,836,1806,1002]), ([577,600,19,88,84,100,288,20,169,194,473,432],[1956,796,1679,578,545,1944,955,817,960,786,780,803,765,1465,1958,1960,1466,1471,1300,1961,1302,1270,1741,1328,1247,1409,1959,140,1237,1368,1455,444,451,25,1534,1963,447]), ([612,576,288,194,473,432],[803,802,478,271,76,912,1699,836,1016,607,340,909,441]), ([193,609,576,288,473,432],[1701,478,271,76,1699,836,1016,607,340,909,441]),
  ([216,685,237,86,82,650,218,290,37,576,88,84,100,288,169,473,432],[1956,1300,1266,1679,1213,836,93,1857,1739,1256,25,988,987,1002]), ([6,648,681,576,288,473,432],[1857,1002]), ([7,288,74,473,432],[338,337,133,411]), ([649,86,82,650,218,290,37,576,88,84,100,288,20,169,194,473,432],[1956,1407,661,1408,641,807,955,817,690,682,1967,29]), ([179,579,600,19,88,84,100,6,288,20,169,194,473,432],[1956,1964,1679,1391,1389,1466,1302,1270,1409,138,140,1970,1968,1534,816,29,1213,1967,954]),
  ([39,178,576,100,6,288,194,473,432],[1956,1679,1326,1271,1303,887,888,1158,306,1327]), ([680,38,178,146,100,194],[1956,816,691,1407,1411,687]), ([145,693,649,178,100,104],[1415,1416,708]), ([579,600,19,88,84,100,6,288,20,169,194,473,432],[1956,1964,1965,796,1679,1465,1971,1972,1973,1968,661,786,821,765,1974,1743,1745,599,1408,1306,1344,1464]), ([36,602,104,100,605,600,40],[1463,1481,1344]),
  ([649,37,82,576,19,88,84,100,288,20,169,194,473,432],[1956,1300,1266,1679,661,732,1408,207,1302,1270,1409,140,1970]), ([600,19,88,84,100,6,288,20,169,194,473,432],[1956,1679,796,1964,1975,544,542,591,1427,1976,1407,1977,1968,816,691,1302,1270,1409,140,1534,29,1213,1967,954]), ([680,37,144,579,577,19,88,84,100,104,20,194],[1956,1407,1300,1266,578,803,780,817,691,1302,1270,1409,1741,1247,140,1534,1237,25,1455]), ([178,37,237,100,288,194,473,432],[1956,1300,1266,1679,884,96,1213,1269]), ([37,577,19,88,84,100,288,20,169,194,473,432],[1956,578,803,780,960,817,955,1679,1944,545,1266,1300,1979,1980,1302,1270,1409,1741,1247,1328,1237,1368,1455,449,15,30,1963]),
  ([179,36,34,40,605,144,579],[1405,1395,596]), ([45,178,461,613,541,144,579,577],[1956,1393,1394,1745]), ([19,88,84,100,6,288,20,169,194,473,432],[1956,1679,1978,1566,578,545,1944,797,786,803,765,1958,1960,1981,1982,1983,596,1403,1404,1745]), ([144,178,579,461,613,541,605,577,36],[1956,1958,1960,1983,596,1403,1404,1745]), ([178,579,461,613,541,605,577,36,104],[1956,1985,1396,1398,1399,620]),
  ([579,461,104,613,541,605,577,36],[1986,1391,1400,1389,1982]), ([40,144,602,605,577,36,100,104],[1454,1451,594,1393,1392,598]), ([41,602,577,100,104],[578,1306,1369,1390,1166]), ([577,36,18,100,104,20,169,194],[578,797,786,803,765,1987,1169,1989,1988,1396,1398,1399,1166]), ([83,603,578,600,18,20],[546,550,589]),
  ([603,578,600,18,88,84,20],[1991,591,548,552,589]), ([602,605,104,100,600,36],[1976,1427]), ([41,579,605,600,100,104],[1306,1369,1391,599]), ([36,18,88,84,100,288,20,169,194,473,432],[1956,1679,1990,1566,796,1993,1992,1994,1466,1344,1387,1389,599]), ([178,33,20,168,96,290,288,98,18,176],[1956,1127]),
  ([178,176,106,477,104,98],[1956,423]), ([178,176,106,389,96,100],[1956,306]), ([178,176,381,98,96,106],[1956,288]), ([178,176,96,301,100,98,104],[1956,207]), ([178,176,96,104,100,269,106],[1956,109]),
  ([178,176,108,96,541,104],[1956,525]), ([178,176,98,461,100,106],[1956,405]), ([178,176,613,98,104,108],[1956,620]), ([178,349,98,176,108,104,100],[1956,220]), ([178,176,96,237,100,98,104],[1956,96]),
  ([178,176,100,110,685],[1956,692]), ([176,298,301,41,96,98],[1956,1258]), ([610,108,98,176,613,104],[1956,618]), ([610,108,176,98,104,192],[1956,1079]), ([608,610,104,108,98,613],[1956,617]),
  ([24,195,22,576,20,18,288,83,108,360,98,106,100,104,432],[1956,1145]), ([219,39,104,232,98,96],[1956,897]), ([33,219,233,98,288],[1956,1216]), ([234,232,104,96,34,98],[1956,870]), ([19,35,108,106,104,100,98,195],[1956,1475]),
  ([33,176,24,22,578,20,168,290,18,288,98,96,434],[1956,1138]), ([402,400,96,106,104],[1956,869]), ([378,402,43,474,216,192,104,98,177],[1956,868]), ([378,376,98,96,106],[1956,871]), ([378,176,106,192,96,98],[1956,1077]),
  ([474,176,106,477,104,98],[1956,421]), ([474,176,104,98,106,192],[1956,1070]), ([106,474,472,98,104],[1956,1090]), ([33,363,192,98,96,176],[1956,1478]), ([234,176,237,100,98,96,104],[1956,94]),
  ([234,458,176,98,44,217,100,490],[1956,1430]), ([234,232,237,100,96,104,98],[1956,93]), ([458,176,100,98,461,106],[1956,403]), ([458,176,98,100,192,106],[1956,1068]), ([456,458,461,106,98,100],[1956,402]),
  ([298,35,176,96,98,301],[1956,1257]), ([298,176,301,104,96,100,98],[1956,205]), ([298,176,104,100,192,96,98],[1956,1074]), ([298,296,98,301,104,96,100],[1956,204]), ([680,178,100,110,685],[1956,691]),
  ([682,47,680],[1956,879]), ([21,33,176,192,168,290,98,96,106],[1956,1480]), ([72,35,178,288,8,2,66,98,106,104,100,96,194],[1956,1476]), ([682,176,110,685,100],[1956,690]), ([682,680,685,110,100],[1956,689]),
  ([386,176,106,389,96,100],[1956,304]), ([386,384,100,96,106,389],[1956,303]), ([442,176,106,98,96,445],[1956,389]), ([338,176,106,98,100,341,104],[1956,215]), ([232,178,100,98,96,194,104],[1956,884]),
  ([388,178,98,194,100,106,104,96],[1956,888]), ([400,106,194,178,104,96],[1956,883]), ([296,301,178,104,96,98,100],[1956,206]), ([536,178,108,541,104,96],[1956,524]), ([608,178,108,613,98,104],[1956,619]),
  ([33,35,96],[1956,1196]), ([33,23,86,82,88,98,104,472],[1956,1482]), ([536,538,96,104,108,192],[1956,856]), ([35,289,291,96,106],[1956,1479]), ([33,291,98,88,472,19],[1956,1238]),
  ([538,176,104,108,96,541],[1956,523]), ([89,96,100,218,290,20,104,98,18,232],[1956,1191]), ([218,290,232,98,100,104,87,96],[1956,1255]), ([433,35,82,434,86,88,104,98,106,19],[1956,1474]), ([376,106,194,96,98,178],[1956,887])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s9 : List (List ℕ × List ℕ) := [
  ([376,106,381,178,98,96],[1956,287]), ([376,22,96,106,18,98,26,16],[1956,1010]), ([85,39,96,18,104,98,289],[1956,1435]), ([35,579,106,98,104,472],[1956,1483]), ([81,24,20,100,96,98,104,218,18,232],[1956,1144]),
  ([290,218,100,20,96,87,104,98,232,24,18],[1956,1147]), ([608,92,88,108,104,192,98,86,82],[1956,1005]), ([98,178,194,106,472,104],[1956,886]), ([456,461,106,100,98,178],[1956,404]), ([490,176,493,106,98,108],[1956,432]),
  ([106,82,98,104,86,472,90,88],[1956,1017]), ([234,232,100,104,96,98],[1956,1013]), ([218,290,96,98,18,232,578,20,104,100,600,108],[1956,1187]), ([16,22,96,98,232,100,24,18,20,104],[1956,1128]), ([16,24,34,96,104,232,20,22,18,98],[1956,893]),
  ([106,26,22,24,18,98,472,104],[1956,1124]), ([682,649,100,685,145],[1956,1460]), ([610,176,577,104,145],[1956,1496]), ([291,147,96,237,98,176,104],[1956,1500]), ([387,362,23,33,218,235,299,434,379,104,98],[1956,1503]),
  ([177,178,70,685,100,37,6],[1956,1509]), ([33,177,288,178,104,100,237,98,194],[1956,1517]), ([538,176,192,108,104,96],[1956,1526]), ([402,176,104,96,192,106],[1956,1527]), ([22,683,680,84,147,86],[1956,1584]),
  ([651,649,192,147],[1956,1585]), ([376,90,80,86,106,82,98,96],[1956,1604]), ([651,680,147,685],[1956,1645]), ([105,649,192,22,169],[1956,1660]), ([651,233,216,192,147,288],[1956,1670]),
  ([105,288],[1956,1679]), ([22,38,84,650,86,36,680],[1956,1692]), ([608,22,108,192,98,104,24,18,28],[1956,1713]), ([108,178,176,579,613,461,541,144],[1956,1745]), ([233,218,37,18,100,288,20,169,473,432],[1300,1266,2092,1213,1240,1269,1164,2034]),
  ([22,86,650,576,37,84,6,288,169,194,473,432],[1534,1968,661,1408,987,817,1450]), ([179,576,88,84,100,6,288,20,169,194,473,432],[1984,1995,1300,1266,2092,1302,1270,1409,2096,954,2028,2059,2097,148,25,87]), ([178,37,100,288,194,473,432],[1300,1266,2092,2046,1213,1240,1269,955,2006]), ([71,6,288,473,432],[136,124,341,410]), ([649,669,650,37,18,100,20,169],[1407,1300,1408,641,807,675,671]),
  ([88,84,100,6,288,20,169,194,473,432],[2100,2092,1984,1995,1266,1300,2099,1302,1270,1409,2098,2096,578,954,2028,2059,813,2101,1002,1534,148,25,87]), ([218,96,232,98,18,89,100,104,20],[28,33,18,2075]), ([577,36,98,18,100,104,20,169,194],[578,797,786,803,765,1987,1169,1989,1988,1398,1399,1166]), ([577,36,98,89,194,20,18,100,104],[578,797,786,803,765,1987,551,547,555,590,1989,1988,1398,1399,1166]), ([7,288,473,432],[339,1969]),
  ([683,86,22,650,84,70,6],[988,1002,987,684,936,643]), ([176,20,18,24,290,693,690,96,144,100,661,36,658,685,168,682,22,288],[2040,1411,705,686,667,1306,1996,1391,1349,2017]), ([177,690,217,144,36,649],[661,820,1412,1281,705]), ([290,83,176,690,218,96,144,100,36,658,192,168,682,86,22,288],[2092,820,815,2040,1411,705,1306,2034,686,1326,810,667,2038,1834,138,2108]), ([217,218,96,100,36,94,649,137,168,682,86,22,80,84,288],[661,815,2078,666,2092,38,703,820,2109,2040,1411,705,686,1306,1369,1428,88,2110,191,1308,797,600]),
  ([176,381,291,96,144,100,36,685,682],[2040,1411,686,1326,1303,1305,1999]), ([666,34,144,46,36,192],[812,673]), ([83,475,472,195],[381,191,138,148,153,351,412]), ([85,667,195,649],[662,191,77,21,139,639,642,671]), ([33,35],[1365,2052]),
  ([20,136,28,26,24,22,35,192,18],[1386,1345,1344,2077,1387,1296,395,1137,590,2030,1486,1485,1298,1566]), ([577,137,35,578,82,168,84],[1387,1386,1344,1296,1819,1485]), ([433,137,35,192,434,82,168,84],[1344,1296,1345,357,356,1346,397,2030]), ([46,144,36,192,18,195,82,94,168,84],[672,812,381,479,579,272,77,673,1345,1296,1344,1386,1387,2116,853,666,15,25,30,240,449,2077,20,1137,2117,244,35,453,2118,2119,1234,1243,2066,313,750,1442,1277]), ([682,176,110,100,192],[815,2040]),
  ([600,20,99,36,18,195,84],[1344,1306,1392,579,876,1611,1992]), ([602,34,40,44,144,36,192],[795,594]), ([472,26,22,24,99,18],[1306,412,1539]), ([600,20,603,18,195,84],[579,1611,1992]), ([458,42,34,38,144,36,192],[764,399]),
  ([144,36,649,18,195,82,94,168,84],[672,661,812,381,191,579,77,2120,1410,1411,1412,675,1392,1303,1306,1344,1350,1521,1083,2121,684,150,352,2123,2124,22,2125,2126,395,160,356,1566,1819]), ([36,649,18,195,82,94,168,84],[672,661,812,381,191,77,2127,1414,1416,1415,675,2121,1355,1309,1396,684,22,155,150,352,2122,2124,1566]), ([649,18,195,82,94,168,84],[672,661,812,2128,1406,1300,1407,1408,675]), ([86,22,20,177,37,648,18,195,82,168,84],[1269,1301,1268,1300,1266,1406,662,191,77,1534,1634,2073,2058,88,30,2066]), ([22,20,145,177,37,648,18,195,82,168,84],[1337,1399,1269,1301,1268,1300,1266,1406,381,191,77,2130,155,17,2059,1106,1810,2125,794,1427,352,313,750,1442]),
  ([23,192,37,648,195,82,94,168,84],[1406,1300,1407,672,812,675,1269,1301,1268,1266,191,77,150,151,25,684,88,815,2041,2073,1634]), ([21,22,216,288,37,648,195,82,168,84],[1268,1300,1266,1406,662,77,22,1833,1534,2073,1634]), ([400,40,602,26,16,24,22],[313,1694]), ([600,87,144,20,22,177,192,37,18,195,84],[1266,77,1268,1406,1300,191,2059,381,352,17,155,1269,1301,272,2125,794,1427,1101,1366,1387,2134,1810,1327,1332,245,384,761,386]), ([361,34,26,16,87,144,22,177,192,18,362],[1327,1323,1332,245,384,761,386]),
  ([192,37,18,195,82,94,168,84],[1407,1268,1300,1266,1406,2129,381,191,272,77,672,812,675,1301,1269,2132,2133,2131,2130,155,17,352,2059,2135,1106,1388,1390,2136,1810,313,750,1442]), ([87,20,22,193,104,98,96,100,18,195,84],[190,76,271,381,191,77,155,17,352,2059,1061,1810,2125,794,1427,2134]), ([22,193,37,648,18,195,82,168,84],[190,76,1268,1300,1266,1406,662,191,77,2133,2138,1534,1634,2073,2058,88,30,2066]), ([37,18,195,82,94,168,84],[2129,191,77,1406,1266,1300,1268,2137,76,190,2139,150,151,25,684,88,1452,2073,1634]), ([216,233,288,474,682,298,36,648],[2092,1634,814,2037,685,1326,1272,1271,1303,2024,1213,1093,1348,2034]),
  ([177,98,217,288,474,402,386,234,682,36,648],[76,747,815,1428,2092,866,1287,1345,1346,1388,1453,2024,2106,1968]), ([98,217,288,474,402,386,458,234,682,298,36,648,666],[76,751,815,731,812,1428,2092,2142,1813,1448,686,1283,2032,1716,2034]), ([217,288,474,378,402,386,458,234,682,298,36,648,666],[2092,76,1428,742,768,2143,1306,1344,1350,1539,417,866,1283,1355,1396,2085,2106,1322,1336,281,1158]), ([99,192,288,474,682,36,648],[768,815,1303,1306,1344,1350,1539,417,1355,1396,2106,1968,2037,685]), ([34,38,98,232,104,234,36],[2015,1277,1365,970]),
  ([680,38,685,682,36],[2037,685]), ([681,473,432,648,288,576],[1968,2106]), ([38,192,232,288,474,234,682,36,648],[2145,815,2092,2146,1345,2024,2023,2147,1346,1388,2148]), ([192,232,288,474,234,682,36,648],[2092,2145,2149,1272,1271,2073]), ([39,232,104,234],[1272,1271,1303,2073]),
  ([680,38,682,36],[814,2037,685]), ([98,472,232,104,234,90,88,86,36,82],[2151,2146,2072,1345]), ([288,474,378,402,386,458,234,682,90,298,88,86,36,648,666,82],[2092,2144,2141,2150,578,380,2151,2152,2148,2153,1306,1539]), ([99,38,289,474],[190,768,1306,1344,1350,1309,417]), ([35,98,289,474],[190,1345,1386,1298,2023]),
  ([177,104,38,289,474,378,402,458,234,36],[2155,2156,190,866,2019,1313,2126]), ([104,38,289,474,378,402,458,234,682,298,36,648,666],[2155,2156,2152,190,768,742,751,815,812,2157,1813,1448,2023,686,1322,1336,1357,1310,281,2034,1073,1277,1283,1002,416,836]), ([105,289,298],[190,1638,1312]), ([23,18,195,82,94,168,84],[2140,2129,191,272,77,672,150,151,25,1110,238,684,88,397,299,105,316,280,415,2154,190,959,2159,2158,1304,1449]), ([39,289,474],[190,1326,1303,1274,1304,2023]),
  ([98,472,232,38,104,474,234,36],[2146,2024,1345]), ([472,232,36,38,104,474,234],[2162,1306,1539]), ([105,38,234,36],[1386,1280,1263,2092,1312,190,989]), ([432,473,377,360,216,681,648],[1073,836,1002]), ([41,237,104,234,176,98],[1278,1277,2026]),
  ([89,24,289,22,20,290,218,18,235],[161,18,86]), ([474,40,360,216,576,233,34,145,104,192,176,98,38],[2023,768,1352,1357,416,1234]), ([71,297,609,432,8,576,504,216],[9,5,335,1700]), ([600,100,20,36,195,104,98,18,84],[2125,1481]), ([22,36,685,179,86,680,38,84],[2152,2093,2086,1413,687]),
  ([682,680,38],[1452,2152]), ([600,18,578,98,88,100,20,104,36,84],[1481,1992]), ([578,603,600,19,88,84],[544,542,591]), ([600,100,98,19,88,104,36,84],[1481,823,796,2174,1994,1466,1387,1389,599]), ([35,605,178,579,601,100,98,288],[2092,1345,1387,2065,600,1346,1388,1566]),
  ([433,177,34,178,194,100,98,19,288,36,84],[2092,380,1348,1353,1358,955,744,2126,2083,284,1363,345,343,344,346,397]), ([41,576,177,178,194,601,100,98,288],[2092,1277,1281,2046,1106]), ([576,432,177,34,178,194,601,100,98,19,88,288],[2092,1566,2069,769,1326,1352,2178,418,416,1362,345,344,414,343]), ([177,605,178,579,100,98,19,88,288,36,84],[2092,2175,2176,579,2177,2179,1390,1394,1399,1404,596]), ([605,178,579,100,98,19,88,288,36,84],[579,2092,2175,2176,2180,600,1393,1366,1369,1403,596,1398,1378,1528,779,490]),
  ([178,579,100,98,19,88,288,36,84],[579,2092,2175,2181,797,578,271,76,380,1061,1691,829,1566,2046,816,857,2069,769,1271,1277,1365,1329,1533,1345,418,2172,743,1362,2089,1289,281,345,343,344,988,25,279]), ([86,22,38,576,145,685,179,601,100,288,36,84],[2171,1537,2078,1417,987,1579]), ([219,145,146,237,38,40,576,34,179,288,601,36],[1265,1288,91,1106]), ([217,33,23,84,218,389,90,86],[1365,1262,1322,25,1264,29,2042,299]), ([99,145,146,477,38,40,576,34,288,601],[1350,1355,418,1566]),
  ([360,401,537,216,504,8],[1249,1250]), ([25,82,86,218,235,232],[30,33,31,87]), ([194,684,601],[816,817,1691]), ([85,649,683,650,22,218],[21,639,642,682]), ([472,26,24,234,18,232,38,36,22,104],[2163,412]),
  ([145,474,433,104],[380,768,1355,1358,1357,2022]), ([98,474,433,36,234,232,104],[380,2151,2146,1345,1346,2023]), ([36,234,232,24,18,87,434,22,576,288,601],[2092,2151,352,2191,1566,380,356,413,768,2192,2193,1306,1344,1350,417]), ([232,24,18,87,434,22,218,576,288,601],[22,2092,1804,2194,1406,1266,1300,2073]), ([37,237,234,217,98,104],[1406,1266,1269,2026]),
  ([96,100,301,237,298,234,217,87,98,24,18,22,576,288,601],[2092,2196,1428,829,857,908,832,2026,1287,1264,1281,201,1345,1346,1566,2077,352,381,1347,2039]), ([472,35,87,98,24,18,22,104],[1345,2077,352,381,1347,2069]), ([100,298,234,136,192,217,87,98,24,18,22,576,288,601],[2092,953,2196,731,1428,2197,1277,1365,1283,90,1345,1387,2198,1566,1346,2023,413,352,381,1347,797,600]), ([233,87,218,98,24,18,22,576,288,601],[17,22,2092,1106,1061,37,846,1428,197,953,731,2196,2199,1262,1278,1296,1284,201]), ([41,217,237,234,98,104],[2166,1281]),
  ([360,473,8,66,2,72,288],[919,909,410]), ([435,40,144,176,192,32,108,100,98,104],[381,1532,797,600]), ([434,475,433,87,24,18,22],[352,356,413]), ([35,87,98,24,18,22,576,288,601],[2092,1345,1296,1387,2198,1566,380,1346,2023,2204,381,1347,797,600]), ([179,433,477,461,237,435,100,176,87,98,24,18,22,576,288,601],[2205,2092,1364,1354,1359,1349,1471,419,2026,1282,1899,2200]),
  ([433,477,461,237,435,100,176,87,98,24,18,22,576,288,601],[2205,2092,2206,1997,2006,1357,1362,1471]), ([178,472,477,605,435,100,176,34,98,104],[600,1997,1369,1326,1352,1362,418]), ([435,192,100,176,87,98,24,18,22,576,288,601],[2205,2092,381,955,797,765,770,2207,1566,2208,1364,1354,1349,418,1277,1282,1308,2200,2059]), ([218,434,87,98,24,18,22,576,288,601],[2200,2195]), ([41,605,219,100,176,98,104],[1369,1282,600])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s10 : List (List ℕ × List ℕ) := [
  ([178,557,525,605,237,219,100,176,34,98,576,288,601],[2092,2211,600,2006,1393,1366,1289,490,1259,1528]), ([192,100,176,87,98,24,18,22,576,288,601],[2205,2092,2209,2210,77,955,797,732,780,788,2211,2212,1270,1276,1265,1294,203,2184]), ([434,100,176,87,98,24,18,22,576,288,601],[829,857,2213,271,380,76,1533,832,908,2202,1061,2205,2092,352,2210,2077,1688,77,1322,1326,1352,954,283,1294,1289,2006]), ([178,477,685,435,680,100,176,98,104],[2007,1997,1407,1411,1326,1362,687]), ([100,176,87,98,24,18,22,576,288,601],[2205,829,857,908,832,2092,2213,271,1061,1691,2202,2214,381,2189,769,2215,1364,1354,1349,418,1277,1282,1308,2059]),
  ([146,685,101,576,288,601],[1410,1406,1272,687,688,1537,1414]), ([218,101,87,98,24,18,22,576,288,601],[1406,1278,1272,1262,2205,2200,1899,970]), ([101,87,601,98,24,18,22,576,288],[2218,77,1290,2189,2217]), ([33,237,219,177,100,98,288],[77,2092,1265,2083]), ([41,219,177,100,98,576,288,601],[77,1282,2178]),
  ([232,36,38,40,219,146,177,100,34,98,288],[77,954,2220,91]), ([36,38,219,146,177,100,34,98,576,288,601],[2221,77,2222,1106,1061,2014,1287,955,92]), ([37,219,177,100,98,576,288,601],[77,2092,1266,1270,1269,2046,1106]), ([219,146,177,100,34,98,576,288,601],[2092,77,2224,2223,1326,1348,1276,2069,1566]), ([218,87,98,24,18,22,576,288,601],[2219,2205,2092,22,17,2200,1899,2075,1456,2146,1266]),
  ([87,98,24,18,22,576,288,601],[2092,2205,2219,2216,2226,77,2225,1294,1289,1293,2046,1106]), ([219,147,100,98,576,288,601],[2092,77,1294,1289,2046,1106,1061,1293,955,2006]), ([137,168,36,38,650,96,217,218,100,86,22,576,288,601],[36,35,2093,1579,1537,2111,643]), ([20,36,38,34,650,434,290,179,235,685,96,233,176,218,100,98,24,18,22,576,288,601],[1061,2092,2034,1106,2227,1164,2229,86,1848,16,2030,2183,1352,2126]), ([21,290,235,217,218],[143,24,1833]),
  ([85,20,235,217,218,24,18,22],[16,36,86]), ([106,434,290,235,299,233,176,218,100,98,24,18,22,576,288,601],[1106,2231,2232,1164,1061,2227,2092,2030,1848,35,38,199,351,355,2077,1566]), ([194,96,233,176,147,100,98,24,18,22,576,288,601],[1061,2092,2034,1106,2228,2227,2189,955,2026,2006,2080,1364,1421,2231,1164,2232,1579,1450,2233,1326,1345,2230]), ([176,168,235,96,233,147,100,98,24,18,22,576,288,601],[1061,1106,2228,2227,2092,2034,2234,191,381,662,1719,2233,2232,1326,1579,2172,815,1450,2040,1537,1411,2078,855]), ([651,144,36,38,177,192,147,100,576,288,601],[662,1432,1421,1419,2189,1537,2036]),
  ([84,650,144,36,38,177,168,192,86,22,576,288,601],[2093,1579,1537,815,686,1412]), ([85,235,217,218,24,18,22],[21,2232]), ([177,168,84,233,147,100,86,22,576,288,601],[1061,1106,1275,1269,1287,2236,2237]), ([682,144,38,36,176,192,100],[815,2040,686,1411]), ([168,235,233,147,100,98,24,18,22,576,288,601],[2228,1106,2238,1061,2227,2239,2235,1266,1271,1283,2240,1579,2086,2087,1537]),
  ([235,233,147,100,98,24,18,22,576,288,601],[1106,2228,2241,712,19,24,86]), ([176,234,86,18,20,24,136,98,169,192,217,147,100,22,8,66,2,72,288],[2092,953,2201,2196,1428,2026,1365,1283,1339,1381,989,1345,1387,2023,2030,1166,2203,413,1723,590,243,351,450,2202,2072]), ([18,98,169,233,147,100,22,576,288,601],[1106,2228,24,34,712,1061,829,857,908,832,2092,2227,2242,1428,953,2196,2243,1287,1433,2236,1537,2172,681,2093,639]), ([179,475,86,19,169,147,576,288,601],[1364,1405,346,1562,1566]), ([106,86,176,19,98,169,192,147,576,288,601],[2092,2023,2245,1997,770,579,381,1562,346,1566]),
  ([579,178,176,98,192,147,100,104],[579,1403,797,600]), ([195,683,86,19,169,147,22,576,288,601],[191,662,139,987,2086,1537]), ([144,36,38,86,176,98,169,233,147,100,22,576,288,601],[2244,1061,2246,1362,346,343,345,1341,1352,1345,1322,1106,2228,24,19,712,829,857,2240,2248,744,748,282,301,297,243,240,999,279,1073,1071,831,276,275,223]), ([36,169,22,576,194,86,176,19,98,233,147,100,288,601],[1061,2246,1326,1106,955,2189,2092,2249,1283,2006,2080,2183,139]), ([169,22,576,194,86,176,19,98,233,147,100,288,601],[2228,1106,1061,955,1239,2189,2092,2246,34,24,1326,1345,1352,1362,346,1566,2250,1266,1450,2006,2080,1421,2245,141,139,987,416,1535]),
  ([37,168,22,576,237,685,86,176,19,98,147,100,288,601],[2092,1266,1450,2006,2080,1421,139,1579]), ([179,290,84,36,168,22,576,685,86,176,19,98,192,147,100,288,601],[141,138,2092,1364,1405,345,1511,544,415,2010,592,2023,1393,1387,1369,1326,2123,2183]), ([290,84,168,22,217,576,237,477,685,86,176,19,98,192,147,100,288,601],[2252,2092,138,141,2253,1997,2247,2006,1345,544,1371,1277,1283,592,2123]), ([291,168,217,237,477,176,19,98,192,147,100,104],[1320,2080,1997,2247,1371,1271,1277,1283,1345,1362,1521,1511]), ([22,576,194,86,176,19,98,233,147,100,288,601],[1106,1061,955,1239,2189,2092,2251,2255,139,2254]),
  ([576,194,86,176,19,98,233,147,100,288,601],[1061,753,955,1239,2092,1106,2228,2256,26,28,25,29,2255,138,1110,88,2034,1428,2201,1365,1329,1283,1339,318,238,316]), ([96,290,168,23,237,176,98,192,147,100,104],[2034,2006,1110,1294]), ([579,176,98,192,147,100,104],[1405,2247]), ([194,86,176,19,98,233,147,100,288,601],[2092,1061,2259,543,542,544,1239,2257,545,612,2079,2010,1393,1387,1369,1521,1326,2023,1997,415,1364,345]), ([434,578,104,168,577,176,19,98],[543,542,578,345,344,1511,415,2079,2010,2023,1393,1387,1369,1326,1521]),
  ([104,168,577,176,19,98,147,100],[578,2259,2261,381,1364,1362,770,1997]), ([105,577,19,147],[1318,1402,138,140,141,1573]), ([577,176,19,98,147,100],[578,2263,2259,2262,545]), ([106,178,290,86,192,578,104,169,176,19,98,147,100],[142,139,543,2264,2023,2246,1997,2175,770,1266,1407,272,381,662,2021,2121,346,1562,2106,2100,2107,875,239,1158]), ([473,195,432,178,290,86,192,88,104,169,576,176,19,98,100],[662,77,142,139,1566,2106,2175,2100,1266,1407,2006,2121,953,2107,839,29,1213]),
  ([23,235,601,195,288,84,169,576],[77,839,29,1106]), ([195,178,290,86,192,578,104,169,176,19,98,147,100],[2265,1362,346,1352,1345,1326,142,139,543,544,2264,2266,1562,768,416,1277,1369,2006,1018,953,2267,2248,815,2172,1450,1537,2240,2078]), ([178,290,86,192,578,104,169,176,19,98,147,100],[142,139,543,2264,2265,1326,1345,1352,1362,346,2268,817,955,770,2007,2006,1407,1277,2175,1566,1562,416]), ([601,194,290,192,104,169,176,19,98,147,100],[770,955,817,2259,140,2269,1364,346,1421,1385,1294,142,139,543,542,2264,2246,1566,2260,2245,1326,1345,1352,416,1277,1369,2166,2084,1739,2188,25,442,449,20,515,807,1537,1535,2171]), ([474,235,34,40,194,432,218,288,84,86,290,88,82,192,104,169,576,176,98,100],[770,2023,1326,1352,416,417,2106,2102,1336,20,24,2168,1739]),
  ([194,290,192,104,169,176,19,98,147,100],[2259,140,2269,1364,346,1294,142,139,543,542,2264,955,797,2270,2175,2174,1266,1427,1451,2026,2271,1562,2106,2102,20,24,1739,1213]), ([473,235,683,195,432,650,218,288,84,86,169],[2106,2100,2107,839,29,1213]), ([472,34,40,434,86,578,192,104,19,98],[345,543,542,2072,1562,1326,1352,768,416]), ([600,195,650,218,434,288,84,86,578,192,104,169,176,19,98,100],[346,543,2175,2174,1266,1407,795,1427,1451,2121,2274,2273,953,2026]), ([234,96,192,104,176,98,100],[953,2026]),
  ([290,192,104,169,176,19,98,147,100],[2259,2264,140,139,142,2269,1364,1294,1421,346,2272,2275,2246,1566,1326,1345,2274,1277,2276,2267,2248,815,1450,2183,2240]), ([682,473,432,36,107,97,693,178,192,104,576,176,100],[1271,2172,2240,1283,1336,1974,836,1002,13,230,1016]), ([85,683,473,432,362,218,650,169,576],[21,26,639,682,712,738,836,1925,13,230,1016]), ([71,6,601,84,683,473,432,86,218,38,650,36,169,576],[341,1016,536,13,537,538,29,588,2093,987,632,634,679]), ([23,84,473,432,86,34,362,218,32,40,38,36,88,82,169,576],[25,29,239,984,1234]),
  ([6,22,601,84,683,473,432,86,218,38,650,36,169,576],[2280,2107]), ([192,104,169,176,19,98,147,100],[2264,2259,542,543,2277,191,1320,817,955,797,821,765,2007,2006,600,2003,1407,1419,1271,1277,1365,1329,1289,1339,1387,1362,345,344,346,2274,2278,2279,2175,2281,987,2282,836,338,339,337,1283,411,2126,537,540,534,396,587,393,632]), ([291,578,472,42,40,38,104,19,98,147],[191,1320,769,2069,1345,1362,416,344,1562]), ([680,86,685,20,22,38,147],[2172,2089,681,2086,639]), ([107,477,445,381,237,685,648,20,24,136,22,18,144,40,290,36,38,34,192,169,147],[1322,1352,1362,1341,90,386,282,417,2126,1727,86,1738,1734,413,233,232,354,279,1073,1071,2285,1002,337,226,276]),
  ([217,17,177,169,147],[19,1293]), ([433,477,24,136,22,18,144,40,38,34,177,169,147],[1353,1363,354,417,413]), ([17,377,401,473,432,177,169,147],[2287,1519,1342,235]), ([87,19,147,194,472,104],[140,344,1320,1315,1362,2069]), ([578,603,84,600,19],[2174,543]),
  ([100,605,600,19,84,147,36,104],[1465,1993,2291]), ([83,434,475,472,22,290,18],[153,351,412]), ([235,681,233,650,218,290,21,288],[143,2231,1833,1634,638]), ([680,21,38,86,147,84],[2172,683,637,662,2089,816]), ([433,192,35,84,434,82,137],[2119,758]),
  ([433,137,434,35,82,84],[380,2296]), ([649,18,195,82,21,84],[662,637,638,2129]), ([35,602,600,104],[1296,1344,1387,1101]), ([101,666,34,649],[661,1406,1410,1414,2113]), ([99,602,600],[1438,2299,794,1427,1392,1300,876]),
  ([195,84,31,136,659,235,649,20,18],[77,662,1722,641,640,666]), ([84,31,136,235,649,101,38,36,20,18],[1262,661,1410,1414,853,2302,817,688,2087,1290,641,640,1722,666]), ([136,667,649,101,38,36,34,40,20,18],[1262,661,1414,989,671,2303,639,2115,1418,955,92]), ([144,669,605,651,649,40,34,36],[661,2087,1636,596,674,1393,1392,1410,1413,1412,600]), ([577,137,83,179,145],[554,1400]),
  ([146,237,685,216,648,46,32,38,288,40,34,36],[91,687,1634]), ([683,195,649,22,86],[662,77,2190,987,684,936,643]), ([682,649,192,46,38,36],[815,855,1414,2078]), ([47,682,649],[661,815,1410,1411,1412,2040]), ([602,176,144,98,100,36,192,104],[795,1451,1166,1393,1369,594]),
  ([109,605,146,144,36],[1393,1387,1369,596]), ([690,40,144,36,46,192],[820,705]), ([82,18,578,577,650,603,667,168,84],[672,1819,637,640,671]), ([18,168,84,578,577,667,290,650,603],[2314,554,143,153,550,590]), ([168,84,603,578,577,667,290,650],[2315,138,543,544,592]),
  ([169,578,577,650,603,649],[638,545,1169]), ([577,84,667,290,177,147,603,649],[661,2087,1404,2317,2316]), ([666,176,98,34,144,36,192],[812,2113,1813]), ([136,290,218,683,84,168,299,650],[1110,936,1487]), ([219,176,104,98,96,100,147,192],[77,1294,955,2006]),
  ([291,176,104,98,96,147,192],[191,2080,955]), ([85,22,290,218,299,650,649],[144,642,16,139,31,197]), ([298,32,38,34,40,144,36,192],[731,201]), ([682,38,36,649],[661,2310,2309]), ([219,98,176,147,192],[1292,1290,1289,2321]),
  ([23,443,434,362,218,168],[27,349,236,347,385]), ([137,84,577,168,578,603],[1819,554]), ([99,147,649,85],[661,2087,642,639,636,1300,1303,1315,2325,149,682]), ([147,649,176,85],[661,2087,2329,2326,26,2190,815,2310,1450,2309,1272,1271,1274,2034,2322,2323]), ([577,578,362,627,194,137,216,233,16,288,18,20,24,22,475,403,100,36,98,104,168],[2105,554,556,626,1118,246,313,1810]),
  ([218,290,22,682,98,649,176,85,168],[2330,1636,661,815,1450,2310,2309,1271,139,2064,144,154,1272,2078,2311,2276,2034,1326,2023,2085,16,2323,1558,2238,197,662,797,955,813,805,2312,2006,674,628,2010,1328,1389,2331,1106,1991,1121,589,1118,552,313,612,1810,245]), ([219,39,98,192,176],[1272,1326,77,1276,765,2003]), ([291,144,96,100,682,192,176],[815,1450,191,2112,744]), ([682,98,649,176,85,168],[661,815,2310,1450,2309,1272,1271,2078,2333,2334,26,2332]), ([39,36,22,98,649,176,85,168],[2335,2330,1636,661,1326,1272,1271,2333,2085,2023,2034,2276,21,16,31,2190,662,797,955,813,805,2006,1417,1305,1328,1413,2311,2312,139,1254,1558,674,628,2010,2238,197,1389,2331,1106,1991,1121,589,1118,552,313,612,1810,245]),
  ([179,651,38,36,146,649],[661,662,817,1417,1413,688]), ([100,178,693,605,36,98,146,649,176],[1636,1974,600,2312]), ([651,38,36,98,146,649,176],[1636,661,662,797,744,821,770,2337,2338,1997,1262,1296,1414,1469]), ([650,22,683,649,85],[639,642,682,636]), ([36,22,98,649,176,85,168],[2335,2340,2330,2336,2339]),
  ([22,98,649,176,85,168],[2335,2330,1636,661,2340,662,955,2341,1406,1266,1409,2006]), ([37,237,219,98,104,176],[1406,1266,1270,2006]), ([107,288,216,145,233,34,40,477,38,146],[1352,1357,418,1213]), ([42,443,8,288,216,145,233,34,32,40,179,477,405,38,23,146,168],[319,418,1810,1049,1338,1359,237,238,236,347,385]), ([443,8,168,288,216,145,233,34,32,40,179,477,405,38,23,146],[2345,1333,1354,237,238,236,347,385]),
  ([100,291,219,23,98,146,649,176,168],[1636,661,77,955,2343,770,788,762,821,786,753,732,797,2333,2338,2211,1265,1299,91,202,92,1288,1314,1698,1000,1025,2344,2346,2044,1371,1329,1259,1334,520,319,2187]), ([98,649,176,85,168],[2330,1636,661,2342,26,149,77,2333,955,2343,2347,1262,1278,1296,1414,92]), ([195,683,649,85],[77,662,26,2190]), ([649,176,85,168],[661,2330,2348,1392,1300,1303,1306,1344,2325,2349,797,770,596,595,1309,1396,2186]), ([99,40,34,145,146,477,605,36,38],[1392,1350,1309,1355,1396,595,418,1566]),
  ([6,650,683,85,22,70],[1925,636]), ([433,179,169,145,23],[1359,350]), ([577,20,100,98,194,36,169,104,145],[2104,1944]), ([67,432,6,2,473,288],[340,134,410]), ([9,66,70,609,576,288],[137,538,608]),
  ([66,6,360,609,473,576,288],[1806,1701,2356,2202,607,540]), ([6,360,609,473,576,288],[1701,2357,134,539,607]), ([360,609,288,473,576],[2358,133,130,919]), ([361,16,24,362,33,22,192,169,104],[1365,1322,1323,243,738,2085,314]), ([612,85,22,24,82,86,192,608],[803,800,579,191,139,609,552,551,611])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s11 : List (List ℕ × List ℕ) := [
  ([92,88,40,34,38,82,86,192,608,104],[611,801,613,1393,1392,2068]), ([579,147,108,98,608,104],[579,1405,802,2051]), ([578,22,24,108,98,93,192,608,104],[544,552,2094]), ([145,168,433,88,82,86,179,23,104],[1359,2192,349,415]), ([402,400,40,192,104],[751,1442]),
  ([232,82,88,80,84,41,86,104],[1306,1277,1278,2073,87]), ([433,145,104,88,82,86,179,23],[2365,2353]), ([35,472,82,88,179,23,98,86,104],[1345,1347,2072,349]), ([21,650,683,235,233,84,290,218,86,288],[2294,637,683]), ([19,169,233,578,290,108,98,100,216,288],[2092,545,544,1106,1018]),
  ([600,20,18,84,578,108,98,100,88,104],[1101,1992]), ([602,233,41,288],[1369,1306,1278,2092,1101,1989,1061,1106,1166,1281]), ([217,21,290,218,41,104],[1306,1277,1278,76,1281,2231,2276]), ([77,504,521,576,8],[535,541,436,482]), ([195,218,85,576,87,18,290,299,98,24,216,233,288],[1708,1698,150,1487,998,2092,272,381,662,241,245,356,2323,2352,1234,1634,2172,2077,1326]),
  ([39,179,137,22,87,18,176,192,98,24,216,233,288],[2092,1326,1349,2023,356,352,412,1213]), ([650,38,6,218,85,22,290,299,216,233,288],[998,2323,2352,1634,2172]), ([218,85,576,87,18,290,176,192,41,24,216,233,288],[1106,150,1277,1306,1278,2092,2034,1369,1708,1487,1698,2376,797,817,599,2377,2378,1421,1409,1413,2339,687,1634]), ([219,176,192,41,104],[1306,1278,77,2211,797]), ([651,38,179,685,98,176,216,233,288],[1421,1409,1413,2339,687,1634]),
  ([600,578,603,84,18,20],[1121,1992]), ([179,193,100,38,216,600,98,218,579,87,290,288],[271,2092,1465,579,796,1994,17,155,150,1395,1389,595,1266,2059,1239,1240,1810,418,752,1442,1333,313,241]), ([100,178,193,38,176,600,98,218,579,18,20,22,87,288],[579,796,2092,1994,1465,600,1973,1632,1804,954,1457]), ([232,101,38,218,18,20,22,87],[1406,1296,1278,1262,1804,970]), ([178,193,46,38,176,216,600,98,218,579,18,20,24,22,87,288],[271,17,579,2092,2384,1278,1406,2385,1239,1632,1810,1997,816,752,1442,687,313,1341,241]),
  ([193,46,38,176,216,600,98,218,579,87,290,288],[579,796,140,145,155,150,2386,1395,1389,1391,1405,2383,595,1406]), ([179,192,38,176,98,218,579,87,290,288],[579,803,797,140,145,155,150,2092,1395,1389,1391,1405,1741,615,1400,1701,2227,595,1406,1266,2034,2276,2059,1708,846,998,1233,1698,607,1811,539,1702]), ([192,38,176,98,218,579,87,290,288],[579,2092,803,770,2388,2004,1997,1393,1387,1369,1403,1743,1352,1336,615,1398,418,2359]), ([38,176,98,218,579,87,290,288],[140,145,155,150,2389,578,76,2227,2387,1410,2383,2384]), ([176,98,218,579,87,290,288],[579,140,155,150,2092,2390,1326,1272,1271,2059,1239,1997,2022,1349,2204,352,413,2077,37,1213]),
  ([472,106,146,40,34,179,38,98,194,18,24,22,87,104],[769,2077,418,241,1333]), ([145,473,179,38,177,579,288],[1405,1391,1389,1395,579,1337,1358,1400,2359,1965,615]), ([193,609,473,288],[578,380,1966]), ([473,179,38,177,579,288],[579,2393,1741,802,2394,803]), ([600,41,194,178,98,104],[1369,1278,796,599]),
  ([41,194,24,22,18,178,98,87,288],[2092,1278,1277,1369,2046,2396,1061,2227,797,1390,600]), ([577,179,288,41,194,22,18,38,87],[1306,1280,1308,1278,1277,1282,2059,2373,22,1370,1391,1369,578,1390,1169,817,780,493,2034,2010,2084,1516,1530,1708,2328,2381,1698,2378]), ([192,176,85,576,290,218,288,41,24,22,18,87],[1306,1280,1278,1277,2059,22,2276,2379,846]), ([176,288,41,194,24,22,18,38,87],[1306,2397,1282,22,1391,1280,1308,1278,1277,2059,2373,2398,2227,2382,2399,271,76,1632,999,998,2172,816,2352,2381]), ([193,70,85,233,179,288,194,22,38],[271,1632,999,2172,816,2352,1421,1409,1413,687]),
  ([651,685,216,233,179,288,38],[1421,1409,1413,2337,687,1634]), ([6,650,685,216,85,233,288,22,38],[998,2352,2172,1256,1634,2325]), ([288,41,194,24,22,18,38,87],[1280,1306,1277,1278,2397,1282,1308,1391,22,2059,2373,2398,2227,2382,2400,1281,998,2401,817,2402,2403,133,130,131,7,84]), ([41,194,24,22,18,38,87],[1278,1277,1306,1280,1369,2404,190,1307,797,2034,2380,600,17,22,1308,197,160]), ([298,176,96,104,98,289,40,38],[190,731,2034,2032,1262,1406,1310,2324]),
  ([107,363,381,34,144],[1322,1469,1341]), ([219,179,34,36,144,192,40,38],[77,1294,1265,955,92]), ([537,360,401,504,216],[2187,13,11,438,439,513]), ([33,541,194,178,177],[1322,1365,1263,1366,1323,1367,1264,2048,2050,2409]), ([25,86,290,299,218,289],[157,1834]),
  ([17,539,86,147,218,536],[18,15,873,516,785,444,1382,1383,1385,1381,2050]), ([507,541,147,536],[1382,1383,1385,1381,2050]), ([506,29,539,86,536],[450,451,449,516]), ([507,147,536],[479,2413,785]), ([540,24,22,86,506,536],[785,783,873,2414,514]),
  ([539,24,22,86,147,218,536],[2415,2412,2414,514]), ([400,192,90,80,88,104,86,40],[2366,315]), ([234,232,104,98,96],[2015,2073,1296]), ([232,82,84,80,88,98,96,104,86],[87,2419]), ([472,474,90,82,23,88,98,179,104,86,144,40,38],[2369,2072,767,417,1352]),
  ([472,434,144,38,179,90,40,290,23,88,86,98,104],[148,1902,2421]), ([434,144,38,179,90,40,290,80,216,288,23,88,86,98,96,233,104],[148,2422,1213,1093,350,415,316,768,751,1443,2085,1346,1353,417]), ([144,38,104,179,90,40,290,80,216,288,23,88,86,98,96,233],[2423,381,1364,1347,1354,1239,419]), ([38,179,90,40,290,80,216,288,23,88,86,98,96,233,104],[148,2424,2368,1213,2369,414,2072,767,416,1352]), ([179,90,40,290,218,216,288,23,88,86,98,96,233,104],[148,25,26,2425,1326,1272,1349,2072,1213,1093,1348,350,2276,88]),
  ([39,90,40,290,216,288,23,88,86,98,96,233,104],[148,1326,1272,2072,1213,1093,1348,2333,2034,2426,1110,1997,350,770,381]), ([435,106,361,433,178,38,40,98,233,104],[381,1239,1997,1337,1346,1353,1363,419]), ([106,361,433,178,38,90,40,82,23,88,86,98,233,104],[380,2428,350,415,2192,768,2023,1346,1353,417]), ([474,144,42,34,192,38,40],[768,417]), ([107,433,38,90,40,82,23,88,86,233],[380,1345,1352,1357,2430,415,350,381,1362,1239,419]),
  ([433,178,38,90,40,82,216,288,23,88,86,98,96,233,104],[380,2431,2429,1810,2048,2418,77,25]), ([472,38,90,40,82,88,86,98,104],[414,2072,767,1345,1352,416]), ([90,40,290,216,288,23,88,86,98,96,233,104],[148,2427,2433,1213,1093,2432,2425,2426,2368,236,77,1294,1265,1270,1333,960,107]), ([147,178,433,477,435,363,98,104],[1363,1341,1997]), ([144,42,146,405,38,477,40,96],[320,419,2052]),
  ([145,178,433,477,98,104],[1358,1357,1997]), ([146,36,32,613,301,605,541,360,177,473,38,98,144,178,40,104],[521,203,2312,1394,1298,2051,2359]), ([288,73,10,473,432],[2106,137,125,410]), ([8,401,377,6,432,360,473],[1073,831,1071,410,311,334,223,276]), ([401,377,6,432,360,290,147,32,34,36,40,38,144,177,589,525,605,541,192,473],[1073,2324,1519,1072,1293,2440,438,537,1374,1384,1454,1404,1521,489,583,519,1530,1260,712]),
  ([73,9,22,539,523,603,611,506,218,290,299,147,177],[14,537,1404,1504,1530]), ([577,22,627,475,275,539,523,611,506,362,218,403,432,290,299,147,177,473],[1404,1504,1518,1083,1487,1494,15,1493]), ([377,6,432,360,177,289,473,106,194,178,104],[1313,1301,1307,190,955,786,2410,1304,1298,92,1319,2324,770,961,805,793,780,753,797,1071,831,1073,2441,2048,1440,1371,1329,1289,1339,1381,1521,2123,489,519,116,2126,417,627,1086,2443,1016,536,2442,411]), ([169,20,217,218,299,290,289],[142,1164]), ([87,22,218,299,290,289],[160,1487]),
  ([9,521,576,504],[438,439,437,536,483]), ([73,521,576,504],[2447,540,534,435,482]), ([610,38,98,608,104],[800,2011,1393,1387,1369,613]), ([472,178,290,23,39],[148,151,150,1274,1303,1326,2072,2069,349,381]), ([433,179,290,23,39],[150,1326,148,1303,1274,151,1328,238,2072,1271,149,236,2420,1240,1349,1272,1348,350,2030,397]),
  ([179,288,290,23,39],[148,149,151,150,1274,1303,1271,1326,1328,1276,238,236,2072,2420,2451,1213,1428,29,88]), ([80,168,432,473,288,82,84,88,86,39],[1274,1303,1271,2420,88,1213,1428]), ([219,432,473,178,288,39],[1274,1303,1271,1272,1326,77,2013,2047,1213,1998,1275]), ([432,288,290,23,39],[2452,2450,148,149,151,150,1274,1303,1271,2454,25,2420,2453,1213,29]), ([288,290,23,39],[148,149,151,150,1274,1303,1271,1272,1326,2452,2455,380,1348,1997,2333,2276,770,25,88,381,350]),
  ([290,23,39],[1274,1303,1271,1272,2456,190,1304,152,2333,2034,1110]), ([291,39],[1274,1303,1271,1272,1326,191,1305,2069,2046,2047,1998,1275,1304,1348,1213]), ([194,178,177,39],[1327,1348,1275,1274,1303,1271,1326,2061,2048,2069,1519]), ([83,36,192,473,195,177,288,39],[77,2458,1274,1275,1348,1213,2151,1558,1303,1272,138,143,2170,1566,1390,1394,1399,1388,1114,2123]), ([19,82,36,192,168,88,84,473,578,177,288,39],[1348,1274,1303,1272,544,2175,592,1566,795,1390,1399,1454]),
  ([192,168,473,178,177,288,39],[2459,1274,1275,1348,1213,2151,973,662,2458,2457,77,1558,836,1327,1806,2107,974,579,1303,1271,1272,815,2082,2460,2420,1833,2461,2188,2066]), ([168,473,178,177,288,39],[2459,1274,1275,1348,1213,2151,974,77,2458,1558,973,662,2457,1303,1272,2462,578,661,1566,2148,1534,2175,2170,143,1833]), ([193,376,88,84,86,473,195,432,288,39],[1303,1326,1271,2020,872,662,479,2458,2457,1274,1272,578,661,1566,2148,1534,2175,1481,2170,2063,1614,444]), ([376,473,178,177,288,39],[2463,2459,1274,1275,1348,1213,2151,973,662,2458,2457,77,1558,836,1327,1806,2107,974,579,272,1303,1271,1272,1326,2020,872,2464,815,2082,2460,2420,232,277,2175,545,1566]), ([473,178,177,288,39],[1327,1348,1275,836,1806,2465,1071,831,2439,1022,411,134]),
  ([577,46,94,36,25,84,192,18,82,195,177],[579,1399,549,2120]), ([84,192,67,377,178,177,288,39],[1274,1326,1303,2466,2024,2459,381,579,122,1327,1275,825,1348,831,126,392,2458,1272,2070,763,1012,1562,1071,1073,275,1,0,295,1426,1434,2114,662,272,77,2457,1271,396,2107,242,815,412,394,2082,33,2298,637,2420,1634,2037,2467,1106,1481,1153]), ([600,89,36,195,39],[1274,1303,1272,1611,1481]), ([192,67,377,178,177,288,39],[1348,1327,1071,1073,1275,825,831,122,275,1,0,295,2459,1426,1434,890,1274,1326,1303,2466,2024,381,579,126,392,2458,1272,2070,763,1012,1562,2114,662,77,2457,1271,2468,21,31,2352,394,2075,815,353,2082,2072,551,2469,1106,1390,1394,1399,1388,555,2123,590]), ([36,600,86,472,195,39],[1274,1326,1303,2024,381,579,1562,2114,272,2458,2457,1272,1481,2469,1153,2072,2077,242]),
  ([67,377,178,177,288,39],[1348,1327,831,1073,1275,825,2466,2459,662,381,2458,2457,1303,1272,1326,122,126,392,2070,763,1012,2470,578,661,857,1002,2471,1534,1452,2352]), ([37,86,70,6,178,177,39],[2459,662,2458,2457,1272,1408,2082,1002,986,814,2352]), ([85,603,577,18,459,456,82,475,578,362,218,22],[21,31,394,1169,1118,551,555,590]), ([377,178,177,288,39],[2459,2466,1274,1326,1303,2024,2114,381,479,579,272,77,1327,1348,1275,2458,2457,1272,825,1071,1073,2472,1533,123,393,2070,763,1012,1562,2473,2471,829,578,1390,1394,1399,1388,2123,2474,396,242,412,33,447,549,592]), ([178,177,288,39],[2458,2457,1274,1303,1271,1326,2459,77,272,579,381,2466,2024,2114,2475,2062,2020,872,1689,1688,2072,1562,18,2063]),
  ([37,682,6,70,177],[1408,1452,1002]), ([89,195,472,86,177,288,39],[1274,1326,1303,2024,2476,1349,579,1562,2114,662,1276,1328,1327,1348,1275,2458,2457,1271,1272,23,33,551,2103,2077,998,999,240,353,1000,2088,1071,831,1098,1426,298,2352,2477,2471,1061,1106,1390,1394,1399,1388,555,2123,590]), ([195,472,86,177,288,39],[1274,1326,1303,2024,2476,1349,1276,1328,1327,1348,1275,2458,2457,1271,579,479,662,2114,1562,2478,2072,242,234,2063,412,825,1073,31,30,447,2107,2420,2477,2471,1061,1106,1390,1394,1399,1388,549,2123,592]), ([577,578,25,82,84,36,88,177],[548,578,1390,1394,1399,1388,549,2123,592]), ([578,25,82,84,233,36,88,177,288,39],[1275,2458,1274,1303,1272,2480,1106,1481,1153]),
  ([579,233,36,194,177,288,39],[2476,1275,1274,1272,1391,1389,1466,1061,1106,786,797,765,803,1987]), ([233,36,88,472,86,177,288,39],[2479,1274,1326,1303,2024,2476,1349,1276,1328,2458,2457,2482,1562,2293,2072,242,2077,31,2481]), ([82,232,88,472,86,179,39],[1276,2458,1274,2151,1558,1349,1303,1271,1272,1326,2072,2420,2188,345,20,2066]), ([83,472,434,39],[1274,1326,1303,2024,2458,2457,138,2293]), ([88,472,86,177,288,39],[2476,1349,2485,1274,1326,1303,2024,1276,1328,1327,1275,2458,2457,2072,2484,242,345,998,999,2483,412,1409,2477,31,2107]),
  ([37,85,6,70,179,177,22],[1409,2477,2352]), ([472,86,177,288,39],[2476,1349,1276,1328,1327,1348,1275,2458,2457,1274,1303,1271,1272,1326,2479,2485,2486,23,33,141,2103,2077,998,999,1000,240,353,2088,1071,831,1098,1426,298,2487,2482,2105,1106,1481,1121]), ([89,232,218,39],[2458,1274,1303,1271,1272,23,141,2103]), ([195,83,36,473,177,288,39],[2458,143,138,2476,1276,1275,1348,1213,1274,2151,1558,1303,1272,2170,2460,1566,578]), ([577,194,24,20,18,83,36,179,177],[578,1390,1394,1399,1388,797,2123,1982,550,554,590]),
  ([83,36,473,177,288,39],[2476,1276,1275,1348,1213,2489,2458,1274,2151,1558,1303,1272,138,143,153,2490,2491,1566,2173,1391,1389,1466]), ([194,19,20,36,473,177,288,39],[1348,1272,2476,1276,1275,1213,2489,1274,2458,2151,1558,1303,2175,1566,578,2492,836,1984,786,797,765,803,2461,1987]), ([36,86,177,288,39],[2476,1276,1275,1348,2488,1213,2489,2458,1274,2151,1558,1303,1271,1272,2492,2188,1739,20,2066,2175,1566,578,2493,579,2461,545]), ([86,177,288,39],[2476,1276,1327,1348,1275,2458,2457,1274,2488,1213,2151,1558,2494,1409,1962,1534]), ([177,288,39],[2458,2457,1274,1303,1271,1272,1326,1275,1348,2476,1276,1349,2495,32,140,352,2059,2077,1213]),
  ([87,473,233,288,39],[1272,1271,1303,2496,1274,1240,2034,2276,2333,1326,2023,2458,2457,32,22,140,846,1487,1213,2377,2204,1997,381,770]), ([137,24,216,195,433,86,379,403,233,288,22],[381,272,758,355,357,280,244,240,232,1810,313]), ([442,192,176,39],[1303,1271,1326,761,2044]), ([169,136,216,195,433,473,233,288,39],[1272,1271,1303,2496,1274,1240,2034,2333,2458,2457,1736,381,272,2499,2497,1326,2030,2276,2021,2085,2023,346,1738,1512,1727,999,1735]), ([136,216,195,433,473,233,288,39],[381,2497,1303,2496,1272,1326,1240,2030,1271,1274,2034,2276,2333,2458,2500,1848,139,138,345,397]),
  ([216,195,433,473,233,288,39],[381,2497,1272,1271,1303,2496,1274,1240,2034,2333,1326,2021,2085,2458,2457,2501,758,2498,1834]), ([137,217,434,433,86,235,218],[35,36,712,38,355,88]), ([195,433,473,233,288,39],[2496,1240,2499,2497,1303,1272,1326,2030,1271,1274,2276,2333,2458,381,2502,2503,1726,139,138,346,345,397]), ([168,136,434,86,459,299,235,218,290],[1848,139,138,345,397]), ([217,434,433,86,459,299,235,218,290],[2231,2503,2505,1164,346]),
  ([136,433,473,233,288,39],[2458,2496,1303,1240,2333,1272,1271,1274,2276,2034,1326,2030,2497,2504,955,2006,1349,2506,1328,2499,2021,2085,2023,2457,1736,2505,346,1738,1512,1727,999,1735]), ([433,473,233,288,39],[2497,1303,2496,1272,1326,1240,2030,1271,1274,2034,2276,2333,2021,2085,2458,2457,2504,955,2006,1328,1349,2506,2507,758,355,357,1834,397,280,16,244,240,313,1810]), ([362,26,18,24,91,137,432,379,403,473,288,22],[2106,2100,246,234,277,313,831,1072,2439]), ([363,192,176,39],[1274,1303,1326,272,1328,770,1997]), ([137,434,362,217,432,86,299,235,218,379,403,473,288,39],[2458,2457,35,36,712,38,88,316,1834,138,351,2509])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s12 : List (List ℕ × List ℕ) := [
  ([434,362,217,432,86,459,299,235,218,379,403,473,288,39],[2458,2231,2106,2457,1272,2511,1736,2505,34,19,1164,314,139,1984,243,872,579,1158,545]), ([473,233,288,39],[2496,1274,1303,1271,1272,1326,1240,2085,2021,2333,2276,2034,2030,2497,2508,1213,2510,2512,381,1349,770,1997]), ([435,472,39],[1274,1303,1326,381,1349,2069]), ([136,217,86,459,299,235,218,362,379,472,39],[2514,2485,2458,2457,1274,1303,1326,1736,1730,2072,345]), ([217,86,459,299,235,218,362,379,472,39],[2514,2485,2515,35,36,712,38,88]),
  ([37,84,6,685,179,70,86,176,22],[1409,1450,2107]), ([577,36,169,25,613,461,605,541,104],[549,1987]), ([88,137,194,216,86,192,362,233,288,39],[803,765,817,797,786,1274,2513,1326,1303,2069,998,1272,1271,2496,2034,2333,2514,2485,2458,2457,2072,242,345,246,2077,999,31,1834,2517,2518,1106,1481,1153,1391,1389,1466]), ([37,85,6,685,179,70,176,22],[1409,1450,2352]), ([600,36,20,89,179,39],[2458,141,1274,1303,1272,1481,1121,1391,1389,1466]),
  ([137,194,86,192,362,379,432,233,288,39],[1272,1326,1271,2496,748,2042,817,1274,2513,1303,2069,2333,2276,2034,2030,2516,998,2514,2485,2458,2457,2519,23,18,33,141,196,2077,1698,240,353,1000,2088,280,738,1071,831,1098,298,2520,2521,2105,2233]), ([136,86,443,299,218,362,472,39],[2514,2485,2458,2457,1274,1303,1326,1736,2072,345,1734]), ([91,195,216,86,192,362,233,288,39],[1274,1326,1303,2513,2024,2514,579,1562,662,2496,2333,1272,1271,2034,2499,2523,998,2458,2457,242,246,2077,999,31,1834,549,2107,1106,815,1450,2471]), ([683,6,70,86,22,650],[2107,2352]), ([86,192,362,379,432,233,288,39],[2496,2499,1303,1272,1326,2030,1271,1274,2034,2276,2333,2513,2514,2485,2024,2458,2457,2516,998,2523,2522,579,662,1562,2524,414,23,18,33,555,196,1106,1698,2471,1407,2121,2525]),
  ([192,362,379,432,233,288,39],[2513,2514,2496,2458,2457,1274,1303,1326,2333,2526,352,32,140,2077]), ([87,362,472,39],[2458,2457,1274,1303,1326,155,140,241,2077]), ([36,89,600,472,39],[2458,146,1274,1303,1326,2469,2521,2069]), ([37,86,70,6,680,472,39],[2458,2457,1274,1303,1326,1452,2525,662,1409,2069]), ([579,179,36,600,39],[1274,1272,1391,1389,1466]),
  ([362,379,432,233,288,39],[2513,2514,2485,2458,2457,1274,1303,1272,1326,2527,271,76,1061,1632,999,998,2528,2530,1481,2471,2529,2069,2072,242,2531,345,2077,1153]), ([363,472,39],[1274,1303,1326,272,1328,2069]), ([432,233,288,39],[2513,2533,2528,2514,2485,2496,2458,2457,1274,1303,1271,1272,1326,2532,2021,2020,271,76,1061,1632,825,1073,2530,1481,2471,2529,2069,2072,2531,242,345,1153,2077]), ([233,288,39],[2496,2458,2457,1274,1303,1271,1272,1326,2513,2514,2485,2533,2528,2534,380,2021,2333,2034,2030,2499,2523,758,357,1834,397,280,139,240,2077]), ([472,232,39],[1271,1303,1274,2013,2489,1272,2458,2059,2151,1326,2514,2485,2188,1739,2072,20,2066,345]),
  ([435,232,39],[1274,1303,1271,1272,381,1349,2046]), ([21,88,86,218,235,232,290],[143,20,1739]), ([363,232,39],[1274,1303,1271,1272,272,1328,2046]), ([433,83,288,39],[2535,2537,351,2458,138,1274,2151,1271,1303,2013,1272,2059,2489,2538,2496,2457,1326,380,355,2030,395]), ([194,17,288,39],[2535,2536,1271,1303,1274,2013,2489,2151,2458,1272,2059,15,1739,2540,2106,2100,138,2539,234,2538,1558,2496,2457,1326,2046,2102,316,2085,2018,578,478,271,76,661,1243,2148,816,2517,2531,2173]),
  ([193,17,288,39],[2541,2535,2536,1271,1303,1274,2013,2489,2151,2458,1272,2059,15,1739,2540,2106,1558,578,271,2464,1158]), ([17,24,288,39],[2535,2539,2458,1274,2151,1271,1303,2013,1272,2059,2489,2538,2537,2536,1558,2496,2457,1326,15,234,1739,138,351,2540,2106,2100,2541,579,479,662,2525,2542,2023,2085,2021,2034,2030,2121,413,316,315,2512,1846,1407,738,775,1243,2170]), ([192,432,19,288,39],[2535,2536,2106,2537,345,2458,138,1274,2151,1271,1303,2013,1272,2059,2489,2538,1558,2496,1326,2023,415,2102,579,662,545,2275,1566]), ([432,19,288,39],[2535,2536,1271,1303,1274,2013,2458,2151,1558,2489,1272,2059,2496,2457,2106,2100,2544,578,271,661,1566,1158,2148,2175,2464,816,2046,2517]), ([19,288,39],[2535,2537,1271,1303,1274,2013,2458,2151,1558,1272,2059,2496,1326,138,345,2545,380,346,2030,397]),
  ([24,288,39],[2546,2458,2535,1274,2151,1271,1303,2013,1272,2059,2489,2538,2457,2543,85]), ([288,39],[2458,1274,1303,1271,1272,2535,2151,2013,2059,2547,153,2188]), ([82,232,39],[2458,1272,1303,1271,1274,2548,1304,190,2276,2333,2457,2034,2446,2489,2538,2537,2411,1254,1326,2030,1739,2066,142,345,397]), ([232,39],[1303,2548,1304,1272,1326,190,2030,2458,2537,2549,158,138,1727]), ([435,39],[2550,2548,1304,1274,1303,1326,381,1349,1239,1997]),
  ([83,39],[2551,1303,2548,1304,1272,1326,190,2030,2458,158,138,1727]), ([136,18,39],[2552,2551,1272,1271,1303,2548,1304,1274,190,2034,2458,2333,2457,2446,2411,2510,2499,1326,2030,2276,2021,2085,2161,1736,1730,2523,1512,1734,413,2505,2088,315,354,1738,1519]), ([18,39],[2552,2551,1272,1271,1303,2548,1304,1274,190,2034,2458,2333,2457,2446,2411,1254,2510,1326,2030,2276,2085,2161,2553,727,161,397,88,1118,234,357,246,35,2077,2063,313,1519]), ([39],[1326,1272,1271,1303,1274,2458,2457,2548,190,1304,2333,2034,2030,1254,2446,2551,2552,2554,142,345,397]), ([377,360,473,432,288],[2106,2100,1071,831,2439,1022,411,134]),
  ([195,22,473,137,432,288,169,86,19],[2555,2106,2100,579,662,545,2525,807,2172,2148]), ([361,147,194,81,106,98,137,104],[271,244,1342,1343,770,1997]), ([218,235,473,137,432,169,19,290,82],[2555,142,2106,2100,141,140,139,712,1213,1739,2538,25,2557,954,2102,1262,1278,1296,1406,91,1418,807,2093,1002]), ([147,81,219,473,106,98,137,432,288],[77,2092,2558,1289,1294,2556,2061]), ([178,376,40,146,232,194,473,106,98,432,288,169,88,84,19],[2555,954,2092,2061,1266,1365,91,1296,2175,2182,1566,545]),
  ([179,40,146,232,219,473,98,432,288,169,88,84,19],[2555,77,954,2092,1265,1270,91,1296,1389,2175,545,1566]), ([40,146,232,219,473,106,98,432,288,169,88,84,19],[2555,77,2092,2562,2561,2556,271,753,770,1997,1332,1337,1323,320]), ([232,219,235,473,106,98,137,432,288,169,88,86,84,19,82],[77,2092,87,2560,2563,1278,1277,1282,2046]), ([178,146,389,613,301,605,541,477,32,217,473,106,98,104],[2555,1997,1281,1269,1287,302,2438,1332]), ([179,192,217,219,473,98,432,288,169,88,84,19],[2555,77,803,2092,1282,1270,1288,2408,1741,1296,545,2175,1566]),
  ([235,473,106,98,137,432,169,19,290,82],[142,2092,141,140,139,2559,77,2564,1213,1240,2014,1239,786,797,732,803,748,2566,1997,2565,1293]), ([233,219,473,106,98,432,288,169,88,84,19],[77,2092,1213,1240,2014,1239,786,797,732,803,748,2566,1997,2565,1293]), ([219,234,473,106,98,432,288,169,88,84,19],[2092,2568,2419,1277,1289,2563]), ([106,98,137,432,169,90,19,290,82],[2555,142,2092,141,140,139,2072,2567,2569,712,1213,2419,952,1266,1277,1457,2146,1296,2016,2175,1566,578,545,786,797,765,803,1987]), ([218,473,34,98,137,432,169,19,290,82],[2555,142,2092,712,2559,1213,2419,2146,1266]),
  ([234,232,34,98,104],[2555,2419,2146,1266]), ([97,232,219,107],[2555,77,954,1345,1322,1266,1277,1289,91]), ([147,96,232,219,98,104],[77,1294,1290,2046]), ([41,96,232,219,98,104],[77,1278,1282,2046]), ([232,219,473,107,98,432,288,169,88,84,19],[2555,77,1345,1322,2092,954,2573,2574,2575,2562,91,2046,1406]),
  ([37,237,217,219,98,104],[1269,2343]), ([176,96,178,477,192,217,219,42,34,98,104],[2555,77,955,2006,2326,2380,1284,419]), ([177,36,178,613,301,381,605,541,217,219,473,34,32,98,104],[2555,1281,1293,1287,2438,1470]), ([473,107,98,137,432,169,19,290,82],[2555,1352,1345,1322,142,2092,141,139,2571,77,2576,1213,1240,1239,786,797,744,732,803,955,2566,2577,2579,2326,2380,2578,419,1283]), ([219,233,41,98,288],[1278,2092,77,1282,2396,1061,2380,1390,2178]),
  ([233,41,32,98,137,169,19,290],[1369,1278,142,2092,141,139,2581,712,2371,579,1391,2182,2396,1248,1106]), ([37,601,576,179,22,137,288,169,86,84],[1409,807,1534,1537]), ([194,22,232,41,98,137,169,19,290],[2555,1369,1277,1278,142,2092,140,139,2046,1391,544,545,1018,2189,2583,2171,1537,1691,807,2337,2087]), ([680,650,84,86,22],[2555,2093,1534]), ([98,137,432,169,90,19,290,82],[2555,142,2092,141,140,139,2570,1322,2580,2433,1278,1277,1369,2582,2367,2575,25,2584,579,662,544,545,807,1018,1537,2585]),
  ([680,22,36,86,84],[2555,2585,2172,662,2086,816,687,2171,1410,1973]), ([649,178,100,651,99,104],[662,1344,1306,1300,661,797,813,821,2305,1974]), ([472,99,90,88,86,82],[1306,1539,414]), ([649,99,137,104,169],[2555,1306,1300,1392,661,807,2087,2337,662,2588,786,1262,1414,521]), ([651,680,36],[2555,662,816,2089,687,1410,1411,1413,2036]),
  ([194,680,473,34,40,36,137,432,169,19,290,82],[2555,139,140,2172,683,2591,637,142,2106,141,816,1984,1262,1410,687,1290,712,2559,1213,952,89]), ([137,432,169,90,19,290,82],[142,2092,141,140,139,2586,1392,1300,1306,1344,2589,2106,2100,2590,1002,2592,579,545,1566,2291,876]), ([578,473,34,40,36,44,432,288,169,84,19],[545,1566,2291,876]), ([99,680,432,288,169,90,88,86,84,19,82],[2555,2172,683,1392,1300,1306,1344,2589,2591,2106,637,2594,579,1401,816,1984,687,1410]), ([40,194,36,680,432,288,169,90,88,86,84,19,82],[2555,816,2172,683,2591,637,2587,2595,2092,2433,2106,1984,1262,1296,1410,687,1290,29,25,1213,984]),
  ([473,100,194,20,432,288,169,88,84,19],[2106,1984]), ([179,41,23,98,169,19,290,82],[1369,1277,1278,142,2092,141,140,139,1282,1391,29,25,2371,2420]), ([194,36,680,432,169,90,19,290,82],[139,140,2587,141,142,2595,2092,2596,1278,1277,1369,2598,2046,2182,2581,2371,29]), ([41,80,216,578,98,169,19,290,82],[142,2092,141,140,139,1278,1369,2367,2371]), ([36,680,432,169,90,19,290,82],[2555,139,140,141,142,2595,2092,2587,2599,77,272,579,29,25,239,544,545,2600,2433,2359,2449,865]),
  ([195,96,98,680,169,90,19,290,82],[142,2092,141,140,139,77,579,662,2585,29,25,2600,2420,2434]), ([680,432,169,90,19,290,82],[2555,142,2092,141,140,139,2172,683,2595,2601,1406,1266,1407,2602,816,2036,1409,2585,637,2598,2597,2433]), ([37,649,473,194,432,288,169,88,84,19],[1406,2099,2597,1409,638]), ([650,23,649,473,40,194,136,432,288,169,88,86,84,19,82],[2555,2604,661,955,732,638,641,2597,1262,1296,1410,1414,203,90,2313,1290,701,29,2188,1213]), ([177,651,649,36,192],[2555,1432,1416]),
  ([651,36,649,98],[2555,661,2087,2339,2606]), ([98,40,194,681,136,432,288,169,90,88,86,84,19,82],[2555,2092,2433,2106,2100,1002,2604,2325,2607,2525,2605]), ([40,194,681,136,432,288,169,90,88,86,84,19,82],[2092,2608,1392,1300,1344,2589,2594,1464,1691,1566,786,797,765,803,1987]), ([577,613,461,605,541,36,104,169,19],[545,1987]), ([36,194,432,169,90,19,290,82],[2555,139,140,141,142,2593,2603,2609,1306,1277,1278,2092,2175,1691,786,797,765,803,955,2610,1537,1566,2325,2607,2072,987,1345,2598,2179,2006]),
  ([649,685,613,37,41,169,19,290,82],[1369,1306,142,2092,1408,2004,1450,1409,2598,987]), ([600,605,41,104,19,290],[1369,1306,1278,1018,1994,544]), ([601,576,37,41,194,681,169,19,290,82],[142,2189,1691,1537,803,2612]), ([600,41,194,104,19,290],[796,2613]), ([194,432,169,90,19,290,82],[2603,2593,142,2092,141,140,139,2609,1278,2611,2615,1691,2614,786,765,803,545,1944,1958]),
  ([37,96,100,98,649,192,601,576,195,288,169,86,84],[2092,1407,1408,2276,2121,2267,2308]), ([601,432,169,90,19,290,82],[2555,2616,579,545,77,2603,142,2092,141,140,139,1691,1566,1537,2589,2433,1278,1277,2617,2325,2308,29,25,2600]), ([66,70,6,576,609,8,2],[1702,607,540]), ([169,434,19,290,82],[2555,345,141,140,139,142,346,2092,2603,2616,579,544,545,2618,591,2301,794,2299,1427,2433,2106,2148,1857,661,2362,1701,2355,2356,2619]), ([66,2,6,576,70,609],[2619,537,538,608]),
  ([2,609,6,576,70],[2621,536,539,607]), ([609,70,6,576],[2622,533,535,534,608]), ([105,602],[1280,2092,1441]), ([578,608,168,434,88,84,19,82],[2555,544,1511,592,800,2624,2449,1392,1306,1703]), ([99,40,579,608],[2555,579,802,1392,1344,1401,615]),
  ([105,579],[1636,1402]), ([41,579,608],[2627,579,802,1306,1369,1391,2051]), ([108,579,608],[2555,2628,2626,2627,579,802,2363,2051,1395,1389,615]), ([608,168,82,434,88,84,19],[2555,2625,579,802,2628,2629,1393,1387,1403,615]), ([473,432,504,146,34,32,44,194,40,71,6,576],[341,1857,1016,190,2447,780,490]),
  ([472,104,40,90,88,86,82],[2555,2589,2433]), ([34,44,146,613,473,104,194,40,71,6,576,474,458],[2555,616,2192,1857,190,1313,2155,1310,744,2030,1322,1352,1336,283,1073]), ([35,473,579,474,434,88,86,84,19,82],[2627,579,1345,1296,1344,2156,1389,2060,2099,2182]), ([432,177,146,34,473,194,40,71,6,576],[2555,341,1857,1016,190,1313,1301,13,732,203,1264]), ([146,613,34,473,579,40,71,6,576,474,458],[2555,2627,579,2633,1371,1393,1392,1395,2004,2635,380,2192,1353,753,770,2436]),
  ([433,177,34,104,194,40,474],[2555,380,2192,1353,770,417]), ([613,34,473,579,40,71,6,576,474,458],[2555,2627,579,2636,1401,1405,1403,2004,2637,1857,190,1313,770,417,1352,1329,1332,2061,2444]), ([579,40,6,576,609,474,458,434,88,86,84,19,82],[2623,345,579,2627,2632,2634,2638,803,190,380,1966]), ([144,178,477,613,493,98,432,194,34,490,610,40,71,474],[2555,417,614,1352,1329,1393,2061,2071,1073,1332]), ([178,217,289,432,194,34,104,490,610,40,71,474],[2555,190,955,770,803,968,2155,2640,1313,1310,1283,2006]),
  ([145,432,194,34,40,6,576,434,19,290,82],[2555,141,140,345,2620,415,139,2630,2623,397,2639,1511,544,430,592,2624,2632,1857,341,1016,13,2641,190,817,803,765,538,536,537,2155,335,1313,1310,1283,1288,2030,2010,2406,1352,1393,1110,199,2633,35,1421,936,1450,2078,398,1481,392,588,632]), ([432,194,34,40,6,576,434,19,290,82],[2555,140,141,345,139,2620,397,415,2630,2639,544,592,2624,2632,430,1511,2623,335,341,1857,1016,190,2155,537,13,536,538,968,765,803,770,955,2641,2642,417,614,1352,1393,2071,2635,1301,1264,1293,1421,90,2324,88,1110,35,936,855,2325,1410,2031,1018,392,588,632]), ([194,34,40,6,576,434,19,290,82],[2555,139,141,2620,140,345,397,415,2630,2639,544,592,2624,430,1511,2643,380,2192,2637,968,803,770,417,614,1352,1350,1393,2071]), ([433,34,104,490,610,40,474],[2555,380,2192,768,801,967,417,614,1352,1350,1353,1393,2071]), ([144,76,66,217,72,289,10,2,650,218,34,610,92,40,6,434,19,290,82],[2555,190,801,141,140,345,2620,415,768,139,397,764,2155,592,2624,417,614,1352,1393,2023,1301,1264,2324,1110,199,35,936,855,2325,1410,2031,1018,392,588,632]),
  ([34,40,6,576,434,19,290,82],[2555,140,141,345,139,2620,397,415,2630,2639,544,592,2624,2632,430,1511,2623,2644,77,662,2645,335,341,1857,1016,190,2155,537,13,536,538,764,2646,1313,1310,1283,2023,2010,2406,1352,1393,1110,199,35,936,2121,1407,1415,398,876,392,588,632]), ([40,6,576,434,19,290,82],[139,141,2620,2630,2623,140,345,415,397,2639,544,592,2624,2632,2647,1296,1344,1387,2156,1486,2100]), ([35,104,98,71,6,474,434,88,86,19,82],[345,1345,2156,2072,2060,2100]), ([651,232,37,41],[1280,1306,1277,1278,662,1409,2046]), ([92,37,288,41,576,168,19,290,82],[1369,1280,1306,1277,1278,141,140,139,592,612,1018,2373,2367,2575,25,2650,2585,1691,1537,2010,1408]),
  ([288,432,6,576,434,19,290,82],[139,141,2620,2630,2623,341,335,140,345,415,2648,1306,1280,2649,1278,397,128,2100,392,2072,1690,1407,2651,544,579,1391,2615,2189,2179,2007]), ([289,41,168,434,19],[1369,1280,1306,1278,190,1307,2010,1511,579,1391,797,600]), ([176,192,41,168,434,19],[1369,1280,1306,1278,2010,1511,579,1391,797,600]), ([6,576,434,19,290,82],[2555,139,141,2620,2630,140,345,415,397,2623,2648,1278,1277,1306,1280,2649,2653,2652,380,2192,764,2654,1281,1353,998,399,2367,2575,2650,2651,1408,25,2585,544,1537,579,796,1994]), ([194,22,232,177,288,41,576,168,19,290,82],[2555,1280,1306,1277,1278,140,139,2615,2189,2046,1391,544,2651,2183,2587,1691,1537,2237,2607]),
  ([177,288,41,7,576,168,19,290,82],[2555,132,131,130,133,1369,1280,1306,1277,1278,140,139,1281,7,1698,84,1695,2575,1110,2656,579,662,544,2585,1018,2651,1537,1579,2325]), ([41,576,434,19,290,82],[2655,139,141,2620,2630,345,140,397,1278,1277,1306,1280,2653,130,131,132,2657,2654,271,380,661,1966,999,228,2072,2367,2575,2073,2188,2538,393,25,1690,2651,2650,544,1535,579,796,1994]), ([288,579,194,176,473,104,7,609,474,458],[2555,2106,2394,2192,764,786,803,1743,1741,2095]), ([579,194,176,100,473,104,98,7,609,474,458,434,88,86,84,19,82],[2555,2634,2659,190,744,2023,2259,1322,1352,283,1469,2192,1336,337,338,339,226,276]), ([289,194,176,100,104,98,576,434,19,290,82],[2555,2620,140,345,139,141,397,415,2630,2655,2658,2632,2660,544,430,592,1511,190,2156,768,732,780,748,955,2023,817,2010,2645,1322,1352,1393,337,338,339,836,417,2027,411,1283,1336,1378,88,438,540,534,2448,2000,226,490,1288,1343,1421,2258,1833,15,35,240,936,297,1450,2078,876,300,587,295,632])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s13 : List (List ℕ × List ℕ) := [
  ([194,176,100,104,98,576,434,19,290,82],[140,141,345,2658,2632,2655,139,2620,2630,415,397,2660,544,1511,430,2661,2106,2394,2645,2010,1387]), ([288,490,610,176,473,104,98,40,7,609,474],[2106,2394,2645,2010,1387]), ([176,100,104,98,576,434,19,290,82],[2555,140,141,345,2658,2632,2655,139,2620,2630,415,397,2662,77,272,579,662,544,1511,592,430,2663,190,2156,768,2023,2010,2645,1322,1352,1393,337,338,339,836,417,2027,411,1336,1378,88,1719,438,540,534,226,25,15,35,240,936,297,815,1450,2078,747,876,300,587,295,632]), ([289,177,100,473,104,98,40,7,576,338,474,458,168,19,290],[2555,141,140,139,190,1298,1444,1313,1301,764,768,337,338,339,836,417,2175,411,1264,1352,1329,1332,537,540,534,2324,2031,226,587,393,276,632,2607,2325,684,637,640,643,682,2320,1599,2408,2061]), ([100,104,98,576,434,19,290,82],[2555,140,141,345,2658,2632,2655,139,2620,2630,212,415,397,2664,2665,2106,2394,2192,1346,1353,768,417]),
  ([288,177,34,473,104,40,7,609,474],[2555,2106,2394,2192,1353,768,417]), ([195,81,683,299,217,168,84,290],[77,662,35,2320]), ([177,104,98,576,434,19,290,82],[2555,2666,1410,1406,1296,1262,140,141,345,2658,2632,2655,139,2620,2630,212,415,2667,190,1444,1313,768,337,338,339,836,417,2324,855,1352,1329,1332,199,226,276,2668,813,2061,674,2408,1421,35,2320]), ([192,176,101,473,104,98,40,7,474,458],[2555,1406,1296,768,2023,1352,417,1716,2192,836]), ([104,98,576,434,19,290,82],[2658,2655,139,141,2620,2630,140,345,415,397,2632,2666,2669,2670,190,380,1966]),
  ([105,168,88,84,19,82],[2624,2627,592,544]), ([576,434,19,290,82],[2555,139,141,2620,2672,2630,140,345,415,397,2655,2658,2632,2671,1300,1344,1350,2155,2106,2394,2192,2126]), ([99,577,458],[2555,578,1300,1344,1350,1396,2126]), ([177,144,34,577,168,434,19],[2555,578,1390,1394,1521,1511,579,1404,803,616]), ([144,34,98,577,104,474,168,434,19],[2555,578,768,2675,2654,2022,2430,1352]),
  ([145,98,577,104,168,434,19],[578,1399,1398,2261,579,1400,803,2004]), ([434,19,290,82],[141,140,139,345,2620,397,415,2672,2673,578,2674,2677,2676,1345,1388,2023]), ([35,98,577,435],[381,578,770,1345,1386,1347,1388,1997]), ([144,42,146,179,104,34,613,445,477,577,88,84,19,82],[2555,1741,388,419,544,545,1262,1989,592]), ([179,176,104,34,577,435,88,86,84,19,82],[381,578,803,762,770,1364,1354,2680,2079,1400,544,545,612]),
  ([176,104,98,577,435,88,86,84,19,82],[2679,381,578,803,788,770,2681,1997,2004,1322,1352,1362,1393,1369,1398,531]), ([177,34,613,577,88,86,19,82],[2555,578,1390,1399,1394,1521,616,1404,544,545,612]), ([105,577,19],[1636,2263]), ([98,577,435,88,86,84,19,82],[2684,381,578,803,2679,2682,2683]), ([577,435,88,86,84,19,82],[2555,381,578,803,2685,1392,1306,1344,1360,1396,616]),
  ([192,145,146,99,194],[2555,1344,1306,1300,770,797,2351]), ([472,146,42,34,40,194],[2555,418,769]), ([193,473,146,34,40,44,576,194],[2555,271,190,380,2359,1965,615]), ([99,576,435],[2555,381,1392,1300,1306,1344,1350,1360,2688,2689,963,2687,214]), ([109,360,432,44,145,473,42,525,405,381,40,146,34,576],[2555,1366,1378,319,283,490,1073,2448,1072]),
  ([32,360,432,609,42,445,381,146,34,576],[2555,387,283,1073,1071,2623,337,226,383]), ([360,289,432,44,42,192,40,146,34,19,290,82],[2555,2678,381,770,419,1310,1313,142,803,615,2688,965,762,780,753,744,1636,139,140,141,2686,2690,2691,2010,2005,612,2692,1322,1365,2025,1265,1368,2022,2030,2085,2406,2084,1118,1086,1834,444,451,199,515,514,313,453,35,2409]), ([432,36,44,42,192,40,146,34,19,290,82],[2555,2678,381,797,595,803,615,770,419,2688,748,732,1636,139,140,141,2686,2690,1566,142,1313,1310,2693,1336,1334,1997,2022,2030,2042,2085,2406,2276,1338,415,199,1118,1086,234,246,297,314,1833,2038,446,1288,202,1380,836,1242,2169,2623]), ([433,145,477,104,98,435],[2437,1359]), ([168,299,683,475,362,361,218,650,19,290,82],[141,140,139,415,2320,246]),
  ([504,521,2,288,432,473,576],[2106,2355,2448,2447,1030]), ([361,179,37,145,473,192,104,19,290,82],[1270,1409,1266,1406,2678,139,140,141,2686,2690,381,770,2695,817,732,1336,1337,1338,2022,1450,2276,2033,2696,142,2597,2538,2370]), ([360,44,42,192,40,146,34,19,290,82],[2555,2678,381,803,615,139,140,141,2686,2690,1636,770,419,2695,2688,2359,2693]), ([44,42,192,40,146,34,19,290,82],[2555,2678,139,140,141,2686,2690,1636,381,770,419,2695,2688,2694,2699,1336,1337,2698,1997]), ([536,80,32,146,44,40,92,88,86],[2555,976]),
  ([608,610,613,40,34,44],[2555,613]), ([610,144,613,44,40,34],[2555,614]), ([32,144,445,146,34,42],[2555,388]), ([32,144,40,42,405,146],[2555,320]), ([32,144,146,421,42,44],[2555,332]),
  ([144,42,34,146,40,477],[2555,419]), ([144,36,146,42,34,461],[2555,401]), ([144,36,42,146,40,34,341],[2555,214]), ([32,144,42,146,40,36,269],[2555,107]), ([536,32,541,40,44,146],[2555,520]),
  ([538,536,32,541,44,40],[2555,518]), ([474,144,42,40,34,477],[2555,417]), ([32,232,40,237,34,146,36],[2555,91]), ([298,32,36,40,34,301,144],[2555,201]), ([80,232,84,34,40,88,86,36,82,32],[2555,984]),
  ([442,32,34,42,144,445],[2555,386]), ([296,32,301,146,34,40,36],[2555,202]), ([32,144,36,34,40,301,146],[2555,203]), ([32,144,34,146,40,36,237],[2555,92]), ([234,32,36,34,40,144,192],[2555,989]),
  ([234,32,237,144,36,40,34],[2555,90]), ([32,376,42,381,34,146],[2555,283]), ([472,42,477,40,34,146],[2555,418]), ([456,36,42,461,34,146],[2555,400]), ([234,32,36,34,232,40],[2555,970]),
  ([22,649,169,136,177,192],[2555,1433]), ([402,32,42,40,405,144],[2555,318]), ([400,32,146,40,42,405],[2555,319]), ([378,32,376,34,381,42],[2555,281]), ([682,46,144,192,36],[2555,855]),
  ([46,32,285,40,146,144,36],[2555,120]), ([46,144,146,36,685],[2555,688]), ([680,46,36,146,685],[2555,687]), ([682,46,685,144,36],[2555,686]), ([472,474,34,477,42,40],[2555,416]),
  ([456,458,36,461,34,42],[2555,398]), ([298,296,40,301,32,34,36],[2555,200]), ([386,32,36,389,42,144],[2555,301]), ([384,386,389,42,32,36],[2555,300]), ([266,144,42,36,40,32,269],[2555,106]),
  ([32,144,146,40,541,44],[2555,521]), ([144,44,613,146,34,40],[2555,616]), ([274,217,177,44],[2555,1429]), ([608,44,613,146,34,40],[2555,615]), ([538,32,144,44,40,541],[2555,519]),
  ([680,178,146,100,194],[2555,1973]), ([577,146,144,40,34,291],[2555,1507]), ([600,6,613,70,100,533,579,685,144,96,605,34,104],[2555,1957]), ([579,179,613,144],[2555,1741]), ([610,144,34,44,192,40],[2555,1521]),
  ([105,234,237,34,40,144],[2555,1524]), ([85,232,218,101,40,36,34],[2555,1709]), ([101,232,291,40,36,34],[2555,1710]), ([144,458,36,34,42,192],[2555,2126]), ([289,474,99],[2555,2155]),
  ([378,234,458,474,104,36,177,289,402],[2555,2157]), ([378,234,289,682,104,402,648,458,298,36,474,666],[2555,2158]), ([105,234,36],[2555,2164]), ([233,216,145,360,176,98,40,104,192,576,474,34],[2555,2168]), ([682,680],[2555,2172]),
  ([22,288,179,100,36,86,576,601,685,84,145],[2555,2183]), ([219,288,36,40,145,601,34,237,179,576,146],[2555,2184]), ([682,100,144,36,176,192],[2555,2240]), ([23,169,84,32,432,473,36,34,82,576,86,218,88,362,40],[2555,2281]), ([6,22,650,84,683,473,86,169,601,576,218,36,432],[2555,2282]),
  ([19,147,578,98,40,104,472,291,42],[2555,2284]), ([680,20,22,147,86,685],[2555,2285]), ([24,22,107,381,237,685,477,648,445,136,144,20,18,40,290,36,34,192,147,169],[2555,2286]), ([34,177,24,433,477,22,169,40,18,136,144,147],[2555,2288]), ([21,680,147,86,84],[2555,2295]),
  ([667,20,136,101,36,34,40,649,18],[2555,2304]), ([46,648,34,685,216,32,36,146,288,237,40],[2555,2307]), ([298,32,34,40,192,144,36],[2555,2324]), ([649,682,36],[2555,2325]), ([651,649,179,36,146],[2555,2337]),
  ([233,216,145,34,288,40,477,107,146],[2555,2344]), ([605,145,34,99,36,40,477,146],[2555,2351]), ([92,608,192,86,82,40,34,88,104],[2555,2362]), ([101,20,218,18,232,22,87],[2555,2385]), ([146,40,472,87,34,179,98,194,18,24,22,106,104],[2555,2392]),
  ([579,288,177,473,179],[2555,2395]), ([651,233,179,685,288,216],[2555,2402]), ([41,194,24,22,18,87],[2555,2405]), ([298,289,96,104,98,176,40],[2555,2406]), ([219,179,192,34,36,144,40],[2555,2408]),
  ([474,144,40,34,192,42],[2555,2430]), ([472,90,40,82,88,86,104,98],[2555,2433]), ([96,144,42,146,477,405,40],[2555,2436]), ([610,608,98,104],[2555,2449]), ([178,108,96,145,473,192,104,576,435],[2690,381,770,2695,803,780,2004,494,2051,1313,1379,1468,2697]),
  ([177,609,145,473,576],[1313,1337,2359]), ([42,192,40,146,34,19,290,82],[2678,381,770,1636,139,140,141,2686,2690,2688,2707,2695,2700,1371,1393,2791,1395,544,2068,2792,2010,612,142,2106,2623,2100]), ([192,40,146,34,19,290,82],[1636,2678,139,140,141,2686,2690,381,770,786,797,732,803,748,2793,1352,1329,1354,1997,2069,2061,2048,2410,1353,1332,1519,2565]), ([43,193,104,98,435],[380,190,271,381,1352,1329,1354,2069,2061,2556]), ([40,146,34,19,290,82],[1636,2678,139,140,141,2686,2690,381,2794,271,190,2795,2688,2689,2359,1393,2790,2629,865,544]),
  ([193,473,601,576],[190,380,1566]), ([288,473,42,146,34,19,290,82],[2678,381,139,140,141,2686,1636,2796,2615,2797,955,803,762,780,732,797,770,765,1369,1277,1278,2690,1566,829,832,857,2695,908,2708,2704,2202,1407,1322,1323,2121,2006,2010,2084,493,2022,598,2033,2380,2025,2750,1370,1409,1531,2696,2600,442,446,2598,2360]), ([473,42,146,34,19,290,82],[1636,2678,381,2796,2615,1277,1278,139,140,141,2686,2690,2797,955,2798,1307,142,1446,2006,592,1391,544]), ([289,237,41,104,19,290,82],[1277,1278,2678,139,140,141,2686,2690,1307,142,1446,2006,592,1391,544]), ([37,169,179,601,41,19,290,82],[2678,139,140,141,2686,2690,2598,381,1409,2614,2585]),
  ([169,179,192,42,146,34,19,290,82],[1636,2796,2678,381,955,2800,765,2615,2189,1278,139,140,141,2686,2690,2598,2801,2708,2762]), ([179,92,192,42,146,34,19,290,82],[1636,2796,2678,381,955,2800,765,2615,2189,1278,139,140,141,2686,1282,2802,2651,592,2708,2373,2762,2367,25]), ([178,288,605,472,601,41,104,34,576,435],[381,769,1278,2690,2178,2208]), ([192,42,146,34,19,290,82],[2799,1636,2678,381,2796,2615,139,140,141,2686,797,955,2800,2804,1391,2803,544]), ([193,601,41,104,98,194,88,86,84,82],[1277,1278,1061,1691,2367,2575,2046,25,2587,2585,1409]),
  ([146,34,19,290,82],[2678,139,140,141,2686,2690,381,1636,2796,1278,1369,2615,2806,797,955,2805,2800,1354,2178,600]), ([41,106,178,98,576,194,19,290],[1278,1277,1280,2615,2047,1998,1307,2178]), ([360,377,432,178,194,106,473,289,177,104],[2444,1073,1071,337,226,276]), ([96,100,104,601,34,19,290,82],[141,140,139,2678,2686,2807,1364,1362,381,2690,2069,2797,770,1997,1363,1566,142,786,2410,2808,1301,1313,2721,88,748,803,753,732,2061,2049,2809,1332,1342,244,2787,2728,2755,2739,1086,1118,232,297,314,1833,446,1293,1384,1383,1242,836,2051,2623,2169]), ([97,36,144,289,32,192,34,19,290,82],[141,140,139,142,2678,381,2686,2690,2807,1364,1362,2808,2721,88,2774,960,753,786,1371,1329,1289,1339,1381,2746,2741,2787,2728,1833,2411,1110,15,1118,1492,2417,104,313,35,244,2409])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s14 : List (List ℕ × List ℕ) := [
  ([104,601,34,19,290,82],[2678,381,139,140,141,2686,2690,2807,1364,1362,2808,2069,2797,770,786,1997,2410,1363,1566,142,1313,1301,2721,2774,88,2811,2061,2810,2809,1410,1418,1290,1342,244,2731,2320]), ([105,19,290,82],[141,139,2092,2672,142]), ([289,34,19,290,82],[2813,2812,2678,2807,1364,1362,381,139,140,141,2686,2690,2069,2808,190,142,770,786,1997,2410,1363,1313,1301,2721,2175,2774,2811,88,1410,1418,1290,2061,2731,2809,2320,1342,244]), ([432,288,473,178,147,104,98,576,194,19,290],[1965,2106,2100,2623,2790,2051,865,1403,544]), ([34,19,290,82],[2813,2678,139,140,141,2686,2690,381,2807,1364,1362,2069,2814,2815,380,1363,770,1997]),
  ([19,290,82],[139,140,141,2678,381,2686,2690,2813,2816,1345,1296,1387,1347,1484,2069,2797,765,2003,1346,1298,1566]), ([600,194,178,35,104],[1387,1344,1296,796,599]), ([577,194,178,35,104],[1387,1344,578,1388,803,2004]), ([194,178,35,288,104],[1387,1344,1345,2069,2818,2819,1566,2797,1346,803,2004]), ([23,86,88,475,433,434,82],[349,350,415]),
  ([86,136,84,88,601,576,611,475,459,603,433,195,288,18,82],[662,381,579,2821,2585,1513,1537,592,2298,354,395]), ([87,601,576,218,98,288,18,290],[27,155,2227]), ([136,88,86,601,576,611,475,459,603,433,195,288,18,82],[381,2821,579,77,2822,1513,21,612,395,354]), ([88,86,361,601,576,611,475,459,603,433,195,288,18,82],[381,272,2824,758,246,415]), ([601,576,433,473,195,35,288,104,290,82],[380,1387,1344,1346,2010,1345,2023,1296,2030,1486,662,381,579,77,2817,829,832,857,908,2202,2823,2825,151,1523,33,146,551,1106,610,2058,758,2296,1266,1334,2350,639,2764,1537,681]),
  ([137,86,88,475,433,434,82],[758,357,415]), ([86,24,88,611,475,433,195,18,82],[381,579,2821,2827,1513,413,612,354]), ([600,611,475,603,433,195,290,82],[381,579,77,2817,1611,1153,2828,27,2204]), ([87,475,433,195,18,290],[381,77,27,155,2204]), ([88,577,611,475,433,195,290,82],[2817,2830,381,579,2821,2828,1504,1083]),
  ([433,473,195,35,288,104,290,82],[579,77,1387,1344,1296,1345,2817,380,1346,1486,2023,2010,2829,2826,2831,33,146,555,551,590]), ([89,24,611,603,432,473,195,288,18,290],[579,151,551,1611,610,1566,555]), ([137,577,603,176,70,6,195],[662,579,77,789,2328,2350,26,2352,1002,2761]), ([22,136,577,88,24,611,475,195,18,82],[579,272,1504,413,1118]), ([577,88,24,611,603,176,475,70,6,195,290,82],[662,381,579,2817,2834,2835,150,149,349,415,2317,1169,1002,637,2761,683]),
  ([23,576,88,473,195,35,288,104,290,82],[2832,1566,662,579,1387,1344,1296,2817,150,149,2372,2298,637,2148,2761,683]), ([136,22,608,88,24,611,192,475,195,35,104,18,82],[579,272,1387,1344,1513,413,2068,241]), ([24,192,176,475,473,195,35,288,104,290,82],[1387,1344,2010,1296,1166,2832,2106,2100,662,579,2817,2833,2836,1566,2623,2837,2838,2364,591,642,2352,2148,2761]), ([192,176,475,473,195,35,288,104,290,82],[2832,579,77,1387,1344,1296,1166,2010,2839,33,1153,1083,1566,549]), ([176,475,473,178,35,288,104,290,82],[2820,2832,2106,2100,662,579,1387,1344,1296,2817,600,2840,578,661,1566,2148,794,2761,1611,2837,2525,2352,145,2372]),
  ([177,473,195,35,288,104,290,82],[2832,2106,2100,662,479,579,1344,2817,1388,1566,2623,2299,2790,1611,2837,1153,609,451,591,2352,2761,2477,2148,2775]), ([473,178,35,288,104,290,82],[2820,662,579,1387,1344,1296,1345,2817,2832,2106,2100,2842,1997,2841,768,578,661,1566,2148,2299,2761,1611,2837,2525,2352,145,2372]), ([22,24,88,472,434,35,104,18,82],[1345,1344,2024,2198,412,2072,353]), ([23,475,472,434,290],[150,1902]), ([88,603,576,176,178,35,288,104,290,82],[2820,381,2843,1345,1344,2024,2845,662,479,579,272,77,1296,2817,2844,32,31,1153,447,2072,2585,592,1691,1537,2030,807,2298,1723]),
  ([84,137,86,601,576,22,195,288,18,82],[662,2585,1537,807,2129,643]), ([603,576,176,178,35,288,104,290,82],[2820,381,2843,1345,1344,2024,2845,662,579,77,2817,2846,33,146,551,1611,2198,590,2847,639,642,1537,2761,681]), ([576,176,178,35,288,104,290,82],[1387,1344,1296,600,2820,381,2843,1345,2024,2845,662,77,2817,2848,795,1101,1691,2823,2761,2585,21,639,681]), ([176,178,35,288,104,290,82],[2820,381,2843,1345,1344,2024,2845,579,1387,1296,2817,2849,578,1485,2010,1504,1083,2844,146,551,555,590]), ([89,20,603,576,22,472,195,35,288,104,18,82],[662,579,77,1344,33,551,1611,2198,590,2847,639,642,1537,2761,681]),
  ([88,603,178,35,288,104,290,82],[2850,1388,2820,381,2843,1345,1344,2024,2845,662,479,579,77,2817,2844,32,31,1153,447,2585,2847,592,1537,2727,1691]), ([603,178,35,288,104,290,82],[2850,1388,2820,381,2843,1345,1344,2024,2845,2817,2852,146,2851]), ([649,86,177,22,195],[1408,2308,2775]), ([178,35,288,104,290,82],[1387,1344,1296,1345,2817,2820,77,381,662,2843,2024,2845,2850,1388,2853,1101,2823,2854,1537,2761,2585,21,639,681]), ([680,86,195,22],[662,77,2761,2585,21,639,681]),
  ([600,195,472,22,578,434,35,104,290,82],[2817,2299,1611,1153,2844]), ([195,472,576,22,35,288,104,290,82],[2855,1389,1347,1344,1296,2817,77,2857,2823,2856,1537,1691,2308,2854,2121,2775,1407]), ([682,649,685],[2775,1450,1408]), ([650,218,86,683,649,601,576,22,288],[2190,987,1579]), ([651,649,179,98],[1409,2607]),
  ([87,472,22,35,104,18,290],[1344,155,2198]), ([84,650,683,601,86,576,22,288],[2585,1579,1537,987]), ([650,683,601,86,576,22,288,290],[2863,144,639,2340,681,1537]), ([651,601,576,179,98,288],[1409,2591,2861,1537]), ([601,86,194,576,22,179,98,288,290],[2189,2865,2864,2761,2859,1537]),
  ([85,600,472,22,578,434,35,104,290,82],[2299,2817,154,144,2844,1121]), ([472,576,22,35,288,104,290,82],[2855,1389,1347,1344,2817,2858,2862,2866,2299,2867,2382,146,2844,1153]), ([433,28,24,84,194,22,434,35,104,18,82],[1387,1344,380,1346,2297,803,2009,610]), ([84,194,600,576,22,35,288,104,290,82],[2299,2868,2855,1389,1347,1344,2817,2382,146,1153,591,552,2869,2106,2100,2623,2790,609]), ([608,92,88,86,98,104,82],[2790,611]),
  ([433,169,477,24,22,434,35,104,18],[1344,1345,1346,758,354,2022,413]), ([432,609,473,576,288],[2106,2100,2623]), ([194,86,600,576,22,35,288,104,290,82],[2299,2868,2855,1389,1347,1387,1344,1296,2817,2870,154,144,1137,1121,552,2871,2394,770,803,2873,1346,2872,2009,612]), ([86,600,576,22,35,288,104,290,82],[2299,2868,2855,1389,1344,2817,2874,2832,1611,2873,1153,2790,2871,609,552]), ([682,432,473,576,288],[2761,2148,661,2859,815]),
  ([432,85,473,576,22,179,98,288],[2106,2100,2876,2352,1409,2591,2861,2148]), ([600,576,22,35,288,104,290,82],[2868,2855,1389,1347,1344,1345,2817,2299,2875,155,145,2382,2877,380,1346,2204,2023]), ([576,22,35,288,104,290,82],[2855,1344,2817,2868,2878,1566,2832,2866,155,2227]), ([680,20,85,22,179],[2761,681,639,1409,2591]), ([88,86,433,168,475,611,22,578,434,18,82],[612,2827,1513]),
  ([89,24,603,577,578,18,290],[551,555,590,146]), ([84,88,611,603,577,22,578,35,18,82],[1504,2118,592,1513]), ([136,88,24,168,475,611,22,578,434,18,82],[413,1513,352,612]), ([473,432,681,648,288],[2106,2100,1002]), ([22,35,288,104,290,82],[2855,1389,1347,1387,1344,1296,1345,2817,2879,578,1388,1485,2010,2023,1504,1083,2882,2883,144,2350,2880,2884,556,612,2204,2885,2844]),
  ([193,168,473,84,86,179,35,288,104,18],[1389,578,380,661,2797,2876,2148,2299,2382,684,637,1409,2591]), ([168,473,90,84,86,179,35,288,104,18,82],[1389,1344,1296,1345,397,2887,2030,1388,1346,1566,2876,2299,2382,684,637,1409,2861,2591,2148]), ([649,21,169,179,98],[2861,638]), ([21,432,169,473,84,86,179,98,288],[2889,2885,2761,683,637,1409,2591]), ([35,288,104,290,82],[2817,1296,1344,1387,2855,1347,1389,2886,150,151,149,349,2369,2888,350,2890,2372,1566,1485,1169]),
  ([195,23,98,473,432,84,169,34,288,104],[77,29,1213,2572,839]), ([218,36,40,32,23,88,473,432,84,86,169,34,288,82],[25,29,2716,1213]), ([192,219,101,194,70,6,179,34],[1290,1406,1278,817,2786,1490]), ([23,88,98,473,432,84,20,86,169,179,34,288,104,82],[2106,2100,2892,2102,1262,1278,1406,2893,1290,2894,1240,954,2714]), ([36,22,98,473,432,84,86,169,179,288],[2587,2885,2861,2775,987]),
  ([22,98,473,432,84,86,169,179,288],[2106,2100,2896,1409,2525,2876,1256,578,815]), ([682,36,473,432,288],[2761,2775,2885]), ([600,99,84,20,34,18],[1306,1300,1464,2301,2382]), ([22,36,473,432,84,86,179,288],[2898,2106,2100,2525,2587,1421,2776,2885]), ([577,99,20,169,179,34,18],[1306,1300,1392,578,1396,2123,1169,579,1982,797]),
  ([601,22,576,36,98,84,86,179,288],[2587,2865,1537,2863,2775]), ([649,22,36,98,169,179],[2861,2775,987]), ([232,16,96,218,22,98,20,86,34,104,18,82],[2572,2188,2076]), ([217,101,218,192,40,36,20,169,34,18],[1262,1164,1284,2774]), ([232,218,22,86,20,98,34,104,290,82],[2817,2572,2188,85,15,18,1739]),
  ([474,433,40,192,98,34,104],[2192,2787,1352,1353,2023]), ([177,36,40,217,192,234,34],[1287,1264,2721]), ([145,176,217,237,234,98,104],[1284,1283,2026]), ([217,192,234,98,34,104],[953,2201,2196,2908,2909,2721,1262,1365,2026]), ([33,176,237,234,98,104],[1262,1365,2026]),
  ([87,683,650,578,603,600,18,290,6,70],[150,145,2352,2382]), ([21,650,683,84,86,233,288,216],[637,684,683,638,1634]), ([602,605,100,577,40,36,104,98],[578,1988,1399,1398,1166]), ([578,93,168,20,603,84,18,577],[2328,552,548,590]), ([20,18,82,84,88,603,194,100,577,36,104,98],[578,803,765,797,786,1987,2104,592,2915]),
  ([651,233,288,216,36,98],[2591,2607,1634]), ([682,233,288,216,36],[2761,2775,1634]), ([651,233,288,216,36],[662,2591,2917,1632,1634,1306,1344,2091,797,813,2687,2305]), ([99,192,477,291,36],[191,803,797,1392,1306,1344,1315,2778,2743]), ([363,96,177,178,147,34,144,381,194,233,288,216],[2092,1342,2407,1810,2048]),
  ([579,288,216,291,147,613,605,541,461,233,36],[1316,1318,1465,1987,1106]), ([25,84,177,578,288,216,100,104,98,233,36],[546,547,548,2480,1106,1481,591]), ([576,24,6,22,578,288,216,291,147,605,98,233,36],[998,2918,2919,2352,1316,1318,1106,2623,1481,2292,2790,609,552,550,551,591]), ([21,84,24,577,288,216,291,147,233,36],[191,578,765,803,797,786,2922,744,1318,1320,2820,2919,2918,1315,1316,2913,22,2581,2014,2326,1289,2914,1399,1394,2921,2751,2746,237,233,1504,2328,515,552,550,551,592]), ([18,82,98,84,20,603,194,100,577,36,104],[2916,2105]),
  ([82,603,20,84,578,577,98,100,104,194,36],[578,803,797,786,765,2926,543,2610,544,592]), ([603,20,84,24,578,577,98,100,104,194,36],[2927,542,550,554,590]), ([602,605,577,288,98,100,104,233,36],[2373,2914]), ([20,603,84,36,578,577,98,100,104,194],[2928,2927,546]), ([25,603,578,84,577],[549,546,547,548,592]),
  ([217,34,147,168,82,21,98,104,192],[2910,1833,1293,2326]), ([176,178,147,168,82,21,194,98,104,577,36],[2819,578,955,803,2326,2004,1833,1366,1369,1398,2722]), ([178,216,289,93,18,88,86,147,136,168,82,24,21,194,98,104,84,577,36],[578,803,765,797,786,1987,552,780,732,744,2819,2933,1307,1399,2410,1394,2715,2721,2751,489,199,1833,1513,485,1289,236,442,1342,2407,1384,2415,2048,2409]), ([177,80,234,362,289,93,88,86,290,136,168,82,578,104,577,36],[2817,578,1388,1307,1399,1394,2751,1513,238,1086,280,415,316,2757]), ([179,289,290,147,168,82,21,603,578,100,104,84,577,36],[146,592,2817,145,2328,578,1343,1421,1294,637,2314,1833,20,684,199,2775,2935,2764,2079,1513,238,1086,280,415,316,2758]),
  ([289,290,147,168,82,603,194,98,100,104,84,577,36],[578,803,765,797,786,1987,2930,146,592,2817,145,2328,2931,2936,2819,2934,2932]), ([216,233,288,86,21,84,36],[2918,2919,2913]), ([233,34,288,290,146,21,194,98,104,84,577,36],[145,578,803,732,2938,2910,2231,2581,2014,2719,1399,1398,1288,2004]), ([109,146,605,577,36],[2312,1398]), ([288,290,21,84,179,146,194,98,104,577,36],[146,143,145,578,955,2891,2939,2572,2538,1265,1282,2714]),
  ([34,232,168,82,21,179,146,237,98,104,36],[2572,1833,1265,1282,2714]), ([35,23,168,289,88,82,86,98,577],[2679,2156,349,415]), ([219,473,40,474,34,179,146,194,98,104,577,36],[578,2907,753,744,1265,2786,1399,1288,2023,1352,1336,2723,2729,1519]), ([41,168,82,21,179,237,98,104,577],[1390,2166,1282,1833]), ([21,176,218,40,168,34,82,179,146,194,98,104,192,36],[955,788,753,732,786,2942,1833,20,23,22,21,2910,2911,199,2938,2719,2785,1371,1329,1259,1334,2711,2729,2409]),
  ([234,289,176,40,34,146,194,98,104,192,36],[955,788,753,732,786,2910,2911,2719,1310,2026,1371,1329,1259,1334,2711,2729,2409]), ([145,235,289,20,176,218,168,82,179,108,194,98,104,577,36],[578,2010,803,765,797,786,1987,1314,1310,2817,1083,1166,2927,26,159,16,86]), ([289,176,218,40,168,34,82,179,146,194,98,104,577,36],[578,2946,797,2940,803,765,786,1987,813,2947,2948,2319,2748,674,1471,2817,1410,1413,2785,1166,2314,837]), ([144,235,288,176,40,34,146,194,98,104,577,36],[578,797,2940,2010,803,2004,765,786,1987,955,748,732,813,770,2748,2707,674,1471,2720,2786,1352,1354,1333,1410,2033,2021,2042,2081,1504,1083,2038,1511,2017]), ([290,681,648,85,218,235,288],[31,26,139,1558,2238,1634]),
  ([18,681,648,85,20,218,235,288],[31,26,838,2238,1634]), ([20,218,168,100,235,288,176,40,34,146,194,98,104,577,36],[578,797,2940,1166,2950,803,2004,765,786,1987,770,2930,26,2350,2880,2952,2677,2695,1354,2885,2688]), ([218,168,100,235,288,176,40,34,146,194,98,104,577,36],[2950,578,797,2940,2010,803,2004,765,786,1987,770,2953,1833,22,21,2306,542,1522,2695,1354,2688,2898,684,637,2591,2607,2885]), ([435,8,145,233,34,219,179,288,477,194,98,104],[1288,1282,1294,2695,1354,1049,2688]), ([84,18,21,603,219,168,179,288,176,194,98,104,577,36],[1282,1265,1294,578,803,765,797,786,1987,732,770,2328,2941,2931,1299,1705,2786,2718,1288,1698,2777,2938,1000,2023,1025,2955,352,348,413]),
  ([85,21,219,179,288,685,192,36],[1282,1265,144,636,1299,1705,2783,2786,1288]), ([21,603,219,168,179,288,176,194,98,104,577,36],[578,803,765,797,786,1987,817,2957,2956,542,543,544,592]), ([577,192,19,219,179,288,194,98,104,36],[780,770,1282,1265,1294,1247,545,542,2817,1299,1705,2786,1288,2677,2695,1354,1213,2688]), ([579,576,237,605,219,179,288,36],[1282,1294,1389,1395,1982,595,2763]), ([192,19,219,179,288,194,98,104,36],[1282,1265,1294,770,797,732,955,2959,2960,542,543,544,2817,1299,1705,2786,2718,1288,2763,1698,998,1233,595,2623,2955,1393,2068,344])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s15 : List (List ℕ × List ℕ) := [
  ([578,193,19,219,179,288,194,98,104],[76,271,578,1282,1265,1294,542,543,544,2817,1299,1705,1239,1240,999,998,2724,2623,1354,2871,344]), ([19,219,179,288,194,98,104,36],[1282,1265,1294,2961,578,2962,1389,1395,2689,769,2724,1354,343,2817,1705,1061,796,595]), ([600,44,34,40,146,194,36],[796,595]), ([579,193,219,179,194,36],[1282,1265,1294,1389,1395,2964,1061,954,2714]), ([232,34,40,32,146,194,36],[954,2714]),
  ([89,603,18,611,434,608,650,683,600,233,578,288,216],[1121,547,551,636,2913,609,348]), ([87,82,88,603,18,434,98,106,650,683,70,6,600,472,34,578,219,179,194],[1294,1636,1282,348,2352,2781,591,548]), ([82,88,603,18,434,98,106,650,683,70,6,600,472,34,578,219,179,194],[1294,1636,1282,2968,2788,2525,349]), ([34,193,219,179,194,36],[2965,190,76,271,578,1294,1636,1282,1265,2966,1239,1240,1632,1061,999,998,2918,2919,2724,816,2734,2623,1352,1350,1354,1410,2790,2024,2963,1481,2967,2969,546,347,351,412]), ([193,219,179,194,36],[1294,1636,578,190,2965,2970,1345,1296,1344,1387,1299,1347,2963,2891,153,148,550,351,143,2077,1137,2797]),
  ([288,601,35,219,179,194,36],[1389,1347,1299,1344,2971,1294,1636,2963,2891,546,550,347,351,143,2117,554,2227,2866]), ([83,18,611,289,578,434,290],[158,1522]), ([216,432,576,609,473,601],[836,1242,2623,1016,341]), ([24,136,22,82,18,475,176,601,35,525,405,541,477,192,219,179],[1294,1636,1387,1344,2010,1389,1513,1347,1345,1282,1265,610,413,551,352,353,2844,2884,2871,553,2872,2974,1288,2705,2742,1329,1333,1375,493,2021,243,240,452,279,486,2418,1241,2448,1071,1073,337,411]), ([25,611,289,578,290],[1083,157]),
  ([144,85,136,20,22,176,100,219,179],[77,1270,2971,962,1282,1265,1294,2732,2764,1413,682,639]), ([169,22,82,18,35,219,179],[1299,1389,1294,1636,2891,1270,77,2971,1387,1344,1298,2010,2976,1296,1345,2030,1166,2156,1347,780,753,786,770,147,727,1504,2872,395,590,1513,2975,352,551,2382,2867,2871,2977,1288,836,2623,335,341,13,410]), ([136,168,22,24,611,475,82,18,578,434],[610,2884,551]), ([216,609,473,576,432],[836,2623,335,341,13,410]), ([22,82,18,35,219,179],[1299,1389,1294,1636,2891,1270,77,2971,1387,1344,1298,2010,2976,963,1345,1296,2045,1166,2156,1347,780,753,786,1282,1265,2978,2979,159,160,161,2296,2118,212,592,2844,353,552,2364,2980,1288,2705,2742,1329,1333,1448,1375,493,2021,234,246,455,484,277,313,2448,1073,1072]),
  ([82,18,35,219,179],[1347,1299,1344,1296,1345,1294,1636,1270,77,2971,2891,1298,2030,2981,150,149,152,349,397]), ([18,35,219,179],[1389,1347,1299,1387,1344,1296,1294,1636,1270,77,2971,2982,546,550,347,351,143,2117,1137,158,2972]), ([35,219,179],[1299,1389,2983,542,2817]), ([290,19],[138,2817]), ([19,219,179],[77,1294,1270,2971,1282,2984,2786,2687,1636,2963,1314,2985]),
  ([106,26,609,576,24,86,88,137,434,22,82,176,18,216,98,104,192],[2023,2077,2827,2980]), ([107,609,576,216,145,34,40,146,194],[1352,1357,2688,2980]), ([108,24,86,84,168,88,137,434,22,578,82,289,18,216,145,34,192,40,146,194],[1310,1313,2687,1636,2010,1166,612,2328,2364,2988,2023,2987,415,353]), ([24,86,84,168,88,137,434,22,578,82,289,18,216,145,34,192,40,146,194],[1313,2687,803,1636,2989,1393,1398,2745,2988,2023,2987,415,353]), ([137,434,22,578,82,289,290,219,179],[1270,77,2971,1294,1636,1282,2984,2786,2687,1313,2947,2986,1288,1265,732,2718,2966,780,161,727,159,160,88,2990,548,1083,446,2871,2079,1380,1375,2988,1233,490,2023,2375,2448,2827,2169,2623,608,337]),
  ([70,72,76,537,576,609,216],[2623,513,7]), ([25,578,82,289,290,216,98,233,145,34,533,525,541,192,40,32,146,36],[1313,1636,547,548,155,2976,2871,2010,2079,1393,1378,1233,2711,490,505,2375,2448,2992,5,2,498,539,948]), ([609,576,88,86,136,434,22,24,82,176,18,216,145,34,192,40,146,194],[2687,1636,2988,2023,413,353,414,415,2980,354]), ([608,88,86,136,22,578,82,18,98,34,104,192,40],[2790,2779,1513]), ([88,86,136,434,22,24,578,82,176,18,216,145,34,192,40,146,194],[2687,1636,2995,2994,2079,1513,1504,612]),
  ([89,136,22,24,578,289,290,219,179],[1270,77,2971,1294,1636,1282,2984,2786,2687,1313,2947,1310,2986,1288,1265,2966,782,780,786,146,2105,551,86,1233,610,443,2790,1380,1375,2711,490,505,2375,2448,2992,5,2,498,539,948]), ([434,22,578,82,289,290,219,179],[1270,1294,1265,1282,77,2971,786,780,782,2984,2786,2966,2687,1288,2993,1636,1313,2947,2986,2991,2997,2996,145,352,86,413,233,1338,1333,2760,2688,2944]), ([87,362,22,24,235,289,290,18],[145,160,233,86]), ([136,22,578,82,289,290,219,179],[77,1294,1270,2971,1282,2984,2786,2687,1313,2998,1354,2688,1265,744,2723,1288,1636,770,2695,753,2729,1519,1336,762,1334,2044,2023,1338,786,780,782,2966,2993,2986,2997,1738,413,1118]), ([22,578,82,289,290,219,179],[1270,1294,1265,1282,77,2971,786,780,782,2984,2786,2966,2687,1288,2993,1636,1313,2947,2986,753,744,770,2998,2695,1354,2688,2723,2729,1519,1338,2999,3000,161,727,159,244,88]),
  ([23,82,289,290,219,179],[1270,77,2971,1294,1636,1282,2984,2786,2687,1313,2947,1288,753,744,1265,150,151,149,152,2368,88,236,1338,1333,2688,2723,2729,1519]), ([401,360,609,529,8,576,216],[1250,828,2623,1251,5,2,540,498]), ([93,611,506,505,22,18],[451,447,455,610]), ([169,506,505,22,235,289,290,18],[147,157,727,445,86]), ([505,96,82,289,290,219,179],[3002,1270,77,2971,1294,1636,1282,2984,2786,2687,1313,2947,2986,780,786,1378,1380,2010,2057,493,1492,3004,3005,487,161,156,450,610]),
  ([504,609,529,521,537,8,576,216],[2375,2448,2992,5,2,498,539,948]), ([82,289,290,219,179],[1282,1270,77,2971,2984,2786,1288,1294,1265,2966,803,788,782,780,786,3002,3001,1400,1395,1233,2711,490,505,2745,3007,1259,3006]), ([505,576,289,290,219,179],[1282,1270,77,2971,2984,2786,1288,1294,1265,2966,1233,1636,2687,1313,2947,3008,153,148,2986,158,143,86,788,782,753,786,1259,1378,1380,2010,2057,1492,3005,610,1493,550,233,1395,2629,1338,1333,505,3003,2729]), ([44,504,8,576,216,34,613,533,525,541,40,32,146,36],[2711,490,505,2745,3007]), ([45,136,22,24,83,176,219,179],[2986,77,1294,1270,2971,1282,2984,2786,2687,1636,1393,1395,2010,550,610]),
  ([576,289,290,219,179],[1282,1270,77,2971,2984,2786,1313,3008,153,148,158,3011,1288,1294,1265,2966,803,782,780,786,1233,3009,3010]), ([289,290,219,179],[2986,77,1294,1270,2971,1282,2984,2786,2687,780,797,1636,1265,1310,3008,143,153,158,3012,1247,2914,550,590]), ([85,6,650,683,70,290],[149,2352]), ([577,290,219,179],[1270,77,1294,1265,1282,2984,2966,2971,2786,1288,3013,998,2918,2919,732,2718,1698,3014,2894,2687,780,797,1636,1247,2914,2930,2939]), ([290,219,179],[2986,1282,1270,77,2971,2984,2786,1288,1294,2687,1265,732,2718,2966,955,797,1636,3013,998,2918,2919,1698,2894,3014,3015,2763,2960,1481,2382,2912,2938]),
  ([472,87,576,219,179],[1294,1636,77,1270,2971,1282,2984,2786,2687,770,3016,1314,1265,2966,1288,732,2718,1698,1000,1025,2955,352,348,955,797,2960,2763,2918,2919,2986,998,2623,2790,2894,1481,2967,2777,2024,412,2969,546]), ([84,576,219,179],[1282,1270,77,2971,2984,2786,1288,3016,1314,955,797,2960,1294,1265,2966,2763,2918,2919,2986,1636,2687,770,732,2718,1698,1000,1025,2955,998,2623,2790,2894,1481,2967,2382,2938,348,3017,1213,356,1522,1513,591]), ([576,219,179],[1294,1636,77,1270,2971,1282,2984,2786,2687,770,3016,1314,1265,2966,1288,732,2718,1698,1000,1025,2955,998,2894,2919,2918,2777,2986,955,797,2763,2960,2623,1481,2790,2967,3018,636,2352,1991,348,2368,2969,1213]), ([85,475,577,434,100,6,650,683,70,18,98,145,104,36,194],[636,2352,2105,2354,347,348,349,415]), ([219,179],[77,1270,1294,1265,1282,2971,1636,770,797,732,780,2984,2786,2966,2718,2687,1288,2986,3016,1314,2777,998,2918,2919,1698,2894,1000,1025,2955,3019,1247,2914,1399,2079,2023,3020,2930,2938,2958,348,1504]),
  ([34,98,434,18,217,21,84,36,104,577,179],[3021,24,22,23,20,578,2910,1719,2231,88,765,786,797,803,1320,1308,1987,2748,554,1399,2079,1522]), ([35,21,288,179],[2092,1299,2891,143]), ([434,18,217,21,84,36,288,577,179],[3023,3021,24,22,23,2092,578,3022,1392,1306,1350,1498,1396,2674,143,2231,2787,2123,592,397,2908,2721,349,353,1365,1366,1324,1368,2084,234,451,447,515,2124,2827,2900]), ([435,217,21,84,36,288,577,179],[3023,3021,24,2092,578,381,1364,1354,765,955,2708,2687,1399,1284,2909,2941,2954,1308]), ([21,84,233,36,288,577,179],[2092,578,3021,22,2938,24,3023,3025,3024,2985,343,1498,1833,2910]),
  ([291,217,20,84,36,104,577,179],[578,191,1320,1498,1308,1299,2748,1399,1398,1400,1284,1166,2930]), ([145,98,217,20,84,36,104,577,179],[3027,2985,578,3021,1399,2079,1398,1400,1284,1166,1523,1169,2915,2328,2930,592,827]), ([603,195,667,290,20,84,577],[662,579,2985,1169,2316]), ([195,176,40,34,144,98,290,217,20,84,36,104,577,218],[578,2319,2910,2985,579,662,1725,3029,2311,2123,1262,1410,2905,1393,2774,2731,2010,2668,2320,1523,88,554]), ([101,650,578,40,235,34,144,290,217,20,84,36,577,218],[2985,578,1262,1410,2905,2774,2731,2320,554,555,37,35,88]),
  ([176,40,34,98,217,20,84,36,288,577,179],[2092,578,2910,3028,3027,3021,3030,765,786,797,803,2950,1987,1421,3031,2311,2930]), ([578,100,168,603,611,98,18,217,20,84,36,104,577,218],[1523,2930,2915,1114,592]), ([579,40,34,144,36,192,179],[579,1982,797]), ([40,34,98,217,20,84,36,288,577,179],[2092,578,2910,3028,3027,2985,3021,3032,1264,1394,2744,2774,2751,2123,1164,1110,3034,1523,1083,2915,2328,846,115,1512]), ([41,98,217,20,84,36,104,577,179],[3027,2985,578,3021,1278,1369,1390,1989,1391,2010,1169,3033]),
  ([578,100,218,603,611,98,18,217,20,84,36,104,577],[3033,1169]), ([98,217,20,84,36,288,577,179],[2092,3027,2985,578,3021,3036,3035,1296,1387,1389,1388,1485,2010,3037]), ([217,20,84,36,288,577,179],[2092,578,3021,3027,2985,3038,1392,1306,1344,2901,1396,2751,2123,3034,1083,2915,2328,1523,592,590,550]), ([99,20,84,36,577,179],[578,1392,1306,1344,1498,1396,2123,3034,2985,1169,2931,2915,2328,2882,592,590,550]), ([18,603,578,20,84,577],[2931,1169,2915,2328,590,550,551,592]),
  ([603,578,577,20,84],[3041,542,543,544,545,592]), ([291,101,40,216,36,288,577,179],[1410,1296,1262,578,191,1320,2748,955,817,1414,2773]), ([82,92,88,24,168,362,434,611,176,145,18,602,578,98,216,233,288,192,218],[2373,2092,612,17,27,352,2134,1810,1336,245,2023,2884]), ([83,434,611,145,18,578,577,179],[2306,1522]), ([88,168,147,145,290,602,578,98,216,233,288,577,179],[2092,1399,2079,1083,2985,1364,3045,1343,2373,578,3021,3044,556,1513,150,2368,349,1213,2632]),
  ([168,147,145,290,602,578,98,216,233,288,577,179],[2092,1399,2079,2985,1083,3046,151,555,551,610]), ([147,145,290,602,578,98,216,233,288,577,179],[2092,1399,2079,2985,2373,1364,3045,3047,1504,350,150,151,349,1213,2632]), ([169,82,195,611,290,34,40,578,98,84,288,577],[381,2092,1504,350,150,151,349,2892,2632]), ([88,168,434,362,145,290,602,578,98,216,233,288,577,179],[2092,1399,2079,1083,2985,3045,2373,578,3021,3044,556,1513,150,2368,349,1213,2632]), ([145,578,84,233,36,288,577,179],[3026,3039,3042,2373,2092,3040,578,795,2929,3043,2985,1410,1296,1399,2079,1414,1634,3048,2734,816,272,381,3045,3049,1083,3050,151,555,551,610]),
  ([168,667,299,290,578,650,683,216,20,84,233,288,577,218],[1110,2320,554,672,640,643,681,1634]), ([578,84,233,36,288,577,179],[3026,3040,3039,2919,2918,2092,578,3021,3042,795,2373,2929,1262,1296,1410,3043,3051,2123,1454,2774,1532,2113,1371,1393,2010,3052,1504,150,151,349,2434]), ([579,36,577,179],[578,1391,1400,1389,3034]), ([216,681,85,233,36,288,218],[26,2918,2919,1634,2190]), ([18,34,40,144,217,85,36,104,577,179],[3021,36,16,31,21,26,3054,578,2238,2910,2908,2721,1350,2901,1322,1365,1366,1324,1368,2787,2085,2084,1494]),
  ([34,40,179,144,217,85,36,104,577],[3056,2985,1320,2748]), ([35,136,85,578,288,577,179],[2092,578,1344,1387,1299,1347,1388,2010,139,2891,1522]), ([41,217,85,104,577,179],[3021,31,26,578,1278,1277,1306,1390,1308,2276,139,2238]), ([233,36,288,577,179],[3054,2092,578,3021,3053,26,21,31,2880,3055,36,3058,3059,3057,1396,1399,2079,1284,2910,1504,2238,2677,2264,381,2954]), ([34,40,145,85,36,288,577,179],[3054,3021,26,2092,1399,2079,1504,1396,3060,2572,2753,1558,972,1320,2954]),
  ([35,145,85,578,288,577,179],[1399,1396,2092,578,1345,1296,1299,1347,2030,139,2891,1846]), ([145,85,36,288,577,179],[3060,3054,2092,3021,1396,3062,2572,3061,1558,1308]), ([41,85,232,104,179],[3021,16,31,21,26,1278,1277,1306,1308,2075,139]), ([290,98,85,36,288,577,179],[3060,3054,2092,578,3021,139,1558,2572,1345,1296,1347,1388,2891,2030,1846]), ([291,40,144,577,179],[1320,1299,2748]),
  ([195,362,475,603,611,168,99,290,681,24,22,85,578,288,577],[139,2882,381,662,1114,2979,2831,1118,642,2885,2124]), ([85,36,288,577,179],[3060,3054,2092,578,3021,26,21,31,2880,3063,3064,3066,139,1558,3065,953,1392,1344,1350,2674,2901,2722,2751,2123,2787,1324,2882,3067,963,2709,1364,2329,1846,1118,2884,2124,556,2885,612,356]), ([22,434,88,82,18,475,603,611,84,578,577],[2931,1504,2884,2328]), ([147,434,99,36,288,577,179],[3068,3040,1498,143,1396,578,1344,1306,1350,2787,3021,23,22,3054,1392,2751,2123,2985,3069,349,415,2845,2821,1421,2771,2317,2885]), ([434,99,36,288,577,179],[3021,3068,3040,22,23,1498,143,2985,1396,578,1344,1306,1350,2787,1392,2123,2751,3054,3069,2821,2845,2898,3070,2743,803,662,2298,637,2885,683]),
  ([99,36,288,577,179],[578,1392,1306,1344,1396,3071,381,1364,803,2743]), ([435,144,34,36,192,179],[381,1364,1354,765,2708]), ([194,146,144,40,235,34,98,36,288,577],[2092,578,797,2950,596,1394]), ([195,434,290,144,40,34,98,84,232,578,36,104,577,218],[2572,2985,1899,578,974,839,2538,2906,3042,554,795,2123,1454,1522,1393,2010]), ([83,611,434,18,578,577],[554,1522]),
  ([20,176,434,290,144,40,34,98,84,232,578,36,104,577,218],[578,3075,797,2572,2985,1899,3042,2914,2123,1262,1393,2010,3076,2906,151,25,2716]), ([21,290,235,232,218],[2985,1899,23,2538]), ([144,40,34,98,84,232,36,104,577,179],[2572,3054,578,3021,3066,3073,3075,797,3078,3042,3077,1454]), ([290,434,40,34,98,84,232,36,104,577,179],[3079,1399,2079,2572,3054,578,3021,2985,3078,1899,3045,3042,2906,795,2914,151,25,1262,2716]), ([434,40,34,36,288,577,179],[2092,3060,3068,3072,3079,1399,2079,2572,3054,3021,3080,191,1320,2754,2966,2954,545,1504,350,2354,1899,3045,28,2053,2890]),
  ([40,34,36,288,577,179],[2092,3072,3060,2572,3068,3054,578,3021,3079,1399,1398,3081,381,1364,1354,1359,2966,2688,1262,1166,2954,3042,22,2890]), ([34,36,288,577,179],[3072,3068,3060,3054,2092,3021,2572,3082,1278,1989,1308,3042,3078]), ([36,288,577,179],[2092,3054,3068,3072,3083,1296,1387,3023,1485,3042]), ([35,288,577,179],[3084,1302,2985,1300,2092,578,1387,1347,1389,1388,2891,2010,3076]), ([84,603,683,235,578,650,290,288,577,218],[3042,22,2231,3078,2913]),
  ([176,108,578,288,577,179],[3084,1302,2985,1409,1407,1300,1266,1406,2092,578,3021,2276,2121,1166,3086,26,21,31,1558,2238,2190,2880,1634]), ([85,216,648,18,98,96,100,288,179],[2092,3021,26,21,31,16,2880,2075,1634]), ([22,233,20,434,84,177,578,34,18,650,37,288,577,218],[1269,1408,1634,2761,3042,1390,578,1399,1394,2751,3076,988,1504,681,17,32,352,640,2134,2140,1810,744,1323,1470,1342,2136]), ([233,20,434,84,177,578,34,650,290,37,288,577,218],[1269,1390,2985,1300,1266,2092,3089,150,151,349,2434]), ([20,434,84,177,578,34,650,290,37,288,577,218],[2985,1390,578,1399,1394,2751,3076,1300,1266,1406,2092,3090,2073,2059,2103,2188,2420,2066]),
  ([434,84,177,578,34,650,290,37,288,577,218],[1390,578,1399,1394,2751,1269,1408,2985,1300,1266,2092,3076,3091,20,23,22,2420,1634,2913,2761]), ([177,578,288,577,179],[3085,3084,1302,2985,1409,1300,1266,1406,578,3021,1390,1399,1408,1269,3088,3092,381,1364,1354,770,753,2789]), ([21,84,683,235,650,290,288,218],[22,3078,2370]), ([233,667,216,20,84,434,611,40,683,299,578,650,290,98,96,288,577,218],[2092,3052,1504,150,151,349,2434]), ([232,20,84,82,235,290,98,96,100,104,218],[2985,2059,2103,2188,2420,2066]),
  ([666,176,37,192],[1407,1300,1406,812,675]), ([84,667,434,611,40,683,299,235,578,650,290,98,96,100,288,577,218],[2985,3076,2092,3094,3096,3095,1523,1164,1083,1110,2320,846,556,612]), ([578,288,577,179],[3085,3084,1302,2985,1409,1407,1300,1266,1406,2092,578,3021,3093,2276,2034,2121,3087,1393,1366,1369,1398,2751,1532,3097,3098,26,31,2238,2190,3088]), ([579,577,179],[578,579,1400,2750,803]), ([85,176,290,98,194,144,577,179],[2985,578,955,753,732,786,3100,3099,3021,26,1254,159,21,31,16,2159,86,2166,2911,2785,1371,1266,1329,2742,2746,2715,2728,1343,1385,515,2156,1494,553]),
  ([35,24,104,362,434,84,176,290,98,289,578,577],[2985,578,1345,1296,1387,1485,2030,2010,2882,1846,1086,2883]), ([34,650,40,36,44,84,176,290,98,144,289,578,577],[578,2123,2319,3042,2316,147]), ([104,35,362,434,84,176,290,98,289,578,577],[1387,1296,1485,3102,2931]), ([35,362,577,434,84,176,290,98,289,578],[3104,1386]), ([97,84,176,290,98,541,144,577,179],[3100,3099,578,1371,1266,1277,1365,2742,1532,1343,1421,3103,3105]),
  ([35,96,84,176,290,98,577,179],[2985,3100,3099,578,3021,1345,1296,1386,1387,1347,1485,2030,2276,3042,1846,147,1833]), ([603,104,96,84,176,290,98,237,577,179],[2985,3100,3099,3021,2931,3042,2882,20,22,147,143,2945,199,2785]), ([21,299,84,290,289,218],[20,23,22,147,143,199]), ([610,40,104,34,176,98,144,192],[2010,2751,1393]), ([88,86,22,168,82,611,299,84,18,578,577,218],[199,612,1512,556])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s16 : List (List ℕ × List ℕ) := [
  ([168,82,611,299,84,290,289,578,577,218],[3109,2985,1110,2446,2411,3111,161,1489]), ([82,611,218,299,84,290,289,578,577],[3112,152,1504]), ([104,434,96,84,176,290,98,237,144,577,179],[3107,2985,3100,3099,578,3021,3108,1446,2785,3110,2973,3113]), ([105,34,84,176,290,98,144,577,179],[3100,3099,1372,1280,1268,1636,3103,1421]), ([176,290,98,194,144,577,179],[578,955,753,786,770,3100,3099,3101,3106,3107,3115,3108,3114,1446,1364,1354,2789]),
  ([84,82,147,611,36,603,40,34,290,98,194,144,289,578,577,218],[578,732,3042,3113,147,2159,2715,2937,1262]), ([290,98,194,144,577,179],[578,732,797,3100,3099,3021,2985,3116,1388,1307,1394,1747,1301,2751,596,3073,2976,2973,1421,2882,3117,26,1254,159,21,16,639,2880,1504,2159,2715,2979,1513,682,3057,1322,1365,1323,2907,2024,612,2775,2165,352,2063]), ([291,144,577,179],[1320,1308,1299,2748]), ([194,144,577,179],[3119,2985,3100,3099,578,797,3118,1392,1300,1306,1344,2674,2756,1445,2751,596,3073,1846,2976,1343,2882,1086,3069,1504,159,2979]), ([99,434,362,290,144,289,578,577],[2985,578,1392,1306,1344,2674,2756,1445,2751,1846,1086,2976,1504,2882,2979,3069,159]),
  ([44,522,92,88,168,82,648,234,104,681,16,24,136,22,34,40,98,195,18,144,577],[578,778,2910,953,381,2751,489,2835,612,1322,1365,2911,1323,2907,2024,352,2165,2063]), ([45,298,40,98,289,577],[2159,1371,1394,2785]), ([85,34,40,144,577,179],[3100,3099,3119,3120,272,381,3121,662,479,2985,578,3021,26,1254,159,21,31,16,639,2880,2159,86,682,815,2859,3123,2751,2973,1504,1513,610,551,449,3122,487]), ([136,88,22,168,298,82,24,611,84,34,40,98,434,18,144,289,578,577],[2159,578,1513,2979,592,2787,795,1747,1329,2785]), ([88,22,168,298,611,84,34,40,98,434,290,144,289,578,577],[2985,2973,2976,3125,160,556,612]),
  ([22,168,298,611,84,34,40,98,434,290,144,289,578,577],[2976,2985,3126,161,551,610]), ([168,611,84,34,40,98,434,290,144,289,578,577,218],[2985,2973,3113,2159,578,3127,150,151,25,349,88,415,316,280,2910,2787,751,2019,1448]), ([611,84,218,34,40,98,434,290,144,289,578,577],[3128,152,1504]), ([34,40,144,577,179],[3100,3099,3119,3120,272,381,3121,578,3021,3124,3129,801,2751,1495,1394,3110]), ([35,98,195,290,289,578,577,218],[381,272,2985,578,1296,1386,1387,1388,1485,2156,3105,2010,835,26,159,31,1504,2979]),
  ([144,577,179],[3100,3099,578,3021,3119,2985,3120,272,381,3121,3131,3130,1278,1277,1280,1369,1390,1712,2034,2010,837,3113]), ([299,603,290,289,578,577,218],[2985,837,3109,3042]), ([84,577,179],[3132,1399,578,1396,3100,3099,1310,1312,3021,1314,1398,1166,3133,2034,1277,1266,2985,2079,2976,2882,3042,22,147,143,612,2328,2936,1513,2943,2946,662,2160,637]), ([195,34,87,82,648,681,16,136,22,360,216,42,32,40,88,18,24,611,98,104,577],[578,272,2835,241,768,2907,2736,278,2165,742,2730]), ([34,577,179],[3132,1396,3100,3099,1312,578,1399,1398,1310,1166,1314,2985,2079,2976,2882,3021,3134,26,159,1513,1504,610,550,612,2350,21,2880,16,3133,2034,1334,1283,1329,1365,1277,1266,3135,770,744,2949,1364,2884,352,2907,2736,278,2165,2730]),
  ([577,179],[3021,578,3100,3099,3132,1312,1396,1399,2079,1398,1314,1310,2976,2985,1166,2882,3134,26,159,1504,610,550,3136,1347,2156,2884]), ([71,385,601,401,648,360,576],[224,227,230,311,294,537,536,538,632,588]), ([194,95,681,144,42,44,36,40,26,91,473,432,84,137,22,24,603,459,32,18,578,192,179],[3137,786,753,748,2742,2728,2739,1343,1421,234,246,637,643,313,2382,394,296,3138,1002,337,339,411,393,537,540,534,632,587]), ([70,457,601,648,681,473,432,576],[1002,337,339,411,393,537,540,534,632,587]), ([384,20,16,42,36,26,22,32,192],[296,747,2740]),
  ([22,168,35,18,176,104,578,289,98,179],[1299,190,1387,2010,2976,1347,2973,1296,1166,1345,2030,2156,2116,3137,3021,2979,161,159,160,2297,2844,592,415,2364,353,2980,35,199,88,2034,953,2201,2196,1371,1329,1283,2764,2587,684,3139,272,662,2308,234,246,637,2382,394,3140,3141,3138,2366,313]), ([168,35,18,176,104,578,289,98,179],[1299,190,1387,2010,1347,2973,2156,3142,150,151,349,415]), ([651,144,42,44,32,192,179],[662,1421,966,2706]), ([35,18,176,104,578,289,98,179],[190,3137,3021,1296,1387,2116,1299,1347,2156,1166,2010,2973,2976,3143,152,147,727,1513,610,413,551,352,353,354,2844,611,2980,1164,2034,1371,1266,1329,1283,2764,2903,682,3144,639,2585,2382,1472,2766,3140,338]), ([169,299,217,18,218],[24,1164]),
  ([137,168,82,235,217,84,218],[37,38,35,88]), ([667,136,20,168,82,650,84,18],[672,671,640]), ([666,144,176,98,192,34],[2319,3097]), ([168,82,667,235,217,650,84,18,218],[1833,3147,3148]), ([169,235,217,18,218],[34,29,712,24,19,86]),
  ([291,144,32,34,192,179],[191,1320,1308,1302,955,2720]), ([521,689,504,648,576],[2447,2448,833,698,632,633,699]), ([194,520,601,36,648,40,17,602,80,136,83,88,681,24,86,22,100,290,145,32,168,42,84,34,18,176,104,192,98,179],[1166,1393,3137,765,770,780,748,490,1364,1343,351,1727,234,413,2030,2737,1717,299,2907,2736,1336,2740,3140,3138]), ([195,601,36,648,40,17,602,80,136,83,88,681,24,86,22,100,290,145,32,168,42,84,34,18,176,192,98,576],[272,381,234,351,1727,1717,299,316,413,764,2030,2737,747,2740,751,1443,768,2736,1336,3138,3140]), ([522,33,176,104,192,98],[1366,1365,778,493]),
  ([297,504,216,609,8,576,432],[2169,2623,337,10,8,7,195]), ([9,609,216,576],[537,13,536,538,608]), ([70,297,609,432,216,576],[2623,337,10,8,7,195]), ([297,609,8,432,216,576],[3159,9,5,2,335,194]), ([34,194,22,40,84,82,88,86,104,232,472,98,179],[3021,2572,87,2188,15,20,85,2906,2056,1320,1302,2966]),
  ([35,82,104,98,179],[1299,1389,2891,1298,3145,2985]), ([177,601,22,41,84,86,98,179],[1308,3137,1307,2865,2866,2585,2854,1537]), ([193,601,20,22,24,41,84,88,86,98,179],[3163,3137,190,661,2865,2902,1535]), ([41,84,83,88,86,104,98,179],[3137,1278,1369,1391,1308,542,546,550,148,143,1137,3163,3164,2010,610,158,2865,2863,2902,815,1450]), ([601,288,290,84,176,192,22,86,98,179],[3137,2865,2864,2902,815,1450]),
  ([649,137,683,650,84,22,86],[987,643,684]), ([506,539,168,88,29,86],[451,449,517]), ([35,179],[3137,1345,1296,1344,1386,1387,1299,1347,1389,3162,2985,153,148,143,351,550,2077,1137,2797,2117,2094,158,355,2873]), ([680,650,24,28,18,108,98,36,146,194,84,86,600,104],[2761,683,816,2734,637,1410,1137]), ([101,681,435,291,288,179],[3169,1320,191,1308,1354,2688,1302,2754,1240,3073,1284,1414,1634]),
  ([433,36,435,179],[3169,380,1359,3073]), ([651,473,432,98,36,288],[2591,2607,2885]), ([435,291,83,288,179],[1302,1308,1320,191,2092,3169,3137,3021,2690,1354,3172,2688,2876,2873,1965,1566,2790,2745,1393,1395,542,550,546,609,27,28,26,3173,3170,3171,2885,2173,638,637,684]), ([432,473,291,83,288,179],[3174,343,347,1308,1320,191,2092,3169,3137,2873,1965,2745,1393,1392,1395,2011,550,546,609]), ([433,291,83,288,179],[3174,351,343,347,1302,1308,1320,191,2092,3169,3137,3021,380,355,770,2920,2907,413,31,546,32,2902,1395,2964]),
  ([291,83,288,179],[2092,3169,3137,3021,191,1320,1308,1302,3174,347,343,351,3176,3175,2688,1352,1350,2077,31,546,32,2902,1395,2964]), ([43,98,472,24,22,18,83,104,179],[1352,1354,2077,351]), ([194,146,98,472,83,288,179],[2092,3177,2985,148,153,3178,143,3169,3137,2688,1278,1369,1391,2784,550,2866,1137]), ([195,98,472,83,288,179],[2092,3177,2985,148,153,3178,143,3169,3137,3021,579,662,2114,550,767,2736,1278,1369,1137,2823,2856,2864,1691,1537,815,2859]), ([98,472,83,288,179],[3177,153,148,143,2985,2092,3169,3137,3178,3180,769,3179,1364,1405,2293,550,2736,1278,1369,2784,1137,2866]),
  ([472,83,288,179],[3177,153,148,2985,3137,3181,2690,2124,351]), ([601,99,83,288,179],[3137,2690,351,1350,1306,3182,3177,153,148,2985,3169,1566,2797,355,1355,413,2787]), ([99,83,288,179],[3177,153,143,2985,3169,1392,1300,1306,3183,1464,977,550]), ([579,40,83,288,179],[3184,3182,3177,153,148,2985,2092,3169,3137,579,1395,1405,2689,803,2750,2745,2873,1359,2907,351,355,413]), ([608,28,98,24,22,18,104],[2790,609]),
  ([435,433,192,40,179],[3169,381,1364,1354,1359,770,2707]), ([40,83,288,179],[3184,3182,3177,153,148,2985,2092,3169,3137,3185,550,3186,2394,2873,2907,3187,351,355,413]), ([83,288,179],[2092,3137,3021,3177,2985,143,148,153,3182,3184,3188,1278,1369,1391,550,3186,1137,2394,2823,2865,2866,2856,2864,1537,815,2859]), ([601,195,22,41,192,288,179],[662,1308,2985,1306,3137,3021,2823,2856,2864,1537,815,2859]), ([195,22,28,24,41,192,288,179],[1308,2985,1369,1306,1277,1278,3189,2092,3021,3190,1101,1137,1611,20,22,21,2374,2420,2856,2298,1634]),
  ([22,28,24,41,192,288,179],[1308,2985,1369,1306,1277,1278,3189,2092,3137,3021,3191,817,2784,2866,1137,20,23,21,2374,2420,2783,2585,2913,1634,2859]), ([296,88,80,84,86,41,82],[1278,1695,198]), ([216,297,233,609,288,576],[998,1698,2623]), ([23,41,192,609,288,179],[1308,2985,1306,3189,2092,3169,3137,3021,150,149,25,28,2367,3193,3194,2910,3151,88]), ([84,86,29,41,192,609,288,179],[1370,449,1391,551,552,1308,2985,1306,3189,2092,3169,3137,3021,2367,3193,2373,3194,592,2910,3151]),
  ([217,85,24,22,18,98,192,104,179],[3169,3021,2910,2238]), ([85,24,41,192,609,288,179],[3195,1308,2985,1306,1278,2092,3137,3021,21,16,3064,3197,3194,1695,196]), ([24,41,192,609,288,179],[3195,1308,2985,1391,1369,1306,1278,2092,3137,3021,3192,551,3198,3196,22,2823,2372]), ([41,192,609,288,179],[3189,2092,3169,3137,3021,1306,1391,1308,2985,3199,31,547,548,32,30,2367,3193,2373,3194,592,2910,3151]), ([217,25,18,98,84,86,192,288,179],[3021,30,33,3189,2092,3169,2910,3151,88]),
  ([233,216,609,288,576],[998,2623,10,8,7,130,84]), ([25,18,98,84,86,192,609,288,179],[3189,2092,3169,3137,3021,3201,3202,2572,2188]), ([88,235,232,18,475,84,86,434,433,82,218],[2827,87,20,1722]), ([232,24,18,475,98,84,86,434,433,288,179],[3189,2092,3169,3021,2572,3204,28,23,18,85]), ([18,98,84,86,433,192,609,288,179],[2092,3169,3200,2907,3187,3189,3137,3021,3203,3205,3202,2910,3151,3147,1833,1722,88,28,18,86]),
  ([98,84,86,433,192,609,288,179],[3200,3187,3189,2092,3169,3137,3021,2907,3206,2985,345,346,191,1320,1302,415,28,543,2902,1395,2964]), ([19,578,611,434,433],[346,1511]), ([168,459,578,475,611,84,86,434,433,82,218],[3208,397,357,353,349,413,2881,33]), ([84,86,433,192,609,288,179],[3200,3187,3189,3169,3137,3021,3207,1392,1300,1350,1355,2751,2787,2123,3034,2755,3208,3209,758,350,354,1513,395,2587,23,591,2824,1537,813,797,2775,2305,2860]), ([474,433,104,192,40,34],[2907,2192,1350,2787]),
  ([169,18,24,22,475,434,433],[758,354,413]), ([99,144,18,85,86,40,433,192,288,179],[3187,3169,2092,3211,3021,26,31,3212,21,2880,3189,3137,1392,1300,2751,2123,3034,2881,2979,1121,1537,2329,642,2776]), ([98,18,85,192,609,288,179],[3021,31,21,26,2092,3169,3137,3197,3202,2572,838]), ([18,86,433,192,609,288,179],[3210,3200,3214,1355,3213]), ([86,609,473,288,179],[3169,2394,3200,2092,3137,2873,3211,3187,3189,3021,3210,26,21,2880,3215,2985,345,346,191,1320,1302,415,543,1395,2782,2964,2350,1537]),
  ([609,473,288,179],[2092,3169,3137,3021,2394,2873,3200,3187,3211,3216,344,32,27,2204]), ([87,18,475,434,433,218],[32,27,2204]), ([579,613,40,608,179],[3169,1395,1405,2745]), ([611,578,24,22,86,18,475,434,433,608,82],[3212,609,2881,551]), ([613,24,22,18,475,434,40,433,608,288,179],[3021,3218,3189,2092,3169,3219,3220,2790,2702,1392]),
  ([24,22,18,40,433,192,608,288,179],[3021,3187,3169,2092,3211,3218,3189,3221,803,801,579,3220]), ([25,86,40,192,608,288,179],[3189,2092,3169,3021,33,2779,447,548,479,3219,802]), ([18,40,433,192,608,288,179],[3169,2092,3211,3187,3189,3021,3218,3223,3222,28,2821]), ([40,433,192,608,288,179],[3189,2092,3169,3187,3211,3224,2985,344,345,346,191,415,802,543,3219]), ([89,41,192,288,179],[1391,3021,28,33,551,3192]),
  ([434,475,93,86,88,18,611,578,433,82],[2821,2827,1513]), ([216,297,233,84,28,24,86,41,192,288,179],[1308,2985,1369,1306,1278,2092,3137,1106,998,1698,1137,2938,1409,2913,815,1256]), ([86,41,192,608,288,179],[3226,2092,1306,2790,1391,1370,1369,3189,3169,3021,611,447,451,2364,25,26,2367,3193,3228,2910,29,88]), ([433,192,608,288,179],[2092,3137,3021,3225,1278,1277,1306,1369,1391,1308,2985,3226,3229,22,32,27,2784,2059,2823,381,2372,1838,2880,3197,731,2008,1634,3055,1408]), ([41,192,473,288,179],[3137,3217,3230,1566,2092,3021,1278,1306,1369,1391,1308,3229,1101,2985,22,27,2382,2877]),
  ([18,108,98,87,22,192,473,288,179],[3217,2629,3230,3137,2877,3021,32,22,1566,2092,3169,2382,1101,2780,1213,2910,846]), ([108,98,87,22,192,473,288,179],[3217,3230,3137,2877,2106,2100,1566,2092,3169,2629,3232,2985,344,2291,191,1320,1302,3073,1101,817,1490]), ([19,578,44,84,40,600,179],[3169,2985,2291,1302,876]), ([578,98,87,22,192,473,288,179],[3233,1393,3217,3230,3137,2877,3021,32,17,22,3231,1566,2092,3169,3234,2382,876,1406,1266,2075,1213,2910,846]), ([579,192,473,288,179],[3231,3217,3230,3137,579,3219,1965]),
  ([98,22,192,473,288,179],[3236,3217,3230,2106,2100,3137,2876,2877,3235,2900,2525,1409]), ([86,36,22,432,473,288,179],[2106,2100,3137,2876,3021,2900,2525,21,2880,1421,2776,2885]), ([22,192,473,288,179],[3217,3230,2106,2100,3137,1566,2876,3169,3021,3237,1300,2690,3238,22,344,2899,2880,2352,2885,1421,2776]), ([651,99,40,600,179],[1300,1392,3169,662,1421,2964]), ([99,192,473,288,179],[3236,2092,3189,3169,3021,3239,27,3231,3217,28,2779,544,26,3137,3230,1566,2876,2899,3240,637,683,684,2885,638]),
  ([234,98,432,192,473,288,34],[2092,2572,2910,1213]), ([192,473,288,179],[3217,3189,2092,3169,3021,3230,3239,27,25,28,26,3241,3242,88,2890,2895]), ([169,84,86,98,473,288,179],[3243,380,3189,2092,3169,3021,2897,2890,28,2895]), ([22,84,86,680,179],[2585,2587,1409]), ([84,86,98,473,288,179],[2092,3169,3243,1240,2572,380,661,2885,3189,3021,3244,3245,25,28,88]),
  ([85,680,179],[3021,26,21,2880]), ([98,473,288,179],[3243,380,661,2885,3247,1240,3137,2797,3217,2092,3169,3021,2572,3246,973,1899,1965,2985,1308,1302,2754,3219,1481,2291]), ([473,288,179],[3137,3021,3217,3243,380,661,2797,2876,2885,3247,3248,1392,1306,2626,2301,3240,3234,2382,22,637,683]), ([600,578,99,84,86,288,179],[3249,1306,1539,3137,2690,1562,3189,2092,3169,3021,2301,2899,23,2632,591,353,349,548,2124]), ([22,601,99,84,86,288,179],[1350,1306,1300,3249,3169,3137,3021,2587,1537,2775,2308,2860,2688,1421]),
  ([23,434,40,86,472,82,104,218],[28,349,2632]), ([99,84,86,288,179],[3249,3189,2092,3169,3137,3021,1300,1306,2690,3252,3251,1464,3250]), ([649,36,22,98,84,86,179],[2607,2775,2903,936,3167]), ([233,137,168,648,681,98,84,288,179],[3189,2092,3169,3021,1632,1634,2910,3147]), ([232,88,22,40,84,86,288,179],[3253,3249,3189,2092,3169,3021,2572,3161,87,191,20,2906]),
  ([88,648,434,22,40,84,86,288,179],[3245,3253,3249,3189,2092,3169,3021,2632,345,3256,1632,1634,2910,3151,3255,1833,88,1722]), ([578,89,648,36,681,22,40,600,98,86,288,179],[3021,18,23,33,3189,2092,3169,543,551,977,1371,2904,1632,1634,2910,38,86]), ([36,434,22,40,600,84,86,288,179],[3245,3253,3169,3254,3257,3258,579,1395,1405,2964]), ([648,18,96,100,434,22,40,84,86,288,179],[3245,3253,2092,3169,3021,3257,33,23,18,2103,1632,1634,2910,38,86]), ([683,650,86,649,84,22],[3167,987,936])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s17 : List (List ℕ × List ℕ) := [
  ([434,22,179,40,600,84,86,288],[3259,1406,1266,1407,1302,1409,2985,3260,661,1408,2121,3261]), ([435,40,472,179],[3169,381,1364,1354,2688]), ([40,600,84,86,288,179],[3249,3189,2092,3021,3263,3252,3262]), ([600,84,86,288,179],[3253,3189,2092,3137,3021,3264,1278,1369,1391,1308,1101,2985,2382,20,23,2374,2367,3202,2938,3229,1409,1632,2913,2761]), ([192,41,86,288,179],[3200,3229]),
  ([41,84,86,288,179],[3137,3253,3265,2865,3189,2092,3169,3021,1278,1277,1308,3266,1691,1061,2761,2572,3094,3096]), ([84,86,288,179],[3249,3189,2092,3137,3021,3253,3265,3267,3263,3252,3245,2902,1691,1537,1302,3166,1408]), ([98,290,601,86,288,179],[2985,3268,3247,1691,3021,31,21,26,3189,2092,3169,3137,3197,2906,1106]), ([99,601,86,288,179],[3137,3268,3247,1537,3021,26,1300,2329,2775,2776,2860]), ([601,86,288,179],[3268,3247,3021,26,3137,1537,3270,2865,3269,2190,1302,2775]),
  ([291,40,86,288,179],[3249,3263,3271,3268,3247,3021,16,31,21,26,3189,2092,3169,191,1320,1302,2688,2964,1352,1329,1350,1395,2024,1562,2904,3055,1632,2910,2238]), ([98,290,86,288,179],[2985,3268,3247,3021,31,21,26,3189,2092,3169,2906,1632,3197,3055,1634,1406,1266,1409,1408,2323,2034]), ([40,86,288,179],[3271,3021,3268,31,21,26,3249,3189,3169,3263,3272,2985,3273,1392,1300,2124,1464,977,353,551,2589]), ([86,288,179],[3274,1306,1308,3273]), ([41,600,98,18,288,179],[3021,3275,27,32,17,22,2092,1278,1277,1369,1391,2784,2075,1101,2382,3247,1632,3197,3055,1634,1408,2115,3097]),
  ([98,290,288,179],[2985,3021,3275,27,32,3249,2092,3169,3137,2823,3276,3263,352,412,2077,767,2736,1352]), ([290,288,179],[3021,3275,27,32,3249,3137,2985,3277,2690,2124,352]), ([288,179],[3169,3021,2092,3249,3275,32,27,3278,191,1320,1308,2688,3263,1352,1350,344,2781]), ([475,216,291,87,179],[1320,1636,3021,27,3169,3279,190,191,765,1314,1471,1302,770,2920,17,32,22,3073,344,3152,1262,2075,1308,1322,2781,352,1324,3137,3218,413,1234,245]), ([216,291,87,179],[1320,1636,3021,27,3169,3279,190,191,765,1314,1471,1302,770,2920,17,32,22,3073,344,3152,1262,2075,1308,1322,2781,2707,3137,3280,2023,3211,1332,1234]),
  ([291,87,179],[3021,27,32,22,3279,190,3169,191,1320,1302,1314,770,1636,3073,2920,344,3281,2910,846]), ([37,40,98,298,289],[2159,1266,1301,2785]), ([40,26,98,87,179],[3279,3282,160,3021,27,17,32,314,2985,278,413,22,395,2446,2159,86,3169,190,2910,2572,953,731,3137,3283,2757,2911,2023,2715,1336,2760]), ([41,98,298,289],[190,731,1277,1307,2008]), ([98,87,179],[3279,3021,27,3282,2446,2159,17,32,2985,22,160,86,190,3169,3285,3283,3284,352,381,1364,3073,2947,1313]),
  ([87,179],[3279,3137,3021,32,27,3282,2985,160,3286,2690,2756,352,413]), ([194,290,22,26,99,179],[3137,2690,3279,1300,1306,190,3169,1309,3034,1392,2751,2985,2973,3287,2756,2976,413,161,727,415,3021,159,2827,2124,1445,592,552,609,2980,3147,2721,1324,234,2908,1322,2759,1365,2085,313,1262,2764,684,246,3245,1350,2755,770,748,2707,2042,1421,3261,637,589,394,296,3140,3138]), ([290,22,26,99,179],[3279,190,1300,3169,1350,1309,2755,1306,3034,1392,2751,1445,2756,3137,2690,3287,3021,2985,2976,2973,2124,413,727,159,161,2827,415,592,3245,552,609,2980,3147,2759,2721,2908,1322,1262,1365,1324,2764,2085,234,246,684,313,3288,662,2308,637,589,394,3140,3138,296,747,2043]), ([291,99,192],[1300,191,2920,770]), ([23,99,179],[3137,2690,3279,190,3290,1300,1306,3169,1309,3034,1392,2751,2985,2973,2756,3287,3021,152,28,349,415]),
  ([194,88,99,179],[3291,1300,1306,3279,190,1309,3169,3290,3137,2690,3034,1392,2751,2985,2973,3287,3289,353,2756,415,147,3021,354,2589,727,1513,611,2980,2445,2774,2976,19,1324,1467,243,240,2905,3151,2908,2764,1365,1322,1350,2755,1445,770,748,817,2707,2042,1421,2768,987,2279,396,591,298,3140,3138]), ([88,99,179],[3137,2690,3279,190,3290,3291,3289,353,1300,1306,3169,1309,3034,1392,2751,2985,2973,1350,2755,1445,2756,3287,3021,2589,415,727,147,354,1513,611,2980,2445,2905,3151,2774,2908,1324,2764,3292,662,2856,2308,2279,396,591,3140,2766,338]), ([99,179],[3279,190,3169,3021,1392,1300,1306,1309,1445,2751,3034,3290,2985,2976,3293,161,23,551,590]), ([290,603,144,40,89,179],[3021,23,33,28,3294,3279,190,3169,2985,161,1736,590,3283,551,3034]), ([298,8,504,216,609,43,96,100,104,301,179],[3294,3279,190,3137,2034,2035,1353,3157]),
  ([603,144,40,89,179],[3021,18,23,33,28,3294,3279,190,3169,3137,3295,191,1320,1302,3152,770,797,786,732,782,1636,2312,3034,1262,1365,1368,2707,543,551,2075,3186,590,38,454,1233,3296,196,3157,1353,3156,2057,508,484,514,500,3007]), ([137,18,144,40,89,179],[3279,190,3297,795,2624,3021,18,23,33,28,3294,3169,3137,161,38,191,1320,1302,3152,770,732,2312,3034,1262,1365,1368,2707,598,1101,551,454,1353,1242,3186,3160,3296,196]), ([18,144,40,89,179],[3297,2624,3021,18,23,33,28,3294,3279,190,3169,3137,3298,86,197,953,2572,2910,3283,2722,1233,3034,2123,1262,1365,1366,2911,551,1374,3186,485,515,501,778,492,2054,781,507,3007]), ([144,40,89,179],[3279,190,3169,3299,2985,543,1302,3034]), ([579,36,234,176,104,40,179],[3294,3279,190,3169,579,1405,2947]),
  ([40,89,179],[3021,18,23,33,28,3294,3279,190,3169,3137,3300,1312,1313,1314,1310,2985,161,2167,1736,953,2572,2910,2911,2276,3283,1233,1371,1376,3301,551,3186,485,515,778,488,784,2712,2375,2448,2992,9,2,512,539,948]), ([89,179],[3294,3279,190,3021,28,33,23,3302,1278,1277,1280,1391,1308,1307,2276,543,2167]), ([530,176,108,104,96,100,192],[781,508]), ([522,41,179],[3279,1307,1369,1280,1277,3294,190,778,493]), ([92,22,41,179],[3305,3279,190,1278,1277,1280,1369,1307,3304,3303,3294,1391,1308,2985,3021,3285,837,3109,2372,3287,3165,2010,2976,2084,2276,1446,1370,3137,2871,612,727,2445,3005,590,1512,1242,2414,502,486,3007]),
  ([22,41,179],[3305,3279,190,1278,1277,1280,1369,1307,3304,3303,3294,1391,1308,2985,3021,3285,837,3109,2372,3287,3165,2010,2976,2084,2276,1370,3137,3306,552,1513,2364,3004,444,500,727,3147,514,484,1242,3007]), ([41,179],[3294,3279,3021,1308,3285,3307,152,1110]), ([144,290,168,23,179],[3279,3021,1110,2159,3294,3169,190,25,3287,26,3303,148,88,2910,953,3308,3283,3073,2721,349,2911,415,316,280,2787,2019]), ([290,168,23,179],[3021,26,25,3308,3303,3294,3287,3279,190,3169,3137,148,1110,88,2159,2572,2910,3309,1313,2368,2785,1334,1234,3263,3252]), ([168,23,179],[3021,26,25,3308,3303,3294,3287,3279,190,3169,3310,191,1320,1302,1314,3152,770,762,748,1636,3073,1322,1365,1324,2707,349,347,2327,415,316,280,2185,2044,2019]),
  ([23,179],[3308,3303,3294,3287,3279,190,3169,3137,3021,25,26,3311,152,29,1320,1302,1314,3152,1636,3073,1365,1324,347,3252,350,2420,239,1234]), ([608,93,104,22,192,98,578,108],[2364,548]), ([608,82,291,179],[1302,3308,3279,190,3169,1314,3034,191,797,1320,2312,1636,3312,3303,3294,3287,2068,3313]), ([433,84,80,216,82,291,169,179],[3137,1320,1636,3303,3279,1314,3169,190,3152,1365,3287,3294,2420,1233,3314,3308,191,770,2707,1368,1262,1302,3073,3034,797,2312,786,3312,3211,1353,346,3212,3304,3156,2057,548,448,516,502,486,3007]), ([84,80,216,82,291,169,179],[3314,3279,1314,3169,190,3152,1365,1262,1320,1636,191,732,3303,3294,3287,3137,2420,1233,3315,3160,198,2035]),
  ([85,216,609,291,169,179],[3137,3158,3279,1314,3169,190,3152,1324,1320,1636,3312,3303,3021,31,16,1467,2360,1250,2623,2,230,311]), ([216,82,291,169,179],[3314,3279,1314,3169,190,3152,1368,1324,1365,1262,1302,191,797,1320,2312,1636,782,3312,3303,3137,3021,3158,3317,3316,15,20,30,449,1473,1467,3003,507,500]), ([82,291,169,179],[3279,1314,1302,1320,3169,190,191,813,674,1413,3152,1368,1324,1365,1262,1322,3073,3308,3034,3312,3294,2903,797,2312,1636,817,748,744,3303,3287,3137,3021,3318,2910,19,24,34,712,1264,3151,1467,2360,3304,2311,2112,2042,2030,2274,544,345,346,501,859,2279,591,449,683,298,396,3138,3140]), ([217,291,169,179],[1302,3308,3279,190,3169,1314,3034,3319,542,1320,1636,3294,3021,2910,3151]), ([291,169,179],[3312,3308,3294,3279,190,3169,3137,191,1320,1302,1314,3152,797,1636,2312,3034,3073,1322,3319,542,550,351,546,2077,2094,3320,2980,3211,3212]),
  ([472,83,104,169,179],[3279,3321,157,2985,3312,3308,3294,190,3169,3263,3178,2293,768,2736]), ([433,104,169,179],[3279,3321,157,2985,3312,3308,190,3169,3187,3211,3212]), ([579,608,179],[3308,3279,190,579,3219,803]), ([608,104,169,179],[3279,3321,157,727,2985,3312,3308,3303,3294,3287,190,3169,3186,3324,550,2995]), ([472,104,169,179],[3279,3321,157,727,2985,3312,3308,3303,3294,3287,190,3169,3263,3322,2632,353,413,2077,768,1352,2736]),
  ([104,169,179],[3321,2985,3294,3279,190,3169,3137,3021,3323,3325,3326,2980,2910,3151]), ([169,179],[3312,3308,3303,3294,3287,3279,190,3169,3137,3021,3321,2985,727,147,157,3327,1372,1263,1268,1636,2624,2627,1382,2159,1312,2090,2759,1364,1421,590,550,552,449,452,837,2445,2751,87,198,611,1233,3160,354,3212,395,768,2787,2770,1352,2030,1410,2313,981,3153,486,778,489]), ([105,433,18,179],[3308,3279,190,3187,3328,3312,3303,3294,3287,3169,3137,3021,1372,1263,1268,1636,2624,2627,1382,2159,1312,3152,2759,1421,837,3109,2411,2751,3254,2973,199,592,2881,15,449,1722,455,2787,357,1352,1353,397,2030,3149,1410,672,2313,640,700,3153,484,778,489]), ([82,235,433,18,179],[3169,3308,3279,190,3329,3211,3187,3328,3312,3303,3287,3021,2827,415,1833,1722,353,88,413,31]), ([83,433,18,179],[3169,3308,3279,190,3329,3211,3187,3312,351,355,413,546,153,579,1395,1405,1314,803,2743]),
  ([579,36,234,104,179],[3308,3279,190,3169,3034,3301,1313]), ([434,601,36,80,602,17,145,24,83,432,18,179],[3287,3312,3021,16,3294,3254,3279,1312,1313,190,1310,1166,1378,1366,3245,1314,158,3328,3308,3303,3169,3137,351,1727,413,764,2029,768,1352,1690,1336,2736,3155,3140,3154,338,230,2447,1016]), ([36,80,17,145,578,83,432,18,179],[3294,3279,1312,1313,190,1310,550,546,1314,143,158,590,1166,1378,1366,1393,3312,3287,3021,16,3245,3308,3169,3137,3254,977,3333,381,1364,1354,3263,765,2725,3140,338,2631]), ([145,578,83,235,432,18,179],[546,3279,190,3328,3312,3308,3294,3021,1313,1314,1310,158,143,86,1722,16,3334,1407,1409,3283,2121,2320]), ([37,83,18,179],[3279,190,3328,3312,3308,3294,3287,3021,1406,1407,1302,1301,1409,3283,2121,158,837,936]),
  ([100,401,386,602,458,648,681,360,473,106,104,96,36,432,179],[3279,190,747,795,764,3294,3137,1993,2031,2043,3140,3138]), ([136,144,28,24,83,432,18,179],[3169,3279,190,3336,3073,351,3328,3312,3308,3303,3294,3287,3137,3021,610,413,2751,2787,1371,1393,1372,1352,1333,3178,2010,2094,2980,1264,1332,3197,3152,2774,3245,3254,143,1727,197,1512,590,234,299,2418,3337,1410,2731,936,662,1421,955,2720]), ([578,83,235,432,18,179],[3336,3279,190,3328,3312,3303,3294,3287,3169,3137,3021,546,550,3335,3073,351,3338,158,191,1320,3152,797,786,744,813,821,817,1636,2312,1322,1262,1365,1368,674,3186,2077,1411,1413,2980,36,35,1264,3254,2112,3156,2057,707,684,517,1493,637,455,484,981,3153]), ([434,648,681,601,381,461,477,145,146,83,432,18,179],[3279,1314,153,158,1310,1313,3336,3312,3308,3294,3169,3137,351,1727,413,2029,1322,1352,1690,1336,2723,2736,3140,1073]), ([457,601,432,576,681,648,473],[3140,338,335,341,392,1016,632,537,536,538,588]),
  ([83,235,432,18,179],[3279,190,3312,3308,3294,3287,3169,3137,3021,3336,3339,579,1395,1405,3034,770,797,765,744,595,1314,158,143,153,86,16,3245,3254,3340,1354,3263,2725,3341]), ([136,82,235,18,179],[3328,3021,1833,3312,3303,3287,1722,88,31,16,86]), ([85,473,137,82,432,179],[3279,3137,3021,159,36,3314,2980]), ([71,216,473,432,576],[836,341,13,1016]), ([473,648,137,82,235,432,179],[3328,3312,3287,3137,3021,3344,3147,836,3345,3245,1002]),
  ([70,233,216,681,648,432],[1002,337,10,8,7,84]), ([84,648,235,432,18,179],[3342,3343,3328,3021,1833,3312,3303,3287,3137,3245,3147,88,15,30,85,1233,3347,9,5,2,335,83]), ([648,235,432,18,179],[3342,3343,3279,190,3328,3312,3303,3294,3169,3021,3346,3348,31,159,1320,1314,3152,1636,1322,1324,2077,2024,1118]), ([235,432,18,179],[3279,190,3312,3294,3287,3342,3343,3349,2861,642,3261,815,2859]), ([649,84,179],[3279,190,3312,3294,3287,2861,3261,815,2859]),
  ([144,472,24,82,234,18,179],[3308,3263,3279,190,953,3312,3303,3294,3287,3169,2752,2632,353,412,2077,2787,1352]), ([472,24,82,234,18,179],[3279,190,953,3312,3308,3303,3294,3287,3169,3137,3263,3352,1312,1313,1310,2909,2632,2572,2276,353,1334,412,2760]), ([145,473,84,234,432,179],[3351,3312,3287,3245,3279,190,953,3294,3169,3137,1312,1313,2909,2572,3345,3347]), ([473,84,234,432,179],[3351,3312,3287,3245,3279,190,953,3308,3294,3169,3137,3354,2752,2572,2910,3347,3345]), ([84,82,432,18,179],[3350,3279,190,3328,3312,3303,3294,3287,3169,3137,3021,3245,3351,3355,3353,30,199,2159,2572,2910,1233,3347,9,5,2,335,83]),
  ([82,432,18,179],[3350,3279,190,3312,3308,3303,3294,3287,3169,3137,3021,3356,21,31,16,3353,3344,197,2159,3283,3197,3332,2980,2995]), ([432,18,179],[3279,190,3312,3308,3294,3169,3137,3350,3357,3336,2759,3332,2910,546,550,3186,2980,3263,3178,351,412,768,2736]), ([458,42,18,179],[3279,3308,3294,3287,3021,3169,190,3358,3329,3211,3312,3331,3187,3303,2827,3328,415,353,413,31,30,199,3283,764,2755,1313,1310,1357,2029]), ([145,690,18,179],[3279,190,3358,3331,3328,3303,3021,3169,3308,3329,3211,3312,3287,3187,2827,415,353,413,30,3330,3294,31,199,3283,3332,548,487,778,592,3351,953,3137,1313,1310,2911,2276,1693,1371,1376,3153,488]), ([690,18,179],[3279,190,3358,3331,3328,3303,3021,3169,3308,3329,3211,3312,3287,3187,2827,415,353,413,30,3330,3294,31,199,3283,3332,548,487,778,592,2881,3351,3137,3360,2774,3110,1525,1262,1365,1367,1693,3153,492]),
  ([43,18,179],[3287,3021,3169,3308,3279,190,3358,3329,3211,3312,3331,3187,3303,2827,3328,415,353,413,31,30,199,3294,1329,1353,2785]), ([18,179],[3279,190,3328,3312,3308,3303,3294,3287,3169,3021,3358,3187,3329,3331,3211,2827,415,353,413,31,30,199,3283,3361,703,3362,3359,395,637,662,1421,770,2946,2707,1313]), ([179],[3137,3169,3279,3294,3303,3308,3328,190,3363,2985,191,1320,1302,1314,3152,770,797,1636,3034,3073,2707,2312,2056,542,1511,2010,3314,1264,1353,2980]), ([289,43,40,291],[3364,1350,1329,1352,191,190,2055,786,744,955,1999,2410,1313,1301,1319,2720]), ([177,473,288,377,43],[1353,1332,2556]),
  ([43,40,291],[3364,191,1352,1329,1350,2061,3365,2092,2069,3366,1997,770,271,380,2556]), ([106,96,176,288,98,194],[3364,2092,2061,2069,1997,770,271,380,2556]), ([147,473,96,176,104,98,291],[3364,191,1316,2322,2046,1240]), ([376,146,32,34,42,194],[743,2723]), ([473,432,96,176,288,98,40,291],[3364,191,3368,1322,2092,2820,3367,3369,3370,2556,271,1336,770,2707]),
  ([472,96,176,288,98,40,19],[3364,2092,2985,191,2820,3367,2688,1316,2767,2322,2046,1465,1061]), ([96,176,288,98,40,19],[3364,2092,2985,191,2820,3367,3368,3372,3369,3371,380,1357,770,2707]), ([146,97,176,288,98,42,40,194],[3364,1365,1266,2092,2820,2966,1239,1997,2707,2777,1283]), ([433,475,434,147,176,104,98,19],[345,343,344,2985,1316,380,346,2259,415,543]), ([432,86,473,576,218,147,36,288,98,19],[2985,1316,2092,191,2106,2898,3173,1566,2100,2525,796,2292,26]),
  ([434,473,176,288,98,40,19],[3364,2985,191,3367,3373,3374,1316,2264,1289,1266,2092,2820,344,3376,380,3211,3375]), ([473,176,288,98,40,19],[3364,2985,191,3367,3373,3374,1316,2264,1289,1266,2092,3377,1362,1997,770,380,661,2797,2898,3173,3376,2885,796,2292,22,27,681,639]), ([176,288,98,40,19],[3364,2092,2985,3367,191,3373,3374,1316,1289,3378,2767,2290,2069,1465,2259,1362,2189,1691,343,345,3252,2788,2768,23]), ([472,147,288,98,40,19],[3364,2985,1316,3379,2092,3367,191,2069,2767,2290,1362,1404,1465,343,345,2228,2189,3252,2788,23,2768,1691,1537,2859,2087,2860]), ([576,681,22,601,685,192,218,86,147,288],[1537,2859,2087,2860]),
  ([577,613,434,147,177,34,19],[343,344,2683,1404,543]), ([193,218,86,473,147,288,98,19],[3364,2985,1316,191,578,380,3376,2099]), ([432,576,218,86,473,147,288,98,19],[3364,2985,1316,191,3376,2099]), ([218,434,147,288,98,40,19],[3364,345,343,344,3380,2985,1316,3379,2092,191,2820,3383,803,817,3382,3384,3211,346,415,28,23,543,2768,1465,3381]), ([434,147,288,98,40,19],[3364,3380,2985,1316,3379,2092,191,2820,344,343,345,3385,1289,1293,2574,1240,1239,1213,998,797,732,782,803,817,3211,2437,346,2049,3382,415,1698,2228,543,2749]),
  ([219,432,473,147,177,288,98],[2092,1289,1293,2574,1213]), ([86,435,473,147,177,288,98,19],[3364,1363,3387,2985,1316,191,2099,3173,2898,2106,2100,2525,3384,28,26,2686,1404,542]), ([577,84,20,36,100,147,177,34,104,98,40,194],[578,1399,1394,1404,2930,797,594]), ([147,288,98,40,19],[3364,3379,2092,2985,191,2820,1316,3380,3386,1363,2106,2099,2100,2898,3173,3387,3388,22,27,2352,3389,1566,796,2292]), ([576,432,473,146,288,98,40,194],[3364,2092,2820,2873,1965,2051,2745,1393]),
  ([577,146,177,34,40,291],[2748,1399]), ([288,98,40,19],[3364,2985,3367,191,2092,2820,3379,3390,2688,3392,3391,380,1358,770,2707]), ([144,146,405,477,42,40],[2707,2705,2116]), ([146,289,98,42,40,194],[3364,190,821,753,732,770,1636,3394,2437,1313,1310,1974,1997,2000,2747,1322,1345,1336,1283,3370,2165,2688]), ([98,40,19],[3364,2985,3367,191,3393,190,770,3395,1316,1318,1319,2264,2322,2259,2283,1997,1371,543,542,544,2767,1345,1362,344,345,1511,415,2871,2751,3211,1283,2980]),
  ([40,19],[2985,191,3367,3396,1392,1300,1344,1498,3290,1315,2964,2688,2797]), ([19],[3364,2985,191,3397,1278,1277,1306,1280,1369,2396,2046,1061,797,600,1307,1390,2178]), ([194,41,98,146],[3364,1369,1278,1636,2396,2747,1691,797,600,1307,1390,2178]), ([177,288,601,576,195,41,98,104],[3398,77,191,2823,662,1277,1278,1281,1106,2073,1558,839,2585,2854,1537]), ([682,649,192],[815,2859]),
  ([649,299,235,86,288,601,576,192,195],[662,191,77,3401,2860,2349,1110,2267]), ([288,601,576,192,195,41,98,104],[3398,191,77,1277,1278,2823,3400,2276,2034,3402,1537,2856,149,1110,2267]), ([169,537,22,86,20,84,531,611,235,82,289,601,576,192,290,506,578,218,108,96,98,104],[3398,3364,2976,2167,727,3005,3151,1722,1513,1242,2068,502,3007,494,486,778]), ([601,576,192,195,41,98,104],[3364,3398,191,479,579,77,1369,1277,1278,3403,1446,1307,3285,1712,2002,2276,2010,2084,3304,837,3109,1600,1599,2976,2167,2416,3404,3168,592,88,3186,610,455,444,35,500,1242,3007,494,484,778]), ([289,88,600,290,578,218,41,98,104],[3398,1369,1278,3285,837,3109,2372]),
  ([84,600,195,41,98,104],[3398,77,579,191,1369,1278,1101,1611,3406,662,2372,20,22,143,2374,2298,2367,1634,2913,2761]), ([217,34,85,24,192,218,98,104],[3398,26,2910,2238]), ([680,30,20,22],[2761,681]), ([600,192,195,41,98,104],[3398,662,191,579,77,1369,1277,1278,1101,1611,1153,3406,3407,26,21,639,1991,2074,2891,3408,3409,1634,3401,2190]), ([85,288,299,235,195],[3398,662,191,77,26,21,31,639,2238,1558,2323,3409,1634])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s18 : List (List ℕ × List ℕ) := [
  ([84,288,218,603,578,650,290,577,235],[3086,3042,2761,23,22,2538,2294]), ([192,195,41,98,104],[662,191,579,77,1277,1278,3410,3405,1390,1989,2276,2034,3133,3411,3412]), ([84,195,41,98,104],[3398,3413,190,578,191,77,1277,1278,3407,1061,1691,2823,2073,839,2856]), ([41,98,146],[3398,1636,1278,1277,3399,77,662,3413,190,3414,26,21,31,16,639,2075,3409,1632]), ([195,193,288,218,85,40,98,104],[3364,3398,661,380,76,271,578,31,21,26,191,662,639,3409,1634,2951,952,2572,1457,1345,1296,2855,2012]),
  ([193,288,218,85,98,146],[3364,3415,1636,578,380,3416,2820,3391,2069,2688,1352]), ([472,34,194,98,146],[3364,3415,1636,2069,2688,1352]), ([433,613,541,461,477,34,98,146],[3364,3415,1636,2437,2707,2743,1471,1353,1393,2002]), ([194,288,218,85,98,146],[3364,3398,3417,31,21,1636,2820,770,765,786,803,3408,3418,3419,3242,1213,838]), ([232,34,290,218,85,98,104],[1558,2572]),
  ([649,650,192,218,85],[26,3401,2190]), ([217,234,434,290,578,192,288,218,85,98,104],[3364,3398,31,21,26,2910,36,2855,550,351,2117]), ([288,218,85,98,146],[3364,3398,31,21,26,3415,1636,3417,3420,579,191,381,662,639,3409,3422,2951,953,3423,1634,2572,1457,1296,2855,550,351,1137,2117,1537,554]), ([232,682,234,36,136,434,578,362,289,24,20,22,98,146],[3398,190,953,3415,1636,2572,2419,1457,1345,1296,2116,1298,2156,1371,2010,2030,2764,413,610,1513,1723,1283,1376,1334,352,240,551,2418,2701,2409]), ([35,216,233,682,36,301,136,195,289,24,20,22,218,40,98,104],[3364,3398,381,191,579,272,190,1345,1296,1387,3131,1298,2156,2000,2010,2030,2764,413,2973,610,1723,1334,352,2979,551,2788,3212,1234]),
  ([536,108,96,86,80,92,88,192,104],[516,2054]), ([26,666,682,36,648,136,298,289,16,24,20,22,104],[3398,86,314,278,395,413,2758]), ([432,473,216,233,681,648],[3347,836,13,335,341,410]), ([88,34,216,27,233,681,648,434,362,192,24,22,40,98,104],[3398,351,353,352,2788,3429,3211,3212,1118]), ([177,458,433,34,36,289],[190,1313,1353,2755]),
  ([176,8,541,533,525,586,610,34,216,234,36,192,98,146],[3364,792,801,953,3415,1636,2004,2911,3110,1393,1398,1422,3010]), ([71,541,533,602,586,522,610,34,216,80,82,90,86,234,36,289,98,146],[3364,190,795,778,3415,1636,13,2,3432,1313,2721,2751,1525,1747,1322,1365,1367,1323,1424,2050,2088,1605]), ([144,70,541,602,522,610,34,216,233,681,666,234,36,301,648,289,40,98,104],[3364,190,795,778,2721,3149,2751,1525,1747,1262,1365,1367,1323,1424,2050,1233,2049,1626]), ([216,27,681,666,682,36,301,648,136,195,289,16,24,20,22,218,98,146],[3398,272,240,381,351,353,352,579,86,3425,190,3415,1636,3426,3430,551,610,485,501,515,581,590,778,781,784,3433,3434,1313,2079,3432,1233]), ([195,218,85,98,146],[3398,3424,190,16,31,21,26,3415,1636,191,662,837,159,639,3422,731,3283,86,682,671,3409,953,3428,3435,2910,1296,1298,2764,2909]),
  ([218,85,98,146],[3364,3398,3415,1636,26,21,31,16,3424,190,3436,770,786,3395,1352,3367,1997,159,1298,1313,1301,2410,86,2721]), ([289,194,98,146],[3364,3415,1636,190,3395,770,786,732,1352,1997,1298,1313,1301,2410,2719]), ([36,192,194,98,146],[3364,1636,3438,2820,3418,770,803,786,765,3419,3242,3415,3391,797,2940,3074,2004,1399]), ([192,194,98,146],[3364,1636,3438,2820,3418,770,765,786,803,3419,3439,1406,2099]), ([194,98,146],[3364,3415,1636,3438,2820,3418,3440,578,380,3391]),
  ([473,34,193,288,84,195,98,104],[3398,661,380,77,1240,2885,2572,1899,839,2856]), ([680,22,235,193,288,84,195,40,98],[3398,76,271,578,662,191,579,272,77,2761,2856,3094,17,32,241,2227,1899,2382,1810,2134]), ([22,235,34,193,288,84,195,40,98,104],[3398,3442,381,191,579,77,3443,1632,1899,974,2538,2906,546,351,2114,2077,767,2736,1352]), ([23,472,434,218,40,104],[27,347,3252]), ([34,193,288,84,195,40,98,104],[3398,76,271,662,381,191,579,272,77,3442,3445,3444,2572,1061,1632,999,1810,998,2761,2856,2912,17,32,241,2134]),
  ([193,288,84,195,40,98,104],[3364,3398,381,191,579,578,271,380,3446,1345,1296,1387,2855,347,546,143,2012]), ([35,22,192,288,434,290,578,98,104],[3364,3398,1345,2855,546,550,351,143,3186,2117,2077,554,355,2873]), ([433,83,24,34,22,192,434,40,104],[3398,351,3211,355,413]), ([106,83,24,22,192,288,84,650,434,290,578,218,40,98,104],[3398,3448,3449,550,3186,351,2077,2873,3242,3412,554,795,413,2023,1399,3092,1454]), ([577,42,83,24,34,22,192,434,578,40,104],[3398,351,3076,554,413,768,2713,1399,2079]),
  ([83,24,22,288,98,146],[3398,1636,3441,579,191,381,3415,77,3437,3447,3448,662,550,3186,3449,3450,1352,3451,2873,2114,2724,768]), ([473,432,576,24,34,22,192,288,84,650,290,218,98],[3398,3242,2106,2876,2100,3094,2525,846,1899,1213]), ([217,235,86,82,24,22,84,290,218],[3398,3151,2231,3147,86,1722,18,88]), ([649,86,22,192,84,650],[3401,3261]), ([235,648,86,82,24,34,22,288,84,195,98,104],[2856,191,77,3454,1634,974,2538,2906]),
  ([86,82,24,22,192,288,84,195,98,104],[579,191,381,3448,662,2856,3455,3456,2572,2910,1634]), ([472,26,24,34,22,192,40,98,104],[3398,2077,412,1352,768,2736]), ([432,473,87,24,34,22,192,288,218,98],[3398,22,3242,846,1899,1213]), ([24,22,288,98,146],[3398,1636,3441,579,191,381,3415,77,3437,3447,3448,272,3452,3457,241,3458,3459,3211,2830]), ([232,88,86,82,34,22,290,218,98,104],[2572,2538,2906]),
  ([22,288,98,146],[1636,3415,3441,77,3437,3447,662,381,191,579,3448,3460,546,32,33,30,2856,3455,3461,1634,2910,34,88]), ([217,34,82,88,23,192,84,218,98,104],[25,27,2910,29,88]), ([235,609,25,216,80,82,88,86,288,84,578,218],[2188,88,3202,549]), ([433,34,88,86,23,192,434,40,104],[347,2821,3211]), ([288,98,146],[3441,77,3437,381,191,3415,1636,3447,3462,27,151,347,25,3445,2891,3463,3465,3242,1213,1739]),
  ([23,98,146],[3466,190,3441,77,3437,381,191,272,3415,1636,27,151,349,347,1086,25,1599,152,3445,2418,3283,88,415,316,105,280,953,2156,3211,751,2757,959,742,3463,2785,2911,1448,2710,2723,1334,1519]), ([432,233,648,216,681],[3347,9,13,5,2,335,83]), ([25,71,88,234,82,34,86,98,146],[3441,662,77,3437,3466,190,3467,3455,2856,1636,2910,9,5,679,634,2572,13,2,83,191,579,3415,30,157,548,2411,2976,582,487,517,503,592,731,3283,778,784,781,795,3432,1313,2480,2719,1525,533,535,534,1262,597,588]), ([24,136,88,234,34,648,681,22,192,434,362,40,98,104],[3398,2910,2572,3468,3211,3430,413]), ([177,541,36,301,602,522,26,70,610,168,136,234,82,34,648,681,22,289,84,650,40,98,104],[3398,190,2910,2572,3468,1313,3431,3434,395,672,637]),
  ([88,234,82,34,86,98,146],[3415,3466,190,1636,3441,3467,2856,2910,662,77,3437,3455,2572,3468,3211,953,381,191,579,272,2827,3470,30,157,548,2411,2976,3469,1118,487,517,503,592,731,3283,778,784,781,3471,2911,3110,2993]), ([234,82,34,86,98,146],[3398,3441,662,77,3437,3466,190,3467,3455,2856,381,191,3415,1636,2572,2910,3468,3211,3472,33,23,18,161,1489,3212,413,3148,731,3283,936,3435]), ([89,235,22,289,290,218],[3398,33,23,2167]), ([25,88,235,82,86,289,84,290,218],[30,157,88]), ([82,34,86,98,146],[3398,3441,662,77,3437,3466,190,3467,3455,2856,381,191,272,3415,1636,3473,3474,3461,3475,3454,3468,3430,3211,2827,413]),
  ([216,473,432,648,681],[836,1002,13,335,341,410]), ([145,298,217,289,40,98,104],[1313,1283,2785]), ([37,682,289],[190,815,1301,1450]), ([176,36,474,458,473,432,610,20,28,24,34,648,681,192,40,98,104],[3398,801,2023,2009,3110,2079,1690,1393,3341,977]), ([682,34,86,98,146],[3398,3466,190,3441,191,381,3476,158,1727,764,351,3467,579,546,413,835,795,1636,3415,3458,3449,2973,143,550,662,77,3437,3455,2856,815,3479,3480,1313,2733,1747,2312,2787,1410,597,1352,2031,3341]),
  ([34,86,98,146],[3398,3441,662,77,3437,3466,190,3467,3455,2856,381,191,579,3415,1636,3476,546,351,158,3449,3458,3477,3481,2910,3151,936]), ([136,82,24,603,611,475,576,35,648,681,86,22,84,434,578,40,98,104],[3398,413,610,1513,2979,353,551,591,3212,2788,1472,3341]), ([86,98,146],[3398,3467,3466,190,3441,77,3437,662,381,191,579,272,3415,1636,2856,3455,3482,1345,1296,1387,3131,1298,2156,2030,2010,1166,2976,2973,3483,161,727,2827,2844,1118,3477,3147,953,2909,2196,2764,684,637,394,2382,3341]), ([98,146],[3398,1636,3415,3441,77,272,191,3466,190,3467,3484,22,17,32,2999,241,1600,160,314,278,953,395,3283,413,751,2366,742,2757,2156,3211,2911,2023,1448,2910,2722,3458,2730,1336,1519]), ([87,362,218,459,290,289],[3398,1086,22,241,160,395]),
  ([136,289,146],[3398,190,3485,1306,1344,1392,1309,2743,803,3290,1350,1300,2755,272,1086,77,3486,2856,2751,579,2976,381,3121,1445,835,662,2756,1636,413,610,1513,2979,353,551,2779,147,3212,2632,2980,2905,3151,2908,2764,2279,2308,2122,396,3341]), ([289,146],[3398,3485,1350,1344,1306,1300,1392,190,1309,2756,1445,3290,2751,2743,2755,803,77,272,579,381,662,835,1086,3121,2976,3486,2856,3487,161,727,159,2827,1118,3455,2124,3477,3147,2721,2908,1262,2764,684,637,394,2122,3341]), ([432,473,650,86,22,146],[3488,3485,1300,2106,2898,2100,2525]), ([24,144,195,218,26,192,137,86,22,146],[3398,3485,1350,1344,1300,2755,1306,2787,1392,2123,2751,2856,662,381,579,3290,3488,2124,3489,355,2827,3212,2829,2882,3209,1537,3422]), ([144,195,218,26,192,137,86,22,146],[2856,662,579,3485,3290,3488,1344,1306,1300,1392,2123,3490,31,33,2931,1153,3455,1537]),
  ([195,218,26,192,137,86,22,146],[3398,3485,3290,3488,1306,579,662,3491,1396,1355,3489,2124,1539,2114,31,33,2847,2301,1153]), ([194,192,146],[3485,1344,1306,1392,2687,803,2743]), ([25,603,82,195,290,137,86,22,288],[3398,579,77,31,33,2931,1153,2847]), ([84,144,192,137,86,22,146],[3398,3488,3485,3290,3493,381,77,3492,351,1300,1306,1392,1344,2123,3494,1350,2755,2787,2751,353,2856,662,579,1636,3455,397,1504,3212,2847,2148,1611,2632]), ([600,475,603,611,82,90,195,290,86,22,146],[662,3485,1306,1636,1611,2829,2632,3489]),
  ([144,192,137,86,22,146],[3398,3493,381,77,3492,351,353,2856,662,579,272,3485,3290,3488,1350,1344,1306,1300,1392,2751,2123,2787,3494,3495,21,3422,3496,1537,3067,1169]), ([192,137,86,22,146],[3398,3488,3485,1344,1306,1300,1392,1636,3493,77,579,381,662,2856,3492,353,351,3497,1396,1355,3489,2632,33,23,551,977,2847,1537,3422]), ([195,137,86,22,146],[3398,3485,3498,578,2690,380,3488,1306,1636,191,662,2856,3489,1691,1539,2114,2301,3494,1611,2124,2632,353]), ([137,86,22,146],[3485,1350,1344,1306,1392,3498,578,3499,2689,2688]), ([473,601,193],[2797,578]),
  ([194,146],[3485,1350,1344,1306,1300,1392,2964,2688,3493,3501]), ([193,86,22,146],[3398,3502,2856,662,381,191,579,3485,1306,1636,380,1691,3489,2301,1539,2114,1611,2632,1153,353,2124]), ([600,472,86,22,146],[3398,3485,1306,1539,3502,2114,381,191,579,1636,2301,1611,2632,1153,353,2124]), ([25,601,86,22,146],[3503,3502,2856,662,579,77,3488,3485,1344,1306,1300,1392,31,3455,1537,2931,1396,2123]), ([472,86,22,146],[3398,3503,3502,2856,3500,662,381,191,579,3488,3485,1344,1306,1392,1636,1539,2114,3504,3505,2124,353,2632,551,610,801,2703,1396,2864,1537,3401]),
  ([86,22,146],[3398,3502,662,381,191,579,3485,1344,1306,1300,1392,1636,3500,3503,3506,3489,1355,3211,2751,2123,1522,2829,3505,3212,2979]), ([432,601,22,146],[3398,3502,77,3507,32,3485,272,241,2124,3501,22,662,191,579,3488,1344,1306,1300,1392,2106,2898,1566,2100,3014,3042,1396,2123]), ([601,22,146],[3398,3502,77,3507,32,3485,272,241,2124,191,1344,1306,1636,3501,3508,3211,2830]), ([192,22,146],[3398,3502,77,3507,22,662,3485,1344,3509,2899,639,3409,32,272,241,2124,191,3488,1306,1636,3422,2885,3211,2830]), ([22,146],[3398,3502,662,272,77,3488,3485,1344,3507,22,32,241,2124,3509,2899,639,3409,3510,578,380,661,2148]),
  ([193,146],[3398,1636,3485,1306,3502,77,381,3511,3445,191,149,27,662,3488,1344,578,380,661,3501,2876,2148,2899,683,637]), ([20,146],[3398,1636,3485,1306,3502,381,191,3511,151,77,27,1344,3512,3465,3445,149,579,3488,1300,1392,2122,1566,3042,1396,2123]), ([146],[3398,1636,3485,1300,1306,1344,3488,3502,77,191,381,662,3511,27,151,149,347,3445,3512,3465,2898,3513,2298,637,2885,683]), ([99,577,84,288,650,432,34,192,473],[3514,1392,1300,1306,1315,1401,1396,2898,2123,3042,145,2771,637,2885,684,2317]), ([219,98,288,432,192,473],[3514,2326,3387]),
  ([21,218,84,288,650,432,192,473],[3514,637,22,2771,2885,3401,638,684]), ([169,23,86,20,218,235,98,84,288,432,34,473],[28,25,2106,2092,29,2892,1213,2102,87,1278,1406,2754,148]), ([23,86,20,98,577,84,288,432,34,192,473],[3364,3514,3516,3242,2092,25,28,3518,88,347,148,381,1362,1316,770,1997,2099,1390,3389]), ([682,288,432,192,473],[2106,2100,815,2898,1256]), ([86,577,84,288,650,432,34,192,473],[3515,3516,3517,3520,2106,2100,3519,2525]),
  ([577,84,473,288,650,432,34,192],[3515,3516,3521,32,27,3459]), ([98,22,87,288,432,34,192,473],[3516,32,3459]), ([99,87,600,84,34],[3514,3398,1315,2899,145]), ([87,600,84,288,432,34,192,473],[3524,3516,3523,27]), ([98,84,288,650,432,34,192,473],[3364,3514,3398,3520,2106,2100,3522,1566,3525,2525,2092,3242,3516,3517,25,28,3518,88,347,148,381,1316,2099,1465,2173]),
  ([84,288,650,432,34,192,473],[3398,3514,3520,3522,1566,3525,3526,2899,637,2771,684,2148,638]), ([288,650,432,34,192,473],[2106,2100,3520,3527,3014,2352,3290,26,3516]), ([23,85,98,289,192],[3514,149,26,1319,2326]), ([683,22,85,98,650,432,192,473],[3514,639,636,3409,2340,682,3477,36,1293,2326]), ([219,217,98,192],[3514,2326,1293]),
  ([85,98,650,432,34,192,473],[3398,3528,636,639,3529,3409,3530,3401,3479,3477,3531,31,2238,3408,2759]), ([105,20,36,22,217,218,84,289,192],[3514,3398,2624,2627,2159,1667,2759,1318,2411,3454,158,550,590]), ([177,299,602,610,290,690,136,104,682,648,681,218,98,289,432,34,192,473],[3398,3364,795,1446,3477,2910,3151,3479,815,1313,2751,1454,2735,1371,1393,1374,1410,599,1693,3341,3153,494,780,381,1848,764,1690,2070]), ([299,602,610,290,690,17,80,666,136,86,24,104,682,22,648,681,218,84,98,289,432,34,192,473],[3364,3398,795,1446,3477,2910,3151,18,88,3479,3534,3149,2010,1310,2079,1283,1366,1993,2000,732,381,3155,1848,1352,2030]), ([28,290,690,666,136,24,20,682,22,648,681,218,84,98,289,432,34,192,473],[3398,3477,3479,3533,2910,86,1722,846,610,590,1446,3535,731,3478,3110,2715,1264]),
  ([290,690,666,136,24,20,682,22,648,681,218,84,98,289,432,34,192,473],[3364,3514,3398,3477,3479,3533,2910,3151,846,1722,86,18,88,815,3536,550,579,1403,797,765,786,732,803,2004,1987,2410,1307,1313,2715,2735,1410,1465,3341,2070,1362,1690,1848]), ([136,24,30,20,682,22,648,681,218,84,98,289,432,34,192,473],[3398,3514,3364,3477,3479,3533,671,701,3537,191,1316,1319,732,2000,3149,1283]), ([291,104,682,217,98,289,192],[3514,3364,3479,191,1316,1319,732,2000,2764,1283]), ([137,290,235,217,218,84,289],[3398,3151,3147,158]), ([25,88,290,235,218,84,289],[32,153,3475]),
  ([145,176,290,235,20,36,22,648,681,218,84,98,289,432,192,473],[3514,3364,3398,3477,3474,3541,846,3454,3540,3151,3533,1310,1283,2259,2000,2034,550,2173,732,610,381,2079,1848,3341,2030,1690]), ([176,235,20,682,22,648,681,218,84,98,289,432,192,473],[3477,3479,3533,3539,815,3542,2735,2764,1410]), ([195,177,690,83,136,104,682,648,681,218,98,289,432,34,192,473],[3398,3479,1307,1313,3477,1264,2774,3539,579,381,835,2973,3534]), ([28,177,690,24,136,104,20,682,22,648,681,218,98,289,432,34,192,473],[3398,3479,1307,1313,3477,1264,2774,3539,610,590,3534]), ([20,682,22,648,681,218,98,650,432,34,192,473],[3364,3514,3398,3528,3479,815,3477,3532,3533,2910,3151,3539,3474,3540,3541,846,3538,3454,640,703,3543,1307,1313,1264,2735,2774,1410,3544,765,3389,3545,550,1465,3341,2070,1362,1690,1848]),
  ([104,21,682,217,218,98,289,34,192],[2910,3539,2231]), ([682,22,648,681,218,98,650,432,34,192,473],[3514,3477,3532,3528,3546,3547,2159,1318,3109]), ([105,683,217,218,84,289,650],[3514,3398,1268,2159,2759,1318,3146,2320,3540]), ([298,104,217,98,289,34,192],[3285,3283,3478,2774,1262,1365,1264,2034]), ([290,299,235,683,217,218,84,289,650],[3398,3151,3540,2320]),
  ([683,648,681,218,98,650,432,34,192,473],[3364,3514,3398,3477,3532,3528,3549,2910,3151,3550,3551,191,1316,1319,770,797,786,813,780,762,2259,2322,1997,600,676,1371,1266,1277,1365,1329,1339,1283,1362,1525,1411,2751,2746,2755,2717,3149,2313,1523,2327,3150,703,1516,546,550,554,351,637,977,394,3341]), ([104,23,682,217,218,98,289,34,192],[29,3539,3550,1110]), ([648,681,218,98,650,432,34,192,473],[3514,3528,3477,3552,3548,29,3553,2159,1318,1110]), ([576,601,216,432,473],[836,1242,1016,340,1019,540,534,6,587]), ([22,299,290,683,649,218,84,289,650],[2446,3261]),
  ([299,290,650,683,649,218,84,289],[3556,1110,152]), ([602,577,100,36,40,98,104,192],[795,2914]), ([99,82,168,88,86,23,289],[3514,1360,2756,349,415]), ([217,234,82,168,88,86,23,298,289,192],[3559,3285,2159,2910,3478,1296,1387,2116,1298,2156,2203,415,349]), ([435,234,36,40,104,98,289,192],[3514,3364,953,381,1362,770,786,1997,1298,1313,2410,2722])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s19 : List (List ℕ × List ℕ) := [
  ([22,99,289,649],[3514,3398,1401,1360,1315,1306,661,1309,1344,1392,2751,2973,2976,2756,2329,3401,2087,3261,987,2979,160]), ([99,289,649],[3514,3398,661,1392,1306,1344,1315,1401,1360,1309,2751,2973,3562,151,348,152,3559]), ([144,34,666,289,649],[3563,661,3149,1301,1412,2113]), ([34,666,289,649],[661,812,3563,2300,3564,1313,1415,675]), ([290,23,289,649],[3514,3398,3364,661,3563,3529,3401,2087,151,150,152,148,684,637,643,3148,3565,1296,1386,1387,1298,2156,2005,415,965,349,381]),
  ([23,289,649],[3364,3514,3563,661,2087,3529,3566,191,1316,1318,1319,770,821,955,2322,2326,2259,1997,1974,1266,1277,1365,1339,27,25,28,1345,1362,2311,3465,3445,2722,347,88,2317,2765]), ([95,22,649],[3514,661,3401,2087,859,643]), ([82,289,649],[3514,3398,3364,3567,3568,661,3401,2087,987,2340,3563,672,2129,3565,770,1345,1386,1298,1997]), ([35,83,98,289,192],[3364,3398,1345,1296,1386,1387,1298,1997,1166,770,835]), ([195,104,176,289,649],[3514,3398,661,3401,2087,3567,2340,3261,3563,2326,22,32,3569,3570,3565,272,579,191,381,3413,835,1600,2999,241,160,2973,795,3550,3283,2785,953,2911,2726,413,2772,3110,2914,1334,2760]),
  ([104,176,289,649],[3364,3514,3398,661,3401,2087,3567,2340,3261,3563,2326,22,32,3569,3570,3571,770,803,2784,1997,2004,1352,1362,1403,3451,352,3449,550,3458,3186,2980,2910,846]), ([176,289,649],[3514,661,2087,3401,3567,2340,3563,2326,3572,2159,1318,3557]), ([105,20,24,136,83],[3398,2624,2627,590,550]), ([433,104,24,40,177,34,87,22,192],[3514,3398,1363,3211,2204]), ([600,104,100,20,36,40,34,84,98],[3398,1466,2382,1481]),
  ([217,104,20,24,34,87,22,98,192],[3398,3531,2910,846]), ([577,104,100,20,36,40,177,84,98,192],[3514,3558,1404,3042]), ([289,649],[3398,3514,3364,661,3401,2087,3563,3567,2340,3261,3569,3570,3565,3573,1307,1301,1319,160,155,145,2772,3574,3575,3576,3577,3578,3555,3458,352,381,1362,2069]), ([435,472,98,104],[3514,3364,381,1362,2069]), ([41,98,24,22,649],[3514,3398,661,3401,2087,2340,3261,3579,2092,3413,2784]),
  ([472,34,98,24,22,649],[3514,3581,661,3401,2087,2340,3261,3579,2092,3580,3458,352]), ([34,98,83,290,649],[3398,3514,3364,148,153,3581,661,3401,2087,2340,3261,3579,2092,3582,3528,3211,3449,3575,2830,1362,770,1997]), ([98,83,290,649],[3514,3364,661,2087,3401,148,2340,153,3579,2092,3581,3583,1345,2820,77,579,381,3450]), ([83,290,649],[3514,3398,3579,2092,661,3401,2087,148,143,153,2340,3261,3584,1306,1344,1350,1401,1360,2899,3451,352,3449,1566,2124]), ([22,24,99,34,649],[3514,3398,2329,1360,1306,3579,2092,661,3401,2087,3261,352,2124,3528,3211,2204]),
  ([23,99,290,649],[3514,1360,1306,3579,2092,3585,2891,661,2087,151,150,349,2632,3465,3528]), ([99,290,649],[3514,3579,2092,3585,2891,661,3401,2087,2329,3587,3261,3586,155]), ([435,290,649],[3364,3514,3588,3579,2092,3585,2891,661,2087,381,1362,3580,770,1997,3528,1363]), ([41,98,649],[3364,3579,2092,661,1278,1369,3413,797,2396,600,1390,2178]), ([218,601,576,290,649],[3514,3398,3588,3590,3589,3579,2092,3585,2891,661,3401,2087,3422,2823,2863,151,3445,3465,3528]),
  ([601,576,290,649],[3514,3588,3579,3591,1290,2228]), ([219,611,100,576,36,301,290,649],[3514,3364,3398,3579,2092,3592,3588,1481,3585,2891,3590,1466,3589,661,3401,2087,1289,3531,2574,2049,3202,998,1698,2967,3014,2912,2173,2938]), ([100,576,177,194,290,649],[3514,3364,3592,661,3579,2092,3585,2891,3588,3590,786,2410,1408,1416,2721,732,797,3401,2087,599,1393,2751,3593,3422,3094,3576]), ([101,667,235,36,290,649],[3514,3398,3588,3590,3579,2092,3585,2891,661,3401,2087,1290,3422,3094,2772,643,807,672]), ([85,290,649],[3514,661,3401,2087,2340,149]),
  ([177,577,605,290,649],[3514,3596,3588,3590,3579,2092,3585,2891,661,1408,1416,1412,1454,2113,2318]), ([603,667,578,577,290,649],[3514,3596,661,2087,2316,2317]), ([577,194,290,649],[3514,3364,661,803,813,797,3588,3590,3579,2092,3585,2891,3597,2004,1393,1403,1398,3149,3598,2123,1406,1407,676]), ([37,176,669,98],[3364,1406,1407,676]), ([176,194,290,649],[3364,3514,3398,3599,3592,661,803,813,3596,3588,3590,3579,2092,3585,2891,3401,2087,2326,2004,1393,1403,3600,876,2382,637,22,638,684]),
  ([194,290,649],[3364,3588,3590,3579,2092,3585,2891,661,786,3599,3601,1408,1416,1412,2410,3594,2721,2113,3595]), ([101,177,290,649],[661,1416,3579,2092,3585,2891,1408,1412,2113,3588,3590,1262,3595,2721]), ([177,290,649],[3398,3596,3585,3602,2298,3588,3590,3579,2092,2891,661,1408,3603,3576,3578,3592]), ([100,36,290,649],[3398,3596,3585,3602,2298,579,3588,3590,3579,2092,2891,661,3576,3592,3042,3558]), ([36,290,649],[3588,3590,3579,2092,3585,2891,661,3605,1262,1414,2300,3595,2721]),
  ([168,290,649],[3514,3604,3606,1406,3588,661,3579,2092,1266,2034,3097,3602,77,3596,3585,3401,2087,672,2320,643]), ([290,649],[3514,3398,661,2087,3585,3596,3602,2298,3604,3606,3097,3607,807,641,671]), ([169,667,649],[3514,3398,661,2087,807,638,641,671]), ([176,83,136,649],[3364,3514,3398,3579,2092,3608,1316,661,191,821,1974,3290,3590,2820,770,2259,1997,3110,1362,1522]), ([36,177,87,20,136,84,649],[3364,3514,3398,3608,191,661,786,2410,3579,2092,1316,821,1974,3290,3590,2820,3576,3578,2228,2774,32,27,17,197]),
  ([177,87,649,20,136,84],[3611,1408]), ([20,136,84,667,649],[3514,3398,3609,661,3401,2087,3148,671,640,684,3610,3612]), ([136,84,667,649],[3514,3364,3398,3609,3579,2092,3608,191,2820,1316,661,821,1974,3290,3590,770,3367,2713,803,744,786,765,797,3401,2087,3613,637,684,672,22,3610,1289,3531,2574,1408,2922,2921,2923,237,241,413]), ([105,298],[2092,2159]), ([105,145],[2092,1312]),
  ([105,234],[1268,2759]), ([105,610],[1372,1386,3616,2092,190,1280,2751]), ([105,85],[3514,1292,3615,3398,2092,1318,837]), ([105,577],[3514,1292,1318,2092,3615,2627,2624,3133]), ([105,21],[3615,3619,3514,1318,2092,1292,3109]),
  ([105,600],[3621,3619,2624,2627,3398,2382]), ([41,649],[1306,3590]), ([579,608],[3514,1403,2629]), ([21,137,649],[3364,3514,661,3401,2087,807,642,643,684,3579,2092,3608,1316,191,821,1974,2820,803,732,744,786,765,797,3290,22,2326,1289,3531,2574,1408,2049,2922,2921,2923,2925,1698,237,2924]), ([177,137,649],[3364,3514,3398,3625,661,3401,2087,807,642,643,684,3579,2092,3608,1316,191,821,1974,2820,955,786,3290,3623,1408,3578,2410,3576,2722,2228,1899,37,1106]),
  ([137,649],[3364,3514,3398,3579,2092,3608,1316,661,191,821,1974,2820,813,3290,3401,2087,3623,642,643,807,684,3625,3626,2326,2259,3600,2311,32,27,3576,2328,2227]), ([666,649],[3364,3514,3579,2092,3608,1316,661,191,821,1974,2820,3290,3149,1408,1412,2113]), ([649,192],[3398,3514,2087,3627,3628,3614,639,636,671]), ([649],[661,3629]), ([219,86,98,144,34,36,651,20,192,85,136],[3630,3398,3514,3364,662,786,3619,1418,821,1419,708,2410,817,2036,955,762,744,1289,3531,2574,2919,3468,1307,3529,1319,3211,1363,3431,1353,2722,395,154,3212,1727,2717,86,353,385,415,232,442,2105,2407,1342,2415,1384,1233,2048,1246]),
  ([41,98,177,100,194,104],[3364,2396,1307,1390,2178]), ([288,235,98,651,20,192,85],[3364,3398,3630,3514,1418,662,817,1419,2036,3619,2952,1289,3531,2574,2091]), ([98,144,34,36,651,20,192,85,136],[3364,3398,3514,3630,662,786,3619,1418,821,1419,708,2410,817,2036,955,3632,2722,2774,3633,3529,1319,837,154,1289,3531,2574,3631,3468,3575]), ([144,34,36,651,20,192,85,136],[3364,3514,3398,662,786,3619,1418,821,1419,708,2410,955,770,3634,1392,1306,1350,1315,1401,1360,2123,2751,2722,2713,154,149,590,1513,1522,413,86,551,2979,352,353,2287,2632,1169,3212,2779,2980]), ([99,82,88,472,85,136],[3514,3398,3619,1306,1315,1360,1539,154,149,413,352,353,2632]),
  ([34,36,651,20,192,85,136],[3364,3630,3514,3398,1418,662,817,1419,2036,3619,821,708,797,3635,1313,1399,1287,1358,2091,1537,2148,1465,1993,1121,1991,3636,3633,2572]), ([35,177,194,104],[3364,2820,1298]), ([20,667,192,85,136],[3398,3364,3514,3619,671,639,662,1418,1419,821,708,3638,3637,1266,1300,1301,1269,2046,2091]), ([21,192,85],[3364,3514,3630,3619,21,636,144,77,1290,1289,1419,3290,817,2322,2036,2046,3531,1319,1634]), ([651,288,192,85,136],[3364,3514,3640,3619,662,1418,1419,821,2820,708,3637,1266,1300,1269,2046,2091]),
  ([232,98,681,194,100,288,20,85],[3364,3514,3398,3630,3619,2820,2046,2572,1289,2952]), ([98,681,194,100,288,192,85],[3364,3630,3619,2820,3640,3642,1634,3531,31,3408]), ([217,99,34,177,192,85],[3514,3398,1315,149,154,1306,1300,2908,1293,2238]), ([28,24,99,681,34,605,288,20,136],[3398,3630,1306,1300,1392,977,590,1537,594,1396]), ([681,194,100,288,192,85,136],[3364,3514,3630,3398,3619,2820,797,3641,639,3640,3643,1300,1315,1401,1360,154,149,682,2145,413,352,353,351,3645,551,3636,415,3528,3212]),
  ([194,100,177,288,192,85,136],[3364,3514,3398,3641,639,3640,3639,3619,797,765,786,803,817,2820,3646,2761,681,2036,149,26,1407,1411,3290,1289,1293,2113,3632,2046,1399,1337,1358,2922,2228,1234,1993,3580,1991,1121,348,349,2788]), ([98,234,681,22,434,290,578,288,192,104],[3630,3448,2910,2572,1634]), ([145,82,90,86,99,681,682,578,177,288,20],[3630,3398,1399,1358,1537,2876,2301,2589,1121]), ([195,177,288,192,85,136],[3630,3398,3641,639,3640,3619,77,579,191,381,31,26,16,682,3409,86,3648,1392,1300,1306,1344,3644,2145,413,352,353,351,3649,2123,2751,590,1513,2979,551,2779,3212,1504,3636,2980]), ([177,288,192,85,136],[3364,3514,3630,3641,639,3640,3639,3619,3650,2820,3647,1278,1406,1410,1290,2753,2113,26,1287,3409,1634]),
  ([681,194,288,192,85,136],[3364,3514,3630,3619,2820,3640,3639,3651,3097,3646,1278,1410,1290,2753,2113,1634,1284]), ([23,176,192,85],[3514,3619,149,26,3290,2322,1289]), ([145,82,90,86,99,578,681,682,288,20],[3630,3398,1396,1355,1537,2876,2301,1121,2589]), ([288,192,85,136],[3630,3398,3640,3639,3619,3641,639,3651,3097,3653,682,3409,3652,77,579,191,381,31,2952,953,3648,1306,1344,2145,413,352,353,351,3654,2722,2764,1262]), ([99,682,22,192,85,136],[3514,3398,3655,3479,3640,3639,3619,1392,1306,1344,1315,1401,1360,1309,2756,1445,154,2751,2113,413,590,1513,1522,2979,1410,352,551,2779,3212,1504,2764,3636,2980,3644]),
  ([88,475,90,86,82,434,650,24,40,34,98,22,192,85],[3398,3619,2788,415,3532,3212]), ([28,689,177,144,98,36,192,85,136],[3514,3630,3364,3398,3655,1319,154,1307,1298,3640,3619,590,795,1747,594,1371,1393,1374,3153,494,780,778,77,485,16]), ([90,86,82,434,88,650,24,40,34,98,22,192,85],[3619,2788,3657,3532,3211]), ([26,650,24,40,34,98,22,192,85,136],[3398,3619,3458,413,3532,3211]), ([434,82,88,27,650,24,40,34,98,22,192,85],[352,353,3659]),
  ([435,650,34,177,98,192,85],[3514,3619,3580,1363,3532]), ([144,30,22,192,85,136],[3514,3630,3364,3640,682,3656,3655,3479,815,3639,812,3619,2735,1410,1411,1813,1319,1298,1307,154,3637,701,820,706,3658,3660,3662,352,353,351,3659,551,450,579,1403,1404,1381,1384,780,3153,494]), ([34,689,504,362,44,32,434,40,16,24,578,100,98,36,22,681,20,192,104,136],[3398,3630,86,3470,551,590,485,795,2914,778,488,3153]), ([30,22,681,192,85,136],[3630,3514,3364,3398,3655,3640,3639,812,3619,682,3479,3656,3663,1313,1310,2326,1813,2259,31,16,701,197,86,820,731,2034,3285,3428,953,3561,2911,2909,1371,1339,1376,704,352,353,351,3664,1345,1387,2156,1997,2004,1166,2010,770,2361,590,2979,191,3131,3426,551,3212,2980,2153]), ([651,192,85,136],[3514,3364,3655,3640,3619,662,1418,1419,821,708,1298,1301,3637]),
  ([23,289,192,85],[3514,3529,149,1315]), ([192,85,136],[3640,3655,3666,639,3667,3409,3665]), ([99,681,20,22,85,136],[3630,3514,3398,3668,380,578,190,2148,1691,1306,1315,1401,1360,2301,1539,2293,1121,3636]), ([219,98,232,104],[3514,1289,2574]), ([681,20,22,85,136],[3398,3630,3364,3668,190,3619,1632,3669,3670,2952,2419,2572,1277,2820,3416]),
  ([20,22,136,85],[3514,3671,2761,681,639,662,2089,816]), ([21,193,85],[3364,3514,190,3619,21,636,144,77,1290,1289,1315,2046,1632,2089,816]), ([85,136],[3514,3364,3398,3619,3668,578,190,3673,3672,149,26,191,1315,1316,2820,3670,2228,1632,1240,2581,796,1465,816,3580,599,2036,348,347,349,1393,1407,2632,876,1121]), ([219,576,34,288,98,685,680,20,84],[3514,3364,2092,1290,3670,2228,2036,2581,1407,3576]), ([233,218,193,104,98,194,23],[3364,1061,1240,2396,3445,3580]),
  ([193,288,98,194,680,20,23,84],[3514,3364,2092,2820,816,578,76,380,3675,27,25,28,3676,2572,87,148,347,1316,3580,2046,2099,3555,1277,3576]), ([83,477,192,34,288,98,685,680,23],[3364,3514,2092,2089,148,347,1316,3580,2215,3528,1363]), ([232,88,80,86,82,34,104,98,84],[2572,87]), ([435,477,192,34,288,98,650],[3364,3514,2092,1362,3580,1997,3528,1363]), ([41,237,104,98,194],[3364,1278,1277,3632,2006]),
  ([218,40,434,82,192,34,288,650,23],[349,2092,27,28,2632,3465,3528]), ([288,98,194,680,20,23,84],[3364,3514,816,2089,2092,2820,3677,770,955,3678,3680,3681,3682,1290,2326,3675,2036,3389,1407]), ([219,666,289,98,685,680],[3514,3364,190,1290,2326,2036,1298,1301,1313,1411,2113]), ([177,34,218,40,289,650,194,683,23,136],[3514,3364,190,786,3674,1319,1301,1313,2410,152,2774,2320]), ([34,218,666,434,104,289,98,650,194,683,23,136],[3364,190,955,3681,3445,28,25,347,348,803,770,3674,3679,3463,3465,3685,3149,1997,2004,1336,1398,1234]),
  ([35,104,477,289,98],[3364,1345,1298,1997]), ([218,104,98,194,680,20,23,136],[3364,3514,3398,3674,3683,190,770,3687,955,3681,816,2089,2761,27,3685,683,1997,640,1362,671,3686]), ([219,289,98,685,680,20,23,136],[3514,3398,190,2089,2761,3674,2326,3684,1319,671,150,640,683]), ([98,194,680,20,23,136],[3514,816,2089,2761,3674,3683,3689,3688,3615,1318,2320,152]), ([289,99,23],[3514,1315,148,150,151,152,3559]),
  ([194,680,20,23,136],[3514,3398,3674,816,2089,3690,1306,1344,1315,1360,2899,151,150,148,349,2589,3501,3691,2092,3528,3465]), ([99,195,20,23,84],[3398,191,148,272,238,77,28,27,662,381,1306,1344,2899,3691,2589,3682,3501]), ([288,98,195,23,84],[3364,191,148,272,238,77,28,25,27,662,381,2092,2855,3679,3414,2788,3682,1240]), ([680,20,23,136],[3398,3364,3674,2761,3692,77,272,191,662,27,25,28,238,148,683,640,671,3693,3694,190,152,1599,1086,88,316,415,280,3615,3285,3560,953,751,2366,2156,768,3211,742,2788,3283,2757,1997,3149,2911,1448,1336,2730,1519]), ([195,681,20,23,84],[3630,77,272,191,3693,27,25,28,238,148,3694,190,152,1599,88,415,3615,3285,3560,2156,3211,3679,2788,3429]),
  ([168,80,90,473,40,34,88,82,86,192,98,681,84],[3630,88,415,3617,2910,3211,3477]), ([218,90,473,40,34,88,82,86,477,289,98,681,23,84],[3630,3364,3514,190,25,3697,152,29,1318,1319,3477,1997,350,1362]), ([219,473,40,34,88,86,192,98,681,23],[3630,3514,1292,3531,2326,3477,3465,1363]), ([473,40,34,88,82,86,289,98,194,681,23,84],[3514,3364,190,955,744,786,770,3699,25,3698,349,238,1362,1339,1999,1319,1301,1313,2410,152,2722,88]), ([105,289,23],[3514,3615,1292,1318,1110,152]),
  ([40,34,88,82,86,289,98,194,681,23,84],[3701,3700,2788,3580,349]), ([89,289,98,23],[3514,190,28,151,2326,1319]), ([83,461,289,98,23],[3514,3364,148,347,1316,1319,1362,2003]), ([289,98,194,681,23,84],[3514,190,770,765,955,3701,3681,3687,3703,3704,3702,150,27,1319,2322,1289]), ([87,288,98,194,681,23],[3630,3514,2092,27,348,1289,3670,1362,3368,1634,1293]),
  ([219,177,288,98,681],[3514,3630,2092,3670,1293,1634]), ([435,177,288,98,681],[3514,3630,2092,3580,1363,2885]), ([177,86,34,288,98,681,23,84],[3630,2092,3707,25,28,3708,347,3679,1632,1634,3463]), ([218,82,86,34,288,98,681,23,84],[3630,2092,25,28,3679,1632,1634,3463]), ([219,176,288,98,681],[3514,2092,3670,2326,1632])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s20 : List (List ℕ × List ℕ) := [
  ([98,194,84,681,23],[3630,3364,3514,3705,2092,2820,3706,3709,3711,3710,347,1362,3580,1997,2885,770,380]), ([681,20,84,23],[3630,3398,3514,3696,3712,1306,1344,1315,1360,2899,3691,151,150,148,349,1691,2092,2589,3465,2885]), ([20,23,136],[3674,3695,3713]), ([99,681,104,23],[3514,3630,1306,1344,1315,1360,3691,151,150,148,349,2589,2885,380,3465]), ([681,21,23,84],[3398,3621,3715,3712,191,662,3694,148,152,637,2160]),
  ([23,136],[3514,3674,3714,3621,3716,2771,150,27,348,191,1315,1289,3670,3580,816,1240,1239,3369,2089,1319,3638,3680]), ([192,288,36,219,291,21,136],[3364,3514,3621,1315,3670,1289,1316,191,3717,3674,797,765,786,732,803,2322,3531,2049,2922,1698,2923,2924,2925]), ([288,36,650,219,291,21,683,136],[3514,3398,3621,1315,3670,1316,3717,3674,3718,578,76,1061,1240,3202,1465,1481,3580,2790,2967,1513,1522,591]), ([21,680,136],[3364,3514,2761,3717,3674,2086,3621,145,22,191,1315,1316,1289,816,2036,2089,1407,3719,190,1319,2322]), ([291,104,289,98,680,136],[3514,3364,3398,190,3720,2761,3717,3674,2086,191,1316,1319,816,770,744,813,753,955,2326,2215,2322,1997,3687,3600,3681,32,17,352,1365,1329,3577,197,314,278,3458,2774,2366,1443,2730,1336,1519]),
  ([218,104,289,98,680,136],[3514,3398,3364,2761,3717,3674,2086,3721,155,190,3720,1487,17,3285,3283,86,953,3561,352,413,395,314,278,2156,768,3211,751,2366,742,2757,3577,3458,1997,2911,1448,2774,2730,1336,1519]), ([104,289,98,680,136],[3514,3398,3364,190,3720,2761,3717,3674,2086,3721,155,3722,77,1290,2326,3531,786,744,955,2784,1298,1301,1313,3389,3575,2410,3576,2722,3555,2999,2069,2407]), ([289,98,680,136],[3514,2761,3717,3674,2086,3723,3615,1292,1318,2446]), ([41,192,24,104,98,87,22],[3398,2784,3413]), ([472,192,24,104,98,87,22],[3398,3725,3580,2198,3458,352]),
  ([34,177,192,24,288,98,87,22],[2092,3726,3725,3575,3523]), ([177,36,192,24,98,680,136],[3514,3364,3398,3724,2092,3720,2761,3717,3674,2086,3727,1296,2820,1388,2170,2227]), ([35,578,192,290,288,98,22],[3364,2092,2820,3448,381]), ([36,192,218,290,98,680,136],[3514,3364,3398,3717,2761,3674,2086,3724,2092,155,3726,3725,3720,17,86,953,1487,3728,2391,2911,3729,3523,2774,3211,2437,2830,770]), ([192,218,290,98,680,136],[3514,3398,3720,3717,2761,3674,2086,155,17,86,1487,3724,2092,953,3726,3730,1406,1266,2196,2067,2034,1213,3727,1346]),
  ([35,193,24,290,288,98,20,22],[3364,3398,380,271,578,2092,1345,1296,1387,2820,2891,2012]), ([218,290,98,680,136],[3514,3398,2761,3717,3674,2086,155,3724,2092,3720,17,86,3731,578,271,76,380,2227,3732,2572,1213,3202,1810,3580,3624,352,2382,794,1427,2134]), ([290,98,680,136],[3398,3364,3514,3724,2092,3720,2761,3717,3674,2086,155,3733,77,1290,816,2784,2820,2036,3675,1407,578,3578,2326]), ([192,98,680,136],[3398,3364,3514,3734,1316,191,816,2036,1407,2089,3724,2092,2820,3720,2761,3717,3674,2086,770,955,3680,3681,352,3367,395,2755,2437,3523,3726,32,3675,2326,3578]), ([98,680,136],[3514,3364,3398,3720,2761,3717,3674,2086,3724,2092,3734,191,1316,816,2820,2036,1407,3735,578,3675,32,2784,2227,3576]),
  ([680,136],[3514,3398,3717,3674,2761,2086,3720,3736,1300,1344,1350,1315,1360,2899,155,352,2124,395,413,3501,2674,2755,2756,1566,1355]), ([87,288,99,136],[3514,3630,3398,1360,1315,1344,3737,3717,3674,3524,145,352,1537,395,2674]), ([20,288,99,136],[3514,3398,3630,1401,1344,1306,1300,1392,3737,3674,2899,1691,1537,1396,3042,2123]), ([577,21,99,136],[3514,3398,1315,146,143,1360,1401,1350,1344,1306,1300,1392,3717,3674,578,1396,2787,2123,2751,3069]), ([472,24,88,82,86,99,22],[3514,3398,1360,2589,2124,353]),
  ([288,99,136],[3514,3398,3630,1401,1315,1344,1306,1392,3737,3717,3674,3738,3739,143,146,3740,1537,2301,1153,591,1513,3741,2885,380,1355,2751]), ([99,136],[3514,3398,3630,3737,3717,3674,1392,1300,1306,1344,1350,1315,1401,1360,3742,190,1309,2756,1445,2755,2751,1727,2976,610,1513,2979,413,551,1504,3212,352,353,591,3741,396,3341]), ([473,432,24,86,290,601,82,576,289,136],[3630,3398,190,3743,3737,3717,3674,3477,3341,3531,3454,3617,2910,953,2201,2196,2156,1472,3561,413,353]), ([35,472,24,88,82,136],[3398,3743,3717,1386,3580,2844]), ([40,104,434,472,24,86,88,82,192,136],[3745,3743,3717,2788,3458,353]),
  ([104,434,472,24,86,88,82,289,136],[3364,190,3743,3746,1277,1369,3413,1307,2002,786]), ([105,432,86,88,82,289,136],[3514,3398,3630,190,3737,3717,3674,1268,3615,3617,3621,1292,3533,1512,87,3468]), ([432,24,86,290,601,88,82,576,289,136],[3743,3744,3748,3580,3747]), ([435,433,24,86,601,88,82,576,289,136],[3364,3398,3514,190,3743,3717,3674,381,1362,1363,786,744,813,753,770,2326,1997,1999,3600,1372,1280,1263,3615,3616,3617,3621,1382,1329,1339,3533,2746,197,1512,88,445,2728,234,235,1242,2417,315,1246]), ([105,434,433,24,86,88,82,578,576,192,136],[3398,3514,3630,3743,3717,3674,1372,1386,1280,1263,1268,3615,3616,3617,3618,3621,1292,1382,197,1512,88,1513,445,3212,354,768,2787,395,2770,1352,2030,1410,1418,2731,2313,859,702,3153,486,778,489]),
  ([41,104,289,98],[3364,190,1278,1369,3413,1307,600,797]), ([475,434,433,24,86,88,82,136],[3398,3717,413,3212,353,415]), ([24,86,290,601,88,82,578,576,289,136],[190,3743,3749,3750,3751,3752,3753,2156,3211]), ([25,290,88,82,603,578,289,84],[157,548,592]), ([104,34,474,433,87,24,192,136],[3743,3717,3725,3211]),
  ([105,87,290,289,22],[3514,3615,1292,2446]), ([475,433,104,169,87,24,290,192,136],[3398,3514,3364,3743,3717,413,3212,2830,241,770,2435]), ([433,169,87,24,290,289,136],[3717,3757,190,3743,3758,2156,3756]), ([290,601,88,82,603,578,576,289,136],[3630,3398,190,3743,3737,3717,3674,3755,3754,145,590,552,592,3757,3725,3726,3759,3477,3341,3531,846,3577,1423,953,2196,1012,3561]), ([87,362,434,34,218,40,104,88,192,136],[3630,3398,3743,3737,3717,22,32,17,3470,86]),
  ([24,86,650,434,34,218,40,104,88,82,192,136],[3630,3743,3737,3746,3554,3211,3753]), ([291,88,82,603,578,576,289,136],[3514,3364,3630,190,3743,3737,3717,3674,191,1316,1318,1319,817,797,813,780,770,765,2003,3752,2326,2322,2007,600,3600,3687,1362,1341,1381,1411,1419,3761,3762,548,30,592,3679,34,448,3468,2437,1525,2764,2313,486,859,702,3153]), ([434,216,34,609,86,104,24,88,82,576,289,136],[3743,3752,190,3747,2980,3211,3753]), ([34,609,168,86,21,104,24,88,82,576,289,136],[3364,3514,190,3743,2932,3764,381,1362,3580,770,2980,1997,1363]), ([88,82,603,578,576,289,136],[3398,3364,190,3743,3717,3674,3763,3755,3760,3622,2382,591,145,147,552,1513,3186,801,3765,1387,1298,2004]),
  ([89,603,578,289,136],[3398,3514,190,3743,547,551,590,146,23,1319,2326]), ([603,578,576,289,136],[3398,3364,3514,3630,190,3743,3737,3717,3767,3766,835,3570,550,546,817,770,590,610,3621,143,3752,1316,1319,2007,2326,3110,1997,1419,2437,1362,3554,351,3458]), ([291,88,24,602,289,136],[3514,3364,3630,190,795,1446,2624,3743,3737,3717,191,1316,1319,817,813,732,770,2007,600,2000,2326,1997,3600,1451,1419,1393,1339,1362,594,3761,3762,2437,351,3554,3458]), ([434,176,28,34,83,290,24,40,104,192,136],[3514,3398,3630,3743,2326,3717,610,143,3737,1727,3449,351,413,3458,3554,3480,662,3600,813]), ([176,28,34,83,290,24,40,104,192,136],[3514,3364,3743,3770,381,1362,770,1997]),
  ([435,96,177,609,20,24,602,576,289,136],[3364,3398,3514,1313,1301,1446,2624,190,3743,3717,3674,381,1362,3580,1363,3561,786,748,2061,2048,2980,86,2410,2809,2289,3531,846,15,1342,1332,234,2739,299]), ([83,290,24,578,576,289,136],[3398,3630,3364,3768,1446,2624,190,3743,3737,3717,3570,550,143,3186,3771,1301,1313,2123,1371,3772,1727,3449,351,2755,3458,1352,1332,2980,3531,3554,662,2061,2809]), ([218,299,235,609,434,34,82,290,88,24,104,576,289,136],[3717,3674,2446,3764,3454]), ([194,434,177,82,88,24,602,576,289,136],[3364,3630,1446,190,1301,1298,1313,2123,1393,3769,2624,3743,3737,3717,786,732,803,2410,2051,2721,2715,3774,3670,3531,3764,3575,3468]), ([434,177,82,88,24,602,576,289,136],[1298,1446,2624,190,3775,77,272,662,3761,3762]),
  ([217,218,235,82,24,22,84,290],[3398,3454,2231,846]), ([177,82,88,24,602,576,289,136],[3514,3630,3769,1446,2624,190,3743,3737,3717,3674,1301,3776,3580,1363,3561,3477,3531,3777]), ([217,34,218,82,290,24,104,192,136],[3743,3717,3674,3777,2910]), ([435,176,104,192,98],[3514,3364,381,1362,770,1997]), ([433,434,34,82,88,24,40,104,192,136],[3398,3717,3211,3753,2204]),
  ([88,24,578,576,289,136],[3514,3630,190,3768,795,1446,2624,3743,3737,3717,3769,3773,3778,2326,1451,3779,3780,3781,3477,3726,3746]), ([176,82,609,610,89,24,602,576,289,136],[3514,3398,190,801,795,1446,2624,3743,3717,3674,2326,1451,3780,2009,3110,23,18,1366,1310,197,86,2276,3550,731,3283,2738,2572,1334,3158,3160,2760,2204,1357,413,3212,2030,353,397]), ([433,434,177,82,24,602,289,136],[3398,1301,1298,1446,2624,190,3717,3674,3211,3575,3431,413,3212,397,353]), ([216,432,96,20,34,290,82,24,104,192,136],[3630,3514,3743,3737,3717,3477,3468,3726,2574,2906]), ([82,609,610,89,24,602,576,289,136],[3514,1446,2624,190,3743,3717,3674,3783,1319,1298,1301,1313,146,2123,1371,3772,3784,3785,3531,3777,2910]),
  ([24,578,576,289,136],[3398,3514,3364,3630,3768,1446,2624,190,3743,3737,3717,3782,551,610,3186,3786,3570,3773,191,1319,2322,770,3780,3110,1283,2437,351,3477,3458]), ([217,34,218,82,88,25,104,192,136],[30,32,3743,3674,34,2910,88]), ([291,433,176,40,602,192,98],[3514,3364,2624,795,1451,191,2322,770,1371,1266,2437,2123]), ([176,578,576,289,136],[3514,3364,3630,3398,3787,548,546,547,190,3768,795,1446,2624,3743,3737,3717,3674,2326,1451,3780,32,30,3679,3788,3468,3211,3789,157,2976,2411,3541,582,487,415,801,2009,3110,3283,953,2911,792,1422,778,353,1393,1310,2437,1357,488,770,2030,3153,662,395,1693,637,702]), ([218,216,578,576,289,136],[3514,3398,3787,546,3768,2624,3790,1298,547,190,3743,1446,3717,1319,155,2995,3158,1301,1313,2123,1374,1393,1371,157,548,3674,30,2411,487,503,3427,2774,778,492,781,1262,3007,507]),
  ([433,578,576,289,136],[3398,3514,3364,3790,3768,1446,190,1301,1298,1313,2123,1374,1393,1371,3787,546,2624,547,3743,3717,1319,155,2995,157,3211,1363,1353,3431,415,353,395,2932,3158,3791,77,786,744,762,2410,2050,2717,1734,2407,1342,2048,1246]), ([216,578,576,289,136],[3630,3514,3792,3768,1446,190,3790,1301,1298,1313,2123,1371,2624,3743,3737,3468,3791,2574]), ([578,576,289,136],[190,3743,3768,2624,3787,547,546,3790,1298,3793,3531,3788]), ([434,432,96,217,579,289,136],[3398,3514,3364,190,3743,2627,579,770,3687,1403,803,2004,1313,1301,3752,786,2410,2721,3531,3151,3674,3717,732,2715,1319,2446,1736,2231,1722,88,3541,351,2505,3458,2755,1352,1332,2061,2809]), ([432,96,217,576,289,136],[3514,3364,3630,190,3743,3531,3794,2627,579,770,3687,765,797,1403,3737,3795,1362,3580,3554,1418,599,2070,3341]),
  ([433,83,24,34,177,40,104,192,22],[3514,3449,1363]), ([217,576,289,136],[3364,3398,3514,190,3794,579,732,2627,3743,1403,803,2004,1301,3752,1313,770,3687,786,2410,2715,2721,1319,3717,3674,3531,3151,1736,2231,1722,2446,3541,86,88,3797,3796,1371,1381,2746,1493]), ([169,24,20,216,144,36,290,34,177,40,104,194,192,136],[3398,3514,3364,3630,770,955,762,744,817,3743,3737,3717,2769,2770,2069,3477]), ([218,576,289,136],[3514,3364,3398,3630,3798,190,3794,579,732,2627,3743,1403,803,2004,1301,3752,1313,770,3687,786,2410,2715,2721,1319,3737,3717,3674,1736,3109,1722,2446,3541,3799,88,3797,3477,3580,3458,351]), ([24,82,459,433,144,34,177,40,477,104,192,136],[3514,3398,1363,3211,3717,3674,3575,2770,413,397,353]),
  ([576,289,136],[3630,3398,3514,3364,190,3743,3737,3717,3794,579,2627,3624,1403,786,744,732,762,803,770,3752,2004,3687,1319,1301,1313,2410,2715,3798,3158,3800,1289,3670,2050,3468,3211,1363,1353,3431,2717,1727,3801,155,156,157,1497,415,446,1734,1384,2407,1342,2048,1246]), ([177,34,289,136],[3514,3398,3743,3802,3620,3752,190,3717,3674,1319,1301,1313,1394,1404,2123,2751,3767,3042,1513,1504,143,592]), ([579,176,104,192,98],[3514,3364,579,1403,803,2004]), ([144,290,34,289,136],[3514,3743,190,3802,3620,3803,3804,3780,2326,3752,3674,3110,3129]), ([145,168,176,289,136],[3398,3743,190,3802,3620,3804,3780,3717,3674,1310,2079,1398,1522,1513,1166,3767,592]),
  ([168,34,289,136],[3398,3514,3364,3743,190,3802,3620,3803,3804,3780,3752,3674,3806,3110,3805,1522,191,1316,2322,797,1266,1988,2933,2930]), ([34,289,136],[3743,3802,3620,3752,190,3717,3803,3804,3807,1504,2079,3110]), ([289,136],[3514,3398,3743,3717,3674,190,3802,3620,3808,1296,1387,1298,2156,3570,1485,2679,2259,2010,3069,3767]), ([35,192,136],[3364,3809,2092,3743,3717,2820,579,191,3729]), ([611,577,195,290,578,192,136],[3398,3809,2092,3743,3717,3737,381,3648,77,3674,1504,1522,1083,1833,3457,86,17]),
  ([577,176,195,290,578,192,136],[3743,3809,2092,3674,3414,3810,3811,2079,3110]), ([168,82,44,600,176,235,40,650,218,578,192,136],[3398,3810,3674,1833,2382,3148,876,3097]), ([82,44,176,195,290,578,192,136],[3630,3398,3809,3737,3812,1537,2092,3743,3717,381,3648,3674,3414,662,77,3810,3813,3151,1634,974,1899,3461]), ([83,176,40,290,578,192,136],[3810,3809,2092,550,546,3771]), ([24,611,82,195,578,192,136],[3398,3743,3809,2092,3674,3414,381,272,77,3810,3717,610,3457,551,3761]),
  ([176,195,290,578,192,136],[3398,3809,2092,3743,3717,3737,381,3648,3674,3414,77,3810,3815,3814,1393,2010,1513,3816,547,155,30,3788,2068,3464]), ([25,82,195,290,578,192,136],[3398,3809,2092,3743,3717,3737,381,3648,3674,3414,77,3810,547,155,30,3788,3464,2995]), ([82,195,290,578,192,136],[3817,3810,3809,2092,3743,3717,3674,3818,3457,3727]), ([195,290,578,192,136],[3630,3810,3809,2092,3743,3737,3717,3674,381,3414,3817,3819,546,351,3797,3458,2885]), ([83,290,578,192,136],[3630,3820,3743,3809,2092,955,3681,3810,3737,3717,546,3815,3797,3708,2885,351,3458]),
  ([177,24,290,578,192,136],[3630,3821,3810,3809,2092,3743,3737,3717,3707,3708,3727,3779,3648,1634,3078,2906]), ([24,290,578,192,136],[3630,3398,3821,3810,3809,2092,3743,3737,3717,3822,3711,3780,3779,3648,1634,1899,3078,2906]), ([218,88,25,82,290,192,136],[3630,155,3810,3809,2092,3743,3737,3717,3788,3461,1634]), ([219,192,136],[3514,3809,3743,3737,2326,3707]), ([290,578,192,136],[3825,3821,3823,547,3824]),
  ([25,82,578,192,136],[3630,3825,3810,3809,2092,3743,3737,3674,547,32,30,3788,3679,1634]), ([232,86,88,82,192,136],[3398,3825,3810,3809,2092,3743,3674,2572,3679,20,1722]), ([86,88,82,192,136],[3630,3514,3398,3825,3810,3809,2092,3743,3737,3674,3828,1634,2910,3151,2932,88,1722]), ([87,24,192,136],[3398,3630,3825,3810,3809,2092,3743,3737,3717,22,17,3577,86,1634,2572]), ([234,192,136],[3630,3810,3809,2092,3743,3737,2910,2572,1634]),
  ([20,36,40,605,100,578,34,136],[3630,3809,2092,3743,3737,3674,3576,1537,3042,2914]), ([232,578,192,136],[3514,3398,3364,3630,3826,191,3743,3809,2092,955,3681,770,797,1316,3831,3825,3810,3737,3717,1899,2046,1371,1266,3832,23,3829,550,546,610,2751,2437,2885,3580,3458,351]), ([97,610,217,40,34,192],[1371,1283,2751]), ([83,578,192,136],[3630,3514,3398,3737,3809,3833,1634,3826,191,3743,2092,955,3681,3367,3810,3717,550,546,610,3834,2322,3708,1287,351,2787,413]), ([578,192,136],[3630,3398,3831,3825,3809,3737,3717,3833,1634,3151,3835,3827,1833,3830,86,3829,18]),
  ([217,192,136],[3364,3630,3514,3398,3836,3809,2092,3737,3743,3804,1404,1537,1465,1418,1316,1410,1406,579,955,3681,786,2410,732,3831,3825,3810,3674,3151,1284,2715,2731,2320]), ([192,136],[3514,3398,3630,3809,2092,3743,3737,3717,3810,3825,3831,3836,579,3804,955,3708,1404,3681,1537,1465,1316,3837,1634,1899,3078,2906,153,351,3797,3458,2885]), ([290,475,34,235,136],[3630,3398,3809,2092,3743,3737,3838,1632,3670,1899,380,2885,3580,3717,3078,2293,2906]), ([40,34,235,136],[3630,3514,3364,3398,3809,2092,3743,3737,3838,1632,3670,1899,380,2885,3580,1691,3717,3674,3447,796,769,2069,1352,2736,3839,1316,1465,2046,1266,3832,23,20,3679,546,351,413]), ([41,136],[3364,3737,3838,1691,3809,2092,3743,3674,2396,3414]),
  ([136],[3364,3674,3737,3743,3809,2092,3838,1632,3841,3447,2820,2572,3840]), ([472,26,24,22,42,194,40,34],[3398,769,2736,412]), ([434,24,83,681,22,291,218,194,98,40,34],[3842,3630,3364,3514,3367,1316,355,351,3843,2885,190,1319,817,3554,2007,1419]), ([177,435,681,291,98],[3514,1319,3708]), ([83,681,22,578,291,218,194,104,98,40,34],[3398,550,546,3186,3844,3580,3845,3780,190,2394]),
  ([21,22,578,291,218,84,194,104,98,40,34,235],[3630,3514,3842,23,22,20,2771,3846,1833,3679,712,1634,3468,190,1319,758,3780]), ([176,106,477,104,98],[3364,1997]), ([106,176,389,100,96],[3364,1998]), ([106,176,96,104,269,100],[3364,2001]), ([96,108,176,541,104],[3364,2002]),
  ([96,108,533,100,176,104],[3364,509]), ([108,176,613,98,104],[3364,2004]), ([108,176,605,104,98,100],[3364,600]), ([685,176,100,110],[3364,2007]), ([693,176,110,100,104],[3364,708]),
  ([669,176,98,100,110],[3364,676]), ([523,16,28,520,24],[3398,484]), ([608,611,22,24,28],[3398,609]), ([505,93,506],[3842,455]), ([93,577,578],[3842,556])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s21 : List (List ℕ × List ℕ) := [
  ([363,107],[3514,1341]), ([435,107],[3514,1362]), ([219,101],[3514,1290]), ([291,101],[3514,1316]), ([651,101],[3514,1418]),
  ([363,97],[3514,1339]), ([685,680,110,100],[3364,2036]), ([361,363,177],[3514,1342]), ([361,362,87],[3842,245]), ([91,361,362],[3842,246]),
  ([361,81,362],[3842,244]), ([96,232,98,104,194,100],[3364,2046]), ([100,108,104,600,98,605],[3364,599]), ([217,219,177],[3514,1293]), ([219,97],[3514,1289]),
  ([99,579],[3514,1401]), ([435,99],[3514,1360]), ([291,105],[3514,1318]), ([507,105],[3514,1382]), ([219,105],[3514,1292]),
  ([87,217,218],[3842,37]), ([89,217,218],[3842,38]), ([177,577,579],[3514,1404]), ([507,109],[3514,1383]), ([507,97],[3514,1381]),
  ([291,99],[3514,1315]), ([177,289,291],[3514,1319]), ([89,289,290],[3842,161]), ([603,89,578,20,600],[3398,1121]), ([505,89,506],[3842,454]),
  ([89,577,578],[3842,555]), ([83,289,290],[3842,158]), ([434,433,83],[3842,355]), ([83,577,578],[3842,554]), ([87,289,290],[3842,160]),
  ([433,434,87],[3842,356]), ([100,579,104,600],[3514,1465]), ([433,177,435],[3514,1363]), ([433,434,169],[3842,758]), ([91,433,434],[3842,357]),
  ([376,106,194,96,98],[3364,2061]), ([169,290,289],[3842,727]), ([169,577,578],[3842,789]), ([24,85,218,20,232,235],[3398,838]), ([217,85,218],[3842,36]),
  ([85,290,289],[3842,159]), ([106,472,98,104,194],[3364,2069]), ([16,24,232,22,20,235],[3398,85]), ([475,472,24,22,26],[3398,412]), ([456,459,20,22,26],[3398,394]),
  ([111,651],[3514,1419]), ([28,24,600,36,40,44,34,20],[3398,977]), ([601,576,681,288],[3630,1537]), ([6,685,70,100,177,37],[3364,2082]), ([577,603,578,168,84],[3842,2328]),
  ([216,288,233,681],[3630,1634]), ([651,216,192,233,288],[3514,2091]), ([685,651,680],[3514,2089]), ([680,683,84,22,86],[3514,2086]), ([288,432,473,576,681],[3630,2148]),
  ([603,83,578,600,20],[3398,1991]), ([87,232,235,218],[3398,1899]), ([33,177,541,194],[3364,2410]), ([433,145,477,98,104],[3364,2437]), ([176,192,291,98,104,96],[3514,2322]),
  ([169,577,20,100,194,104,36,98],[3398,2104]), ([86,680,21,84],[3514,2771]), ([88,20,104,108,84,600,100,98,578],[3398,2372]), ([603,20,600,84,195],[3398,2125]), ([603,20,84,600,578],[3398,2382]),
  ([41,194,600,98,104],[3364,2396]), ([26,472,22,24,99],[3398,2124]), ([377,360,106,194,177,473,289,432,104],[3364,2809]), ([536,539,86,22,218,24],[3514,2417]), ([290,83,472,22,434,475],[3398,2293]),
  ([176,219,98,192],[3514,2326]), ([433,35,84,434,82],[3842,2297]), ([601,576,288,100,98,219],[3514,2228]), ([685,680,86,20,22],[3514,2768]), ([35,194,288,104],[3364,2820]),
  ([433,475,82,434,86,88],[3842,2827]), ([433,611,86,82,475,195,24,88],[3398,2828]), ([24,35,82,434,88,104,472,22],[3398,2844]), ([433,475,22,82,578,88,434,168,611,86],[3398,2881]), ([288,432,473,681],[3630,2885]),
  ([600,20,99,34,84],[3398,2899]), ([290,85,288,218,235,681],[3630,2951]), ([218,85,20,288,235,681],[3630,3398,2952]), ([385,71,360,401,601,576],[3630,3138]), ([457,601,576,473,432,681],[3630,3341]),
  ([217,168,235,82,84,218],[3842,3147]), ([217,169,218,235],[3398,3151]), ([689,521,576,504],[3630,3153]), ([93,611,475,86,433,434,82,578,88],[3398,3227]), ([216,432,681,233],[3630,3468]),
  ([177,577,104,194,34,20,84,100,98,36,40],[3514,3389]), ([216,432,681,233,473],[3630,3429]), ([216,432,681,473],[3630,3477]), ([217,290,235,218,84,289],[3842,3540]), ([650,432,192,98,473,218,34,681],[3630,3554]),
  ([680,110,100,194],[816,3868]), ([217,82,235,218,84],[3952,3953]), ([216,681,233,602,291,98,40],[3917,3956,190,3888,3789]), ([20,291,84,600,194,104,98,40,34],[3865,3898,3576,3931,1266,1407,3873,3962,3964,76,1269,3926]), ([291,218,84,600,194,104,98,40,34,235],[3865,3898,3965,22,3847,3928,3712]),
  ([21,681,290,218,235],[143,2231,3078,1833,3917,3903]), ([289,37,194,98],[190,1301,813,3600]), ([681,100,218,84,600,194,104,98,40,34,235],[3966,3967,3576,1266,1407,3873,3968,1632,3917,817,1269,3855]), ([100,218,84,600,194,104,98,40,34,235],[3966,3969,3962,1407,3576,145,3928]), ([21,680,290,84],[145,3928]),
  ([86,680,36,290,218,84,194,98,235],[3971,2587,3683,25,28,148,152,88]), ([176,477,233,87,20,290,218,84,600,104,98,40],[17,155,3882,3896,150,2391,3848,3931,3863,3862,352,3870,2134,1810]), ([680,218,84,600,194,104,98,40,34,235],[3970,1406,3966,3971,3972,150,3896,3882,155,17,3923,1239,3973,3727,578,271,1240,3202,1810,3580,3624,352,3931,2134]), ([87,681,290,218,235],[3896,3882,3923,3917]), ([434,24,83,288,22,681,194,104,98,40,34],[3894,351,3946,3910,769,3908,2736,1352]),
  ([216,288,86,20,22,681,290,218,194,104,98,40,34],[3917,2906,153,3976,3580,3708,3780,3959,380]), ([288,681,650,290,218,84,194,104,98,40,34,235],[3975,3967,3712,3977,76,3963,770,3680,153,3976]), ([218,84,235,600,194,104,98,40,34],[3966,3970,3866,3974,3712,3967,3975,3978,190,3889,3893,3960,2906,3956,3211,3942,3780,3899]), ([289,86,290,681,219,84,600,194,104,98,40,34],[796,3864,3874,1393,3898,3670,190,3889,3893,3968,3937,3531,1481,1313,3956,591,2751,3211,3899,3955]), ([288,681,219,98],[3707,3711]),
  ([290,681,219,84,600,194,104,98,40,34],[3981,3896,3980]), ([681,219,84,600,194,104,98,40,34],[3876,3981,190,3982,3888,3926]), ([289,291,96,104,98],[190,3888,3926]), ([25,603,578,84,600],[547,546,548,591]), ([217,219,98],[76,3531]),
  ([435,288,650,477,233,104,98,34],[3580,3680,1240]), ([84,600,235,34,194,104,98,40],[3979,3864,3876,3670,3898,1239,3983,816,3962,3919,1407,3576,1481,3928,3971,3367,3984,3985,3986,3987,348,352,3897,1213,2736,3910]), ([288,219,85,600,194,104,98,40,34,8],[3670,1239,3864,3898,3986,3981,816,3962,3919,1407,636,639,3987,1481,3409,347,349,3890,348,2788,1240,1049,3465]), ([219,85,600,194,104,98,40,34,8],[3876,3989,3984,3907]), ([289,233,216,22,20,24,85,600,194,104,98,40,34],[190,3968,3907,821,3865,3888,3898,1481,3856,3780,3890,3922,3912,3661,639,3458,3409,3958,3897,3211,3942]),
  ([233,216,34,22,20,24,85,600,194,104,98,40],[3991,3917,2761,816,681,3919,639]), ([600,194,104,98,40,34,235,8],[3988,3990,31,21,26,3906,3905,3992]), ([288,216,22,192,233,85,98,235],[3640,3917,3633,2761,681,639]), ([24,218,691,523,433,30,434,578,506,22,20,192,104,40,34],[3211,3897,3449,3942,3892,551,3891,700,3954,18,3858]), ([216,22,192,233,85,194,104,98,40,34,235],[821,780,797,3640,1239,3994,3968,3907,3865,3984,3888,3886,3804,3854,3856,3780,1411,3912,639,3409,3956,3925,1525,2313,3876,3995,31]),
  ([217,192,85,98],[3531,3906]), ([233,85,601,194,104,98,40,34,235],[2189,1061,1239,3640,3997,3996,149,26,3667,3653,3865,3939,3981,3633,3680,1394,1399,3884,3904,3678,348,2751,3861,3892,612]), ([85,601,235,194,104,98,40,34],[3998,3670,31,21,3905]), ([289,177,83],[3893,3888]), ([435,83,192,681,104,98],[3780,4000,3708]),
  ([22,24,20,232,601,194,104,98,40,34,235],[3670,3923,3999,2189,3940,3909,1691,18,15,821,3679,4001,3976,3894,351,3893,4000,3458,3865,3856,3961,3912]), ([23,20,86,232,84,194,104,98,34],[3670,3712,25,28,3683,3679,190,3704,765]), ([20,232,601,194,104,98,40,34,235],[3670,3923,3999,2189,4003,3940,4002,1691,2188,546,3804,3884,4000,3914]), ([232,601,194,104,98,40,34,235],[3999,3670,3923,4004,23,20,3078,3928,3679,3712,1691,3847,3804,3884,4000,3914]), ([21,288,83,86,601,194,104,98,40,34,235],[4005,1061,3999,3928,143,3712,3981,3914,3847,3804,3884]),
  ([577,83,192,104,98],[3895,3804,3884]), ([288,83,86,601,194,104,98,40,34,235],[4005,1061,4007,3999,2189,4006,3914,3940,3683]), ([83,86,601,194,104,98,40,34,235],[4005,1061,765,821,3999,4008,3968,3893,4000,3704,2587,3865,3937,3804,3856,3780,546,3912,3894,351,3458,3961]), ([176,681,36,82,86,477,192,233,84,104,98,34,235],[3937,3848,3780,3963,1352,3956,3900,3925,3901,397,2755]), ([433,88,177,82,86,192,104,40,34],[3211,3899,3942])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s22 : List (List ℕ × List ℕ) := [
  ([217,82,192,84,98,235],[3531,3963]), ([681,36,289,82,86,477,192,233,84,104,98,40,34,235],[4012,4010,3956,3888,4011,3889]), ([433,88,23,82,86,192,104,98,40,34],[3465,4011,3780]), ([176,88,23,36,82,86,477,192,84,104,98,40,34,235],[4014,3937,3804,3848,3780,25,1322,3862,3445,88,2765,3904]), ([289,86,601,194,104,98,40,34,235],[3999,4005,1061,4009,4012,1239,3968,4013,3928,2587,3703,4014,4015,3888,3972,3903,3864,88,3957,236,3555,3862,3908]),
  ([86,601,194,104,98,40,34,235],[4005,1061,3999,4009,4012,4016,3917,2761,3928,3683,3920]), ([288,650,216,87,233,84,601,194,104,98,40,34],[1239,1061,2189,998,1106,3680,348,352,3897,3523,3908,3458,3862,155,32,3870,3865,3937,999,3884,3915,2923]), ([289,216,82,87,192,84,601,194,104,98,40],[797,3968,3896,3865,3984,3888,3867,3876,3804,3780,237,22,32,3897,3726,3555,2927,2914]), ([82,601,194,104,98,40,34,235],[4017,4005,1061,3999,4012,4019,3918,4018]), ([217,87,192,98],[3531,3882]),
  ([601,194,235,104,98,40,34],[4005,1061,765,4017,4020,4007,4021,1106,4000,3704,3937,3780,32,3894,3726,3555]), ([194,104,8,98,40,34,235],[3993,4022]), ([87,601,195,104,98,34,235],[381,191,77,973,27,32,3896,3897,1061,3726,3523]), ([681,288,233,601,195,235],[191,579,77,3948,3917,3914,3963,3895]), ([288,233,192,86,601,195,40,34,235],[662,381,191,77,4025,2856,3682,148]),
  ([233,192,86,601,195,104,40,34,235],[381,191,77,4026,3907,3893,3889,3903,3960,88,25,2856,3956,3211,3942]), ([192,601,195,104,98,40,34,235],[4024,191,77,4027,3421,839,974,3461,2856,4007,3893,3914]), ([193,288,195,98,104,218,40],[3416,3447]), ([193,195,104,98,40],[77,190,4029]), ([83,22,84,288,192,650,434,290,578,218,104,98,40,34],[4007,546,3894,351,3453,3458]),
  ([86,216,82,22,288,195,104,98,34,235],[191,77,2856,3967,2906,3917]), ([84,288,195,104,98,40,34,235],[4030,4028,662,381,191,579,272,77,3694,4031,4012,4032,973,22,32,17,3870,241,3930,2134,1810]), ([288,195,104,98,40,34,235],[4030,77,4033,972,26,3906,3994]), ([104,98,8,235,40,34],[4023,77,191,381,4030,4034,3907,3893,3896,3889,3903,3960,88,1833,25,2906,2856,3956,3211,3942]), ([522,105,40,34],[2092,190,3616,1263,1372,778,489]),
  ([195,688,433,24,168,88,86,82,192,20,84,611,144,36,98,40,34],[381,662,3943,3901,981,2787,397,2313,1352,1353,764,1410,2029]), ([98,40,8,235,34],[4035,1372,1263,1268,2092,2624,2627,3616,3618,3619,3620,3621,3881,3880,3879,190,3701,3893,3896,3889,3903,3960,3541,592,2587,552,3860,444,3859,3909,3956,4036,3858,3954,4037,786,782,2746,504,3935,500,3007]), ([105,99,235],[3878,3887,1300,2092,3619,3881,2756,3691,3893,3896,3889,3960,3541,3942,2587,3741,3959]), ([289,24,99,40,34,235],[4039,3878,3877,3887,1300,190,1309,2756,1445,3691,3907,3893,3896,3889,3903,3942,3916,592,3741,2587,552,3959,3963,77,3864,3876,3875,780,821,782,3856,2764,3852,1411,3912,684,3885,1525,2313,637,3860,444,3858,981,3954]), ([88,681,82,86,192,288,24,104,99,40,34],[3715,3878,3741,3946,3211,3942]),
  ([681,82,86,192,84,288,24,104,99,40,34],[3877,3887,4041,3892,146,3914,3947]), ([82,86,650,192,84,288,24,104,99,40,34],[3878,3887,4042,2585,349,151,3465,2589,3528]), ([86,650,192,84,288,24,104,99,40,34],[3878,3887,4043,148,3894,351,2585,3946,3933]), ([217,84,219,288,24,104,99,40,34],[3876,3864,77,3878,76,3875,960,821,3850,3856,3862,3912,4044,237,241,3897,3933,3528]), ([87,216,84,194,288,24,99,34],[3878,3887,3524,150,352,3897,2189,3933,3501,3959,3528,3919]),
  ([192,86,84,288,24,104,99,40,34],[3877,3887,1300,4044,2591,4042,3895,143,3914,3947]), ([681,193,86,84,288,24,104,99,34],[380,578,3878,3887,1691,3715,3921,3947,3933,143,146,353,2589]), ([84,219,288,24,104,99,40,34],[77,3878,3887,4045,4046,4047,4048,816,3919,2585,3928,148,349,151,3947,2589,3501]), ([681,193,86,85,288,24,99],[380,578,3887,144,149,3877,1691,3921,2301,3890,3922,3741]), ([680,86,20,22,194],[816,3940]),
  ([600,192,681,86,20,288,24,104,99,40,34],[3877,2301,3890,3922,4041]), ([86,219,288,24,104,99,40,34],[3887,4049,144,149,77,3877,4051,4050,4052,3914,3895,3892,4041]), ([219,288,24,104,99,40,34],[3878,3887,1300,77,4049,149,4053,352,3897,3933,2898,3946,2106,816,3919,2100,2352]), ([87,218,288,24,99,235,8],[3878,3923,3882,27,352,3897,1049,3933]), ([89,22,218,288,24,578,290,36,44,40,34,235],[3883,3892,551,146,18,3913,3909,1106]),
  ([472,88,22,86,24,99,40],[3878,3887,1539,3741,3936]), ([83,473,288,24,434,578,290,36,44,40,34],[3895,550,143,3894,1566,3913]), ([680,20,22,86],[2856,4051]), ([681,22,86,24,99,40,34,235],[1392,1300,3887,3877,3878,4040,4039,4054,4056,4057,4058,3948,4048,4041]), ([22,86,24,99,40,34,235],[4039,4040,4054,1300,4060,2591,2585,4059,21]),
  ([24,40,34,235,8],[4038,4039,3878,3887,4040,4054,4055,4061,149,148,25,28,3445,4047,1739,1240]), ([23,288,88,82,86,84,104,99,40,34],[3878,1300,349,3715,2589,2591,3928,3947,3501,3528,3465]), ([433,192,88,82,86,104,434,40,34],[3211,3942]), ([577,192,25,99,40,34],[3887,154,3877,1300,1392,1396,2931,2123]), ([600,92,88,82,84,99],[2301,591]),
  ([288,25,104,99,40,34],[3887,154,3877,546,547,548,4066,155,1300,4063,2587,3914,1691,4065]), ([40,34,8,235],[4038,3887,3877,4039,4062,154,546,547,4067,1445,3755]), ([194,41],[1280,1306,1277,1278,3932,3681,3873,955,1061]), ([41,235],[1306,1280,3752,4069,77,191,662,3414,639,21,26,3948,3409]), ([195,85,35,40],[1386,1344,77,579,191,4030,26,3729,3907]),
  ([194,35],[1387,1386,1344,1296,3941,3638,190,3854,797]), ([289,35,235],[4070,4072,4071,381,191,579,272,77,1344,3131,3893,3896,3889,3903,2156,3960,3938,3475,88,1118,1833,25,3872,232,3910,1234,3909]), ([40,235,8],[4068,1344,1386,4072,579,191,4030,4071,4073,3729,3694]), ([235,8],[4070,4074]), ([288,84,192,35,98],[4072,191,579,3729,3694]),
  ([35,98,40,234],[3617,1345,1296,1387,4072,77,272,579,191,381,662,4030,4071,953,4076,3131,3893,3896,3889,3903,1298,2156,3938,1118,2276,2030,2010,1266,1086,2976,2587,3944,3959,2909,2764,684,637,3929,3911,3951]), ([289,195,98,40,234],[3617,4077,4030,2910,953,381,191,272,77,2572,3893,3896,3889,3903,4064,3956,2856,349,1086,3445,25,1599,316,415,280,2418,3283,751,742,2757,2911,2785,1448,2721,2730,1334,1519]), ([195,84,98,40,234],[4077,3617,77,579,191,381,4030,4078,3694,3648,2856,32,3897,3726,3459]), ([192,22,290,288,477,84,34,98,234],[3617,2572,2910,3918,3917,3680,2585,155,3897,3726,3242]), ([22,290,288,84,98,40,234],[3617,4077,2572,4079,1239,4080,578,271,76,1240,1632,1061,3202,1810,999,998,3580,3908,2761,3971,816,3919,3624,2525,3862,3931,155,352,233,2134]),
  ([290,288,84,98,40,234],[4079,4081,3712,3683,3971]), ([23,288,194,84,233,34,98,104],[1239,3712,3683,816,3919,3928,3987,348]), ([216,680,288,84,98,40,8],[4075,4077,3617,2572,4079,1239,816,3919,3987,4083,2761,3920,3897,352,4082,3865,3962,1407,3367,4018,1049,1481,3898,2736,3910,3985]), ([217,34,98,234],[3617,76,2910]), ([288,84,98,40,8],[4075,4077,4085,3617,2572,3917,4084]),
  ([22,680,289,84,98,40,234],[190,3617,4079,3968,3561,797,4077,4085,2572,2587,3896,352,3897,3865,3984,3888,1365,3867,3876,3854,2721,3870,32,1398,2760,3910,1234]), ([169,20,473,432,23,289,194,84,216,34,98,40,104],[3968,152,3865,3965,3927,3555]), ([80,680,289,84,98,40,234],[190,3617,4079,3968,3561,4087,349,348,765,3704,4077,4085,3703,4064,2788,3928,4088,397,415,955,803,2572,316,199,280,2757,2911,2785,3853,2721,1398,1334,2760]), ([680,289,84,98,40,234],[190,3617,4079,3968,3561,765,4077,4087,3704,3703,349,348,4064,2788,4089,25,236,3876,3937,3862,3869,3934,3902]), ([84,98,40,8],[4075,4077,4085,3617,2572,4079,1239,4086,190,3968,955,3561,4090,3956,3897,3894,3900,3901,3925,397,2721,3431,2911]),
  ([289,85,98,40,234],[4077,4085,3617,2572,190,3907,4078,813,770,3640,3667,3865,3984,3888,3968,3857,1365,3912,2721,639,3925,3409,3956]), ([192,98,40,8],[4075,4077,4085,3617,2572,4091,4092,3917,3640,3918,639,3409,149,26,3653,191,3865,2014,3990,3962,1106,1407,1399,2721]), ([98,40,8],[4075,3617,4077,2572,4085,4091,4092,3917,998,2761,4093,271,4030,1061,999,816,3990,3919,26,2352]), ([85,650,680,290],[2761,149,144,639,681]), ([22,680,24,288,99],[3887,1300,2591,4095,1344,3971,3947,3878,2587,352,3897,3933,3501,3528]),
  ([680,288,99,40,104],[1344,4067,3878,3887,1300,2591,4095,4096,151,347,348,4063]), ([86,84,288,99,40,104],[4097,1344,4067,4047,4048]), ([87,22,681,24,288,99],[3878,352,3897,3933,3946]), ([288,99,40,104],[3877,3887,1344,4067,4097,3715,4099,4098,144,4050,4052,3914,3895,3892,4041]), ([40,8],[4075,3617,4094,1300,1344,1350,3887,3877,3878,4100,190,1309,2756,1445,3691,3907,3893,3896,3889,3903,2721,2755,3755,3916,2587,4064,3741,415,1262,1365,1366,3959,353,2908,3851,2764,786,684,662,637,3947,3911,3951]),
  ([8],[4075,3617,4101,1277,1306,4069,3752,2419,191,662,3414,3413,4095,1632]), ([41,104,681,98],[1277,4069,4070,3752,2419,3413,1632]), ([288,85,681,98],[4102,3619,4103,135,3981,21,3906,3949,1025,4077,2572]), ([232,20,85,235,218],[3905,31]), ([85,681,98],[3619,4103,4104,190,3907,4092,3997,3640,3667,191,3984,4073,3996,3876,4105]),
  ([194,104,34,235,84,98],[4070,4022,3988]), ([104,289,218,22,20,232,235,84,98],[4073,3923,4107,191,2906,3893]), ([289,218,22,20,232,235,84,98],[4102,190,4108,1268,3620,3622,3533,1242]), ([34,288,235,84,98],[2092,4070,4034,4107]), ([288,235,84,98],[4070,2092,4110,4072,4076,4030]),
  ([219,232,98],[3881,3670]), ([195,232,235,681,98],[4112,4106,4111,191,839,3967,4109]), ([232,235,681,98],[4106,4111,4073,4112,4113,3712,4107,4109,3621]), ([105,289,235,84],[4102,3620,3622,3881,3879,1242,3960]), ([235,681,98],[4106,4070,4111,190,4073,4114,4115,4107,77,191,381,3975,3893,3889,3960,4064,3956]),
  ([681,98],[4106,4116,3617,4103,4079,4077,2572,4085,1239,3917,3956,190,3968,3925,953,786,2721,2911,3924]), ([289,234,84,98],[3617,4117,3752,4090]), ([34,288,234,98],[4102,135,3617,2572,4085,1025]), ([234,84,98],[3617,4118,4119,4072,4077,3414]), ([84,98],[4117,4120,4111,4073,4115,4107,77,191,3893,3889,3903,3896,88,2856,25]),
  ([289,235,98],[4070,4121,3619,190,3907,4073,3997,3640,3667,191,3984,3996,4105,3876]), ([219,288,98],[4102,135,4121,3619,3670,3986,1025]), ([235,98],[4102,4121,4122,135,4123,21,3906,4105,1025]), ([288,98],[4124,4121,3619,4119,4123,4072,4077,31,21,26,191,3413,3732]), ([98],[4121,3619,4124,4125,3752,4092]),
  ([45],[4126,1392]), ([37],[4126,1300]), ([41],[4126,1306]), ([35],[4126,1344]), ([291],[4126,3887]),
  ([579],[4126,3877]), ([435],[4126,3878]), ([85],[4131,4126,4129,3619,3907,4100]), ([234],[4127,4131,4133,4102,4132,4129,4128,4134,4130,4126,3617,4100,190,1309,2756,1445,3691,3893,3889,3903,3896,2721,2751,415,3916,3755,4057,592,3945,2587,1322,1262,1365,1366,353,536,537,538,552,3959,3859,2908,608,3851,3849,2764,2085,786,747,684,272,662,637,234,3871,3947,296,313,3950]), ([105],[4135,4126,4039]),
  ([288],[4136,4129,4126,4100]), ([602],[4137,4129,4126,1445]), ([83],[4137,4131,3893]), ([89],[4137,4131,3889]), ([24],[4137,4126,4129,4130,4135,4040]),
  ([],[4141,4140,4138,4139,4137,4131,4132,4134,3755])]

def T0 : Tr := baseT 3 misList tagList
def T1 : Tr := insAll 14 T0 712 s0
def T2 : Tr := insAll 14 T1 862 s1
def T3 : Tr := insAll 14 T2 1012 s2
def T4 : Tr := insAll 14 T3 1162 s3
def T5 : Tr := insAll 14 T4 1312 s4
def T6 : Tr := insAll 14 T5 1462 s5
def T7 : Tr := insAll 14 T6 1612 s6
def T8 : Tr := insAll 14 T7 1762 s7
def T9 : Tr := insAll 14 T8 1912 s8
def T10 : Tr := insAll 14 T9 2062 s9
def T11 : Tr := insAll 14 T10 2212 s10
def T12 : Tr := insAll 14 T11 2362 s11
def T13 : Tr := insAll 14 T12 2512 s12
def T14 : Tr := insAll 14 T13 2662 s13
def T15 : Tr := insAll 14 T14 2812 s14
def T16 : Tr := insAll 14 T15 2962 s15
def T17 : Tr := insAll 14 T16 3112 s16
def T18 : Tr := insAll 14 T17 3262 s17
def T19 : Tr := insAll 14 T18 3412 s18
def T20 : Tr := insAll 14 T19 3562 s19
def T21 : Tr := insAll 14 T20 3712 s20
def T22 : Tr := insAll 14 T21 3862 s21
def T23 : Tr := insAll 14 T22 4012 s22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 14 T0 712 s0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1 : chk 14 T1 862 s1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2 : chk 14 T2 1012 s2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3 : chk 14 T3 1162 s3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4 : chk 14 T4 1312 s4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5 : chk 14 T5 1462 s5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6 : chk 14 T6 1612 s6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7 : chk 14 T7 1762 s7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p8 : chk 14 T8 1912 s8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9 : chk 14 T9 2062 s9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10 : chk 14 T10 2212 s10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11 : chk 14 T11 2362 s11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12 : chk 14 T12 2512 s12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13 : chk 14 T13 2662 s13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14 : chk 14 T14 2812 s14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15 : chk 14 T15 2962 s15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p16 : chk 14 T16 3112 s16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17 : chk 14 T17 3262 s17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18 : chk 14 T18 3412 s18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19 : chk 14 T19 3562 s19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20 : chk 14 T20 3712 s20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21 : chk 14 T21 3862 s21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22 : chk 14 T22 4012 s22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pe : nilAt T23 4142 = true := by decide +kernel

end PEqualNP.Outside.L_meta_138249_aux

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_138249 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  dsimp only
  exact PEqualNP.Outside.L_meta_138249_aux.refute (fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)) 3 PEqualNP.Outside.L_meta_138249_aux.misList PEqualNP.Outside.L_meta_138249_aux.T23 4142 (by decide +kernel)
    (fun C hs hn hp => PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s22 PEqualNP.Outside.L_meta_138249_aux.T22 4012
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s21 PEqualNP.Outside.L_meta_138249_aux.T21 3862
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s20 PEqualNP.Outside.L_meta_138249_aux.T20 3712
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s19 PEqualNP.Outside.L_meta_138249_aux.T19 3562
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s18 PEqualNP.Outside.L_meta_138249_aux.T18 3412
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s17 PEqualNP.Outside.L_meta_138249_aux.T17 3262
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s16 PEqualNP.Outside.L_meta_138249_aux.T16 3112
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s15 PEqualNP.Outside.L_meta_138249_aux.T15 2962
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s14 PEqualNP.Outside.L_meta_138249_aux.T14 2812
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s13 PEqualNP.Outside.L_meta_138249_aux.T13 2662
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s12 PEqualNP.Outside.L_meta_138249_aux.T12 2512
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s11 PEqualNP.Outside.L_meta_138249_aux.T11 2362
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s10 PEqualNP.Outside.L_meta_138249_aux.T10 2212
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s9 PEqualNP.Outside.L_meta_138249_aux.T9 2062
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s8 PEqualNP.Outside.L_meta_138249_aux.T8 1912
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s7 PEqualNP.Outside.L_meta_138249_aux.T7 1762
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s6 PEqualNP.Outside.L_meta_138249_aux.T6 1612
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s5 PEqualNP.Outside.L_meta_138249_aux.T5 1462
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s4 PEqualNP.Outside.L_meta_138249_aux.T4 1312
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s3 PEqualNP.Outside.L_meta_138249_aux.T3 1162
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s2 PEqualNP.Outside.L_meta_138249_aux.T2 1012
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s1 PEqualNP.Outside.L_meta_138249_aux.T1 862
      (PEqualNP.Outside.L_meta_138249_aux.chk_sound C PEqualNP.Outside.L_meta_138249_aux.misList 14 PEqualNP.Outside.L_meta_138249_aux.s0 PEqualNP.Outside.L_meta_138249_aux.T0 712
      (PEqualNP.Outside.L_meta_138249_aux.baseT_all C 3 PEqualNP.Outside.L_meta_138249_aux.misList PEqualNP.Outside.L_meta_138249_aux.tagList hs hn hp) PEqualNP.Outside.L_meta_138249_aux.p0) PEqualNP.Outside.L_meta_138249_aux.p1) PEqualNP.Outside.L_meta_138249_aux.p2) PEqualNP.Outside.L_meta_138249_aux.p3) PEqualNP.Outside.L_meta_138249_aux.p4) PEqualNP.Outside.L_meta_138249_aux.p5) PEqualNP.Outside.L_meta_138249_aux.p6) PEqualNP.Outside.L_meta_138249_aux.p7) PEqualNP.Outside.L_meta_138249_aux.p8) PEqualNP.Outside.L_meta_138249_aux.p9) PEqualNP.Outside.L_meta_138249_aux.p10) PEqualNP.Outside.L_meta_138249_aux.p11) PEqualNP.Outside.L_meta_138249_aux.p12) PEqualNP.Outside.L_meta_138249_aux.p13) PEqualNP.Outside.L_meta_138249_aux.p14) PEqualNP.Outside.L_meta_138249_aux.p15) PEqualNP.Outside.L_meta_138249_aux.p16) PEqualNP.Outside.L_meta_138249_aux.p17) PEqualNP.Outside.L_meta_138249_aux.p18) PEqualNP.Outside.L_meta_138249_aux.p19) PEqualNP.Outside.L_meta_138249_aux.p20) PEqualNP.Outside.L_meta_138249_aux.p21) PEqualNP.Outside.L_meta_138249_aux.p22)
    PEqualNP.Outside.L_meta_138249_aux.pe
