import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138263_aux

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

def misList : List (List (Fin 8)) := [[0, 1, 2], [0, 2, 4], [1, 2, 5], [2, 3, 4, 5], [0, 1, 6], [3, 6], [0, 1, 7]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tagList : List Tag := [
  .b 0 0 0 0 0, .b 0 0 0 0 1, .b 0 0 0 0 2, .b 0 0 0 1 0, .b 0 0 0 1 1, .b 0 0 0 1 2, .b 0 0 0 2 0, .b 0 0 0 2 1,
  .b 0 0 0 2 2, .b 0 0 1 0 0, .b 0 0 1 0 1, .b 0 0 1 0 2, .b 0 0 1 0 8, .b 0 0 1 1 0, .b 0 0 1 1 1, .b 0 0 1 1 2,
  .b 0 0 1 1 8, .b 0 0 1 2 0, .b 0 0 1 2 1, .b 0 0 1 2 2, .b 0 0 1 2 8, .b 0 0 1 8 0, .b 0 0 1 8 1, .b 0 0 1 8 2,
  .b 0 0 1 8 8, .b 0 0 2 0 0, .b 0 0 2 0 1, .b 0 0 2 0 2, .b 0 0 2 0 8, .b 0 0 2 0 9, .b 0 0 2 1 0, .b 0 0 2 1 1,
  .b 0 0 2 1 2, .b 0 0 2 1 8, .b 0 0 2 1 9, .b 0 0 2 2 0, .b 0 0 2 2 1, .b 0 0 2 2 2, .b 0 0 2 2 8, .b 0 0 2 2 9,
  .b 0 0 2 8 0, .b 0 0 2 8 1, .b 0 0 2 8 2, .b 0 0 2 8 8, .b 0 0 2 8 9, .b 0 0 2 9 0, .b 0 0 2 9 1, .b 0 0 2 9 2,
  .b 0 0 2 9 8, .b 0 0 2 9 9, .on 0 0, .on 0 1, .on 0 2, .onv 0 0, .onv 0 1, .onv 0 2,
  .a true 0 4 1 1, .a false 0 4 1 1, .a true 0 4 2 1, .a true 0 4 2 3, .a false 0 4 2 1, .a false 0 4 2 3, .op 0 4 1, .op 0 4 3,
  .a true 0 5 0 0, .a true 0 5 1 0, .a true 0 5 1 1, .a false 0 5 1 0, .a false 0 5 1 1, .a true 0 5 2 0, .a true 0 5 2 1, .a true 0 5 2 2,
  .a true 0 5 2 3, .a false 0 5 2 0, .a false 0 5 2 1, .a false 0 5 2 3, .op 0 5 1, .op 0 5 3, .op 0 5 5, .a true 0 6 0 0,
  .a false 0 6 0 0, .a true 0 6 1 0, .a true 0 6 1 1, .a false 0 6 1 0, .a false 0 6 1 1, .a true 0 6 2 0, .a true 0 6 2 1, .a true 0 6 2 2,
  .a true 0 6 2 3, .a false 0 6 2 0, .a false 0 6 2 1, .a false 0 6 2 2, .a false 0 6 2 3, .op 0 6 0, .op 0 6 1, .op 0 6 2,
  .op 0 6 3, .op 0 6 4, .op 0 6 5, .a true 0 7 0 0, .a false 0 7 0 0, .a true 0 7 1 0, .a true 0 7 1 1, .a false 0 7 1 0,
  .a false 0 7 1 1, .a true 0 7 2 1, .a true 0 7 2 3, .a false 0 7 2 0, .a false 0 7 2 1, .a false 0 7 2 3, .op 0 7 1, .op 0 7 3,
  .op 0 7 4, .op 0 7 5, .a true 0 8 0 0, .a true 0 8 1 1, .a false 0 8 1 1, .a true 0 8 2 1, .a true 0 8 2 3, .a false 0 8 2 0,
  .a false 0 8 2 1, .a false 0 8 2 3, .op 0 8 1, .op 0 8 3, .b 1 0 0 0 0, .b 1 0 0 0 2, .b 1 0 0 0 4, .b 1 0 0 2 0,
  .b 1 0 0 2 2, .b 1 0 0 2 4, .b 1 0 0 4 0, .b 1 0 0 4 2, .b 1 0 0 4 4, .b 1 0 1 0 0, .b 1 0 1 0 2, .b 1 0 1 0 4,
  .b 1 0 1 0 8, .b 1 0 1 2 0, .b 1 0 1 2 2, .b 1 0 1 2 4, .b 1 0 1 2 8, .b 1 0 1 4 0, .b 1 0 1 4 2, .b 1 0 1 4 4,
  .b 1 0 1 4 8, .b 1 0 1 8 0, .b 1 0 1 8 2, .b 1 0 1 8 4, .b 1 0 1 8 8, .b 1 0 2 0 4, .b 1 0 2 0 8, .b 1 0 2 0 9,
  .b 1 0 2 2 4, .b 1 0 2 2 8, .b 1 0 2 2 9, .b 1 0 2 4 0, .b 1 0 2 4 2, .b 1 0 2 4 4, .b 1 0 2 4 8, .b 1 0 2 4 9,
  .b 1 0 2 8 0, .b 1 0 2 8 2, .b 1 0 2 8 4, .b 1 0 2 8 8, .b 1 0 2 8 9, .b 1 0 2 9 0, .b 1 0 2 9 2, .b 1 0 2 9 4,
  .b 1 0 2 9 8, .b 1 0 2 9 9, .on 1 0, .on 1 1, .on 1 2, .onv 1 4, .a true 1 2 0 0, .a false 1 2 0 0,
  .a true 1 2 1 0, .a true 1 2 1 1, .a false 1 2 1 0, .a false 1 2 1 1, .a true 1 2 2 0, .a true 1 2 2 1, .a true 1 2 2 2, .a true 1 2 2 3,
  .a false 1 2 2 0, .a false 1 2 2 1, .a false 1 2 2 2, .a false 1 2 2 3, .op 1 2 0, .op 1 2 1, .op 1 2 2, .op 1 2 3,
  .op 1 2 4, .op 1 2 5, .op 1 2 7, .a false 1 4 1 1, .a true 1 4 2 1, .a true 1 4 2 3, .a false 1 4 2 3, .op 1 4 1,
  .op 1 4 3, .a true 1 6 1 1, .a false 1 6 1 1, .a true 1 6 2 1, .a true 1 6 2 3, .a false 1 6 2 1, .op 1 6 1, .op 1 6 3,
  .a true 1 7 2 3, .a false 1 7 2 3, .op 1 7 3, .b 2 0 0 1 2, .b 2 0 0 1 5, .b 2 0 0 2 1, .b 2 0 0 2 2, .b 2 0 0 2 5,
  .b 2 0 0 5 1, .b 2 0 0 5 2, .b 2 0 0 5 5, .b 2 0 1 1 1, .b 2 0 1 1 2, .b 2 0 1 1 5, .b 2 0 1 1 8, .b 2 0 1 2 1,
  .b 2 0 1 2 2, .b 2 0 1 2 5, .b 2 0 1 2 8, .b 2 0 1 5 1, .b 2 0 1 5 2, .b 2 0 1 5 5, .b 2 0 1 5 8, .b 2 0 1 8 1,
  .b 2 0 1 8 2, .b 2 0 1 8 5, .b 2 0 1 8 8, .b 2 0 2 1 5, .b 2 0 2 1 8, .b 2 0 2 1 9, .b 2 0 2 2 5, .b 2 0 2 2 8,
  .b 2 0 2 2 9, .b 2 0 2 5 1, .b 2 0 2 5 2, .b 2 0 2 5 5, .b 2 0 2 5 8, .b 2 0 2 5 9, .b 2 0 2 8 1, .b 2 0 2 8 2,
  .b 2 0 2 8 5, .b 2 0 2 8 8, .b 2 0 2 8 9, .b 2 0 2 9 1, .b 2 0 2 9 2, .b 2 0 2 9 5, .b 2 0 2 9 8, .b 2 0 2 9 9,
  .on 2 0, .on 2 1, .on 2 2, .onv 2 5, .a false 2 1 0 0, .a true 2 1 1 0, .a true 2 1 1 1, .a false 2 1 1 0,
  .a false 2 1 1 1, .a true 2 1 2 1, .a true 2 1 2 3, .a false 2 1 2 1, .a false 2 1 2 3, .op 2 1 1, .op 2 1 3, .op 2 1 5,
  .a true 2 5 1 1, .a true 2 5 2 3, .a false 2 5 2 1, .op 2 5 1, .op 2 5 3, .b 3 0 0 4 5, .b 3 0 0 5 4, .b 3 0 1 2 3,
  .b 3 0 1 2 8, .b 3 0 1 3 2, .b 3 0 1 3 3, .b 3 0 1 3 4, .b 3 0 1 3 5, .b 3 0 1 4 2, .b 3 0 1 4 3, .b 3 0 1 4 5,
  .b 3 0 1 4 8, .b 3 0 1 5 2, .b 3 0 1 5 3, .b 3 0 1 5 4, .b 3 0 1 8 2, .b 3 0 2 2 3, .b 3 0 2 2 9, .b 3 0 2 3 2,
  .b 3 0 2 3 3, .b 3 0 2 3 4, .b 3 0 2 3 5, .b 3 0 2 4 3, .b 3 0 2 4 5, .b 3 0 2 5 3, .b 3 0 2 5 4, .b 3 0 2 9 2,
  .b 3 0 2 9 9, .on 3 0, .on 3 1, .on 3 2, .onv 3 3, .a false 3 2 1 1, .a false 3 2 2 1, .op 3 2 1,
  .b 4 0 0 0 0, .b 4 0 0 0 1, .b 4 0 0 0 6, .b 4 0 0 1 0, .b 4 0 0 1 6, .b 4 0 0 6 0, .b 4 0 0 6 1, .b 4 0 0 6 6,
  .b 4 0 1 0 0, .b 4 0 1 0 1, .b 4 0 1 0 6, .b 4 0 1 0 8, .b 4 0 1 1 0, .b 4 0 1 1 1, .b 4 0 1 1 6, .b 4 0 1 1 8,
  .b 4 0 1 6 0, .b 4 0 1 6 1, .b 4 0 1 6 6, .b 4 0 1 6 8, .b 4 0 1 8 0, .b 4 0 1 8 1, .b 4 0 1 8 6, .b 4 0 1 8 8,
  .b 4 0 2 0 6, .b 4 0 2 0 8, .b 4 0 2 0 9, .b 4 0 2 1 6, .b 4 0 2 1 8, .b 4 0 2 1 9, .b 4 0 2 6 0, .b 4 0 2 6 1,
  .b 4 0 2 6 6, .b 4 0 2 6 8, .b 4 0 2 6 9, .b 4 0 2 8 0, .b 4 0 2 8 1, .b 4 0 2 8 6, .b 4 0 2 8 8, .b 4 0 2 8 9,
  .b 4 0 2 9 0, .b 4 0 2 9 1, .b 4 0 2 9 6, .b 4 0 2 9 8, .b 4 0 2 9 9, .on 4 0, .on 4 1, .on 4 2,
  .onv 4 6, .a true 4 3 0 0, .a false 4 3 0 0, .a true 4 3 1 0, .a true 4 3 1 1, .a false 4 3 1 0, .a false 4 3 1 1, .a true 4 3 2 0,
  .a true 4 3 2 1, .a true 4 3 2 2, .a true 4 3 2 3, .a false 4 3 2 0, .a false 4 3 2 1, .a false 4 3 2 2, .a false 4 3 2 3, .op 4 3 0,
  .op 4 3 1, .op 4 3 2, .op 4 3 3, .op 4 3 5, .a true 4 4 2 3, .a false 4 4 2 3, .op 4 4 3, .a true 4 5 0 0,
  .a false 4 5 0 0, .op 4 5 6, .a true 4 8 1 1, .a false 4 8 1 1, .a true 4 8 2 1, .a true 4 8 2 3, .a false 4 8 2 1, .a false 4 8 2 3,
  .op 4 8 1, .op 4 8 3, .b 5 0 0 3 3, .b 5 0 0 3 6, .b 5 0 0 6 3, .b 5 0 1 3 3, .b 5 0 1 3 6, .b 5 0 1 3 8,
  .b 5 0 1 6 3, .b 5 0 1 6 6, .b 5 0 1 6 8, .b 5 0 1 8 3, .b 5 0 1 8 6, .b 5 0 1 8 8, .b 5 0 2 3 6, .b 5 0 2 3 8,
  .b 5 0 2 3 9, .b 5 0 2 6 3, .b 5 0 2 6 8, .b 5 0 2 6 9, .b 5 0 2 8 3, .b 5 0 2 8 6, .b 5 0 2 8 8, .b 5 0 2 8 9,
  .b 5 0 2 9 3, .b 5 0 2 9 6, .b 5 0 2 9 8, .b 5 0 2 9 9, .on 5 0, .on 5 1, .on 5 2, .a true 5 1 0 0,
  .a false 5 1 0 0, .a true 5 1 1 0, .a true 5 1 1 1, .a false 5 1 1 0, .a false 5 1 1 1, .a true 5 1 2 0, .a true 5 1 2 1, .a true 5 1 2 2,
  .a true 5 1 2 3, .a false 5 1 2 0, .a false 5 1 2 1, .a false 5 1 2 2, .a false 5 1 2 3, .op 5 1 1, .op 5 1 2, .op 5 1 3,
  .op 5 1 4, .op 5 1 5, .a false 5 2 1 1, .a true 5 2 2 1, .a false 5 2 2 1, .op 5 2 1, .op 5 2 3, .a true 5 3 1 1,
  .a true 5 3 2 1, .a true 5 3 2 3, .op 5 3 1, .op 5 3 3, .b 6 0 0 0 1, .b 6 0 0 0 7, .b 6 0 0 1 0, .b 6 0 0 1 1,
  .b 6 0 0 1 7, .b 6 0 0 7 0, .b 6 0 0 7 1, .b 6 0 0 7 7, .b 6 0 1 0 0, .b 6 0 1 0 1, .b 6 0 1 0 7, .b 6 0 1 0 8,
  .b 6 0 1 1 0, .b 6 0 1 1 1, .b 6 0 1 1 7, .b 6 0 1 1 8, .b 6 0 1 7 0, .b 6 0 1 7 1, .b 6 0 1 7 7, .b 6 0 1 7 8,
  .b 6 0 1 8 0, .b 6 0 1 8 1, .b 6 0 1 8 7, .b 6 0 1 8 8, .b 6 0 2 0 7, .b 6 0 2 0 8, .b 6 0 2 0 9, .b 6 0 2 1 7,
  .b 6 0 2 1 8, .b 6 0 2 1 9, .b 6 0 2 7 0, .b 6 0 2 7 1, .b 6 0 2 7 7, .b 6 0 2 7 8, .b 6 0 2 7 9, .b 6 0 2 8 0,
  .b 6 0 2 8 1, .b 6 0 2 8 7, .b 6 0 2 8 8, .b 6 0 2 8 9, .b 6 0 2 9 0, .b 6 0 2 9 1, .b 6 0 2 9 7, .b 6 0 2 9 8,
  .b 6 0 2 9 9, .on 6 0, .on 6 1, .on 6 2, .onv 6 7, .a true 6 3 0 0, .a false 6 3 0 0, .a true 6 3 1 0,
  .a true 6 3 1 1, .a false 6 3 1 0, .a false 6 3 1 1, .a true 6 3 2 0, .a true 6 3 2 1, .a true 6 3 2 2, .a true 6 3 2 3, .a false 6 3 2 0,
  .a false 6 3 2 1, .a false 6 3 2 2, .a false 6 3 2 3, .op 6 3 0, .op 6 3 1, .op 6 3 2, .op 6 3 3, .op 6 3 4,
  .op 6 3 5, .a true 6 6 0 0, .a false 6 6 0 0, .op 6 6 6, .a true 6 7 0 0, .a false 6 7 0 0, .a true 6 7 1 0, .a true 6 7 1 1,
  .a false 6 7 1 0, .a false 6 7 1 1, .a true 6 7 2 0, .a true 6 7 2 1, .a true 6 7 2 2, .a true 6 7 2 3, .a false 6 7 2 0, .a false 6 7 2 1,
  .a false 6 7 2 2, .a false 6 7 2 3, .op 6 7 0, .op 6 7 1, .op 6 7 2, .op 6 7 3, .op 6 7 4, .op 6 7 5,
  .op 6 7 6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s0 : List (List ℕ × List ℕ) := [
  ([137,217,169,218],[24]), ([145,217,177,220],[43]), ([147,219,179,220],[49]), ([206,192,250,252],[53,54,55,62]), ([206,192,194,252],[53,54,55,63]),
  ([208,192,258,260],[53,54,55,76]), ([208,192,194,260],[53,54,55,77]), ([208,192,258,196],[53,54,55,78]), ([210,264,266,268],[53,54,55,93]), ([210,192,266,268],[53,54,55,94]),
  ([210,264,194,268],[53,54,55,95]), ([210,192,194,268],[53,54,55,96]), ([210,264,266,196],[53,54,55,97]), ([210,192,266,196],[53,54,55,98]), ([212,192,274,276],[53,54,55,110]),
  ([212,192,194,276],[53,54,55,111]), ([212,272,274,196],[53,54,55,112]), ([212,192,274,196],[53,54,55,113]), ([214,192,282,284],[53,54,55,122]), ([214,192,194,284],[53,54,55,123]),
  ([137,289,169,290],[148]), ([145,289,177,292],[163]), ([147,291,179,292],[169]), ([304,306,308],[54,53,55,173,188]), ([192,306,308],[54,53,55,173,189]),
  ([304,194,308],[54,53,55,173,190]), ([192,194,308],[54,53,55,173,191]), ([304,306,196],[54,53,55,173,192]), ([192,306,196],[54,53,55,173,193]), ([192,194,196],[54,53,55,173,194]),
  ([206,192,322,324],[53,55,173,199]), ([206,192,194,324],[53,55,173,200]), ([210,192,338,340],[53,55,173,206]), ([210,192,194,340],[53,55,173,207]), ([212,192,194,348],[53,55,173,210]),
  ([137,361,169,362],[234]), ([145,361,177,364],[249]), ([147,363,179,364],[255]), ([192,370,372],[53,54,55,259,269]), ([192,194,372],[53,54,55,259,270]),
  ([192,370,196],[53,54,55,259,271]), ([192,402,404],[173,54,55,259,275]), ([192,194,404],[173,54,55,259,276]), ([147,435,179,436],[304]), ([192,450,452],[54,55,308,173,259,311]),
  ([137,505,169,506],[335]), ([145,505,177,508],[350]), ([147,507,179,508],[356]), ([528,530,532],[55,53,54,360,375]), ([192,530,532],[55,53,54,360,376]),
  ([528,194,532],[55,53,54,360,377]), ([192,194,532],[55,53,54,360,378]), ([192,530,196],[55,53,54,360,379]), ([192,194,540],[308,53,54,360,382]), ([544,194,196],[173,53,54,360,385]),
  ([214,192,570,572],[53,54,360,392]), ([214,192,194,572],[53,54,360,393]), ([137,577,169,578],[405]), ([145,577,177,580],[414]), ([147,579,179,580],[419]),
  ([192,586,588],[53,308,360,437]), ([584,194,588],[53,308,360,438]), ([192,194,588],[53,308,360,439]), ([584,586,196],[53,308,360,440]), ([192,586,196],[53,308,360,441]),
  ([192,594,596],[54,308,360,445]), ([192,194,596],[54,308,360,446]), ([192,602,604],[55,308,360,450]), ([192,194,604],[55,308,360,451]), ([137,649,169,650],[475]),
  ([145,649,177,652],[490]), ([147,651,179,652],[496]), ([672,674,676],[55,53,54,500,515]), ([192,674,676],[55,53,54,500,516]), ([672,194,676],[55,53,54,500,517]),
  ([192,194,676],[55,53,54,500,518]), ([672,674,196],[55,53,54,500,519]), ([192,674,196],[55,53,54,500,520]), ([696,194,196],[259,53,54,500,523]), ([704,706,708],[360,53,54,500,538]),
  ([192,706,708],[360,53,54,500,539]), ([704,194,708],[360,53,54,500,540]), ([192,194,708],[360,53,54,500,541]), ([704,706,196],[360,53,54,500,542]), ([192,706,196],[360,53,54,500,543]),
  ([704,194,196],[360,53,54,500,544]), ([79,648,504,432,360,545,697,705],[453,456,459,521,524,216,278,317,319,384]), ([13,76,78,504,705],[317,318,525]), ([65,12,14,216,705],[0,3,524]), ([67,14,193,697],[256,50,1,4,216,521]),
  ([76,66,14,78,504,216,705],[632,525,633]), ([66,14,705,78,504,216],[635,314,316,319,524]), ([14,78,193,697,705],[357,50,634,636]), ([194,196,697,705],[574,599,256,305,357,497,631,637,457,458,525,522,314,316,319,277,383]), ([93,16,587,584,195],[421,358,330,398,425]),
  ([29,587,584,195],[421,358,328,330,400,427]), ([93,587,584,195],[358,322,639]), ([81,531,28,20,528,218],[9,13,363]), ([19,217,80,275,195],[358,51,14,15,326,16,104]), ([169,18,289,217,20,16,307,195],[171,51,144,545,177]),
  ([92,168,217,16,80,587,275,195],[421,306,51,428,282,400,426,22,23,104]), ([13,504,78,705],[319,632]), ([1,504,66,78,705],[312,314,525]), ([169,18,20,275,505,506],[323,331,590,102]), ([16,217,80,20,587,275,505,195],[358,643,648,645,330,334,102]),
  ([217,80,20,587,275,259,505,195],[498,358,171,51,643,648,649,461,11,135,68]), ([3,216,66,78,673],[3,5,502]), ([17,168,80,259,195],[498,171,51,461,11,135,68]), ([82,84,168,80,20,531,307,259,505,195],[652,358,171,68,366,143,326,334,177]), ([169,20,275,505,506],[327,648]),
  ([80,217,505,587,307,275,259,195],[171,51,650,18,19,139,20,179]), ([81,505,307,195],[358,171,51,9,13,17,141,332,177]), ([216,14,67,673],[1,7,501,4]), ([505,217,587,307,275,259,195],[656,655]), ([17,80,217,259,195],[51,12,652]),
  ([21,80,217,307,195],[171,51,18,19,139,20,179]), ([168,20,16,80,217,587,275,649,195,675],[643,498,358,51,645,330,102,22,23,474,506]), ([80,217,587,307,275,259,649,195,675],[498,51,643,659,660,661,545,471,504]), ([217,587,307,275,259,649,195,675],[171,51,662,9,13,17,141,21,177]), ([81,528,531,195],[358,51,17,328,642]),
  ([19,528,531,195],[664,358,51,14,15,326,365]), ([17,80,259,649,195],[498,463,652]), ([20,16,272,528,587,531,307,275,649,195],[665,664,498,421,358,171,101,329,330,400,365,428,142,614,177]), ([169,16,505,649,195,707],[498,358,327,331,590,471,527]), ([82,84,168,505,531,307,259,195],[656,171,653,68,139]),
  ([137,82,168,80,505,649,195,707],[498,358,334,474,529]), ([505,82,168,371,307,259,649,16,531,80,195,707],[257,51,669,670,15,19,228,262]), ([82,168,4,2,0,67,587,371,307,275,259,649,16,531,80,195,707],[171,51,671,318,361,99,667,19,139,68]), ([83,275,649,16,195],[498,358,51,14,18,329,473,102]), ([67,587,371,307,275,259,649,16,531,80,195,675,707],[673,663,498,358,51,1,4,7,672,467,614,471,668,504,527,318,19,330,361,365]),
  ([2,0,4,273,369,305,432,288,504,66],[99,174,317,131,277,260]), ([3,369,360,504,66,216],[315,5,212,260]), ([1,529,504,66,216],[312,314,2,362]), ([169,66,216,371,307,275,649,16,531,80,195,675,707],[673,498,358,306,257,171,51,467,614,471,668,504,527,19,139,225,140,226,280,330,178,263,365,103,676,677,675,6,8,215,260]), ([84,168,275,259,649,16,80,195,675],[673,498,358,171,104,68,506,326,330,139,474,102]),
  ([5,288,305,66,216],[6,8,175,129]), ([649,16,531,80,195,196,675,707],[173,360,498,358,306,257,171,51,497,552,562,573,585,609,663,673,674,678,671,679,15,19,142,228,176,177,261,146,232,292,474,680,676,529,330,101,363,675,677]), ([304,82,18,20,84,307,16,80,290],[176,178,143]), ([288,305,64,66,5],[128,129,175]), ([101,36,266,264,197],[259,553,258,52,27,32,242,85]),
  ([109,34,36,528,530,508],[593,336,344,367]), ([97,34,36,528,530,197],[593,359,52,25,342,367]), ([99,34,36,528,530,197],[593,359,52,26,343,367]), ([304,24,18,20,16,40,32,34,36],[176,568,180]), ([707,76,195,3,81,18,16,64,66],[498,468,358,328,526,527,525,472,456]),
  ([34,36,530,674,528,672,704,706],[617,628,499,359,624,685,686,687,534,476,484,507]), ([35,704,706],[628,499,359,52,624,30,31,339,479,534]), ([216,78,3,706,76,195,64,81,18,16,66],[525,691,628,499,359,52,624,498,468,51,17,5,651,362,503,664,593,617,690,35,36,37,371,511,336,344,484,530]), ([37,258,217,292,220],[173,50,550,35,36,37,38,152,74]), ([177,96,98,36,530,674,217,704,706],[50,594,618,691,628,499,359,52,624,28,546,508,368,484,344,534])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s1 : List (List ℕ × List ℕ) := [
  ([100,176,96,98,533,677,530,674,704,706],[691,628,499,359,624,512,372,476,484,344,530]), ([101,36,306,217,34,292,220],[50,569,27,156,42,181]), ([96,98,100,36,530,674,217,704,706],[50,594,618,694,695]), ([97,36,306,217,34,292,220],[50,569,25,155,40,181]), ([78,3,706,76,195,64,81,18,16,66],[498,468,358,328,171,141,51,17,525,624,628,52,172,359,499,691,692,21,504,364,177,66,693,696,698,697,26,343,483,530]),
  ([99,649,706],[497,629,499,359,52,625,26,31,343,483,488,531]), ([145,34,36,530,674,649,3,706,76,64,66],[700,497,618,629,499,359,52,625,487,489,615,535,512,685,42,362,5]), ([32,144,34,36,530,674,649,706],[700,497,594,618,629,499,359,625,508,368,482,484,485,344,535]), ([33,98,652,220,674,649],[497,618,25,27,476,477,512]), ([34,36,530,674,649,3,706,76,64,66],[497,629,52,499,700,703,701,702]),
  ([35,98,652,220,674,649],[497,618,30,32,479,480,512]), ([3,706,76,195,64,81,18,16,66],[360,498,468,358,328,171,141,51,17,699,456,497,472,625,629,504,364,177,102,66,52,172,359,499,569,559,700,703,705,704,35,37,152,693,185,5,485,615,100,531,107,344]), ([288,9,64,305,66],[131,132,175]), ([37,309,292,220,306,98,289],[35,37,152,153,185]), ([649,34,289,706,195,81,18,16],[498,468,358,328,171,141,51,17,497,472,700,629,504,364,177,52,172,499,618,569,703,708,702,487,489,615,161,512]),
  ([111,36,672,34,677,652,674],[476,484,507]), ([101,36,34,292,220,306,289],[170,569,27,156,161,181]), ([97,36,672,34,677,652,220,674],[25,482,507]), ([36,672,34,652,292,220,306,674,289],[170,618,710,711,712,511,26,483,507]), ([37,292,220,306,289],[170,569,36,708]),
  ([34,79,289,0,2,706,195,4,81,18,16],[51,17,171,141,145,177,170,629,52,172,714,499,498,468,504,709,713,459,501]), ([98,35,79,285,652,220,282,674,0,2,4],[479,32,30,705,119,459,114]), ([35,79,4,285,652,220,282,674,0,2],[716,31]), ([79,289,0,2,706,195,4,81,18,16],[500,170,51,17,498,468,171,145,115,563,629,499,52,504,715,717]), ([99,704,652,508,220,709,706],[691,26,343,483,530]),
  ([46,32,100,704,36,530,674,289,706],[170,625,629,52,359,499,719,691,594,618,172,508,530,160,566,344,372]), ([32,100,704,36,530,674,289,706],[170,625,629,52,359,499,719,691,594,618,172,720,482,484,695,534,566,344,368]), ([0,706,76,195,64,305,4,81,18,16,66],[706,498,468,358,328,171,141,51,17,174,707,170,145,625,629,504,364,177,52,172,359,499,618,594,714,718,525,691,711,719,721,25,150,695]), ([33,704,220,706],[624,628,359,499,719,25,336,476,534]), ([289,674,704,220,34,706,195,81,18,16],[723,628,172,358,328,171,141,51,17,145,364,177,714,711,721]),
  ([288,1,64,305,66],[125,126,175]), ([34,289,1,706,76,195,64,81,18,16,66],[170,629,52,51,17,498,468,171,145,504,709,453,525,724]), ([706,76,195,64,305,4,81,18,16,66],[498,468,51,17,171,722,725,170,145,629,504,499,52,726,31,691,705,525,453]), ([76,195,64,305,4,81,18,16,66],[498,468,358,328,171,727,527,689,145,707,725,174]), ([137,77,506,290,64,305,4,81,66],[145,332,707,725,316,174]),
  ([35,508,220,505,274],[360,357,559,30,31,32,339,340,108]), ([177,96,100,98,34,505,3,706,258,530,674,66],[357,629,499,359,172,52,594,618,625,337,591,345,531,368,484,485,693,511,456,651]), ([96,100,98,505,3,706,258,274,306,530,674,66],[360,357,629,52,359,730,499,172,559,569,618,731,512,108,185,476,484,349,152,508]), ([97,34,652,508,220,505,674],[357,618,25,35,482,347,508]), ([98,505,3,706,258,274,306,530,674,64,66],[357,629,52,359,499,730,733,172,569,618,625,732,27,37,156,696,181,5,349,591,535,710,489,502,456]),
  ([3,706,258,274,306,530,674,77,64,66],[316,357,625,629,52,359,499,730,734,26,343,483,348,531]), ([99,34,505,706],[357,629,499,359,52,625,26,343,483,348,531]), ([46,144,32,34,505,706,306,674],[736,357,629,52,359,499,733,172,569,618,625,508,531,37,152,345,185]), ([45,110,98,96,508,505,570],[500,357,600,344,345,390]), ([37,98,96,292,220,261,2,258,306,64,305,4,66],[37,152,714,73,707,725,64]),
  ([145,32,36,98,96,34,508,292,505,2,258,274,64,305,4,66],[360,173,357,550,559,349,591,108,156,161,69,707,725,64]), ([32,505,2,570,706,258,274,306,530,674,64,305,4,66],[173,357,550,629,52,172,359,499,730,733,736,739,594,740,737,368,484,738]), ([505,2,570,706,258,274,306,530,674,64,305,4,66],[357,629,618,52,359,499,730,733,736,741,27,476,337,512]), ([34,197,289,528,306,530],[52,172,714,359,593,685,686,687,711,371]), ([195,64,305,4,81,18,16,66],[360,51,171,358,498,17,141,328,468,728,729,504,364,177,102,66,527,386,735,742,314,319,174,361,99,707,593,561,52,359,743,30,31,32,339,371]),
  ([196,194],[623,630,638]), ([3,648,504,705,64,66],[316,456,525]), ([704,706,652,220,508,99],[624,719]), ([264,269,90,84,82,80,42,36,32,34],[85,83]), ([265,360,0,2,64,4,66],[79,217,218,80]),
  ([197,218,528,147,36,81,99,34],[17,359,687,353,642,328]), ([219,147,99],[51,46,745,52]), ([304,24,196,18,16,20],[572,176]), ([5,288,216,305],[680,7]), ([145,98,96,505,100,508,533,530],[349,591,372]),
  ([32,144,96,505,34,36,652,508,533,674,570,706,306,530],[736,737,368,484,738]), ([77,673,705,12,648,216,529,504],[314,316,361,524,6,8,7,459,502]), ([5,76,216,529],[6,8,7,362]), ([66,4,705,12,648,216,529,504],[677,361,315,746]), ([673,705,504,12,648,216,529],[756,757,758,458,657]),
  ([67,529,216,4,12],[1,4,361]), ([529,216,4,76,12,504],[760,677,361,315,5,362]), ([530,220,98,35,192,528],[32,30,597,594,371,359,339]), ([137,92,82,650,80,707,649],[614,474,529]), ([370,176,106,100,96,98,192],[583,267]),
  ([179,27,371,364,31,652,35,649],[237,481,227,228,229,468,471,264]), ([364,652,220,98,35,136,20,18,16,649],[500,705,504,480,479,32,30,497,235,764,262,765,268,121,584,563,257,498,227,228,468,470,471,116]), ([652,220,98,35,136,20,18,16,649],[497,705,766,258,745,629,597,681,358,364,328]), ([196,136,20,18,16,649],[497,745,629,622,597,681,358,364,328]), ([35,652,649,220,136,20,18,16],[767,31]),
  ([195,81,707,136,18,16],[358,498,328,468,527]), ([81,144,46,36,32,707,99,34,508,136,20,18,16,192],[343,770,627,596,533,368,353,364,328]), ([194,99,136,20,18,16,649],[497,768,359,52,499,769,700,26,36,483,488,771,343,258,241,627,584,620,533,265,508,251,493,262,504,469,470,471,228,506]), ([530,144,44,36,32,34,192],[594,368]), ([31,92,82,650,80,707,649],[470,471,529]),
  ([99,136,20,18,16,649],[768,52,499,769,359,497,700,26,36,343,483,488,771,772,358,498,773,364,329,330,774,504,618,508]), ([674,46,32,144,36,34,192],[618,508]), ([282,46,32,144,36,34,192],[500,563,117]), ([65,529,288,504],[124,127,315,317,361]), ([77,576,504,585],[314,319,395,423]),
  ([65,0,305,288,504],[127,315,130,174]), ([0,305,288,576,504,585],[779,780,424,394,396,423]), ([305,288,585,576,504],[781,312,313,725]), ([45,589,586,176,96,197],[422,359,344,409,434]), ([168,176,96,86,92,82,80,144,98,34,197,192],[422,307,442,428,610,605,783,443,296,406,444]),
  ([586,38,176,96,32,144,197,192],[605,783,430]), ([306,40,32,144,36,34,192],[569,181]), ([507,110,176,96,147,709,98,508],[354,592,537]), ([651,44,97,36,32,144,34,652,192],[498,492,596,370]), ([674,100,677,96,36,32,144,98,34,652,649],[508,484,485,512]),
  ([31,88,84,80,650,307,649],[469,471,179]), ([587,584,86,195,80],[641,427]), ([47,674,100,96,98,652,649],[497,618,484,485,512]), ([584,589,86,195,80,108,102,96],[791,433]), ([529,585,216,576,504,288],[779,778,757,424,761,396]),
  ([530,528,108,100,96,98,192],[594,371]), ([93,506,578,587,136,16],[330,398,426]), ([304,104,96,306,100,98],[184,568]), ([529,305,193,195,81,16],[170,50,753,357,51,13,778,744,318,760]), ([528,100,530,96,98,108],[371,593]),
  ([586,32,580,436,589,584,108,96],[433,296,409,429]), ([219,44,146,32,179,220,533,528],[34,39,369]), ([65,504,288,305],[124,780]), ([505,145,176,110,98,96,136,16,18,30,709,508,179,81],[351,349,328,535,527]), ([250,252,192],[308,548]),
  ([252,192,194],[308,549]), ([260,258,192],[173,550]), ([260,192,194],[173,551]), ([196,192,258],[173,552]), ([268,264,266],[259,553]),
  ([266,268,192],[259,554]), ([268,264,194],[259,555]), ([268,192,194],[259,556]), ([266,264,196],[259,557]), ([266,196,192],[259,558]),
  ([276,274,192],[360,559]), ([276,192,194],[360,560]), ([196,192,274],[360,562]), ([284,282,192],[500,563]), ([284,192,194],[500,564]),
  ([322,324,192],[308,575]), ([324,192,194],[308,576]), ([338,340,192],[259,577]), ([340,192,194],[259,578]), ([348,192,194],[360,579]),
  ([572,570,192],[500,600]), ([572,192,194],[500,601]), ([3,673,216,66,648],[456,651]), ([1,305,288,216,66],[0,725]), ([101,66,145,46,648,269,677,309,34,197,146,32],[258,172,52,37,156,242,161,42,247,509,182,87,753,827,828,749,501,457]),
  ([19,259,531,505,20,195,307],[656,358,51,14,15,327,653]), ([195,17,80,307,304],[51,171,10,11,135,178]), ([15,648,673,265,360,216],[458,457,459,827,502,2,8,749]), ([5,66,265,360,64],[214,215,80]), ([216,265,360,673,64,14,648],[657,827,833,749,453,2,502]),
  ([43,364,136,18,179,176,192,98,96,83,16],[242,243,245,764,223,227,262]), ([1,705,504,648],[313,453,647]), ([258,104,176,192,100,98,96],[74,806]), ([17,195,259,217],[498,460,659]), ([402,104,106,176,192,100,98],[586,274]),
  ([259,588,584,217],[606,50,605,640,421,171,51,838,425,397,791,17,13,141,21,66]), ([258,104,176,217,100,98],[50,806,808,837,52,172,25,30,35,155,40,70]), ([81,16,290,218,259,217],[17,13,141,21,66]), ([706,46,44,34,32,144,192],[531,625]), ([67,705,648,504],[836,455,458,318,524])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s2 : List (List ℕ × List ℕ) := [
  ([82,80,92,88,84,16,195,707,675,531,650,506,218,307,217],[660,178,366,16,545,644,364,504,331,470,790,802,528,836,844,707,683,746,174]), ([97,219,217],[51,745,359,52,50,596,45,40,25,30,35,342,370]), ([37,219,217],[846,51,745,172,52,50,571,37,152,39,38,36,187]), ([64,265,360,504,648,705],[844,836,746,833,749]), ([65,504,648,705],[836,315,317,457,524]),
  ([266,264,34,32,144,36,96,269,197],[258,684,86,241,243,89]), ([179,363,34,32,144,36,364,373],[582,245,266]), ([107,363,32,144,36,436,364,341],[243,300,253,204]), ([101,32,144,36,341,219],[51,745,258,172,52,242,47,156,204]), ([362,267,264,650,83],[465,461,223,227,81]),
  ([99,34,32,144,36,373,219],[51,745,258,52,241,46,266]), ([264,98,34,100,32,144,36,96,341,269,373,197,650,83],[307,258,850,854,851,852,91]), ([34,32,144,217,504,705,137,650,83],[22,50,51,823,847,853,846,745,307,258,52,812,584,473,849,855,856,848,231,851,852,268,48,244,266]), ([32,144,217,504,705,137,650,83],[22,847,846,51,745,359,52,50,823,596,853,857,31,339,34,33,374]), ([33,219,217],[846,51,745,172,52,50,571,26,27,29,149,28,187]),
  ([217,504,705,137,650,83],[473,849,50,22,51,745,812,52,258,846,847,859,858,41,42,546,44,92,235,243,248,848,87,85,253,854]), ([264,34,36,100,98,194,178,32,96,650,83],[745,258,811,91,243,87,85,253,854]), ([361,176,100,98,194,178,145,96],[745,258,256,248,584,268]), ([264,100,98,194,178,32,96,650,83],[745,258,811,91,235,238,861]), ([100,98,194,178,32,145,96,504,648,705,650,83],[745,258,849,863,848,581,862]),
  ([101,219,32,145,504,648,705],[51,745,258,52,849,32,37,242,247,47,848,811,87]), ([219,178,32,145,96,504,648,705,650,83],[849,51,745,52,258,865,864,31,36,241,246,46,848,811,87]), ([194,364,264,99,32,650,83],[241,745,811,52,31,36,87,85,251,854]), ([364,264,99,32,650,83],[241,867,257,854,813,809,52,31,36,85]), ([264,99,83,32,650],[868,258,745,813,257,854]),
  ([99,32,145,504,705,137,650,83],[473,849,869,848,246,231,258,257,745]), ([361,178,32,145,96,504,705,137,650,83],[870,473,231,257,745,864,258,247]), ([194,364,264,178,98,32,145,96,504,648,705,650,83],[745,811,864,52,32,37,242,684,87,854,252]), ([101,266,264],[813,52,37,684]), ([364,264,83,178,98,32,145,96,504,648,705,650],[872,257,854,809,873,91,235,238,243,85]),
  ([264,178,83,650,98,32,145,96,504,648,705],[874,258,745,813,257,854]), ([178,32,145,96,504,705,137,650,83],[870,473,849,871,848,875]), ([266,264,98,32,96],[813,809,873,258,89,235,238,243,85]), ([264,179,98,32,96,650,83],[877,854,257,745,811,258,237,240,582,245,87]), ([361,363,179,145],[250,257,258,745]),
  ([32,145,96,504,705,137,650,83],[473,849,870,876,878,848,231,879]), ([672,20,110,100,98,194,96,30,18,16],[619,503,511]), ([529,673,216,504,648,705],[844,849,746,836,759,319,646,757,459,501]), ([20,110,108,100,98,194,96,216,504,648,705,30,18,16,28],[881,882,799,363]), ([528,178,108,100,98,194,96],[595,373]),
  ([194,33,96,216,504,648,705,30,18,16,28,83],[745,52,359,499,26,27,336,476,883,18,29,884,882,513,619]), ([672,110,98,100,20,96,30,18,16],[503,617,511]), ([33,96,504,705,137,650,28,83],[860,473,849,469,465,461,885,51,257,18,231,848,854,813,873,52,359,499,26,336,476,886,882,799,363]), ([264,100,98,32,96,650,83],[877,878,854,863,257]), ([178,528,363,361,100,98,144,32,96],[257,745,422,359,258,256,584,607,884,344,406,432,253,254,268]),
  ([179,373,363,144,32],[257,745,258,237,240,851]), ([36,46,34,363,361,100,98,144,32,96],[256,257,584,890,745,307,258,823,620,852,510,268,254]), ([100,98,32,96,504,705,137,650,83],[880,860,473,849,888,848,256,231,257,571,584,620,745,172,258,499,890,889,882,513,479,484,891,152,239,187]), ([363,101,144,32,504,648,705],[849,257,745,52,172,258,32,37,156,242,252,183,88,571,811,256,848]), ([98,32,96,504,705,137,650,83],[880,473,849,892,893,231,848,877,854]),
  ([96,504,705,137,650,28,83],[473,849,887,880,894,869,848,256,231,257,745,812,52,258,31,36,241,251,88]), ([528,197,20,97,18,16,28],[52,35,30,686,363]), ([362,504,705,137,650,28,83],[895,860,473,849,469,465,461,223,231,848,854,813,52,499,30,35,896,882,503,617,712]), ([672,194,97,650,83],[745,499,482,52,35,30,25,469,465,461,619,509,507,45,503,18]), ([504,705,137,650,28,83],[473,465,461,860,895,897,257,745,52,359,25,30,35,342,898,882,595,896,369,18,45]),
  ([97,507,505],[358,745,499,359,52,357,620,347,25,30,35,352,482,510]), ([46,146,32,34,36,507,505,648],[900,358,745,359,52,357,819,620,571,812,596,118,509,348,351,349,591,374,42,829,458,657]), ([145,47,507,505],[358,745,499,484,483,900,359,357,627,351,349,591,537]), ([146,32,34,36,507,505,648],[900,358,745,499,359,357,627,596,901,483,484,902,370,344,345,346,537]), ([265,673,648,360,216],[832,657,834,827,0,6,501]),
  ([144,216,360,362,42,46,32,34,36,677,269,648,650,83],[223,469,465,461,508,86,503,854,904]), ([264,362,42,32,34,36,269,650,83],[854,85]), ([32,34,36,505,137,650,83],[333,900,358,745,499,359,258,52,357,620,627,812,596,473,469,465,461,903,353,354,592,355,787,374,484,242,252,47,223,231,22,906,904,507,503]), ([33,507,505],[900,358,745,359,52,357,596,338,26,27,337,336,374]), ([35,507,505],[900,358,745,359,52,357,596,31,32,339,341,340,374]),
  ([178,265,37,507,505,648],[358,745,52,36,172,152,37,909,908,900,499,359,258,357,826,620,571,187,591,345,38,239,355,389,904,484,513]), ([650,28,707,83],[461,465,469,527,526,473,899,357,333,358,745,826,52,258,359,499,900,908,909,907,37,36,888,910,592,240,39,346,351,223,231,22,389,904,484,886]), ([179,507,505,32,34,651],[498,357,826,745,499,359,616,346,351,486,389]), ([505,137,32,34,37,651,83],[498,745,52,36,35,258,238,172,152,37,499,359,357,333,812,571,826,912,187,91,591,345,355,910,389,485]), ([269,648,178,705,504,98,96,100,37,364],[849,238,92,91,239,848]),
  ([648,178,705,504,37,194],[745,52,36,35,37,258,849,914,812,811,256,848]), ([264,16,18,26,20,32,98,96],[81,877]), ([648,265,360,705,504],[849,848]), ([528,108,16,18,20,98,96,100,28],[799,363]), ([13,576,585,504],[779,317,396,424]),
  ([529,216,12,76,504],[757,761]), ([528,108,37,194,28,83],[745,52,36,35,37,258,884,799,240,39,223,219,10,363]), ([217,137,37,83],[22,847]), ([585,576,529,216,504],[779,919,920]), ([179,44,704,32,34,651],[498,626,745,499,616,486,532]),
  ([111,44,704,32,34,651],[498,626,745,499,484,494,532]), ([584,16,578,38,44,32,194,28,92,80],[606,429,427,425,397]), ([192,576,585,178,504,37,194],[745,52,36,35,258,238,172,152,37,812,571,92,186,153,782]), ([304,178,37,194],[745,52,36,35,172,152,37,570,186]), ([576,585,178,504,37,194],[928,927,782,170]),
  ([577,146,109,44,32,194],[745,422,406,420,413,607,432]), ([217,370,106,37,220],[36,35,37,50,38,764]), ([577,178,45,37,194],[745,359,344,52,36,35,37,422,420,410,596,374]), ([178,45,504,37,194],[745,359,344,52,35,307,293,932,929,606,435]), ([505,178,33,37,194],[745,359,336,52,36,35,37,357,337,596,374]),
  ([192,178,33,37,194],[934,745,499,476,359,336,52,36,35,37,596,627,374,536,477,915]), ([33,37,651],[498,745,52,35,307,293,499,359,478,336,934,935,420,929,606,435]), ([192,178,35,98,96,106,100,194],[745,499,479,359,339,258,52,596,812,620,374,91,513,33,236,480,904]), ([672,35,96,178,194],[745,499,479,52,32,31,619,513]), ([35,98,178,194,96,106,100],[937,50,256,497,938,904,811,91]),
  ([35,96,178,194],[745,258,52,31,32,235,939]), ([264,106,100,98,96,178,194],[811,91]), ([672,100,98,96,178,32,36,651],[498,940,745,499,619,513,484,494,509]), ([216,648,106,100,98,96,178,32,36,651,83],[498,941,942,940,745,499,359,258,904,256,812,627,584,92,581,244,88,265,494,254,223,227,219,231,262,321,354,355,884,536,882]), ([361,177,373,269,217,34,32,36,364,220,83],[546,244,88,265,254,48,223,227,219,231,10,262]),
  ([147,177,217,648,265,98,96,178,32,36,651,28,83],[498,745,52,258,940,50,812,584,944,546,627,596,499,359,494,48,10,14,18,22,364,368,344,345,536,917]), ([648,106,100,98,96,178,32,36,651,28,83],[498,941,940,745,422,359,307,172,52,943,50,812,571,607,805,816,92,546,945,59,183,106,296,297,406,407,158,345,435,186,782]), ([106,100,98,96,178,32,36,651,28,83],[498,940,745,499,946,497,812,620,92,495,615,485,510]), ([145,677,649,100,98,96,178,652],[489,615,514]), ([649,42,100,98,96,178,32,36,651],[498,940,745,499,497,812,620,948,88,494,495,514]),
  ([176,18,26,20,110,147,648,673,100,98,96,178,32,194,83],[745,359,514,620,50,256,357,904,916,321,354,787,884,626,882]), ([193,18,26,20,110,147,648,673,100,98,96,178,32,194,83],[745,359,50,256,357,904,916,321,354,884,882,626,536]), ([507,216,709,177,110,147,648,673,100,98,96,178,194],[745,359,354,355,884,536,882]), ([216,110,147,648,107,673,100,98,96,178,32,36,194,83],[745,258,253,223,227,219,951,584,627,950,243,940,952,321,916,904,248,231,265,262]), ([147,100,98,96,178,32,36,651,28,83],[498,745,258,947,243,949,942,499,52,494,253,223,227,219,950,953,945,48,916,10]),
  ([217,110,146,42,100,98,96,178,32,36,194],[940,745,52,50,812,620,88,514,546]), ([264,146,42,34,32,36,194],[811,87]), ([361,146,107,34,32,36,194],[745,258,243,256,248,812,88]), ([100,98,96,178,32,36,651,28,83],[498,940,745,359,258,52,942,947,243,949,954,956,957,904,50,955,596,812,88,546,374,349,344,917,925]), ([217,146,101,34,32,36,194],[745,258,242,52,50,42,812,88]),
  ([708,360,265,194],[627,626,357,497,917]), ([528,109,16,18,20,34,36,508,28],[685,363]), ([108,360,145,265,147,98,96,178,651],[498,960,745,499,494,359,536,537,495,591,917]), ([145,265,146,99,34,32,194],[745,499,483,359,343,258,348,488,246,917,960,532]), ([144,97,32,36,651],[498,745,499,492,482,359,342,52,30,370,533,510,788,595,626,619,50,357,497,882]),
  ([672,146,46,34,32,36,194],[619,509]), ([528,146,44,34,32,36,194],[595,369]), ([97,32,36,651],[498,745,499,359,52,30,342,482,492,964,40,347,487,965,966,882,626,532]), ([264,45,34,146,179,96,32,36,194,83],[745,359,346,325,321,343,258,956,245,223,227,916]), ([217,45,46,34,146,179,96,32,36,194,28,83],[745,359,346,325,321,344,343,52,50,959,596,620,510,546,44,372,18,22,364]),
  ([649,179,32,36,651],[498,745,499,486,481,616,497,491,620,510]), ([217,145,136,18,16,505,34,146,179,96,32,36,194,28,83],[745,359,348,357,596,52,959,44,754,18,364]), ([505,178,33,194],[745,499,476,52,27,26,25,359,357,337,620,514]), ([704,110,108,98,178,96,194],[626,536]), ([672,110,100,98,178,96,194],[619,513]),
  ([217,178,33,194],[745,499,476,52,27,26,25,50,28,620,514]), ([33,507],[358,745,499,359,52,25,26,27,336,476,908,338,884,973,974,975,882,497,477,620,514]), ([577,147,177,144,589,32,580,29,92,80],[410,407,418,430,400,402,428]), ([146,46,144,192,504,34,178,507],[358,620,627,976,510,533,933]), ([264,217,144,100,110,98,178,96,507,83],[358,745,52,50,620,514,38,823,976,307,258,941,243,852,955,223,227,219,48,916,10]),
  ([217,144,100,648,110,98,504,178,96,507,83],[358,940,976,745,359,258,52,50,596,812,627,584,620,514,38,944,979,917,536,344,354,370]), ([109,216,144,504,34,178,507],[976,358,745,422,359,344,406,354,432,930,606,929,923,966]), ([144,100,648,110,98,504,178,96,507,83],[358,974,940,980,981,973,884,882]), ([705,216,673,100,648,98,504,178,96,507],[358,940,976,745,359,915,882,884,344,354,966]), ([584,109,507],[358,745,359,354,422,406,344,976,606,431]),
  ([216,145,100,648,110,98,504,178,96,507],[358,974,940,976,745,422,359,983,626,536,344,354,413,984,929,923,966]), ([100,648,110,98,504,178,96,507,83],[358,745,52,982,985,50,546,620,514]), ([217,101,34,507,83],[358,745,258,242,52,37,976,50,959,42,584,252,47,265,223,227,219,10,22,262]), ([192,705,144,101,648,98,504,34,96,507,83],[976,893,219,227,223,358,745,258,242,52,37,584,823,265,853,10,916,262,917,231]), ([144,648,110,98,504,178,96,507,83],[358,940,986,987,745,258,242,52,37,976,981,973,893,223,227,219,988,256,917,956,916,47,10]),
  ([219,576,145,216,101,648,110,98,504,178,96,507],[358,745,52,37,940,976,359,865,47,626,536,344,984,966,923]), ([109,576,216,36,504,34,507],[976,358,745,359,344,354,984,966,923]), ([576,648,110,98,504,178,96,507,83],[986,358,745,258,989,247,940,987,242,52,37,976,990,10,14,18,991,973,917,956,916,252,227]), ([111,28,83,38,652,541,44,144,192],[476,479,484,380,843,494,911]), ([505,506,82,84,137,531,80],[590,334,366])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s3 : List (List ℕ × List ℕ) := [
  ([672,675,650,20,18,16,82,84,80],[503,505,470]), ([649,283,650,137,82,84,80],[614,474,116]), ([674,46,672,34,36,192,32],[618,507]), ([507,145,147,217],[50,358,745,596,52,359,40,41,42,546,592,354,374]), ([37,364,220,370,217],[238,931]),
  ([529,288,585,576,504],[919,779,778,424,394,423,313,125,362]), ([266,42,144,36,34,32,192],[810,86]), ([147,82,84,197,217,80,99,21],[50,52,26,31,36,41,258,241,1001,251,751,225,20,84]), ([219,144,36,34,32,192,99],[51,855,584]), ([17,360,265,84,82,259,675,195,80,216],[498,462,666,505,904]),
  ([28,30,18,648,16,360,265,84,82,506,531,707,80],[527,526,994,917]), ([196,80,192,21,216],[745,629,573,814,622,597,808,609,51,171,257,306,358,421,498,18,19,139,225,279,68,178,83,791,226,140,1004,681,904,505,466,470,1005,331,402,782]), ([1,529,504,216],[313,677]), ([67,4,529,504,216],[760,318]), ([64,265,360,66,529,504,216],[1007,833,749,316,5,362]),
  ([65,529,504,216],[1007,315,317,6,361]), ([99,36,363,269,364,220,264],[26,31,241,251,87]), ([97,32,34,36,306,292,289],[170,155,160,786]), ([35,363],[257,745,258,52,237,30,940]), ([33,96,100,98,306,289],[170,573,172,569,149,150,185]),
  ([145,96,100,98,306,289],[170,573,172,569,162,566,185]), ([96,34,98,306,289],[170,573,172,52,714,711,569,1014,1015,786,157,158,185]), ([34,98,306,289],[170,573,172,52,714,1016,25,1012]), ([178,21,177,98,306,289],[1017,1013,225,224,223,170,573,172,158,499,480,258,236,359,340,52,33,32,30,1015,1014,479,339,714,422,307,940,51,171,306,358,498,17,139,140,279,202,195,84,822,203,820,196,877,301,407,904,917,513,691,617,506,462,466,470,526,330,366,428,762,605,433,923]), ([64,529,360,265,216,504],[1009,7,760,318]),
  ([529,265,360,504,216],[1010,1019]), ([195,80,506,650,21,648,360,504,216,32,110,108,96,100,35,98,289],[1013,225,224,223,170,171,140,84,877,904,917,691,1020,799,365,665,322,330,526,470,506,618,511]), ([265,677,80,506,650,84,82,648,360,504,216,110,108,96,100,35,98],[904,917,1020,511,691,799,505,365,462,466,470,330,526]), ([21,177,98,306,289],[1017,170,573,499,480,258,236,359,340,52,33,32,30,1014,1013,479,339,223,224,225,1018,481,341,34,17,1021,620,1022,877,83]), ([528,92,84,80,82,108,96,100,98],[799,365]),
  ([704,92,94,80,82,35],[691,528]), ([84,80,677,82,506,650,264,20,648,504,216,32,110,108,96,100,35,98],[877,1013,83,229,221,916,462,322,1024,1025,882,511,505]), ([85,218,264,20,32,362,96,98],[11,15,228,916]), ([194,82,218,506,650,264,20,648,504,216,32,110,108,96,100,35,98,192],[1013,1027,620,1026,13,9,468,328,883,691,526]), ([81,195,218,506,650,20,648,504,216,32,110,108,96,100,98,36,289],[171,13,9,468,328,145,886,918,770,364,504,882,721]),
  ([179,264,177,98,306,289],[170,573,52,1017,32,30,1014,877,1023,499,480,359,340,33,1013,479,339,172,714,481,341,34,878,1027,1028,171,1029,1026,83,618,229,221,916,462,136,506]), ([264,177,98,306,289],[1023,1017,170,573,499,480,359,340,52,33,32,30,1014,1013,479,339,172,714,877,1030,940,51,171,358,498,1029,1027,888,1026,83,618,229,221,916,462,136,506]), ([17,82,80,506,218,528,108,96,100,98],[11,322,1024]), ([82,18,80,506,218,650,528,704,672,20,110,108,96,100,35,98],[1032,886,918,470,330,1025]), ([178,528,704,672,20,648,504,216,32,110,108,96,100,35,98,36,289],[799,691,940,942,51,358,1029,665,1033,329,911]),
  ([83,506,650,707],[329,911]), ([80,82,98,506,218,650,528,704,672,20,110,108,96,100,35],[1033,15,326,1024]), ([177,98,306,289],[170,573,52,1017,32,30,1014,499,479,359,339,172,714,258,33,340,236,480,1023,1031,904,917,1020,691,799,1034,481,341,34,1035,1036,328,642]), ([81,707,704,650,506],[468,464,460,328,526]), ([137,361,80,82,371,362],[580,232,233,264]),
  ([530,176,108,96,100,98,192],[594,372]), ([674,176,110,96,100,98,192],[618,512]), ([168,84,707,704,650,506,82,675,531,371,362],[1038,264,506,366,221,462,470,330,526]), ([291,38,105,144,32,36,292,192],[157,171,167,821,197]), ([95,16,136,20,650,675],[466,470,504]),
  ([169,704,650,506,82,290,675,531,35,289],[691,1038,140,565,136,1044,1025,326,330,364]), ([85,290,371,362,289],[134,138,220,228,146,262]), ([704,168,650,506,82,84,675,531,371,35],[1013,691,1042]), ([20,16,18,136,168,650,82,84,675],[504,1044,468,506]), ([21,168,82,84,290,371,362],[225,137,264]),
  ([17,168,650,82,84,675],[460,462,506]), ([136,20,168,650,506,82,84,675],[1050,1048,1044,324,506]), ([168,650,506,82,290,675,531,371,32,96,35,98,289],[1013,1046,1047,1049,1050,1051,145,1039,994,264,506,229,221,474,916,917]), ([18,16,136,20,705,169,506,82,84,531,371,32,35,98,197],[1013,52,30,499,364,769,262,328,331,229,230,917,877,83]), ([650,506,82,290,675,531,371,32,35,98,197,289],[1013,1046,52,30,1052,1045,140,565,136,1053,221,324,467,327,222,917,877,83]),
  ([651,96,35,652],[498,481,940]), ([507,96,35,508],[358,341,940]), ([98,306,289],[170,573,172,52,714,499,359,307,258,569,1017,32,30,235,339,479,1014,1015,1037,185,764,297,1040,1041,1043,1055,1056,1054,1035,625,535]), ([706,265,99,652,508,364,220,192],[483,343,31,26,625,736,531,700,747,246,917]), ([650,83,99,36,652,508,364,220,192],[343,31,26,869,1058,1035,358,353,596,963,370]),
  ([651,42,34,32,99,36,652,192],[498,493,812,956,88,963]), ([169,147,675,704,528,707,290,306,289],[170,573,52,1057,31,172,714,751,750,359,353,687,258,499,26,241,1060,1059,140,565,136,1044,528,326,330,363]), ([20,16,136,168,80,506,362,675,531,704,528,707,82,650],[1051,1044,220,528,363,330]), ([16,136,168,80,506,362,675,531,704,672,528,707,265,648,360,82,650],[1062,224,365,505,326,330,470,1005]), ([17,168,218,675,82,650],[11,1050]),
  ([147,265,145,290,306,289],[170,573,172,52,714,499,1057,31,258,246,488,41,904,713,359,348,1020,687,917,1058,26,241,1060,1059,251,751,353,750,1061,1064,1063,146,365,505,326,330,470,1005]), ([168,265,145,290,306,289],[170,573,52,1057,31,172,714,41,359,348,258,246,1020,687,26,343,1065,966,665,664,358,257,51,499,488,904,713,917,1058,241,1060,1059,1064,1063,146,365,505,330,470,1005]), ([265,145,290,306,289],[170,573,359,1057,348,499,488,258,246,52,41,172,714,26,31,241,1060,1059,343,1058,1020,904,917,687,713,1065,966,358,664,665,1066,140,565,136,1044,363,528,330]), ([169,531,675,704,707,506,290,306,289],[170,573,499,172,52,714,1057,26,31,258,241,1060,1038,359,1059,140,565,136,1044,528,326,330,364]), ([94,16,136,168,531,675,80,704,707,506,290,82],[528,506,326,330,138,364]),
  ([16,136,168,531,675,704,707,506,290,82,650],[1038,1069,466,470,1044,526,138,330,366]), ([17,168,675,290,82,650],[134,1050]), ([531,675,704,707,506,290,306,289],[170,573,499,172,52,714,1057,26,31,258,241,1060,1038,359,1059,1068,1071,1070,146,506,366,466,470,330,526]), ([146,21,84,168,80,264,82,42,34,32,36,192],[956,87,257,810,225,84]), ([90,84,168,80,264,82,42,34,32,36,192],[84,748,810]),
  ([21,84,168,80,264,82,34,32,99,36,364,192],[241,1074,1073,225,251]), ([363,264,99,36,364,220,192],[257,1011,812]), ([266,264,42,34,32,36,192],[810,85]), ([19,218,168,675,80,82,650],[15,466,506]), ([27,80,267,362,264,82],[228,229,83]),
  ([19,80,267,362,264,82],[220,221,83]), ([17,704,707,506,82,650],[1038,462,322,528]), ([21,264,290,306,289],[170,573,52,258,359,499,172,714,1057,26,31,241,1060,1059,137,140,138,1075]), ([80,707,506,264,290,306,289],[1082,170,573,172,52,714,1057,26,31,258,241,1077,1076,359,499,1060,1059,1079,1080,81,462,322,136,529]), ([707,506,264,290,306,289],[170,573,499,172,52,714,1057,26,31,258,241,1060,1083,468,464,460,328,145,527]),
  ([81,506,145,290,306,289],[170,573,499,359,52,1057,1067,1084,747,1082,348,488,41,172,714,26,31,258,241,1060,468,464,460,328,145,364,504,687,713,882]), ([506,145,290,306,289],[1067,1082,170,573,172,52,714,1057,26,31,258,241,1077,1076,359,348,499,488,41,1060,1059,1084,747,1085,1079,1080,81,322,134,136,366,1050,687,713,882]), ([145,290,306,289],[170,573,258,1057,241,52,31,26,172,714,359,1067,1086,358,353,956]), ([507,144,42,34,32,99,36,508,192],[358,353,812,88]), ([17,290,306,289],[170,573,52,1057,31,172,714,499,483,26,1087,776,1003,258,359,241,1060,1059,136,1064]),
  ([168,80,84,362,275,371,16,705,265,506,675,290,82,650],[506,1049,104,1044,474,334,1039,917]), ([361,136,20,169,362,16,267],[222,230,82]), ([169,146,290,306,289],[170,573,258,1057,241,172,52,714,31,26,1087,88,812,257,359,343,106,815,1089,499,483,776,843,773,1088,1072,1084,1001,1060,140,565,654,1091,917,775,467]), ([146,290,306,289],[1089,170,573,52,1057,31,172,714,499,483,26,1087,776,359,343,843,773,258,241,1088,1072,1084,1060,1059,88,266,106,812,583,815,257,1046,1092,1049,1090,1051,145]), ([81,16,506,707,290,650,289],[468,464,328,145,527]),
  ([28,136,18,168,80,16,675,707,531,290,82,650],[527,364,470,138,506]), ([136,18,168,80,16,506,675,707,531,290,82,650],[1095,330,529,366,1044,138]), ([168,290,306,289],[170,573,499,172,52,714,1057,26,31,258,241,1060,483,359,343,1087,843,1088,1089,1094,1093,251,776,773,1072,1084,777,1001,1003,1059,1078,1096,146,996,84,994,917,233]), ([18,360,136,20,169,16,705,265,506,531,99],[775,364,917,331]), ([290,306,289],[170,573,499,172,52,714,1057,26,31,258,241,1060,483,359,343,1087,1001,773,843,776,1088,1084,1072,1089,1093,251,1097,140,565,1091,1098,467,327,917]),
  ([361,169,19,533,44,34,32,99,36,364],[246,222,370,251]), ([264,80,19,82,99,36,364,220,192],[241,31,26,1076,1077,1080]), ([19,506,533,99,36,652,508,364,220,192],[26,31,241,1060,1059,343,324,326,466,1101,1058,528,529,467,327,1100,917]), ([41,306,289],[170,1099,171,821,573,172,52,714,1057,31,711,26,1012,307,157,299,159,158,198]), ([94,675,704,80,531,362,672,707,136,18,506,16,82],[528,505,330,224,364]),
  ([80,218,267,362,264,18,16,269,82,42,34,32,36],[1079,81,19,225,748]), ([672,264,18,16,306,289],[1057,170,573,258,241,172,52,714,26,31,1099,171,956,751,359,499,1060,1059,812,1076,1077,1105,17,468,713,503]), ([264,506,16,306,289],[170,573,52,258,359,499,172,714,1057,1099,171,596,1102,31,26,1103,786,488,348,41,812,241,1060,1059,1076,1077,956,751,1105,750,1106,882,747,1038]), ([20,80,531,675,704,528,672,707,18,506,16,82,650],[363,503,330,470,528]), ([506,16,306,289],[1057,170,573,499,172,52,714,31,26,1103,786,488,359,348,258,246,41,1099,171,596,241,1060,1059,1102,1107,1058,963,904,1020,917,751,713,687,750,1108,19,365,505,330,470,1005]),
  ([265,17,506,648,504,360,82,650,99,652,508,364,220,192],[1058,917,1081]), ([704,17,506,82,650,99,652,508,220],[747,1081]), ([528,84,92,80,82,99,36,197],[52,31,687,365]), ([306,289],[170,573,52,172,258,359,422,499,714,1057,26,31,241,1012,711,1060,1059,1099,171,821,824,1103,786,41,246,348,162,566,164,488,198,209,412,991,1109,460,462,322,1110,956,751,11,1111,1112,882,713,505]), ([672,84,94,80,82,46,32,34,36,192],[997,505]),
  ([649,92,17,82,650,99],[462,460,700,463,529]), ([672,94,80,17,82,46,220,99,34,36,192],[26,1114,134,11,171,46,965]), ([217,17,82,650,46,220,99,34,36,192],[26,41,1003,776,1064,12]), ([505,94,80,17,82,506,99,34],[322,736,323,529]), ([85,528,17,220,44,99,34,36],[26,134,11,171,46,966]),
  ([17,82,650,652,506,220,508,99,34,36,192],[483,343,460,462,322,1111,1115,1116,1117,1118,882,1119,1112,365,597]), ([84,92,80,528,82,99,36,192],[1112,365,597]), ([196,85,289],[170,745,585,171,257,1046]), ([290,20,18,85,16,289],[1113,146,142,177]), ([21,290,84,80,82,289],[1113,140,139,179]),
  ([530,528,99,34,36,192],[597,687]), ([81,528,99,34,36,192],[1125,664,745,596,52,359,26,343,369,751,750]), ([20,649,16,18,82,506,650,80,531,528,99],[700,775,363,763,330]), ([361,707,136,192,195,531,16,18,21,364,506,46,32,80,34,99,36],[51,18,498,257,171,246,226,776,1096]), ([531,506,30,18,16,84,360,707,265,216,82,192,648,80,99,36],[1005,330,1121,366,1020,331]),
  ([530,360,265,197,216,192,32,34,99,36],[359,343,687,773,1020,348]), ([507,672,197,32,34,99,36],[499,483,359,358,353,965]), ([197,31,84,672,82,192,220,80,99,36],[31,26,258,499,241,483,1060,1114,470]), ([196,16,18,84,672,216,82,192,80],[745,622,1006,498,995]), ([16,18,506,84,360,265,216,82,192,648,220,80,99,36],[904,31,26,1133,258,359,499,1132,1058,1129,1130]),
  ([530,360,265,216,192,220,99,36],[31,26,597,1130]), ([648,93,197,84,360,265,216,82,192,220,80,99,36],[258,359,499,1058,26,241,31,1060,1135,904,1131,1132,1120,326,1129]), ([168,197,84,360,265,216,82,192,220,80,99,36],[258,359,499,1058,26,241,31,1060,483,1135,366,1136,488,1003,777,776,1088,996,116,1050,1078,330,470,527]), ([93,197,84,360,265,216,82,192,220,80,99,36],[1137,258,359,499,1058,26,241,31,1060,1136,488,463,467,614,471,1088,527,330]), ([197,84,360,265,216,82,192,220,80,99,36],[1135,31,26,258,359,499,241,1060,1058,1137,1138,1121,1020,348,1088,1120,327,331,994,1134,527,471]),
  ([84,360,265,216,82,192,220,80,99,36],[1135,1139,745,629,622,808,358,498,1004,681,904,1134,505,466]), ([504,648,18,16,650,506,20,675,707,531,360,265,216,82,80],[904,1020,917,1108]), ([196,85,531,360,265,216,82,192,80],[745,629,573,622,817,1006,51,171,358,498,11,15,142,681,177,904,503,470,1141,334,654,529]), ([195,18,648,360,265,216,82,192,220,80,99,36],[31,1135,1140,1142,359,26,258,241,499,1060,904,1131,1120,483,997,1058,51,257,19,228,1141,503,348,470,1001,82,334,590,529]), ([18,648,360,265,216,82,192,220,80,99,36],[31,1135,1140,1142,359,26,258,241,499,1060,904,1131,1120,483,997,1058,343,1143,816,965,251,224,228,1141,503,348,470,1001,105,82,654,334,529])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s4 : List (List ℕ × List ℕ) := [
  ([648,360,265,216,82,192,220,80,99,36],[1135,1140,1142,499,359,258,31,26,904,1131,1144,1102,15,596,51]), ([360,265,216,82,192,220,80,99,36],[31,26,1135,1140,1142,258,359,499,241,1060,1058,1145,488,1003,1088,19,11,15,775,1127,763,1020,334]), ([196,707,649,192,80],[745,622,597,808,681,666]), ([362,18,20,85,16,267,361],[228,232,82]), ([363,144,220,364,192,99],[36,31,26,241,257,251,812,88]),
  ([85,362,16,267,218,361],[19,15,1148]), ([137,82,80,362,267,84,361],[233,580,84]), ([82,80,362,267,20,16,18,84,361],[1151,82,1091,229,84]), ([83,362,267,20,16,18,361],[231,227,82]), ([370,42,144,32,34,36,192],[583,265]),
  ([705,257,305,288,504,648],[802,836,844,746,683,707,64]), ([109,508,18,136,81,20,16,147,144,32,34,36,192],[354,344,328,773,364]), ([179,507,651,32,34,704],[498,745,359,924,346]), ([111,677,651,144,32,34,36],[498,745,499,484,494,510]), ([217,177,137,147,220,81],[21,48]),
  ([66,64,305,673,288,648,216],[753,725,707,827,174]), ([64,305,216,673,288,648],[1160,458,657]), ([505,137,81,508,177,147],[332,355]), ([108,709,533,504,100,178,110,96,98,673,648,216],[536,373,882]), ([101,304,34,32,24,20,197,16,18],[172,52,37,156,688]),
  ([97,706,704,34,32],[628,499,359,624,342,482,530]), ([105,36,291,304,292,34,32],[171,570,167,157,182]), ([36,100,291,304,292,96,98,34,32],[171,570,1166,186,567,159,182]), ([101,36,291,289,197,34,32],[170,171,812,258,172,166,242,161,88]), ([145,96,98,100,291,289,292],[170,171,807,162,566,164,75]),
  ([97,36,291,289,197,32],[170,171,824,359,172,342,155,165,160,208]), ([146,42,44,99,36,533,194,34,32],[370,956,963]), ([265,145,506,650,99,36,192,197],[359,348,499,488,258,246,52,41,1059,917,1058,1146,1038]), ([704,81,506,650,99,709,197],[499,359,52,719,1038]), ([145,99,36,194,192,197,34,32],[359,52,499,258,241,1060,1059,596,343,1171,353,1120,1102,751,251,483,627,812,41,488,348,1172,1077,1105,1126,468,17,1173,882,503,997]),
  ([361,80,587,371,267,275,578,16,18,506,218,362,82],[1150,1039,1152,796,226,104]), ([21,217,80,147,82,99,197],[258,251,224,1002]), ([136,587,84,360,578,20,16,675,531,506,18,80,707,265,82,650,99],[796,1051,1044,1098,528]), ([137,84,360,217,283,675,371,531,506,218,362,80,707,265,82,650],[545,996,994,1042,917]), ([84,360,20,217,16,283,675,371,531,506,218,362,18,80,707,265,82,650,99],[1178,364,1051,1044,330,1098,528]),
  ([85,20,217,16,267,218,362,18],[23,228,82]), ([217,16,283,675,147,371,267,531,506,218,362,18,80,707,265,82,650,99,197],[1176,1180,1152,1179]), ([144,362,709,18,80,265,192,99,36,197,34,32],[52,258,359,499,1058,241,1060,1059,483,343,1003,1088,773,1001,1154,533,776,777,1120,1181,1146,1150,1152,225,226,264]), ([145,80,265,82,192,99,36,197],[258,52,41,246,1146]), ([197,362,361,144,18,82,650,220,652,80,265,192,508,99,36,34,32],[343,483,843,773,1003,258,1182,241,627,1088,1001,1154,1120,1150,1039,1152,1128]),
  ([362,361,144,18,82,650,220,652,80,265,192,508,99,36,34,32],[1003,1184,745,585,814,817,609,358,421,1175,1120]), ([363,144,220,192,99],[257,1149,745,258]), ([20,371,267,506,16,217,360,362,283,675,707,531,218,18,82,650,80,265,99],[1180,1179]), ([197,16,217,360,362,283,675,707,144,18,82,650,80,265,192,508,99,36,34,32],[343,773,1003,258,1182,241,627,1088,1001,1154,171,1187,138,20,1049]), ([144,18,82,650,220,652,80,265,192,508,99,36,34,32],[483,343,1003,773,843,776,777,1186,1185,1146,1117,1188,745,585,573,814,358,1187,660]),
  ([18,82,32,650,220,652,80,265,192,508,99,36,34],[1189,41,1183,1146,745,585,814,817,609,51,257,358,421,1175,1120]), ([145,19,82,650,220,80,265,192,99,36],[41,1183,1146,745,622,51,257,1078,222]), ([82,650,220,652,80,265,192,508,99,36,34,32],[483,1190,1191,1003,776,1186,1078,16,222,1146]), ([83,650,99,36,652,508,192,220],[1059,258,745,629,358,1035]), ([650,220,32,652,80,265,192,508,99,36,34],[1192,1193]),
  ([651,652,192,99,36,34,32],[498,1060,745,241,258]), ([216,360,18,196,650,80,265,192],[629,745,358,1035,1147,808,597,622,1142,1006,904,1004,995]), ([17,648,259,675,307,707,195,650,80],[358,1035,171,134,1071,1081,831,323,135,136,1155,67]), ([18,196,650,80,265,192,99],[745,629,573,622,808,1147,1197,358,1035,421,257,51,609,817,597,814,585,1175,1196,660,658,1180,1177,917,545,1042]), ([652,80,265,192,508,99,36,34,32],[483,1195,1194,52,745,629,622,817,1147,51,257,358,1035,1198,466,643,1078,15,1114,222,904]),
  ([80,265,32,192,508,99,36,34],[1199,499,745,629,622,817,1147,51,257,358,498,1035,1198,466,643,1078,15,505,222,904]), ([21,80,196,192],[573,745,1006,660]), ([18,80,196,192,99],[1201,745,498,629,573,622,808,1147,1197,358,1035,257,814,1198,1079,81]), ([80,196,192,99],[629,745,498,358,1035,257,51,808,817,597,622,814,573,1201,1202,1080,665,643,1078,830,1020,222]), ([196,192,99],[745,629,573,622,597,808,51,171,358,498,1203,664,656,13,17,9,141,468,842,770,1094,176,503,1010,472,1161]),
  ([672,20,16,18,30,46,36,32,34,192],[503,997]), ([704,506,81,192,99],[1204,52,26,31,36,499,1195,359,747,1038]), ([505,506,20,81,192,99],[1204,52,26,31,36,499,1195,460,464,483,359,348,332,736,771]), ([649,20,81,650,99],[460,464,775,472]), ([195,20,81,192,99],[1204,52,26,31,36,499,1195,1208,483,468,464,460,1205,1126,359,343,51,358,1206,1207,882,41,21,843,771]),
  ([20,81,192,99],[1204,52,36,31,1126,26,499,1195,460,464,468,483,359,343,258,241,1205,1208,1209,627,1174,531,1003,1088,771,1038,1207,21,882]), ([81,192,99],[1204,52,36,26,31,1210,137,17,171,1003,1174]), ([21,267,362,264,80,82],[224,225,83]), ([192,99],[1204,52,258,359,499,31,26,36,241,1195,1193,1211,1200,1076,1101,1077,1079,1212,81,1120,358,1088,1174]), ([672,84,94,82,46,32,34,36,80],[505,617,507]),
  ([266,264,32,34,42,36],[85,809]), ([19,218,82,46,650,80,672,32,34,36],[466,15,1214]), ([674,46,672,32,34,36],[617,507]), ([707,506,18,16,82,20,675,650,80,99,265,34,36],[1213,50,497,256,904,503,470,995,357,917,1020,420,170,1141,528,687,745,171,142,752,782,608,641]), ([706,652,704,99],[628,624,52,359,719]),
  ([706,704,99],[628,1219,499]), ([507,672,99,34,36],[358,976,1131,745]), ([674,672,99,34,36],[621,617,52,499,26,483,507]), ([19,650,80,506,707,704],[1035,466,326,528]), ([219,672,99,34,36],[51,751,745,52,499,26,483,965]),
  ([584,196,29],[745,608,640]), ([650,80,99,265,34,36],[1213,50,497,256,904,1224,1222,1221,357,917,1220,1020,420,170,1035,1081,1223,1218,19,505,470,526,330,1112,745,171,139,1225,782,178,572]), ([651,672,99,34,36],[498,745,52,499,26,483,493,965]), ([99,265,34,36],[1213,50,256,357,497,917,904,1220,1221,1227,1038,1226]), ([92,578,38,44,584,32,194,16,80],[606,429,926,427,400]),
  ([109,584,147,32,194,197,16,506,80],[606,422,359,344,406,417,429,1229,330,398,425]), ([97,28,85,147,197,16,18,528],[172,165,896,138]), ([45,586,589,577,96,197],[422,410,783]), ([177,92,80,29,589,147,580,32,577],[977,603]), ([66,64,360,216,265,288,305],[753,725,749,5,212,80]),
  ([67,648,4,360,265],[452,455,216,79]), ([66,360,216,265,288,305],[753,828,1234,130,3,174]), ([216,360,265,288,305],[753,1236,1,4,216,79]), ([168,136,675,707,218,650,28,84,82,80],[1064,506,1078,527,470]), ([530,505,96,145,100,192],[1213,597,594,359,754]),
  ([67,648,360,265],[213,1235]), ([1,305,66,288],[725,124]), ([65,0,288,305,4,648],[130,454,174]), ([64,0,265,4,66,360],[749,211,212,80]), ([194,88,25,106,37,176,292,96,100,192,169,4,360,265,648,84,82,80],[152,1213,1240,812,571,92,185,154,178,144,1241,1242,1243]),
  ([362,371,18,20,16,169,361],[230,580,262]), ([194,145,176,96,100,18,20,16,169,361],[256,1213,745,862,258,879,248,1245,764]), ([145,176,96,100,18,20,16,169,361],[256,1213,1246,257,580,1091,810,90,814,248,258]), ([704,94,33,220,82,92,80],[528,723]), ([290,18,82,80,307,304,20,16],[176,682,142]),
  ([291,304,100,96,33,292,192],[149,1213,171,151,571,186]), ([675,648,504,705,529,650,218,19,82,80],[466,15,1078,505,16,882]), ([648,504,529,650,218,19,82,80,110,33,220,192],[976,326,466,1248,27,25,1213,1251,618,512,511,28,882]), ([649,195,19,82,80,33,197,98],[498,51,499,52,703,467,1078]), ([195,19,82,80,33,197,192],[976,326,499,476,52,27,25,359,336,1213,51,498,15,1024,1253,1252,337,327,1040,366]),
  ([505,84,508,220,33,98,19,82,80],[336,27,25,976,326,357,337,327,1040,366]), ([649,218,650,652,220,33,98,19,82,80],[703,467,1078]), ([194,220,33,98,19,82,80,304],[27,25,976,326,745,570,172,359,499,149,336,476,186,478,29,466,15,1248,1024,1255,1256,1252,1251,50,882,619,511]), ([672,674,100,110,98,96],[511,617]), ([650,197,193,218,504,220,33,98,19,82,80],[27,15,976,326,25,359,336,1024,499,476,497,50,466,1248,882,1251,1258]),
  ([197,193,218,504,220,33,98,19,82,80],[497,50,170,15,27,25,976,326,359,499,336,476,1024,778,1259,498,478,1257,974,1161]), ([193,218,504,220,33,98,19,82,80],[976,326,256,497,1260,745,257,498,466,1248,917,813,1080]), ([196,192,218,504,506,19,82,80],[745,629,622,597,1147,498,1223,1251,665]), ([648,218,504,220,33,98,19,82,80],[27,15,976,326,25,1261,1262,359,336,1024,1254,627,596,499,476,1252,478,975,974,1163]), ([218,504,220,33,98,19,82,80],[27,25,976,1261,1262,359,499,1254,336,596,1263,477,1256,374,478]),
  ([504,220,33,98,19,82,80],[27,25,1264,51,859,29,745,359,499,336,476,884,973,974,882,497,477,596,374]), ([219,505,220,33],[51,29,972]), ([220,33,98,19,82,80],[976,326,1265,357,327,1266,15,1255,366,359,597]), ([505,196,506,19,82,80],[745,498,51,357,327,622,1078]), ([264,196,19,82,80],[745,257,813,1080]),
  ([196,506,19,82,80],[745,1268,51,498,1262,256,497,1269,917,1223,628]), ([220,33,80,19,82],[1267,26]), ([33,19,82,80],[976,1270,52,1271]), ([99,364,220,19,82,80],[1272,31,36,241,1228,1215,1080,257,251,956]), ([704,650,97,34,506,32,19,80],[1223,1165]),
  ([217,46,97,36,146,34,194,220,32],[50,40,620,510]), ([505,94,46,97,34,506,508,19,82,80],[342,326,1272,357,327,347,529,843]), ([36,146,363,194,264,506,197,220,19,82,80],[1013,258,1273,499,359,1272,956,242,243,245,941,342,482,967,966,965,466,1274,1275,1276,882,497,487,620,510]), ([37,363,194,264,98,364,220],[37,238,35,240,941]), ([649,650,44,97,34,92,652,19,82,80],[466,482,1272,497,487,467,843,529]),
  ([144,192,648,504,705,218,650,46,44,36,34,92,19,82,80],[15,1272,773,776,365,1251]), ([192,648,504,705,218,46,44,97,36,34,194,92,220,19,82,80],[15,1272,967,1216,596,1280,40,882,367,365]), ([363,194,264,506,197,220,19,82,80],[326,258,1273,499,359,1272,1013,1278,1277,253,582,252,941,342,482,967,45,466,1216,1274,15,1276,1279,1281,50,882,595,367,365]), ([528,34,36,44,84,194,92,32,82,80],[595,367,365]), ([194,264,506,197,220,19,82,80],[326,258,1273,499,359,1272,1282,220,1080,877,342,35,482,967,30,466,1274,1279,1214,1276,1283,882,50,40,846,1280]),
  ([529,504,648,705,46,97,650,218,220,19,82,80],[35,30,1272,1216,882,1251,50,40,776]), ([264,506,197,220,19,82,80],[326,258,1273,499,359,1272,1284,51,257,498,15,1080,466,877,342,35,482,30,1274,1279,1276,1285,365,686]), ([97,195,506,197,220,19,82,80],[498,466,51,15,326,499,359,1272,342,35,482,30,1274,1279,1276,1285,365,686]), ([361,44,34,36,96,84,362,92,98,364,19,82,80],[221,1272,256,222,366,84,773,810,247,248,581,90]), ([530,109,110,504,360,44,34,36,96,650,218,265,197,220,19,82,80],[258,1273,359,1272,685,1020,50,16,773,1078,42,546,1041]),
  ([504,44,648,34,36,195,506,197,220,19,82,80],[258,1273,326,257,51,15,1287,1288,498,1286,499,1272,917,1223,624,530,484,534,1289,366,665,16,1020]), ([44,648,34,36,195,506,197,220,19,82,80],[1287,498,466,51,15,257,1286,326,258,1273,499,359,1272,1288,1290,357,327,529,1078,366,625,618,773,1239,591,349,42,535,904,710]), ([505,45,34,36,195,220,19,82,80],[358,1270,359,344,258,1273,1287,499,498,466,1286,326,257,221,51,15,1272,357,327,345,387,1078,366,84,1040,738,618,242,710,1001,247,489,42,904]), ([111,216,360,674,706,530,34,36,652,265,650,218,19,82,80],[1272,484,1216,904,702,489]), ([649,110,674,706,530,108,34,36,98,96,652,32],[497,702,625,615,535])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s5 : List (List ℕ × List ℕ) := [
  ([110,360,674,706,530,504,108,34,36,98,96,652,265,32],[1294,917,624,534]), ([360,168,530,45,34,36,195,220,19,82,80],[498,51,1078,358,326,466,529,1292,1270,359,344,258,1273,1287,499,1286,1272,1295,484,1293,50,776,546,42,1040]), ([145,108,361,530,98,96,364],[256,594,247,581,372]), ([361,266,674,530,34,36,98,96,652,508,364,92,84,362,19,82,80],[1272,256,1288,810,344,1297,776,86,484,242,244,1041]), ([168,530,34,36,195,220,19,82,80],[358,1270,258,1273,1287,499,359,498,466,1286,326,257,221,51,15,1272,529,1078,84,1298,1296,1291,702,489,1294,349,1289]),
  ([530,34,36,195,220,19,82,80],[358,1270,258,1273,1287,499,359,498,466,1286,51,15,257,1299,327,16,467,222,1020,917,904,685,1223,624,534,505,617,710]), ([531,265,195,19,82,80],[358,326,51,15,257,366,665,327,16,222,1020]), ([80,267,264,307,195,304,18],[498,257,854,171,831,1249,1212]), ([81,650,290,218,307,304,18],[460,141,17,176]), ([264,32,307,195,304,18,96],[51,171,498,1303,1302,813,877,52,258,31,36,241,1215]),
  ([28,707,704,16,80,650,18,92],[911,528,526,470]), ([82,16,80,290,218,307,304,18],[1249,19,139,178]), ([708,307,195,304,652,18,96],[358,51,171,498,1303,831,1306,329,18,1035,469,257,625,624,50,256,357,497,917,854,1304,813,873,476,52,359,26,886,882,336,918]), ([528,532,28,20,16,18],[363,593]), ([193,265,529],[50,256,357,1020]),
  ([193,216,44,32,34,265,100,98,709,20,706,30,16,652,18,96],[256,357,497,917,904,530,886,484]), ([648,44,34,32,216,360,265,177,100,192,508,709,20,706,30,16,652,18,570,96],[825,1213,904,886,484,388,530,591,917]), ([44,34,96,32,216,360,265,177,100,192,508,709,20,706,30,16,652,18,570],[1311,615,485,843]), ([45,216,360,265,177,100,98,508,28,20,16,18,96],[344,345,918,1020]), ([35,360,265,177,508,706,652],[691,340,480,917]),
  ([33,100,216,192,508,220,28,20,706,30,16,652,18,570,96],[825,1213,476,723,336,390,886,918,337,477,882]), ([705,648,504,177,32,265,36,192,364,26,20,83,16,650,18,96],[1213,894,917,82,236,244,581,1001]), ([361,34,177,32,36,192,364,20,83,16,362,18],[1153,244,581,1001]), ([528,34,100,36,98,508,28,20,16,18,96],[961,918]), ([505,360,145,34,216,265,36,192,508,709,20,706,30,83,16,506,652,18,96],[1213,333,349,591,504,535,618,489,710,904]),
  ([111,360,145,32,34,216,265,36,192,20,30,16,652,18],[484,489,1205,904]), ([101,266,217,36,192,197],[258,52,32,27,242,42,1001]), ([266,37,264,96],[813,873,809,52,258,36,238,89]), ([37,83,264,20,16,18,96],[1322,81,227,257,745,52,258,36,1278]), ([650,100,98,83,672,264,20,16,652,18,96],[469,888,886,476]),
  ([30,100,363,98,36,672,20,16,652,18,96],[257,619,1013,503,886,710]), ([111,672,34,651,652,36],[498,476,484,494,965]), ([648,673,288,305,216],[753,1161,0,1242]), ([196,264,83],[745,813,257,498,854]), ([101,36,363,194,364,220,264],[1013,27,242,252,956]),
  ([43,100,98,96,363,194,364,264],[243,245,941]), ([147,100,98,96,363,194,364,264],[253,582,941]), ([98,219,288,305,216,96,363,194,652,508,364,220,264],[1013,811,1278,1329,1330,1331,87,476,336,29,974,1327,497,477,816,109]), ([99,363,269,364,220,264],[36,1011]), ([178,288,305,216,108,33,96,100,98,194,652],[476,974,1327,497,477,816,109]),
  ([649,706,108,33,96,98,194,652],[476,497,477,627,535]), ([288,305,216,96,363,194,264,83],[1328,359,52,258,811,1333,1278,1329,1330,1013,1331,87,336,976,499,1332,18,1334,478,1035,1335,10,1327,14,1324]), ([289,33,96,100,98,194,197,83],[976,329,359,336,499,476,172,170,150,620,627,514,535,478,911]), ([216,96,363,194,264,83],[1328,52,258,811,1333,1278,1329,1330,1013,1331,87,1337,976,325,321,329,359,336,172,149,499,476,1336,570,186,478,29,469,1035,18,886,723,1335,918,882,357,333,1315,386]), ([96,363,194,264,83],[1328,52,258,811,1333,1278,1329,1013,359,1330,1331,87,976,336,329,321,325,1338,50,859,22,28,816,18,102,108]),
  ([217,46,97,36,34,220,83],[25,967,465,461,469,50,40,846,776,18,22,504]), ([674,20,309,192,673,97,36,34,197,83],[52,499,482,1340,25,967,465,461,172,155,359,733,776,487,160,1327,182,352,329,1035,896,1165,882]), ([506,504,137,650,32,97,34,83],[329,1035,899,1165]), ([137,709,533,216,673,32,46,97,36,34,508,83],[967,342,473,907,1342,352,369,532,882]), ([20,136,309,192,673,97,36,34,197,83],[52,25,967,465,461,469,1341,504]),
  ([192,97,36,34,194,197,83],[52,499,482,1340,25,967,898,359,342,826,596,571,627,1343,1344,18,45,369,389,532,487,347,882]), ([363,194,264,83],[811,1328,499,359,258,172,52,1013,1333,1278,1339,155,482,25,967,461,465,898,1340,1345,170,357,497,1327,570,182,45,352,18,329,1035,896,1165,882]), ([97,20,18,194,197,83],[499,359,172,52,35,155,482,25,30,1345,1340,967,170,357,497,461,898,1327,570,182,352,329,1035,896,1165,882]), ([16,34,36,32,96,20,18,26,364,264],[81,916,1215,241]), ([147,193,17,96,197,83],[497,420,357,321,461,10,499,52,751,547,494,992]),
  ([193,216,34,36,32,194,264,83],[1328,258,1346,227,219,223,1347,1348,461,811,499,357,497,1349,87,241,242,243,941,968,924,966,882,965,486]), ([146,216,34,36,32,194,264,83],[1350,596,1213,1328,258,1346,227,219,223,1347,1348,321,461,10,811,499,52,87,242,243,941,486,970,968,924,912,801,965,882]), ([216,34,36,32,194,264,83],[1328,258,1346,227,219,223,1347,1348,321,461,10,499,359,52,1350,1213,627,1351,47,547,494,354,787,884,974,973,495,355,882]), ([147,709,217,507,651,219,96,197],[50,1213,499,359,52,494,787,48]), ([34,36,32,194,264,83],[1328,1346,219,223,1347,227,811,499,258,52,1348,10,461,321,1352,987,50,1213,620,627,1353,87,243,941,486,44,510]),
  ([35,32,96,264,83],[1328,499,52,31,32,1055,888]), ([37,194,264,83],[1328,1346,219,223,1347,258,52,1323,37,238,36,10,941,39]), ([32,194,264,83],[1356,1328,1346,219,223,1347,1355,1354]), ([219,288,33,96,194,197],[359,336,172,149,52,26,27,499,859,29,1334,570,186]), ([178,288,108,104,98,100,33,96,194,652],[975,1334,570,186]),
  ([216,33,20,18,194,197,83],[499,52,26,1347,359,336,976,27,172,149,1337,1359,478,1035,1335,723,469,321,329,885,357,333,1315,386]), ([194,264,83],[1328,499,359,172,52,1346,219,223,1347,1357,976,476,27,26,149,336,1337,1359,478,1035,1360,50,28,627,535]), ([217,108,110,33,96,706,220],[26,50,28,625,535]), ([192,33,96,264,83],[1328,52,1361,358,498,1035,499,476,359,336,1362,723,26,257,854,873,469,329,51,10,18,14,625,1315,535,386,337,899]), ([33,96,264,83],[1361,257,498,854,873,358,1035,469,329,51,10,18,14,1328,499,359,52,476,26,336,723,886,918,1362,1363,357,497,882]),
  ([32,96,100,264,83,650],[888,869]), ([96,264,83],[1361,257,498,854,873,1364,1365]), ([193,264,83],[1328,52,1366,30,35,499,482,1340,25,1361,358,498,1035,1165,329,51,18,14,10,896,469,357,497,1342,882,504,1217]), ([264,83],[1328,52,359,499,1361,51,358,498,14,18,10,329,469,1035,1366,342,35,482,25,30,896,1165,1340,1367,1205,843,487,347,882]), ([506,528,20,192,650,97,83],[465,461,329,1035,896,629]),
  ([194,20,18,97,83],[745,1347]), ([648,705,504,20,192,216,650,97,83],[465,1370,358,1369,257,461,469,1368,917,1153,231,814,504,882,52,499,618,35,30,712]), ([20,192,216,650,32,97,83],[465,1370,358,1035,629,52,359,499,342,482,30,843,1165,487,347,1371]), ([192,216,83,650,32,97],[1372,223,257,1013,745,52,1345,35]), ([216,650,32,97,83],[465,461,1368,1373,256,357,497,1309,917,904,898,51,358,18,329,1035,896,628]),
  ([650,32,97,83],[469,461,465,1374,50,846,22,18,504,622,52,499,35,30,482,1340]), ([32,97,83],[1375,498,967,745,35,52]), ([97,83],[1368,1376,976,25,52,745,498,1035,628,629,256,357,497,917]), ([196,706,265],[628,629,256,357,497,917]), ([193,705,265],[256,357,497,917]),
  ([33,650,83],[465,461,469,1377,1368,976,329,1035,1378,52,359,499,27,26,723,336,476,1362,1379,625,535,337,477,899,885,386,51,1315,18]), ([177,195,364,648,705,504,192,650,83],[257,227,51,18,1368,917,1380,465,461,1377,1316,239]), ([100,176,266,674,197,361,192,32,96],[810,618,499,258,1213,1041,90,479,484,238,248,508]), ([195,197,648,705,504,192,650,83],[258,52,1368,917,1213,1380,1377,894,465,461,469,51,257,18,227,504,1153,262,1381,1382,37,32,242,247,1154]), ([101,20,269,364,220,648,705,504,650,83],[1368,917,1380,465,461,37,32,242,247,86,893,1153]),
  ([362,34,36,100,674,20,197,361,192,650,83],[258,1380,465,461,1377,1153,1317,1382]), ([34,36,20,28,197,648,705,504,192,650,83],[52,258,1383,812,1384,1213,1380,1377,894,461,465,469,115,504,584,819,499,359,1368,917,1318,1385,1325,882,944,1041,484,117,862,879]), ([35,652,508,364,709,706,361,98,96],[479,339,236,535]), ([20,28,706,648,705,504,192,650,83],[1377,1213,1368,917,625,1378,258,359,499,1387,1383,812,52,465,461,1384,1386,915,238,239,240,90,1153]), ([37,363,194,364,648,705,504],[915,240]),
  ([179,363,373,361,32],[890,879]), ([21,34,373,341,677,269,194,652,436,364,220,648,705,504,98,650,83],[1368,917,1380,1377,223,18,1389,1390,866,893,891,852,889,484,92,513,944,882]), ([363,507,100,282,34,373,285,194,652,364,648,705,504,98,32,83],[1368,917,1377,1389,1390,986,484,117,581,862]), ([706,648,705,504,192,650,83],[1368,917,1213,1380,1377,894,465,461,469,1378,625,52,258,307,359,499,1383,812,620,823,819,584,1387,1391,504,115,1384,1388,329,1392,1153,1385,1382,239]), ([648,705,504,192,650,83],[1213,1380,1377,894,465,461,469,1368,917,1393,1035,358,745,812,620,823,819,584,52,258,307,359,499,1056,1391,504,115,1384,1392,1153,1385,1382,239]),
  ([37,361,266,197,674,192,32,96],[258,52,37,239,1382]), ([361,266,362,34,197,674,20,192,650,83],[810,258,1380,1377,1395,1385,242,247,86]), ([101,36,194,360,266,34,197,20,649,504,192,650,83],[627,571,810,499,359,258,172,1213,1380,465,461,1377,1368,242,156,1321,86,1020,615,489,161,1237,182,787,329,1035,961,535]), ([36,194,360,266,197,674,20,649,504,192,650,83],[499,1213,52,705,618,1380,1377,1397,789,615,489,1041]), ([45,179,177,216,100,360,508,20,98,650,83],[465,461,1377,1368,346,1313,329]),
  ([194,360,370,266,197,674,20,649,504,192,650,83],[810,499,1213,52,705,359,258,172,1380,1377,1368,627,1398,37,238,931,792,90,615,153,1237,928,1399,843,533,1035,592]), ([37,570,706,28,360,370,266,34,652,508,364,220,20,192,650,83],[625,810,1213,1380,465,461,469,1377,1368,37,238,931,90,1313,1312]), ([362,20,705,504,192,650,83],[1213,1380,1377,894,461,465,1394,768,499,469,504,52,705,359,258,1368,227,82,262,1396,1400,358,329,1035,386,364,625,1401,702,615,489,535,1041,685,1321,1020]), ([101,36,360,309,341,363,34,364,292,32,265],[257,242,156,252,959,204,182,161,1237]), ([36,360,363,34,652,364,292,674,649,192,32,83],[257,571,823,618,1213,1377,1368,1403,789,615,489,1041]),
  ([360,363,652,364,292,220,674,649,192,32,83],[257,812,1213,705,1377,1368,1404,37,238,240,928,92,38,153,1237]), ([37,178,361,309,364,292,220,98,96],[37,152,239,187]), ([100,36,178,34,652,677,674,649,98,32,96],[789,948]), ([20,705,504,192,650,83],[1394,1213,1380,1377,894,465,461,469,504,768,618,52,172,258,499,705,1402,257,823,571,584,1405,1390,1406,1407,242,156,247,252,204]), ([101,36,361,364,341,219,32],[247,853]),
  ([361,373,309,341,677,269,219,363,649,98,32,96],[257,745,499,307,258,172,52,1013,1390,1406,1409,948,891,852,485,92]), ([178,36,705,504,192,650,83],[1368,1380,1408,223,257,745,172,258,1013,823,571,1377,1213,1394,18,812,620,584,1410,1403,499,359,307,52,596,819,948,852,92,485,118,48,1020,373,344,354,843,1035]), ([36,705,504,192,650,83],[1377,1380,1213,1394,1408,223,18,257,812,620,823,571,584,1410,745,499,359,258,52,627,1013,1368,1411,582,890,615,489,44,1020,966,344,346,535,1035]), ([705,504,192,650,83],[1213,1380,1377,1368,1394,1408,223,18,257,745,812,620,823,571,584,52,172,258,1410,1412,37,152,240,928,847,187,1237,153]), ([219,178,106,100,37,360,192,83],[1213,1377,1368,51,847,745,812,928,172,92,1237,153]),
  ([194,216,177,178,37,360,265],[745,928,172,1237,153]), ([177,20,178,220,37,360,704,192,650,83],[37,1213,1380,465,461,469,1377,1368,38,1415,358,329,1035,1378,625,691,359,499,1313,530,484,485,886,904]), ([178,106,220,37,360,504,192,650,83],[37,1413,1213,465,461,469,1377,1368,1414,18,1416,92,764,812,257,358,227,329,1035,262,473,22,904,1020,503,363,1308,618,695]), ([506,677,674,528,176,20,100,704,98,650,83],[465,461,1377,329,1035,363,1308,695]), ([176,26,218,179,106,100,360,504,192,650,83],[18,1413,1213,1380,465,461,469,1377,1368,764,262,473,22,904,1020,886,503,622,618,359,499,479,484,1418,358,592,346,627,532]),
  ([47,652,216,177,20,100,360,98,650,83],[465,461,469,1377,1368,484,485,886,904]), ([649,194,26,20,360,504,192,650,83],[745,465,461,469,473,504,82,262,1400]), ([194,216,177,26,20,179,100,360,504,192,650,83],[1413,1213,1380,465,461,469,1377,1368,745,627,359,499,1399,1420,1421,904,886,479,530,532,1035,592]), ([364,220,37,360,504,192,650,83],[37,1413,1213,1380,1368,238,1417,39,240,18,227,1419,38,1422,358,1035,1378,625,691,359,499,1399,1420,530]), ([196,704,650,83],[745,628,358,1035]),
  ([216,195,360,504,192,650,83],[1413,358,1035,691,625,329,257,227,51,18,1424,52,258,1423,499,359,1213,1380,465,461,469,1377,1368,1020,1318,961,242,534,1320,484,1001,1205,82,904,473]), ([195,360,504,192,650,83],[1413,1424,52,258,1423,1213,465,461,469,1377,51,257,358,18,227,329,1035,1425,22,504,82,364,1321,697]), ([46,507,282,100,217,706,709,277,36,508,220,704,192,32,96],[691,1213,777,530,546,344,346,109]), ([136,100,648,20,217,706,360,504,192,650,83],[1413,691,1426,627,596,816,1424,52,258,1423,499,359,1213,1380,465,461,469,1377,504,115,697,364,329,1427,484,1041,986,546,592,346,370]), ([179,507,219,217,34,277,36,197,32],[359,52,547,346,44,106]),
  ([507,219,100,648,217,706,709,277,677,36,197,704,504,98,32,83],[691,499,359,52,1377,1429,986,484,530,344,109,546,48,510]), ([108,178,144,219,100,217,706,709,277,677,36,652,220,704,98,32,96],[691,534,109,484,48,510]), ([178,144,28,219,100,217,706,709,533,277,677,541,36,652,580,508,220,704,192,32,83],[691,1213,1377,1431,344,406,370,993,48,514]), ([144,28,219,100,217,706,709,533,277,677,541,36,652,580,508,220,704,192,32,83],[691,1213,1377,1432,547,106,510,344,484,534]), ([100,648,20,217,706,360,504,192,650,83],[1413,691,1426,627,596,816,620,598,1424,52,258,1423,499,422,359,1213,1380,1377,1428,22,1430,329,1433,44,546,109,514,344,484,530]),
  ([26,20,217,706,360,504,192,650,83],[1426,823,1413,1424,52,258,1423,1380,465,461,1421,1434,1321,42,82,853,22]), ([20,217,706,360,504,192,650,83],[1413,691,1426,571,823,1424,52,258,1423,499,172,1380,465,461,469,1368,1435,227,1403,1434,473,1405,504]), ([144,649,100,219,363,217,706,373,709,533,277,341,677,541,269,36,652,580,508,436,364,220,704,504,192,32,83],[691,1213,1377,1433,890,852,329,1431,92,354,485,978]), ([649,100,219,363,217,706,373,709,533,277,341,677,541,269,36,652,580,508,436,364,220,704,504,192,32,83],[1213,1377,1437,948,44]), ([217,706,360,504,192,650,83],[1413,691,1426,584,627,571,596,816,823,620,598,812,1424,52,258,1423,499,422,359,307,172,1213,1380,1377,1368,1436,223,18,1403,1438,1430,329,1433,44,546,109,514,344,484,530]),
  ([178,672,100,528,706,709,533,194,652,508,704,98,32,96],[691,373,974,344,484,530]), ([146,672,528,706,709,194,36,652,508,704,98,32,96],[691,965,966,484,344,534]), ([672,100,528,706,709,533,194,36,704,98,650,83],[691,1424,499,359,258,1380,465,461,1377,1440,1441,582,592,223,329,1318]), ([362,649,360,504,192,650,83],[1426,227,223,1421]), ([179,363,649,528,34,706,373,709,194,36,197,98,32,96],[499,359,258,890,582,615,489,966,535,344])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s6 : List (List ℕ × List ℕ) := [
  ([100,706,360,504,192,650,83],[1368,1439,1020,1413,691,1426,584,627,596,823,620,812,1424,52,258,1423,499,359,307,1213,1380,1377,1442,904,1443,1444,948,373,852,344,92,530,485]), ([706,360,504,192,650,83],[1426,627,571,823,1413,1424,52,258,1423,499,359,172,1213,1380,465,461,469,1377,1368,691,1439,1020,1445,1403,223,1443,904,1441,1205,503,484,690,534,363,354,329]), ([109,528,34,507,194,36,508,32],[344,354,966]), ([179,528,34,507,194,36,508,32],[592,346,966]), ([216,360,504,192,650,83],[1413,1424,359,1377,1446,1035,1056,1426,571,596,823,620,812,52,258,1423,499,172,1213,1380,465,461,469,1368,1020,1447,1448,373,973,242,1403,484,223,1443,905,1320]),
  ([528,100,507,194,36,508,98,32,96],[1056,1447,1448,884]), ([178,108,100,217,34,194,36,704,192,650,83],[816,620,1424,499,52,1213,1380,465,461,469,1377,973,109,484,546,776,510,48,18,22,504]), ([179,217,507,709,533,285,277,36,704,98,650,83],[1424,359,1377,1056,987,499,52,1380,465,461,469,1429,592,346,18,22,532,370,115,484,546,120]), ([360,504,192,650,83],[1413,1424,499,359,258,52,1213,1380,1377,1423,1426,620,816,819,596,627,1446,1035,1056,1449,987,1452,1451,344,354,532,370,930,484,948,992]), ([195,504,192,650,83],[1453,1413,1424,465,461,469,51,257,358,18,231,1153,1035,504,691,1396]),
  ([362,34,504,192,650,83],[1453,1413,1424,465,461,469,223,231,1153,504,1396]), ([177,36,363,34,373,361,364,32],[581,244,254,266]), ([101,266,36,34,361,364,192,32],[242,247,1001]), ([100,176,36,178,363,341,269,194,361,436,364,98,32,96],[92,862,852]), ([34,504,192,650,83],[1454,584,571,823,812,1453,1413,1424,307,258,172,52,1213,1380,1377,1455,1390,1406,1456,1458,242,247,252,88]),
  ([504,192,650,83],[1213,465,461,1377,1413,1424,52,258,1453,1454,812,1459,1013,32,235,236,223,1153,90]), ([35,361,192,650,83],[1460,465,461,1013,909,223,231,1153,329,814,102,52,359,730]), ([362,361,192,650,83],[1461,465,461,469,223,231,1153,504,814,1396]), ([36,373,341,269,363,34,361,98,32,96],[1390,257,745,307,258,1456,1458,242,247,252,88]), ([361,192,650,83],[1213,1380,1377,1461,1462,257,745,812,823,571,584,172,258,1390,1463,52,1406]),
  ([37,309,363,360,98,83],[257,745,258,172,52,1377,1368,37,152,240,187,1415,38]), ([177,178,363,34,192,650,83],[1368,1380,257,745,172,258,571,823,1464,1213,1465,1403,1460,907,499,359,52,596,816,465,461,1377,591,345,368,106,355,329,1035,364,843,18,484,485,48,974,904]), ([178,363,34,192,650,83],[1368,1380,257,745,172,258,571,823,1464,1213,1465,1403,359,307,816,812,1460,1377,1466,92,109,852,349]), ([363,34,192,650,83],[1464,1460,1213,1380,465,461,1377,1368,257,745,571,627,584,258,359,499,1465,907,1467,890,582,591,349,351,329,1035,971,535,484,489,965,904]), ([176,179,36,34,192,650,83],[1468,227,461,223,465,1460,1380,907,82,814,499,359,258,1464,1213,469,1377,1368,835,1001,349,351,329,1035,364,625,1319,1040,1321]),
  ([179,36,34,192,650,83],[1468,227,461,223,465,1460,1380,907,82,814,499,359,469,504,1469,591,345,776,773,485,364,329,592,903]), ([177,36,34,192,650,83],[1468,227,461,223,465,1460,1380,907,82,814,499,359,469,504,591,345,776,773,485,364,329,355,903]), ([43,176,364,269,266,98,96],[242,243,90]), ([100,108,145,176,178,136,20,192,650,83],[1460,1213,465,461,1377,1239,109,364,816,329,358]), ([36,34,192,650,83],[1468,223,227,1464,1460,1213,1380,465,461,469,1377,1368,907,82,814,810,52,172,258,359,499,1470,1471,1472,1001,349,1473,156,42,161,1320,1237,391,537,826,1307,568,180]),
  ([266,176,37,192,96],[1213,814,810,52,258,37,238,90]), ([176,34,192,650,83],[1474,1468,223,227,1464,1460,1213,1380,465,461,469,1377,1368,1475,82,473,922,333,904,358,910,503,745,627,52,499,359,37,592,346,351,1041,533,484]), ([137,34,192,650,83],[1476,1474,1468,223,1464,1460,1213,1380,1368,473,922,333,358,910,745,627,52,359,499,37,592,346,351,1420,533]), ([34,192,650,83],[1464,1460,1213,1380,465,461,1468,227,223,1474,1476,1477,82,262,814,52,258,359,499,37,999,591,345,1420,843,1035,358,355,627,533]), ([192,650,83],[465,461,1368,1460,1478,1013,909,223,329,1035,333,102,1378,52,359,730]),
  ([35,650,83],[1368,1479,1379,1424,359,1377,691,1056,1035]), ([363,706,650,83],[1368,1479,1379,1220,624,1424,499,359,258,256,50,497,904,170,1237,1309,1380,1377,257,595,570,1465,1441,1442,252]), ([506,650,83],[1480,1368,1479,1379,1424,499,359,52,256,50,497,904,1309,1380,465,461,469,1377,329,1035,624,1220,1481,223,503,363,690,37,1310,918,344]), ([36,674,650,83],[1368,1479,256,50,497,904,1482,358,619,1480,1379,1424,499,359,1309,420,357,1380,1377,991,1448,1228,710,973]), ([20,650,83],[1368,1479,1379,1482,358,626,1480,1424,499,359,52,256,50,497,904,170,1237,1380,465,461,469,1377,503,1483,36,37,928,886,592,346,484,532]),
  ([37,650,83],[1484,223,1479,50,256,1368,170,1237,1482,358,570,1379,1424,52,36,1465]), ([650,83],[1377,1368,1380,1479,170,50,256,357,420,1309,1379,1237,1424,172,258,359,1480,1482,358,595,570,1484,223,1485,991,1448,1228,373,156,252,182]), ([101,507,309,360,363,36,83],[976,1486,1377,498,745,499,1055,258,172,1368,156,1403,252,987,823,182,170,1237]), ([144,146,178,704,253,677,32,709,36,83],[1486,1377,498,745,499,1055,1368,1228,422,1158,59,536,406]), ([146,704,100,507,360,36,83],[1486,1377,498,745,499,1055,976,1157,1368,1228,942,359,1450,1309,805,620,960,422,52,1488,948,904,903,546,986,61,925,409]),
  ([704,100,507,360,36,83],[976,1368,1486,498,960,1377,745,499,1055,1228,359,1157,1489,494,354,536]), ([649,177,178,146,677,100,32,36,83],[1486,1377,498,745,499,1055,1368,1228,948,485,510]), ([648,146,705,507,360,36,83],[976,1486,1377,498,745,499,1055,1368,917,903]), ([178,649,146,677,100,32,36,83],[1486,1377,498,745,499,1055,1368,1228,948,1491,1158,514]), ([146,100,507,360,36,83],[1490,1486,498,1368,1377,745,499,1055,1228,359,976,1450,1309,620,1492,1493,970]),
  ([507,309,360,363,36,83],[1486,1377,498,745,499,1055,1368,1228,359,258,976,1487,1450,1309,620,1494,582,494,354,514,962,495,355,989]), ([179,32,506,360,36,83],[325,321,329,1486,1377,498,745,499,1055,52,1368,616,486,970,965,904,50,969,816,106,924,44,917,22,971]), ([32,309,360,363,36,83],[1495,329,1486,1377,498,745,499,1055,1368,1228,258,172,1496,958,156,252,183,182,959,161,1237]), ([33,98,83],[1486,498,745,499,359,172,52,1377,478,27,149,336,1337,1359]), ([360,363,36,83],[1486,1377,498,745,499,1055,1368,1228,1498,1497,571,570,170,50,1237]),
  ([363,36,83],[1486,1377,498,745,499,1055,1368,1228,1498,1499,256,812,823,584,1463]), ([101,361,36,83],[1486,498,256,823,1500,223,219,1377,745,499,1055,1368,1228,1498,258,1409,1457,10,1153]), ([179,217,361,36,83],[1486,498,745,52,258,1377,499,1055,1368,1228,1498,256,812,584,944,1501,620,1500,231,223,219,227,616,486,957,510,764,44,262,10]), ([217,361,36,83],[1501,1486,498,256,584,620,812,1377,745,499,1055,1368,1228,1498,258,52,944,1502,514,862,1158]), ([176,178,361,36,83],[1501,1486,498,256,620,1377,745,499,1055,1368,1228,1498,514,862,1158]),
  ([178,361,36,83],[1501,1486,498,256,620,812,1377,745,499,1055,1368,1228,1498,359,258,958,329,1504,581,244,1158,949,88,986,355]), ([361,36,83],[1500,223,219,227,1486,1377,498,745,499,1055,1368,1228,1498,359,258,256,231,620,1501,1503,1505,616,486,970,957,965,510,581,764,262,321,1450,1157,912,882]), ([179,100,36,83],[1506,1486,1377,498,745,499,1055,1368,1228,1498,616,1496,1494]), ([100,36,83],[1506,1486,1377,498,745,499,1055,1368,1228,1498,359,1507,958,329,1450,1494,1309,494,354,620,514,962,495,355,989]), ([507,147,178,36,83],[1486,498,745,499,494,1368,1506,960,1377,1055,1228,359,354,787,962,495,355,989]),
  ([504,144,648,147,178,36,83],[1509,329,1486,498,745,52,1508,47,10,499,494,258,242,1368,1506,960,1500,223,219,227,1377,1055,1228,1498,359,917,536,961,1309,1020,1001,22,82]), ([144,648,147,178,36,83],[1509,1486,498,745,52,1508,47,10,258,242,1500,223,219,227,1377,499,1055,1368,1228,1498,1510,357,333,1001,82]), ([177,147,178,36,83],[1509,329,1486,498,745,52,1508,47,10,1506,1500,223,219,1377,499,1055,1368,1228,359,495,1511,962,42,591,961,1020]), ([145,529,109,36,83],[1508,1506,1486,498,745,359,52,1368,42,349,1020]), ([147,178,36,83],[1486,498,745,258,1508,242,1368,1506,960,1500,223,219,227,1377,499,1055,1228,1498,359,52,47,494,10,1509,329,1512,537,961,1309,1513,1001,82,333,22,1020]),
  ([144,146,36,83],[1508,1486,1377,498,745,499,1055,1368,1228,1498,959,307,295,172,156,1506,59,183,805,570,170,1237]), ([146,36,83],[1486,498,745,172,1508,156,1506,1377,499,1055,1368,1228,1498,959,1515,161,1237,570,182]), ([36,83],[1486,498,745,499,1516,616,1514]), ([361,178,83],[1486,498,745,52,1517,36,258,172,1377,256,1406,571]), ([216,178,83],[1518,1517,1486,498,928,745,258,238,52,37,36,1377,1368,1415,1237,92,170,812]),
  ([178,83],[1486,498,745,258,1517,238,52,37,36,1377,1519,50,38,812,92]), ([217,83],[1486,498,745,52,1517,1520,39,10,258,240,223,219,227,238,931,922,262]), ([45,177,83],[1486,498,745,258,1517,239,1521,52,1520,39,10,240,223,219,37,36,359,1377,1368,346,1313,329]), ([192,266,83],[1486,498,745,499,1520,486,616,1517,936,1377,1055,359,258,1368,627,1475,239,1522,924,533,491,591,917]), ([193,83],[1520,1486,1517,936,1377,498,745,499,1055,359,1368,1309,1379,1157,924,329,344,921]),
  ([45,83],[1521,1517,1486,498,745,258,1520,240,219,52,39,10,223,1524,1523,1153,1368,1377,499,1055,936,227,82,913,1020,359,344,346,921,329]), ([83],[1368,1377,1486,498,745,52,258,499,1055,1517,936,1520,616,486,240,39,227,219,223,10,1524,627,1523,1153,82,913,1525,924,533,917,491]), ([304,18,16,80,290,104,218,100,98,96],[1526,797,1306]), ([217,26,20,16,85,106,218,220,37],[15,931,23,262]), ([361,269,16,85,362,218,100,98,96,364,37],[238,239,1150,90]),
  ([264,26,20,18,16,96,37],[1322,81]), ([528,108,92,80,506,434,362,290,218,194,37],[1526,745,258,238,172,152,52,37,36,35,1024,1032,15,138,289,1123,1527,1528,1530,1237,256,1529,812]), ([361,16,269,192,108,92,80,362,218,100,98,96,364,37],[1526,238,239,1529,90,1040,1151,366,226,1091]), ([176,267,20,84,360,16,589,309,253,265,529,108,506,29,197,44,179,37],[1526,1309,330,328,307,294,293,172,154,152,52,39,37,36,35,499,422,837,60,185,1040,434,366,331,1020,16,545,82,56,66,290,291,144,427,1000,399,415,604,408,432,936,476,1041,504,1044,790,1248,917]), ([267,20,84,360,16,589,309,253,265,529,108,506,29,197,44,179,37],[1526,328,258,240,172,154,152,52,39,37,36,35,1533,38,153,1020,1237,331,797,1306,84,221]),
  ([650,19,34,168,144,32,216,177,360,192,265,92,80,218,100,98,96,652,44],[1526,466,1078,529,843,484,485,1258,904]), ([177,360,16,709,265,529,506,29,197,44,508,179,37],[1526,1309,330,328,172,154,152,52,39,37,36,35,499,38,153,1020,1237,337,591,331,340,797,1306,1535,616,486,533]), ([84,531,307,267,360,16,589,309,253,265,529,108,506,29,197,44,179,37],[1526,330,328,172,154,52,39,1534,366,139,1124,20,178,1237]), ([16,709,589,309,253,269,265,529,108,506,29,197,44,508,179,37],[1309,330,328,258,240,238,172,154,152,52,39,37,36,35,1532,1536,90,185,1040,1537,15,138,1123,1527,1180,1237]), ([176,360,17,309,192,265,80,290,104,218,100,98,96],[1526,135,11,837,185,68,178,12,136,1237]),
  ([304,88,84,80,104,100,98,96],[1526,797,178]), ([360,17,309,192,265,80,290,218,292,220,37],[35,36,37,152,11,135,1540,1539,38,153,1237]), ([265,108,506,29,194,44,508,179,37],[1526,745,52,39,172,154,258,240,307,294,328,330,1531,238,152,37,36,35,1309,812,805,816,571,607,627,584,1538,11,135,1540,1541,239,90,267,837,839,108,1151,68,103,222,331,226,12,230,136,272,778,1007,753,287,288,1008,263,675,316,5,362]), ([361,24,84,20,18,26,267,80,362,104,100,98,364,37],[1526,238,256,239,1151,839,272]), ([176,277,192,360,17,529,108,506,29,290,104,218,100,98,96],[1526,328,11,135,1540,330,837,108,68,103,331,12,136,778,1007,753,1008,707,174,211,316,100]),
  ([504,288,216,360,305,529],[753,778,1007,1008,707,174,211,316,362]), ([651,34,144,32,709,652,44,179],[616,486,533]), ([192,108,506,29,194,44,508,179,37],[1526,745,258,52,36,37,172,152,240,328,35,1542,1322,1079,1286,1212,39,81,11,307,294,83,287,1543,154,135,1540,330,1531,499,816,627,1544,38,153,1545,337,591,323,340,1546,1071,462,529,843,484,485,1258,1327]), ([108,506,29,194,44,508,179,37],[1526,330,328,745,307,294,258,240,172,154,152,52,39,37,36,35,1531,1542,1322,1079,1286,1212,81,11,135,83,1540,287,1543,1547,170,50,357,1545]), ([584,38,32,92,80,29,194,44,179],[745,422,606,429,427,431,400,604]),
  ([577,32,34,109,92,80,29,98,96,194,44,179],[1526,745,422,420,413,930,607,604,1233,400,402,784]), ([147,84,251,259,267,533,677,176,289,504,506,29,362,290,218,100,98,96,652,580,179],[1526,328,1124,330,616,604,400,57,136,565,144,1091,66,1080,467,16,466,1020,904,917,505,365,528,695]), ([650,216,265,19,360,169,84,533,677,176,504,92,80,100,98,96],[1526,1020,365,467,466,904,917,505,528,695]), ([169,145,84,259,267,533,677,176,289,504,32,34,92,80,362,290,218,100,98,96,652,44,179],[1526,1124,136,565,144,1091,66,1080,16,1552,924,491,917]), ([289,504,38,32,34,506,29,194,44,179,37],[1526,330,328,745,307,294,293,258,240,238,172,154,152,52,39,37,36,35,499,422,170,1113,153,812,620,823,805,596,607,584,90,267,837,205,60,1046,1124,1551,432,1553,179,143,291,135,147,201]),
  ([19,168,267,80,362,218],[1526,15,221,84]), ([17,304,80,290,104,218,100,98,96],[11,135,1540]), ([176,709,677,269,19,533,504,32,34,92,80,362,106,218,100,98,96,652,44,179],[1526,15,90,1080,1555,16,222,1552,924,1546,491,917]), ([648,216,360,709,265,84,19,504,32,34,80,506,100,98,96,652,44,179],[1526,904,917,924,1223,466,530,505,484,1258]), ([192,19,533,504,32,34,92,80,506,194,44,179,37],[1526,745,52,1286,39,15,258,240,238,37,36,35,499,812,620,627,1557,239,38,1558,615,1546,467,1535]),
  ([504,576,38,32,34,506,29,194,44,179,37],[1526,328,330,1549,745,172,154,152,52,39,37,36,35,499,1554,782,1000,595,1556,1527,15,1286,1559,1379,50,256,497,626,1558]), ([506,29,194,44,508,179,37],[1526,745,52,36,35,422,328,330,1548,339,336,406,1550,1560,357,349,331,598,611,443,380,442,604,400]), ([19,216,360,177,168,92,144,650,192,80,34,32,362,218,100,98,96,652,44,37],[1555,1535,1322]), ([16,18,288,216,360,80,362,290,104,218,100,98,96,37],[1526,1527,1237,1322,1079,1212,81]), ([168,86,92,47,144,650,192,80,34,32,362,290,218,197,44,37],[1526,499,484,172,152,52,37,36,35,258,784,239,38,153,485,1562,1563,1556,1064,1327,1258]),
  ([17,169,110,650,80,290,104,218,100,98,96],[1526,11,136,12,1556,462,463,1327,505,1258]), ([288,216,305,360,16,80,362,290,104,218,100,98,96,37],[1526,1563,1237,1322,1080]), ([216,305,360,169,110,373,269,650,192,80,362,106,290,218,100,98,96,292,37],[1526,152,1565,1566,1113,153,140,565,144,90,267,1041,177,1080,1046,1044,467,904,505]), ([5,288,66,305],[683,127]), ([305,360,169,110,650,192,80,434,362,290,218,194,37],[1526,745,52,35,36,37,172,152,1565,584,571,812,258,238,1567,931,693,38,16,545,20,262,90,185,1041,1180,66,1079,291,504,144,790,1240,1244,1568]),
  ([264,19,80,362,96,37],[1526,1322,1080]), ([505,80,29,194,44,508,179,37],[1526,1561,592,745,52,35,1056,976,307,294,258,240,172,154,152,39,37,36,499,422,357,912,351,812,598,627,533,380,484,406,408,401,400,1564,1565,1532,1569,1527,15,466,16,467,1570,904,1258,505]), ([672,110,94,84,80,100,98,96],[1526,505,1258]), ([649,650,145,269,19,80,362,106,218,100,98,96,652],[615,467,90,1555]), ([650,216,145,269,709,360,265,19,504,80,146,34,32,362,106,218,100,98,96,652,44],[15,466,1573,917,904,532,1572,484]),
  ([651,145,360,265,504,34,32,652,44,179],[924,491,917]), ([217,90,19,80,106,218,220,37],[1526,15,931,16,264]), ([269,650,709,360,216,265,19,504,80,146,34,32,362,106,218,100,98,96,652,44],[466,15,1574,533,484,1572,904,485,467,90,1555]), ([650,360,216,265,19,504,80,146,34,32,362,106,218,100,98,96,194,44],[960,15,745,499,466,1577,812,497,1379,904,532,1572,484]), ([360,216,265,19,504,80,146,34,32,362,106,218,100,98,96,194,44,179],[745,499,960,1578,1546,1575]),
  ([19,504,80,146,34,32,194,44,179,37],[745,258,240,238,52,39,37,36,35,221,1570,1576,1579,256,239,222,812,90,1555]), ([304,18,80,290,104,218,100,98,96],[1556,1527]), ([16,371,269,361,18,80,362,290,218,100,98,96,364,37],[1526,238,239,90,1529,1152,226,1049]), ([651,288,257,709,305,504,34,32,652,44,179],[924,1546,491,1155]), ([361,504,80,146,34,32,194,44,179,37],[1526,745,52,35,36,37,39,172,152,154,1580,1581,258,240,238,499,256,239,812,571,627,584,267,837,185,1582,11,135,179,67,136,1583,1565,463,484,1155,532]),
  ([256,261,88,84,80,104,100,98,96],[1526,67,73]), ([169,257,709,17,305,504,80,146,34,32,290,104,218,100,98,96,652,44,179],[136,1583,1565,463,484,1155,532]), ([648,94,288,216,257,709,84,305,504,80,146,34,32,100,98,96,652,44],[1327,1155,1572,532,484]), ([192,17,504,80,146,34,32,194,44,179,37],[1526,745,172,154,135,52,39,11,35,36,37,152,1580,1581,499,807,627,1585,1586,68,179,693,837,1113,1583,462,1587,615,485,533]), ([17,504,80,146,34,507,29,194,44,179,37],[1526,976,1584,745,52,35,36,37,39,172,152,154,1580,1581,422,11,1588,170,50,420,1545,782,606,984,431,1024,408,401]),
  ([193,16,360,18,80,362,290,104,218,100,98,96,37],[170,50,1563]), ([39,84,176,288,589,192,504,80,29,102,100,98,96,580,179],[1526,406,408,1040,434,401,400,1024,366,427,1000,402]), ([84,176,288,589,541,192,305,504,80,146,34,32,29,102,100,98,96,580,44,179],[1526,1591,380,431,782,413,415,1040,401,402,366]), ([288,589,541,16,360,18,504,80,146,34,32,29,197,44,179,37],[52,35,36,37,39,172,152,154,258,240,1590,1581,307,294,293,238,422,1563,38,1592,138,289,1528]), ([137,217,84,259,289,80,290,218],[1526,545,147,68])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s7 : List (List ℕ × List ℕ) := [
  ([25,84,267,289,80,434,290],[1526,144,287,84]), ([80,29,194,44,508,179,37],[1526,1561,592,745,52,35,1056,976,307,294,258,240,238,172,154,152,39,37,36,1571,1580,1584,1589,1590,812,598,607,584,1593,1113,153,90,267,837,1046,1124,1595,177,565,147,68]), ([289,20,18,16,81,290],[141,1113,145,177]), ([705,648,4,305,504,288],[802,836,844,746,707,174]), ([648,305,216,504,288,20,18,16,81,146,34,507,100,98,96,194,44,179],[753,976,745,499,1327,1598,626,1157,532,468,484,886]),
  ([136,504,81,146,34,507,194,44,179,37],[745,172,154,52,39,9,13,17,1597,141,976,152,37,36,35,499,66,177,693,797,1599,497,627,837,615,485,533]), ([649,137,81,34,32,194,44,179],[745,499,497,472,627,1546,491]), ([304,20,24,18,16,104,100,98,96],[797,176]), ([504,81,146,34,507,194,44,179,37],[745,52,35,36,37,172,152,39,9,13,154,141,17,1602,1597,976,1600,21,1601,1599]), ([217,81,290,218,292,220,37],[9,693,842]),
  ([29,194,44,508,179,37],[745,172,154,152,52,39,37,36,35,499,1561,976,1056,592,1596,9,13,141,17,1597,1602,1603,357,912,351,627,468,533,484,886,1604,1327,472,792,504]), ([507,146,34,505,649,20,18,16,81,100,98,96,194,44,508,179],[497,627,745,499,976,912,351,1601,468,533,504,792]), ([146,34,505,649,20,24,18,16,81,28,104,100,98,96,194,44,508,179],[497,627,596,745,499,1606,332,66,364,837,754,485,477,533]), ([34,505,649,20,24,18,16,81,28,104,100,98,96,194,44,508,179],[497,596,826,745,499,52,1607,616,468,472,504,386,364,703,792,754,388]), ([35,649,20,18,16,81,96,652,220],[1055,769,472]),
  ([137,649,81,194,44,179,37],[745,52,499,35,39,9,13,17,1609,1601,472,936]), ([649,81,194,44,508,179,37],[745,52,35,36,37,172,152,39,9,13,154,141,17,1602,1597,1605,499,497,807,826,627,1609,1608,1610,66,837,73,615,485,477,1583,388,468,386]), ([704,46,32,706,34,194,44],[626,530]), ([30,306,136,34,672,648,4,305,288,20,18,16,28,100,98,96,194,44],[364,745,499,504,527,886,476,484,1612,1598,357,1239,737]), ([136,34,648,81,28,194,44,179,37],[745,52,35,36,37,172,152,39,9,13,154,141,17,1602,1597,1604,1327,753,499,177,364,1613,468,936,924,1598,357,1239,627,1546]),
  ([505,32,137,34,672,20,18,16,81,100,98,96,194,44,508,179],[745,499,357,332,627,592,912,351,468,533,886,484]), ([32,137,34,672,648,4,305,288,20,18,16,81,28,100,98,96,194,44,508,179],[745,499,1615,1598,626,924,468,886,526,484,530]), ([33,672,20,18,16,81,197,37],[52,37,36,35,499,936,476,468,886]), ([34,81,194,44,508,179,37],[745,52,39,9,13,17,35,36,37,172,152,154,141,1602,1597,1604,1611,1327,1617,753,1605,1614,1616]), ([81,194,44,508,179,37],[745,172,154,152,52,39,37,36,35,499,9,13,141,17,1604,1597,1602,1611,1327,1618,1055,479,468,886]),
  ([85,529,20,288,305,18,16,434,362,218,194,37],[745,258,238,52,37,36,35,289,1530,1528,1237,1309,1529,812]), ([672,84,20,18,16,110,650,80,100,98,96],[1526,1258,995]), ([20,288,18,16,110,108,506,650,648,80,28,434,362,290,218,194,37],[1526,745,52,35,36,37,172,152,1581,258,238,918,1620,1621,1327,50,931,38,812,816,627,1582,90,1041,535,1040,108,1569,1042,84,1090,229,81]), ([217,21,362,106,290,218,220,37],[1526,19,931,20,1049]), ([288,18,16,110,108,506,650,648,80,28,434,362,290,218,194,37],[1526,745,258,238,172,152,52,37,36,35,1622,19,225,1623,1563,256,239,226,812,90,84]),
  ([18,16,110,108,506,650,648,80,28,434,362,290,218,194,37],[1526,745,258,238,172,152,52,37,36,35,1581,1624,170,153,812,837,764,1041,1582,1046,1569,1124,68,1048,147]), ([16,110,108,506,650,648,80,28,434,362,290,218,194,37],[1526,745,258,238,52,37,36,35,1625,1286,15,326,221,466,1531,1576,1572,1309,904,812,1532]), ([35,648,80,28,434,362,290,218,194,508,37],[1526,745,172,152,52,37,36,35,499,1055,1056,339,479,1626,11,322,135,1032,462,1565,1025,1572,68,104,693,730,882]), ([110,650,17,648,80,290,218,292,220,37],[1526,462,35,36,37,152,1556,135,11,1565,1572,68,179,693,1113,1327]), ([289,84,17,80,290],[1526,135,1113,136,179]),
  ([92,306,168,216,46,32,94,288,305,84,34,648,80,100,96,194,44],[1526,1327,505,753,366,529,1612,1598,357,1239,737]), ([505,507,111,34,194,44,508,179],[592,745,499,484,476,357,351,627,533]), ([507,4,111,288,305,34,648,194,44,508,179],[745,499,484,476,592,1631,1598,626,532]), ([704,506,46,32,650,17,34,194,44],[1526,1081,1612]), ([216,111,650,288,305,88,84,17,34,648,80,100,96,194,44,508,179],[1526,745,499,484,476,462,753,1632,322,1633,1598,323,179,1630]),
  ([217,88,17,80,218,292,220,37],[1526,11,693,12,68]), ([650,17,648,194,44,508,179,37],[745,52,172,39,1619,154,135,1635,11,1629,35,36,37,152,1556,258,240,307,294,1605,1627,1628,1634]), ([17,648,194,44,508,179,37],[1526,745,52,39,172,154,258,240,307,294,1605,1619,1627,152,37,36,35,499,11,135,1556,1629,1635,753,1636,936,616,486,924,1598,357,912,826,322,323,389,366,1239]), ([85,267,20,217,16,362,218],[15,1180]), ([265,360,305,288,648],[1240,1241,1568,1242,1243]),
  ([264,267,20,16,80,362],[1526,1079,81,1080]), ([217,305,288,16,648,80,362,290,218,194,37],[1526,745,258,238,52,37,36,35,50,931,38,1623,812,90,1640,1639,1582,1039,1091,1555]), ([361,16,80,362,290,218,194,37],[745,258,238,52,37,36,35,256,239,812,90,764,1582,1555,222]), ([86,168,176,96,80,34,144,98,92,197,192],[1526,784]), ([528,92,96,80,100,108,84,98],[1526,1024]),
  ([92,704,94,80,35],[1526,1025]), ([649,99,17,650,92],[1526,1115]), ([84,99,528,80,36,92,197],[1526,1112]), ([275,506,650,362,80,84,371,16,675,265,290,168,705],[1526,1090]), ([531,92,80,168,84],[1526,366]),
  ([528,531,80,92,84],[1526,365]), ([531,371,650,290,289,675,32,506,98,197,35],[1526,1054]), ([675,20,672,84,80,650,16,18],[1526,995]), ([704,528,80,675,18,16,707,531,20,506,672,650],[1526,1108]), ([704,707,675,136,80,362,16,94,672,531,506,18],[1526,1104]),
  ([675,168,20,650,506,84,136],[1526,1051]), ([675,168,18,20,84,650,16,136],[1526,1048]), ([505,99,80,94,34,506,17],[1526,1118]), ([707,94,168,92,80],[1526,529]), ([168,88,307,84,80],[1526,179]),
  ([675,168,650,290,17],[1526,1071]), ([675,168,218,650,17],[1526,1064]), ([704,707,506,168,650,362,531,675,371,84],[1526,1042]), ([675,168,84,650,17],[1526,1050]), ([707,168,531,650,16,18,506,290,136,675,80],[1526,1096]),
  ([675,19,80,218,168,650],[1526,1078]), ([571,94,92,168,80],[1526,387]), ([275,92,84,80,168],[1526,104]), ([675,94,84,80,168],[1526,506]), ([283,94,168,84,80],[1526,116]),
  ([21,168,362,371,290,84],[1526,1049]), ([90,168,84,371,80],[1526,264]), ([90,168,80,84,267],[1526,84]), ([168,88,84,80,259],[1526,68]), ([86,168,251,84,80],[1526,57]),
  ([90,168,451,86,88,84],[1526,309]), ([86,595,168,92],[1526,442]), ([707,704,17,650,506],[1526,1081]), ([704,707,80,92,94],[1526,528]), ([707,649,650,137,80,92],[1526,763]),
  ([675,94,84,80,672],[1526,505]), ([264,19,362,267,80],[1526,1080]), ([42,32,264,267,362,18,218,80,16,269,34,36],[1526,1105]), ([264,90,267,80,84],[1526,83]), ([528,108,98,100,17,96,218,80,506],[1526,1032]),
  ([30,506,707,18,84,648,80,360,531,265,16,28],[1526,1005]), ([283,649,650,84,137,80],[1526,996]), ([272,275,80,92,84],[1526,103]), ([504,265,108,506,650,80,110,84,100,360,648,35,96,216,677,98],[1526,1022]), ([704,528,98,100,506,80,650,35,672,218,20,96,108,110],[1526,1036]),
  ([88,304,307,84,80],[1526,178]), ([168,704,650,84,506,675,531,35,371],[1526,1047]), ([18,506,16,20,32,705,169,136,35,371,531,84,98,197],[1526,1053]), ([88,218,80,307,84,16,675,92,707,531,506,217,195,650],[1526,845]), ([531,506,137,84,505,80],[1526,994]),
  ([704,99,17,506,650,652,508,220],[1526,1111]), ([137,371,80,362,361],[1526,1039]), ([137,649,707,80,168,505,195],[1526,670]), ([31,707,650,80,92,649],[1526,774]), ([21,289,80,84,290],[1526,1124]),
  ([20,675,648,506,650,16,216,18,531,80,360,707,265,504],[1526,1141]), ([137,267,84,362,80,361],[1526,1151]), ([18,20,361,362,84,16,80,267],[1526,1152]), ([275,578,362,80,18,361,506,371,267,587,218,16],[1526,1175]), ([264,21,80,362,267],[1526,1212]),
  ([94,46,672,84,32,34,36,80],[1526,1214]), ([46,672,34,19,80,218,32,650,36],[1526,1216]), ([707,168,84,675,218,650,28,136,80],[1526,1238]), ([704,33,94,220,92,80],[1526,1248]), ([20,304,307,290,18,16,80],[1526,1249]),
  ([196,19,264,80],[1526,1269]), ([196,19,506,80],[1526,1270]), ([33,19,80],[1526,1272]), ([99,19,220,364,80],[1526,1273]), ([505,94,19,97,34,506,508,46,80],[1526,1276]),
  ([19,650,92,97,34,649,652,44,80],[1526,1279]), ([528,32,36,44,84,194,92,34,80],[1526,1283]), ([506,264,19,80,197,220],[1526,1286]), ([19,195,506,197,220,97,80],[1526,1287]), ([530,19,36,195,220,34,80],[1526,1300]),
  ([531,19,195,265,80],[1526,1301]), ([304,307,290,218,80,16,18],[1526,1306]), ([506,169,709,216,265,84,19,360,34,648,80,100,98,96,652,44,179],[1712,327,1558]), ([507,672,709,19,34,194,44,508,179,37],[745,52,39,15,1619,1712,37,36,35,499,592,1580,912,351,466,533,1572,484]), ([19,648,194,44,508,179,37],[745,52,39,172,154,258,240,1619,1637,1642,307,294,1605,1627,238,37,36,35,499,1712,15,221,1570,1576,960,904,1723,326,1558,1722,1649,357,1555,1239,1475,1546,1535]),
  ([288,18,16,648,80,362,290,218,194,37],[745,52,35,36,37,172,152,1581,1642,1563,1641]), ([648,194,44,508,179,37],[1619,745,307,294,258,240,238,172,154,152,52,39,37,36,35,1637,1642,1724,1590,1725,812,807,584,153,74,267,90,1046,1595,1699,66,565,147,1673]), ([289,16,18,269,192,80,434,362,106,290,100,98,96,292,37],[152,153,90,837,764,1046,1699,1595,66,565,147,1673]), ([506,505,32,34,137,168,84,709,649,80,100,98,96,652,44,179],[497,334,1694,1239,1546,474,1679,1668,843,792]), ([505,32,34,137,168,84,709,649,80,100,98,96,652,44,508,179],[1728,592,912,351,533,474,792,1668]),
  ([32,34,257,137,22,168,84,176,288,16,305,649,80,28,102,100,98,96,194,44,508,179],[497,805,60,1674,627,607,826,819,745,499,422,1729,1583,474,1686,1668,120,792,489,389,592,604,403,782,425,1230,434]), ([33,137,84,176,285,649,80,100,98,96,652,37],[936,476,1686,120]), ([168,84,20,176,259,16,18,194,44,508,179,37],[745,172,52,35,36,37,154,258,238,240,307,294,1619,1726,497,812,1727,39,152,1581,819,1605,293,499,1673,143,283,66,65,1731,1730,1055,479,1686,120]), ([650,32,169,16,360,18,649,80,28,434,362,290,218,194,44,37],[745,499,52,258,238,35,36,37,172,152,497,812,1727,1563,1623,545,769,1581,1569,471,484,489,527,843]), ([16,360,18,194,44,508,179,37],[1726,497,627,812,1619,1605,745,307,294,258,240,238,172,154,152,52,39,37,36,35,499,1727,1563,693,38,1623,90,1638,1732,545,364,769,1040,336,1733,491,1546]),
  ([651,709,649,652,44,179,37],[936,481,491,1546]), ([17,650,573,649,80,290,104,218,100,98,96,652,220,44,508,179],[497,11,135,462,463,1661,1673,703,792,705,837,615,389,843,592,1658,322]), ([194,44,508,179,37],[745,52,172,258,499,35,36,37,39,152,154,238,240,1619,1726,497,812,826,627,1735,1736,1642,1734,466,1712,15,221,1570,1573,467,1668,1576,1555,792,705,1475,389,1535,592,326]), ([19,100,96,144,652,32,34,168,649,650,506,218,44],[497,1213,464,326,466,1665,1658,792,843]), ([177,80,18,364,292,220,16,98,195,37],[152,37,35,257,171,51,239,38,153,1563]),
  ([84,93,80,197,709,144,652,32,34,168,16,649,44,508,179,37],[1737,421,398,358,330,52,37,497,1213,35,258,238,172,51,498,1738,1739,764,152,837,1475,171,1581,307,293,422,257,1672,1673,1670,229,1702,82,147,1729,404,1563,782,425,840,434,430,406]), ([85,371,267,80,18,104,100,96,16,98,195,37],[257,171,51,138,1046,1150,1638,1563]), ([80,197,709,144,652,32,34,168,16,649,44,508,179,37],[1737,51,358,498,52,35,37,1738,258,238,172,152,422,497,1213,421,306,257,171,1581,1739,1475,837,764,1741,1672,1673,1670,1740,229,284,1649,1643,82,1040,400,403,147,1729,406,782,785,425]), ([197,709,144,652,32,34,168,16,649,44,508,179,37],[497,1213,1737,498,358,51,52,35,37,1738,1742,328,17,468,472,504,527,792,843]), ([196,16,649,195],[497,498,51,629,1147,13,17,472,768])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s8 : List (List ℕ × List ℕ) := [
  ([81,707,18,16,649,195],[498,472,770]), ([144,32,34,168,16,649,44,508,179,37],[1737,1744,307,293,258,238,172,152,52,37,35,499,422,497,1213,498,421,358,306,257,171,51,1743,1738,625,1745,1581,1739,1475,837,764,1741,1672,1673,1670,229,284,1702,82,147,1679,1697,404,1563,330,782,425,840,434,429,406]), ([80,18,145,168,16,649,195,37],[497,1213,1744,499,615,52,35,37,489,1041,258,238,764,1475,172,152,498,358,257,171,1741,1670,1668,1655,474]), ([18,145,168,16,649,195,37],[1744,52,35,497,1213,37,172,152,499,615,837,498,171,51,1747,141,17,472,66]), ([145,168,16,649,195,37],[1744,52,35,499,497,498,257,51,615,1475,1748,464,1555]),
  ([19,33,650],[464,1712]), ([80,33,168,16,649,195,37],[498,1750,1744,52,37,497,1213,35,258,238,499,477,764,1475,703,172,152,358,257,171,1741,1670,1668,1655,474]), ([33,168,16,649,195,37],[1744,172,152,52,37,35,499,497,1213,498,171,51,477,837,1750,1751,141,17,472,66]), ([81,18,35,96,652,220,16,649,218],[17,1609]), ([18,35,168,16,649,195,37],[1744,52,37,497,1213,35,258,238,499,480,764,1475,705,172,152,498,358,257,171,51,1753,1741,1670,1668,1655,474]),
  ([168,16,649,44,508,179,37],[1737,1744,52,35,499,497,498,257,51,1749,1752,1746,480,1475,1754,464,1555]), ([35,169,16,649,195,37],[498,614,467,1744,258,238,172,152,52,37,35,499,497,1213,257,171,51,480,1753,769,1475,764,1741,1699,1623,226,1563]), ([21,84,80,18,169,106,104,220,16,98,195,37],[37,35,257,171,51,1699,1623,226,1563]), ([80,169,16,649,195,44,179,37],[1756,498,471,614,467,1744,307,293,258,238,172,152,52,37,35,499,422,497,1213,421,257,171,51,1581,1739,1475,837,764,1741,1757,1091,504,66,703,792,1041,144,489,1563,843,668,527,402,782,640,840,429,1591]), ([16,649,44,508,179,37],[497,1213,1737,498,358,171,51,1744,52,172,499,35,37,152,1755,467,614,471,1756,1758,328,141,17,1604,1745,386,504,66,1315,792,837,843,615]),
  ([649,44,508,179,37],[1737,498,358,171,51,497,1213,1759,460,666,322,462,463,808,1666,52,172,499,825,35,37,152,1736]), ([192,96,706,530,258,17,80,648,650,290,218,44,37],[11,1629,1213,808,806,625,52,172,499,37,152,1628,73,1556,476,479,484,843,530,1239,1155]), ([305,100,98,220,504,216,96,706,288,674,94,84,80,648,44],[1327,753,1572,621,1598,499,723,691,624,530,484]), ([220,504,216,96,706,306,288,674,94,84,80,648,44,37],[36,37,1762,572,797,172,152]), ([504,216,37,96,706,306,288,674,94,84,80,648,44],[1763,52,621,572,1327]),
  ([96,706,530,306,674,258,17,80,648,650,290,218,44,37],[11,1629,462,1761,50,357,1764]), ([17,80,168,648,195,44,37],[498,358,171,51,11,652,135,322,462,1661,1629,1659,1649,1658,1765,35,52,629,621,572,50,1327]), ([264,196,16,80,362],[813,1704,1640]), ([304,196,16,80,195],[358,1711,171,51,572,1721]), ([361,196,16,80,195],[358,1711,421,257,51,256,817,814,609,585,1703]),
  ([196,16,80,168,648,195],[498,358,257,171,1767,1378,1768,1769,1639,170,1122,622,597,817,585,1662,1648]), ([289,106,100,98,96,292,16,80,168,195,37],[152,306,257,171,51,170,1113,153,1475,837,764,1555,1741,1670,1673,1595,147,177]), ([192,46,34,706,216,530,84,19,360,265,100,98,96,652,80,648,506,44,179],[1712,625,843,1558,1239]), ([360,265,80,168,648,195,44,179,37],[1766,1770,172,52,35,36,37,258,238,1771,152,499,498,358,257,171,51,1639,797,1721,1712,15,221,326,466,1720,1576,1658,904,1572,479,484,1772,357,1379,1558,624]), ([361,100,98,96,364,16,80,168,195,37],[238,257,171,51,256,239,1475,764,1555,1150,1670,1702]),
  ([80,168,648,195,44,179,37],[257,1766,1770,52,258,35,36,37,1774,1773,1322,1704,1640]), ([704,192,46,34,32,81,650,506,44],[1038,530,625]), ([704,46,44,34,32,706],[530,624]), ([672,196,30,20,18,16],[503,621]), ([196,305,30,81,648,290,218],[9,13,17,1597,1778,1327,50,842,808]),
  ([192,46,34,32,4,305,100,96,288,20,18,16,81,648,650,506,44],[468,328,1776,1598,332,527,364,843,1239]), ([46,34,44,32,4,305,100,96,288,20,18,16,81,648,650,506],[1780,357,1598,1038,1777]), ([305,220,81,648,650,506,290,218,44,37],[37,36,35,9,13,17,1597,468,1779,172,499,1604,1327,753,1617,886,479,484,1781]), ([220,81,648,650,506,290,218,44,37],[17,141,13,9,35,36,37,1782,752,1602,172,152]), ([81,648,650,506,290,218,44,37],[9,13,141,17,468,1783,52,752,1779]),
  ([196,305,20,18,16,169,80,648,195],[498,257,1767,1769,1639,170,1113,644,1196]), ([289,20,18,16,169,290],[1113,565,144,177]), ([137,104,100,98,96,305,288,16,169,80,362,290,218,37],[580,545,1566]), ([217,176,364,220,305,288,20,18,16,169,80,648,362,37],[35,50,999,1475,1245,1640,1639]), ([305,20,18,16,169,80,648,195,37],[171,1786,257,51,1785,52,172,258,35,36,37,152,1739,1787,1788,1566,256,1091,1475]),
  ([304,18,16,80,195,37],[171,51,1721,1768,52,172,35,36,37,152,797]), ([18,16,169,80,648,195,37],[257,171,51,1790,1789,19,225,140,226,1639,1767,1683,52,1322,35]), ([19,648,195,44,179,37],[51,171,358,498,1784,1775,257,15,1711,222,326,466,16,327,52,499,1718,36,37,1717,917,1645,1678,1722,624]), ([305,100,98,96,220,504,216,288,84,17,80,648,650,506,44],[462,1327,753,1680,1598,1762,1677]), ([220,504,216,288,17,648,195,44,37],[51,11,171,358,498,1784,35,36,37,1793,1556,831,152,572,172]),
  ([304,196,17,80,195],[831,572]), ([44,508,37,179],[1737,51,171,358,498,1760,1784,1775,1792,1791,11,462,136,12,323,1794,52,1795,1327,621,1680]), ([196,288,216,195,648,17,80],[498,462,51,11,1795,1327,621,1680]), ([195,169,648,17,80,506,96,108,98,37],[323,51,171,12,136,1797,52,172,37,152,1684,1556,1007,778,753,1008,707,174,316,5,362]), ([169,648,17,80,508,179,37],[1796,346,322,342,344,343,323,1798,745,52,172,258,37,39,152,154,1684,11,12,1556,136,1007,778,1545,753,256,239,1008,816,707,108,174,1687,316,5,100]),
  ([361,258,104,100,364,96,98,37],[256,239,837]), ([197,168,17,80,508,179,37],[1796,346,342,344,343,52,172,258,37,39,152,154,1684,11,1556,135,1629,1673,1635,1800,1545,357,345,837]), ([648,17,37,80,508,179],[1799,1801,745,51,171,652,11,808,1629,50,1797]), ([196,649,80,192],[1147,629]), ([17,80,508,179,37],[1796,346,342,344,343,322,1802,497,1803,52,172,258,1801,37,39,152,154,463,323,1684,11,12,1556,136,498,1007,778,1545,753,816,239,1008,108,707,1687,174,316,5,100]),
  ([360,84,288,216,169,362,290,104,218,100,16,80,506,96,108,98,37],[1563,326,327,1570,1644,1020]), ([84,288,216,169,192,362,290,104,218,100,364,16,80,506,96,108,98,37],[1805,222,226,239,1702,1475]), ([288,216,37,169,192,362,290,104,218,100,364,16,80,506,96,108,98],[1806,15,138,142,1563,580,1800,66]), ([216,169,192,362,290,218,100,364,292,16,80,506,96,108,98,37],[152,1807,140,153,1786,1040,15,222,326,327,1570,1650,1020]), ([169,192,578,434,102,362,290,218,364,292,220,16,80,506,96,108,98,37],[238,152,37,1808,38,1623,16,545,693,1040,1581,1786,66,364,286,330,331,402,782,840,427,433]),
  ([217,168,192,578,434,102,362,106,290,218,292,220,16,80,506,96,108,98,37],[152,37,38,1623,693,1475,1040,1555,1180,1672,1581,1649,1673,229,284,330,82,147,334,404,782,840,433,425]), ([361,168,362,290,218,100,364,16,80,96,98,37],[1642,1774]), ([19,360,216,168,192,362,218,100,80,506,45,508,37],[342,344,343,15,326,1555,1570,1644,1475,1020,345]), ([192,578,434,102,362,290,218,364,292,220,16,80,506,45,508,37],[238,152,37,342,344,343,1809,1810,1811,1812,1563,1771,1727,812]), ([197,80,508,179,37],[1804,1796,346,342,344,343,52,172,258,307,422,37,39,152,154,240,293,294,411,1813,170,50,256,1563,15,326,1570,1644,1309]),
  ([80,508,179,37],[1796,346,1804,1814,745,1744,1711,1770,1791]), ([196,18,16,81],[745,1744,51,171,498,17,141,468,752,1779]), ([505,192,24,20,104,100,81,506,45,508],[324,320,342,343,345,332,837,66]), ([195,288,24,20,216,104,100,81,506,45,508],[342,343,320,324,1602,753,328,344,918,798,1817,802,1008,744]), ([192,20,216,290,81,506,45,508,37],[320,324,1816,52,37,172,152,141,1597,1818,342,343,1602,753,328,344,918,258,1817,816,802,1545,1007,1008,239,1800,707,108,66,174,101,729,5,100]),
  ([508,179,37],[1796,343,344,342,346,1815,328,320,324,1816,52,172,37,39,152,154,1604,17,141,1597,918,1602,1819,256,357,1545]), ([81,196],[745,358,320,324,1816]), ([16,196,37],[745,358,1821,1711,1744,1770,1791]), ([217,17,196],[1821,745,50,659,808]), ([216,196,80,195,288,17],[1797,497,1803]),
  ([196,37],[745,51,171,1821,1822,11,1629,1823,1824]), ([649,195,17,80,37],[1825,52,51,172,171,135,1635,11,1629,498,462,358,322,35,36,37,152,1556,359,1820,499,258,497,666,463,837,1800,1649,1661,1659,1658,615,485,477,480,594,843,737,344,1545,373]), ([168,258,192,195,17,80,37],[1825,52,36,35,258,37,172,152,1800,837,1826,51,171,135,1635,11,1629,358,322,1556,359,1820,1766,1649,344,345,594,373,1545]), ([169,195,17,80,37],[1826,1825,52,51,172,171,135,1635,11,1629,35,36,37,152,1556,498,358,359,323,1798,1793,344]), ([195,17,80,37],[1825,172,152,52,37,36,35,359,258,51,171,358,11,1556,135,1629,1635,1826,1828,1766,652,1827,344,1800,357,1684,1545]),
  ([361,194,37],[1825,359,1820,52,36,35,258,172,256,1406,571]), ([216,194,37],[1830,1825,359,1820,928,258,238,52,35,37,36,941,1415,1237,92,170,812]), ([194,37],[1825,359,1820,258,238,52,37,36,35,1831,50,38,812,92]), ([289,217,80,37],[1825,52,1832,51,171,258,238,257,1623,1829,37,36,35,172,1771,1786,16]), ([169,217,80,37],[1833,50,1825,307,293,52,36,35,37,359,1820,38,61,804,1832,358,1829,172,258,51,171,257,421,306,1813,238,1623,498,152,499,422,1809,16,545,339,336,406,1581,1788,56,471,399,504,618,792,948,843,785,668,527,640,782]),
  ([217,80,37],[1832,1829,498,421,358,306,257,171,51,1825,359,1820,307,293,258,238,172,152,52,37,36,35,499,422,50,38,693,1623,1813,1475,61,1640,1638,804,1833,1834,1811,1673,1810,1555,1674,143,283,339,336,406,1581,400,66,1639,474,403,1749,1668,785,792,425,843,782,1697]), ([192,19,168,80,37],[1832,498,466,358,326,1658,1825,52,35,257,1570,1720,51,1555,1665,1712,36,1829,258,37,171,1811,1835,421,306,359,1820,307,293,499,172,1813,1475,618,810,1314,1535,948,1239,904,914,513,1777,484]), ([168,288,80,37],[1835,1832,1829,498,358,257,171,51,1825,172,152,52,37,36,35,499,359,258,1811,1563,1712,15,326,1570,466,1720,1658,1836,497,1309,1379,904,799,1645,1572,344,1777,484]), ([19,288,80,37],[1837,1835,1832,1829,498,358,257,171,51,1825,172,152,52,37,36,35,499,359,1712,15,222,327,1570,467,466,1805,917,904,339,344,1223,1572,1777,484]), ([288,80,37],[1835,1832,1829,257,171,51,1825,359,1820,258,238,172,152,52,37,36,35,1837,1838,1581,1739,1791,1563,1787,92,497,226,1091,810]),
  ([80,37],[1832,498,358,257,171,1825,258,238,52,37,36,35,172,1829,1835,1839,170,153,1771,1475,764,140,565,1640,1046,1786,1091,327,467,466,1720,917,904,594,1223,1680,617,695]), ([37],[1825,52,172,359,499,35,36,37,152,1832,51,171,358,498,1840,328,320,324,17,141,468,1604,1597,1818,1784,497,472,1745,1753,386,66,504,1315,837,792,615,843]), ([136,176,309,677,649,18,290,100,98,96,16,81],[1841,1821,52,499,137,1609,497,141,172,177,185,149,157,786,948,491,489,468,1041,504]), ([32,651,176,269,649,100,98,96,364],[1841,970,949,92,243]), ([304,34,32,18,20,24,100,98,96,16,292],[1841,688,1602,157]),
  ([34,677,32,674,648,18,20,24,288,100,98,96,216,16,197],[1841,499,172,1844,1327,710,1258]), ([35,30,136,177,194,648,18,20,100,98,96,216,16,81],[1821,499,359,1056,339,479,340,328,883,527,626,534]), ([32,34,674,194,648,18,20,24,288,100,98,96,216,16,197],[172,1844,1845,1327,619]), ([33,651,194,288,100,98,96,197],[499,359,172,478,149,336,1359]), ([651,194,648,18,20,24,288,100,98,96,216,16,197],[1841,499,172,1055,1848,1844,1327,942,619,616,486,509]),
  ([34,32,30,194,648,18,20,24,288,100,98,96,216,16,197],[172,1847,1844,503,1327]), ([35,177,650,194,648,18,20,100,98,96,216,16,81],[468,1821,499,359,1056,339,479,340,328,883,626,1038,534]), ([33,30,648,18,20,24,288,100,98,96,216,16,197],[499,172,149,476,1602,886,1327]), ([706,673,529,176,110,108,35,194,648,98,96,216],[535,691,627,882,357]), ([194,648,18,290,288,100,98,96,216,16,81],[137,141,1821,499,359,1849,468,1852,1850,1056,339,479,1851,328,918,886,1853,1038,527,882,332]),
  ([707,673,529,195,648,18,216,16,81],[498,358,770,1038,332,882]), ([111,648,507,651,288,100,98,96,216,197],[1841,359,498,1848,1450,499,1055,172,494,1326,903,1327,882,570,1157,182,186,157]), ([704,304,110,32,507,651,100,98,96,197],[1841,498,570,499,1055,359,172,626,1157,536,186,354,157,182]), ([505,110,648,32,34,194,507,98,96,508],[1841,357,903,627,787,355]), ([673,648,507,651,288,100,98,96,216,197],[1841,359,498,499,1055,1848,1856,1858,1450,1327,882,1857]),
  ([672,32,651,100,98,96,652],[1841,1055,498,942,619,616,486,509]), ([19,288,100,98,96,216,81],[1841,1821,499,307,258,464,324,498,1848,1860,1859,497,970,812,571,949,1843,243,302,244,941,186,1237]), ([651,507,677,269,649,100,98,96,197],[1841,359,1056,976,499,258,970,1843,948,485,495,510]), ([504,529,305,216,288],[753,778,1007,1008,707,174,316,5,362]), ([363,361,34,269,192,32,98,96],[1841,257,823,584,1463]),
  ([177,364,370,361,34,192,32],[1841,244,581,1154]), ([16,362,20,361,169,34,192,32,96],[1841,580,222,1213,1091,1245,814,810,258,1457,1865,1247,1472,86]), ([705,305,504,288,648],[1598,844,1568]), ([218,675,650,17,217],[12,1661]), ([109,507,144,508,277,34,32],[1841,344,354,106]),
  ([101,304,264,309,269,34,32,364,292,84,168,80,17],[1841,242,156,87,180,166,1659,135]), ([100,504,108,648,216,705,530,96,674,110,192],[1213,1258,795,882]), ([194,264,304,101,34,32,364,292,84,168,80,17,192],[812,571,1870]), ([195,649,101,504,34,32,218,168,650,17,192],[1841,1661,622,172,156,499,359,52,11,462,460,1213,171,358,652,135,1629,322,806,1659,1658,1649,70,569,696,487,489,180,1294,1863,685]), ([145,110,288,305,709,194,649,101,504,34,32,652,508,364,220,674,84,168,650,17,98],[1841,242,462,460,487,42,615,247,1545,1237,956,787,322,1658,1649,1294,685]),
  ([144,269,42,101,34,32,292,84,168,80,17,192],[1841,156,786,88,1659,166,135]), ([649,101,504,34,32,218,168,650,17,192],[1841,1661,622,172,156,258,242,499,359,52,11,460,1213,1873,812,571,627,1875,489,161,1874,180,182,1659,166,135]), ([304,309,101,34,32,292,84,168,80,17],[1841,156,180,182,1659,166,135]), ([109,528,194,34,32,508,84,80,17],[1841,344,1447,1716,322]), ([194,101,504,34,32,218,168,650,17,192],[1841,1876,1661,622,258,242,499,359,172,52,618,11,460,1213,812,571,627,1875,42,161,247,1877,1867,1327,1545,1237,710,712,956,1878,534,536,1677,592]),
  ([101,504,34,32,218,168,650,17,192],[1841,1661,622,258,172,52,11,462,460,156,1876,1879,171,358,652,135,1629,322,806,70,1659,1658,1649,42,247,569,180,1867,1327,1545,690]), ([648,216,504,305,195,34,84,650,17],[1841,358,322,460,171,1629,1863,1650,462,1867,1327,1677,1680,690]), ([216,504,305,195,34,32,218,650,17],[1841,358,322,11,460,171,1629,1824,1863,359,1647,1650,686,685,799,1881,497,463,1880]), ([504,305,195,34,32,218,650,17],[1841,358,322,11,460,171,1629,135,462,1882,50,1823,1868,12,1213,52,172,499,618,1659,1658,1649,1880,698,697,1867,789,489,546,512]), ([305,195,34,32,218,650,17],[1841,358,322,11,460,171,1629,135,462,1883,357,1657,323,1661,1659,1658,1666,1649,622,618,625,594,52,172,359,499,733,755,591,349,1239,535,696,489,710,1327]),
  ([195,34,32,218,650,17],[1841,11,462,460,171,358,135,322,1884,1795,831,52,172,359,499,568,180,155,156,157,1540,1213,483,1647,1695,1646,1657,50,1705,882]), ([99,92,32,648,216,504,194,34,84,650,17],[1841,745,499,359,258,52,462,460,241,483,1228,1647,1705,956,882,353,1695]), ([96,98,100,32,309,304,292,34,218,80,17],[1841,11,1167,1556,135,157,1690,180]), ([92,100,32,648,216,504,304,194,34,218,650,17],[1841,570,745,499,359,172,11,462,460,1886,1887,342,155,482,1716,182,1705,352,1633,882]), ([97,309,304,507,32,197,34],[1841,359,172,155,352,182]),
  ([304,98,507,32,194,34,218,80,17],[1841,745,172,11,570,1889,1887,156,180,182,1690,166,135]), ([672,677,94,96,100,98,652,34,84,80],[1841,1680,1258,710]), ([177,261,144,289,291,32,292,34],[1841,168,158,72]), ([289,291,96,100,98,507,32,194,34],[1841,745,359,172,170,1169,807,816,596,1869,1892,374,346,592,106]), ([144,146,288,504,291,305,32,192,96,98,194,34],[1841,627,805,807,620,745,499,422,172,510,72,59,484,159,406,537,973,485,1867])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s9 : List (List ℕ × List ℕ) := [
  ([93,587,578,16,288,504,305],[401,398,426,425,404,782]), ([81,136,650,218,675,16],[17,468,464,504]), ([87,587,584,16,578],[400,397,425]), ([81,650,218,675,16,217],[21,1896]), ([109,579,584],[421,745,422,359,606,336,344,406,417,431]),
  ([146,32,34,144,96,192,579,584],[1841,421,805,807,1899,745,422,307,606,72,59,299,408,435]), ([147,96,579,584],[1899,421,745,422,606,604,416,435]), ([178,32,96,217,579,584],[1841,1901,421,50,816,1213,1899,745,52,940,959,1900,109,546]), ([32,96,217,579,584],[1901,421,745,422,606,1902,411,408,431]), ([289,169,290,18,16],[140,1786]),
  ([136,93,506,290,707,675,531,218,217,650,16],[330,326,1898,364,1664,20]), ([93,506,290,707,283,675,259,531,307,218,217,650,16],[1898,326,330,1721,1905,545,23,1686,334,1669,1594,1867,470,526]), ([530,217,32,97],[1841,50,597,52,359,30,40,342,773]), ([46,144,34,44,136,20,168,80,92,192,650,32,16],[1841,776,843,1044,1658]), ([196,168,80,192,16],[745,1803,1770]),
  ([168,80,92,217,32,97,16],[1841,1907,846,50,967,1649,19,23,1909,52,359,499,40,482,30,342,1908]), ([291,46,97,197,217],[1841,52,30,25,172,171,165,1275]), ([505,29,97,169],[900,331]), ([97,197,652,169,80,217,16],[1841,359,172,52,50,846,482,25,30,40,698,342,16,545,20,776,843,967,1907,364,1044,504,471,1911,1721,1904,1912,1867,1678,401,330,421,352,1275]), ([146,46,217,704,507,96],[1841,358,50,620,598,1213,626,745,359,1056,422,52,976,510,532,546,344,346,409,381]),
  ([45,178,108,589,541,98,288,504,305,580,96],[409,381,435,410,782]), ([46,217,704,288,504,305,507,29,18,20,136,96,16],[1841,358,50,607,620,598,1213,745,359,1056,422,976,1914,998,354,592,776,973,504,1158,470,468,1915,1777,1678,401,1901,416,782,381,418]), ([217,675,707,650,704,587,577,589,177,147,288,504,305,507],[358,745,422,418,52,976,48,1868,1898,1895,1678,1233,466,1305]), ([28,18,92,16,218,528,707,650,704,531],[1305,363,17]), ([29,92,595,578,577],[402,400,1676]),
  ([19,218,672,650,46,34,32],[1841,464,1706]), ([16,18,218,528,707,650,704,587,595,531,578,577,288,504,305],[1895,1919,1918]), ([648,577,192,177,44,147,288,504,305,507,96],[1841,976,358,745,422,603,607,407,430,611,359,1056,443,773,418,627,823,620,592,354,353,499,1867,536,484,1158,1777,776,1917,1863,1327,1450,853,1920,1921,9,11,462,1680]), ([17,218,675,650,649],[1661,463]), ([169,28,16,587,578,577],[602,399,426]),
  ([16,587,595,578,577,288,504,305],[1895,1919,1924,1676,403,397,426]), ([219,177,147,288,504,305,507,96],[1841,358,745,359,353,52,976,47,48,1450,1863]), ([100,17,102,177,44,147,288,504,305,507,96],[1841,1926,358,745,359,592,354,353,1056,499,976,1450,1863,50,998,620,607,435,782,1922,495,789,1923]), ([649,650,101,84,80,17,177,34,32,194],[745,258,242,499,172,497,615,463,812,1875]), ([217,101,17,218,147,34,507],[358,745,258,242,11,9,172,976,50,998,12,812,1875]),
  ([648,216,84,80,17,147,288,504,305,507,96],[1841,358,745,359,592,354,353,1056,499,1867,1327,626,536,1326,619,710,462,1680]), ([17,102,177,44,147,288,504,305,507,96],[1926,358,745,359,1056,499,976,9,11,1927,1929,1930,495,1928]), ([649,38,102,177,44,147,288,504,305,507,96],[1931,358,745,359,592,354,1056,499,422,976,497,615,611,607,443,430,435,782,418,1925]), ([584,102,178,108,194,96],[606,435]), ([102,177,44,147,288,504,305,507,96],[358,745,359,592,354,422,1933,782,420,407,1922,1932]),
  ([577,177,44,147,288,504,305,507,96],[1841,358,745,422,1934,416,307,296,1926,359,1056,499,976,420,412,611,607,1922,443,430,485,495,1925,776,1923]), ([649,587,584,578,218,177,147,288,504,305,34,652,32],[1841,497,485,615,495,776,1923,1897,1895,427,1896,472]), ([16,192,707,650,46,648,587,584,578,218,288,504,305,507,96],[1841,1867,358,745,359,1056,976,1897,1895,427,17,468,464,1205,526,1327,21,1916]), ([192,707,650,648,584,578,218,147,288,504,305,507,96],[1841,358,745,499,359,354,1867,626,592,353,536,484,976,422,307,606,800,1056,1937,9,11,1930,998,1868,776]), ([17,216,648,218,147,288,504,305,507,96],[9,11,1930]),
  ([177,44,147,288,504,305,507,96],[1841,358,745,359,592,354,353,1056,499,422,307,258,52,976,1926,1934,301,416,1935,782,606,800,1936,1867,626,536,484,925,1777,1938,50,256,1863,1327,1237,1450,619,710,1920,873,1329,811,1939,1682,17,468,503]), ([193,648,147,288,504,305,507,96],[1841,358,745,499,359,354,1867,626,592,353,536,494,484,1056,258,52,976,50,256,1863,1327,1237,1450,619,710,873,1329,811,242,47,1939,1920,1682,17,468,503]), ([176,648,147,288,504,305,507,96],[358,745,359,1056,976,499,354,1867,626,592,353,536,484,422,1941,607,598,1915,1777,816,611,494,307,52,381,109,296,416,47,1938,782,412,443,430,1925,1939,1929]), ([648,147,288,504,305,507,96],[358,745,359,592,354,353,422,1941,598,607,1915,1942,1940]), ([147,288,504,305,507,96],[1841,358,745,359,1056,499,422,307,52,976,353,354,592,1943,497,598,611,816,826,607,1915,1940,381,109,391,296,416,47,484,494,489,776,443,430,1923,1925,1895,782,1229,472,1896]),
  ([584,92,587,578,80,16],[1897,427]), ([587,578,108,80,16,145,176,597,98,288,504,305,580],[1895,1945,782,412,1925,444]), ([586,108,145,176,589,288,504,305,507,96],[358,745,422,307,976,800,434,782,412]), ([579,179,217,145,288,504,305,507,96],[358,745,422,976,1903,415,782]), ([29,80,577,92,587,578],[402,400,428]),
  ([80,577,92,587,578,16],[1949,1924,428,403,397,426]), ([101,146,361,405,34,197],[1841,258,172,242,156,247,273]), ([100,648,677,530,24,674,20,704,706,18,197,98,16,288],[1841,52,723,691,1165,697,1845]), ([145,649,96,706,652,580,577],[420,625,1213,489,615,413,535]), ([145,580,594,577],[420,610,1213,603,413,412,444]),
  ([218,32,34,649,650,136,28,144,81,16],[1841,468,464,527,17,1896,364,702]), ([137,506,505,587,578,577,16],[332,334,1950]), ([706,110,176,108,96,192],[1213,625,535]), ([505,587,578,577,16,35],[420,909,1956,796,1950,1821,324,52,359,499,30,339,340,479,1055,468,1957,328,527]), ([219,220,35],[30,51,34,940]),
  ([28,136,587,578,577,16,35],[1958,420,426,398,1950,1821,52,359,499,30,32,1056,339,479,1055,324,468,527,691,1957,33,480,1959,17,1896,364,1871]), ([29,587,578,577,35],[401,1949,1821,328,52,359,30,1056]), ([587,578,577,16,35],[420,1213,1958,1961,1960,404,1950,1821,52,359,499,30,32,1959,339,479,1055,1056,17,13,1753,21,468,918,886,882,691,1038]), ([81,28,137,197,98,16,35],[359,52,30,1056,499,1055,479,339,1959,32,332,17,13,468,472,21,918,886,882,691,1038]), ([217,80,92,168,137,197,192,35],[359,339,52,1959,32,30,1213,33,23,1040,1649]),
  ([176,672,80,92,168,650,110,108,218,100,96,192,16],[1213,1258,1665,1040,1957,1649,1658,19,470,886]), ([529,705,648,504,216,80,144,92,168,650,110,108,218,100,96,586,577,16],[420,609,605,1232,422,172,1213,882,1258,1665,1965,407,430,149,150,1863,1250,1581]), ([528,80,28,92,108,218,100,96,98,16],[1644,15,19,918]), ([704,80,28,92,197,16,35],[359,52,30,1056,499,1055,691,1223,1305]), ([649,80,92,137,197,192,35],[499,52,30,1055,479,359,339,1679,480,1957]),
  ([28,144,92,168,137,586,577,16,35],[420,609,499,52,30,1055,479,359,339,258,235,1959,32,1213,1013,1963,1964,1967,1968,1969,1966,730,340,1667,1965,19,232,904,1640,809,89]), ([505,80,92,168,137,197,192,16,35],[1969,1964,499,52,30,1055,479,359,339,258,235,1959,32,1213,1013,730,340,1667,1965,19,232,904,1640,809,89]), ([176,648,216,80,92,168,137,650,110,108,106,218,100,96,192,16,362],[1213,1040,764,1965,1649,1696,19,904,1640,809,89]), ([304,18,33,80,218,100,96,292,192],[149,1213,1250,1581]), ([137,578,577,16,35],[420,1962,609,605,52,30,1232,359,1056,499,1055,479,339,258,235,1959,32,422,172,1213,1013,602,404,403,1676,1954,1970,328,1964,1969,1971,1972,407,430,1750,150,1973,1867,1863,1327,1689,1644,224]),
  ([672,216,648,144,80,92,168,586,577,16,35],[420,609,605,52,30,1232,359,1056,499,1055,479,339,1959,32,422,172,1213,1258,1965,1665,407,340,430,150,1973,1867,1863,1644,1689,19]), ([39,594,108,580,436,577],[420,610,1213,296,407,444]), ([176,80,92,168,136,650,110,108,218,100,96,192,16],[1213,1040,1041,1957,1649,1658,19,1044]), ([29,578,577,16,35],[1974,420,1962,609,605,52,30,1232,359,1056,499,1055,479,339,1959,32,422,307,172,402,401,1919,328,1954,1976,430,1977,1750,1973,340,150,28,477,802,1161,1975]), ([80,288,504,216,92,18,33,28,108,218,100,96,292,192,16],[1213,1967,1973,1863]),
  ([177,92,33,28,136,652,508,292,220,192,16,35],[30,1055,1750,479,339,1959,32,33,480,340,150,1979,17,468,1896,364,527,1871,691]), ([92,33,28,136,106,652,508,292,220,192,16,35],[30,1055,1750,479,339,1959,32,1213,1013,1980,1040,1041,1957,364,1896,527,224,1977,470,1698,20,226,1680,904,1704,809,89]), ([176,18,28,136,650,110,108,106,218,100,96,192,16,362],[1213,1040,1041,1957,364,1896,527,224,470,1707,1680,471,20,226,904,1704,809,89]), ([80,288,504,648,216,33,28,136,506,650,110,292,220,192,16,35],[1750,1959,32,30,1213,1013,1973,1867,1863,1327,691,526,762,1258,1654,470]), ([33,578,577,16,35],[1841,1978,1974,420,1962,609,605,52,30,1232,359,1056,499,1055,479,339,258,235,1959,32,422,172,1013,1750,1981,398,1982,33,603,407,480,340,150,1983,17,447,612,448]),
  ([177,32,44,586,577],[420,609,422,605,603,407,430]), ([578,577,16,35],[420,1962,609,605,52,307,359,422,30,339,1232,1984,1985,434,412,296,430]), ([577,16,35],[1841,420,1986,421,745,613,52,422,30,940,411,604,408,415,449]), ([264,21,80,32,96,98,362],[877,1704]), ([80,28,528,32,193,194,16,35],[497,357,256,50,745,359,52,30,1056,499,1055,479,339,1959,32,31,1013,1967,326,918,224,1988,904,1688,619]),
  ([28,528,32,193,194,16,35],[745,359,339,52,32,30,31,799,1959,1989,17,642]), ([32,144,579,16,35],[1841,421,745,422,52,30,940,604,411,408,449,613,497,357,256,50,170,359,1056,499,1055,479,339,1959,32,31,1987,1013,432,606,1000,1990,330,328,1644,19,1027,1379,904,1689]), ([144,579,16,35],[1841,421,745,422,52,30,940,408,604,411,359,1056,499,1055,479,339,258,235,1959,32,31,172,1013,449,613,170,50,256,357,497,1991,149,1750,151,1854,1581,1867,1863,1237,1327,811,1689,89,1704]), ([264,21,80,106,100,96,98,194,362],[811,1704,89]), ([361,21,290,197,35],[1013,224,258,235,52,32,30,31,256,226,236,1670,764]),
  ([21,80,33,194,35],[745,52,30,31,499,1055,1750,1959,172,940,151,32,149,1581,258,235,1013,224,139,1699,1993,1994,1639,1237,480,841,20,1673]), ([217,288,80,33,579,16,35],[421,1995,745,52,30,31,499,1055,1750,1959,172,940,151,32,149,1581,1992,359,1056,479,339,258,235,1013,50,546,1362,841,812,819,571,1040,1041,90,120,185,1640,1638,1906,1702,1649,1639,545,769]), ([264,20,80,106,100,96,98,194,16,362],[811,1640,89]), ([361,80,33,579,16,35],[421,1995,745,172,52,30,940,151,499,1055,1750,1992,359,1056,479,339,258,235,32,31,1013,256,236,1247,1297,1041,764,1957,1664,1696]), ([288,80,33,579,16,35],[1998,1013,421,745,52,31,30,32,258,235,1995,1997,499,1055,1750,1959,172,940,151,149,1581,1996,1237]),
  ([80,33,579,16,35],[421,745,172,52,30,940,151,499,1055,1750,359,1056,479,339,32,31,1995,1999,170,1113,150,1904,1123,1659,1040,1041,1957,1664,147]), ([33,579,16,35],[421,745,52,30,940,359,1056,499,1055,479,339,1959,32,31,172,1750,151,2000,328,17,468,1963,1753,141,1597,527,1852,1362]), ([81,288,579,16,35],[2001,421,745,359,52,30,1056,499,1055,479,339,1959,32,31,1987,328,17,13,468,1963,1753,918,102,527,730,691,1000,883,1903]), ([706,265,194,35],[745,499,479,359,339,52,30,31,258,691,1379,627,1957,1387,1314]), ([177,705,648,265,145,508,364,35],[581,340,917]),
  ([705,136,18,20,80,579,16,35],[421,745,499,52,769,1013,31,30,32,258,235,1997,2001,1992,359,1056,1055,479,339,1959,1379,826,2004,1040,1041,764,1982,390,1044,262,330,1666,228,1692]), ([192,176,704,136,18,707,20,80,506,650,110,108,106,218,100,96,98,16,362],[1041,1982,1044,330,1678]), ([193,704,648,265,20,80,197,35],[359,52,30,1056,499,1055,479,339,1959,32,31,50,256,1309,904,1689]), ([136,18,20,288,579,16,35],[421,1013,745,52,31,30,32,258,235,2002,1997,2003,2001,1992,422,940,408,604,411,359,1056,499,1055,479,339,1959,1987,769,2005,2007,607,2006,431,33,581,340,794,904,1689]), ([177,704,265,20,80,145,652,508,364,220,35],[30,1056,1055,479,339,1959,32,31,33,581,480,340,904,1020,1689]),
  ([505,192,137,80,197,16,35],[359,52,30,1056,590,334,1971]), ([648,176,704,137,18,20,80,194,16,35],[1013,745,52,31,30,32,258,235,1997,2003,359,1056,499,1055,479,339,1959,2007,812,1040,1041,764,90,1696,2010,1700,1638,545,1691]), ([649,18,20,288,579,16,35],[2008,2002,2001,421,745,422,52,30,940,408,604,411,359,1056,339,32,31,1987,497,1969,607,2010,330,431,1000,918]), ([704,648,137,18,20,80,579,16,35],[1013,421,745,52,31,30,32,258,235,1997,1992,499,359,2009,2011]), ([18,20,288,579,16,35],[1013,421,745,52,31,30,32,258,235,2002,1997,1992,359,2008,2012,2013,1379,2004,764,2010,1696,917]),
  ([20,288,579,16,35],[2002,421,745,359,52,30,1056,499,1055,479,258,235,1959,32,31,1013,1997,2003,2014,15,326,466,1572,1658,467,16,222,904]), ([19,648,707,265,21,80,506,650,110,218,100,96,98,362],[224,326,466,1658,1572,16,226,904]), ([92,18,288,579,16,35],[1013,421,745,52,31,30,2001,2002,2015,1988,224,422,940,408,604,411,359,1056,499,1055,479,339,258,235,1959,32,1987,1644,1309,607,431,1000,730,340,2010,1667,1982,331]), ([216,360,648,288,579,16,35],[421,745,359,52,30,1056,1013,31,32,1959,499,479,1055,2002,2015,2001,1988,2003,2016,2017,330,224,1992,339,904,619,1572,1688,470,357,1239,1685]), ([217,90,84,21,80,145,106,218,100,96,98,220],[50,546,20,764,1671]),
  ([361,21,80,197,35],[1013,225,224,258,235,52,32,30,31,256,226,236,1671,764]), ([288,579,16,35],[1992,421,745,359,52,30,1056,499,1055,479,339,258,235,1959,32,31,1013,2002,2015,224,225,2019,2020,2018,497,480,812,819,120,1573,1686,2017,1982,330]), ([579,16,35],[421,745,52,172,258,359,499,31,30,32,235,339,479,1055,1056,1992,2001,2021,170,1169,566,1040,1041,764,1651]), ([290,275,194,675,707,531,197,371,106,100,96,289,16,35],[499,1055,359,1056,170,1213,1013,1046,1094,1651,1699,1750,1997,1786,1648,1691]), ([168,360,18,84,265,20,80,283,675,531,650,506,371,16,35],[1656,1691,1694,1686,917]),
  ([705,504,169,360,18,84,265,20,80,32,283,531,650,506,197,371,98,16,35],[917,1692,1686]), ([18,84,20,80,587,32,194,197,176,106,100,96,192,16,35],[1013,1213,1997,499,479,819,120,359,339,816,108,812,90,1041,1957,1040,1055,1056,52,1959,764,2022,1703,2024,654,2025,2006,614,2011]), ([84,20,80,587,32,194,197,176,106,100,96,192,16,35],[1013,1213,1997,499,479,1041,1055,359,1056,339,52,1959,2026,326,1665,1644,16,327,222,1020]), ([20,80,587,32,194,197,176,106,100,96,192,16,35],[1213,812,90,499,479,1041,359,339,1957,1040,1055,1056,52,1959,764,1013,1997,2027,15,1638,228,1150,262,2010,1700,1020,1969,918,330]), ([504,216,360,265,84,80,587,283,677,531,650,110,506,108,100,96,98,16,35],[2022,1688,1020,1686,1650,796]),
  ([80,587,32,194,197,176,106,100,96,192,16,35],[499,479,1213,819,120,620,359,339,1040,1055,1056,52,1959,764,1013,2028,224,225,1988,2020,1671,20,2029,2010,331,1982,327]), ([81,675,650,506,197,98,16,35],[52,1959,328,1963,1896]), ([194,197,176,106,100,96,289,16,35],[1841,170,1213,359,1056,499,1055,479,1041,2031,339,1957,1040,172,764,816,824,607,940,108,2023,151,1169,159,567,2030,208,783]), ([197,176,106,100,96,289,16,35],[170,1213,764,1113,1013,359,499,339,1056,479,1055,1040,1957,1041,2031,2032,171,1046,1651,1699,1750,1786,1664,1659,147]), ([196,289,16,362],[170,745,1821,597,1803,1767,171,1770,1720,1904]),
  ([19,531,80,195,506,197],[52,1717,1720]), ([531,20,80,195,506,197,289,16],[171,1113,2035,1904,1123,1649,1659,330,147,364]), ([80,195,96,289,16,35],[1013,2034,172,52,32,258,235,2033,150,359,340,236,499,480,33,1055,1056,479,339,170,1213,1021,2036,762,1020,877,1640]), ([195,96,289,16,35],[1013,2034,52,1959,171,2037,17,13,1597]), ([81,96,289,16,35],[2038,1013,2034,499,52,32,258,235,2033,480,33,1055,359,1056,1959,170,1213,328,17,13,468,1963,1846]),
  ([20,96,289,16,35],[2039,2038,1013,2034,359,52,32,258,235,2033,340,236,499,480,33,1055,1056,479,339,1959,170,1213,1997,904,1020,917,1689]), ([96,289,16,35],[1013,2034,499,479,359,339,258,235,52,32,172,170,1213,1056,1055,2033,33,480,236,340,150,2038,620,2039,2040,224,1988,1688]), ([289,16,35],[1013,2034,52,2041,30]), ([196,288,16,362],[745,1821,1744,1769,1767,1768,1639]), ([504,216,84,265,360,648,80,16,35],[1013,2042,2043,52,30,499,1055,479,31,32,904,1572,470,466,359,1056,339,1020,917,799,1650,691,526,330])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s10 : List (List ℕ × List ℕ) := [
  ([216,84,265,360,648,80,290,16,35],[1013,2042,2043,52,30,499,1055,479,359,1056,339,32,31,904,1258,1572,466,470,2044,357,340,2010,1040,1957,527,1664,331]), ([21,265,360,648,80,290,16,35],[1013,2042,2043,258,235,52,1959,32,30,31,224,2045,50,33,20,764,1670]), ([282,176,192,110,100,96,98],[120,818]), ([84,32,18,217,20,265,360,80,16,35],[1013,2042,2043,52,31,30,32,499,479,50,33,2047,1041,359,339,1957,1040,258,235,764,1055,1056,1959,2024,545,1692,2006]), ([217,20,304,265,360,80,195,16,35],[1013,2042,2043,52,30,359,1056,339,258,235,1959,32,31,172,50,33,1040,2035,1973,2048,1638,810,90]),
  ([192,176,26,18,216,20,265,360,648,80,16,35],[1013,2042,2043,52,30,31,499,479,32,904,1258,1055,359,1056,339,258,235,764,1040,1957,262,1700,2010]), ([193,20,265,648,80,197,35],[1379,2007]), ([265,360,648,80,195,16,35],[171,1013,2042,2043,52,30,499,1055,479,359,1056,339,1959,32,31,1639,2046,2049,904,2045,1258,15,228,2051,2050,340,1314,1020,1700,799]), ([266,264,106,100,96,98],[809,89]), ([267,264,362,16,80],[1640,1704]),
  ([264,80,106,100,96,98,16,362],[2053,2054]), ([361,80,195,16,35],[171,1013,2042,2043,52,30,499,1055,479,359,1056,339,258,235,32,31,256,236,1994,1041,764,1040,1957,1696,2035,1664,1245]), ([20,18,649,360,80,16,35],[1013,2042,2043,52,31,30,32,499,479,497,480,2047,258,235,2055,1055,359,1056,339,1959,769,2010,1686,1969,23,330,1020,918]), ([80,195,16,35],[171,1013,2042,2043,52,30,499,1055,479,359,1056,339,258,235,1959,32,31,2022,2055,2056,2052,497,480,764,1040,1957,2047,2035,2057,224,1670,1686,20,668,1982,1020,401,1650]), ([195,16,35],[1013,2042,2043,52,30,499,1055,479,359,1056,339,258,235,1959,32,31,2058,328,17,13,468,1963,1753,770,918,886,102,691,730,882,50,33,1982]),
  ([81,16,35],[2059,1013,2042,2043,52,30,499,1055,479,359,1056,339,258,235,1959,32,31,328,17,13,468,1963,1753,527,102,691,730,883,50,33,1982]), ([217,136,18,20,648,16,35],[2059,1013,2042,2043,2060,52,31,30,32,258,235,2055,2051,812,2003,499,1055,479,359,1056,339,1959,172,33,1041,764,1040,90,2006,1044,1638,1668,1692,1702,1973,1639]), ([176,136,18,20,648,16,35],[2061,2059,1013,2042,2043,2060,52,31,30,32,258,235,2055,2051,812,499,1055,479,359,1056,339,1959,2022,764,1040,1982,90,262,401,228,1649,1702,2044,331]), ([136,18,20,648,16,35],[1013,2042,2043,52,31,30,32,258,235,2060,2055,499,1055,479,359,1056,339,1959,2061,2062,236,340,904,1020,917,1689]), ([360,216,504,20,648,16,35],[1013,2042,2043,52,31,30,32,258,235,2060,2055,499,1055,479,359,1056,339,1959,904,917,1020,1689]),
  ([361,137,192,16,35],[2060,1013,2042,2043,258,235,52,32,30,31,236,1696,764]), ([18,20,648,16,35],[1013,2042,2043,2060,52,31,30,32,258,235,2055,2051,2059,2063,2010,2065,917,2064,2011,33]), ([19,648,707,265,80,650,506,362],[326,466,1223,1658,222,327,917]), ([217,21,16,35],[1013,225,224,2060,2042,2043,258,235,52,1959,32,30,31,50,33,20,764,1671]), ([648,16,35],[2059,1013,2042,2043,52,31,30,32,258,235,2060,2055,2003,499,1055,479,359,1056,339,1959,2067,2066,224,225,2020,2068,2044,357,340,2010,764,1982,1671,331]),
  ([21,16,35],[1013,2042,2043,52,31,30,32,499,479,2069,497,480,2047,258,235,764,2060,2055,1055,359,1056,339,1959,2022,224,225,2020,2068,1686,1671,467,1982,401,331,1644,1020]), ([19,675,649,80,650,218],[467,1665]), ([16,35],[1013,2042,2043,52,258,499,31,30,32,1959,235,1055,2060,2069,497,480,705,764,2070,2071,2057,769,1696]), ([649,80,35],[2072,497,1213,1803,52,499,30,1959,1055,705,1923]), ([508,216,169,673,100,94,218,98,96,80,35],[2073,2072,339,1056,322,1684,323,1645,882]),
  ([192,196,675,650,648,80,17],[745,808,573,629,1197]), ([675,673,100,650,218,98,96,80,35],[2072,462,2073,1661,1868,2074,359,745,1824,2075,170]), ([196,674,673,648,80,17],[745,1795,1823,622,1327,170]), ([193,705,529,673,648],[50,357,882]), ([110,220,650,218,98,96,80,35],[32,2072,462,11,2073,1572,2076,2077,359,339,1056,322,1684,1645,2078,1041,33,340,882]),
  ([196,84,80,17],[745,1823,171,1824,1629]), ([218,98,96,80,35],[2072,11,2080,52,499,479,1055,2079]), ([219,35],[51,1959,745,52]), ([80,35],[2072,2082,11,2080,52,31,30,2081]), ([35],[2072,2082,2083,9]),
  ([506,504,100,648,709,261,677,541,289,216,650,98,96,218,81,110],[1841,2084,17,9,13,1597,1821,172,1169,468,886,422,359,52,328,1318,882,1038,534,723,344,406,380,1892,567,514]), ([507,100,291,289,194,98,96],[2084,976,1893]), ([100,648,289,216,650,194,98,96,218,81,110],[2084,170,627,807,620,598,17,9,13,1597,468,1821,499,359,172,52,1169,2086,328,2085,332,1896,386,527,1041,1315,1892]), ([101,291,289,197],[2084,1841,52,27,1168]), ([289,216,650,194,98,96,218,81,110],[2084,468,13,17,9,1821,499,359,172,52,170,1597,2088,1169,2086,2087,328,472,1955,386,527,1315]),
  ([100,32,674,677,649,98,96,652,110],[2084,1841,497,1041,789,615]), ([649,291,216,650,194,98,96,218,81,110],[1841,2084,2089,9,1821,499,258,172,52,497,472,812,620,571,587,1896,703,2090,242,156,166,87,1951,182,1237]), ([192,146,101,288,216,194,197],[1841,2084,52,27,258,242,956,172,156,571,587,182,1951,1237]), ([101,648,291,288,216,194,197],[1841,2084,258,172,52,27,242,156,166,956,2092,256,1639,570,182]), ([291,216,650,194,98,96,218,81,110],[1841,2084,2089,468,13,17,9,1821,499,359,172,2091,2093,886,1327,1167,149,336,1359,151]),
  ([100,216,650,194,98,96,218,81,110],[2094,2089,13,9,1821,499,52,1854,497,472,620,1896,703,2090]), ([649,216,650,194,98,96,218,81,110],[1841,2084,13,9,1821,2094,141,17,52,2095,27,1164,172,156,2089,468,499,359,497,472,826,627,2092,177,786,615,787,328,364,386,390,349,685,1863]), ([109,145,147,305,288,216,218,81],[1841,2084,13,17,9,1821,359,349,354,1863,328,961]), ([28,108,145,136,709,573,648,305,288,30,98,96,18,16,508,110],[386,527,390,534,591,1867]), ([507,147,648,305,32,288,194,98,96,508,110],[2084,1944,1858]),
  ([136,28,147,709,573,192,648,305,40,32,24,288,216,30,98,96,218,81,110],[1841,2084,13,17,9,1821,359,177,786,2097,2098]), ([192,216,650,194,98,96,218,81,110],[1841,2084,468,9,13,17,2089,1821,2094,141,52,2095,27,1164,2096,1327,503,172,156,359,826,627,2092,2099,328,2100,332,1867,1863,1038,690,363]), ([216,650,194,98,96,218,81,110],[1841,2084,13,17,9,1821,359,258,52,2089,2094,141,2095,27,242,1164,2096,2101,256,357,1639,1867,1863,956,626,2099,328,1038,961,534]), ([101,217,194,218,81],[2084,1841,50,807,9,1821,172,52,27,156,42,959,70,166,842]), ([290,147,650,194,98,96,218,81,110],[1841,2084,1821,499,2102,2103,50,620,9,1898,52,1041,28,2090,546,596,21,468,13,17,359,172,141,1597,177,1844,2099,328,364,386,527,697,755,1867]),
  ([147,650,194,98,96,218,81,110],[2084,1841,1821,499,2102,2103,50,620,9,1898,52,1041,28,2090,546,627,816,807,21,13,17,359,172,1156,2104,1892,1167,567,2099,536,328,1867,102,345,105]), ([291,504,288,146,32,144,100,192,194,98,96,292],[1841,2084,1167,1894]), ([650,194,98,96,218,81,110],[1841,2084,13,17,9,1821,499,422,359,172,52,2102,50,1898,598,620,805,816,571,607,627,2103,1041,546,28,2090,2105,183,59,106,158,406,345,2106,141,1844,1867,1915,534,346,1038]), ([192,504,144,305,288,146,32,651,194,98,96,197],[2084,1841,499,422,598,620,805,816,607,510,59,106,486,406,1915]), ([193,290,100,194,98,96,218,81],[17,9,13,1597,50,497,1854]),
  ([144,192,305,288,146,32,100,651,194,98,96,197],[2084,1841,596,816,805,620,499,422,359,2108,510,59,106,486,406,345,374]), ([505,145,290,32,100,194,98,96,218,81,110],[2084,2109,596,812,17,9,13,1597,2107,1821,359,258,754,591,1843,1854,1858,21,328,364]), ([176,290,146,32,100,194,98,96,218,81,110],[2084,1821,2107,17,9,13,1597,172,141,1844,2109,2110,2111,627,620,812,499,359,258,1843,514,1854,1867,486,21,1157,532,328,344,364,1040]), ([290,146,32,100,194,98,96,218,81,110],[2084,2107,13,17,9,1821,499,172,52,141,1597,1844,2109,2110,2112,546,615,1854]), ([177,145,288,305,673,197],[499,52,546,615,1327]),
  ([504,257,179,648,176,709,277,288,305,32,100,651,98,96,218,81],[2084,1821,499,1860,1327,21,13,17,9,359,1867,1583,1157,344,328,108,102]), ([192,288,146,32,100,194,98,96,218,81,110],[1841,2084,1821,172,2113,1167,499,2107,1860,13,17,9,359,258,812,620,807,816,596,627,2110,2114,1843,514,1327,159,21,71,2115,754,1858,364,328]), ([288,146,32,100,194,98,96,218,81,110],[2084,1841,1821,172,2113,1167,499,2107,1860,2116,50,497,1327]), ([146,32,100,194,98,96,218,81,110],[1841,2084,2107,1821,499,172,2113,2117,170,1169,620,807,510,1892,486,514]), ([289,147,100,194,98,96,218,81,110],[1821,499,2107,616,13,17,9,172,170,1597,620,168,514]),
  ([305,177,192,288,147,673,32,194,98,96,218,81,110],[2084,1841,1821,499,2107,495,607,816,598,616,13,17,9,422,359,2099,2114,1327,328,21,102,1156,105,345,1915]), ([304,32,100,98,96,218,81],[1841,2084,13,17,9,1821,172,1167,1844,141]), ([192,32,100,194,98,96,218,81,110],[2121,2118,2119,1821,499,2107,616,1860,620,2120,514]), ([32,100,194,98,96,218,81,110],[2107,1821,499,1860,2118,2119,2121,2122,50,497,1327]), ([100,194,98,96,218,81,110],[2107,1821,499,172,2123,478,1848,150,170,514,620]),
  ([289,101,194,81],[2084,1841,1821,52,27,172,170,1168,161,823,133,137,853,1597,13]), ([176,178,110,137,305,147,216,18,20,16,709,573,288,98,96,81],[1841,2084,1821,359,787,391,328,332,961,1863]), ([110,137,218,192,101,194,98,96,81],[1841,2084,13,9,1821,17,52,27,172,2125,2103,2092,166,141,1164,627,826,499,359,2107,616,2126,495,1162,2099,1867,1863,328,973,961]), ([144,218,192,101,194,98,96,81],[2084,1841,13,9,1821,17,52,27,172,2125,2103,2092,166,141,1164,156,499,786,177,2127,484,494,776,468,472,503,1327]), ([111,145,305,147,216,18,20,16,192,288,32,81],[1841,2084,1821,499,484,494,489,468,1327,1205]),
  ([218,192,101,194,98,96,81],[1841,2084,826,807,2125,1821,172,156,52,27,499,359,9,17,13,2103,2092,166,141,1164,2128,2097,2129,2107,2127,616,66,973,391,69,495,591,1155]), ([192,101,194,98,96,81],[1841,2125,1821,52,27,823,2130,853,47,42,2092]), ([146,360,216,288,40,42,32,194],[1841,2084,956,1237,570,182]), ([101,194,98,96,81],[1841,2084,1821,499,422,359,258,172,52,27,242,156,2125,2131,50,256,357,420,497,2093,141,133,137,2132,47,13,1164,1863,782,1327,1944,595,619,328,961,363,367,409,1933,616,468,2107,503,710]), ([218,193,288,32,194,98,96,81],[2084,1841,2133,50,1861,357,1821,359,9,17,2121,1863,1450,1318,328]),
  ([305,193,288,32,194,98,96,81],[1841,2084,2134,497,357,50,2133,1821,499,359,52,1863,1327,1867,1450,1860,626,1038,1441,547,974,884,484,344,1612]), ([193,288,32,194,98,96,81],[1841,2084,2133,1821,172,50,497,1861,2135,1167,133,1854]), ([304,18,32,100,98,96,81],[1841,2084,1821,172,1167,141,133,137,1844]), ([528,20,16,18,32,194,98,96,81],[2084,1841,2133,1821,359,1450,1318,328]), ([506,505,649,290,16,18,309,533,677,192,32,100,98,96,81],[2084,1841,137,1821,359,328,332,364,1842,754,345,773]),
  ([290,16,216,288,32,194,98,96,81],[2084,1841,2133,1861,2137,2136,571,596,620,812,1821,499,137,1854,2138,1863,2139,1862,468,472,504,1842,789,615]), ([674,649,32,677,100,98,96,652],[1841,2084,2090,789,489]), ([649,507,20,16,18,677,269,32,100,98,96,81],[1821,499,1862,468,472,504,2141]), ([507,20,16,216,288,32,194,98,96,81],[1841,2084,2133,1861,2137,2138,1863,2136,620,812,1821,499,359,2142,1327,1858,1860,484,468,1205]), ([20,16,216,288,32,194,98,96,81],[2084,1841,2133,1861,2137,2136,596,1821,359,2138,1863,2143,328,332,364,754,773,344,345,1040]),
  ([179,144,219,291,309,32,197],[2084,1841,172,52,547,159,183]), ([176,178,144,291,277,261,192,32,100,98,96,197],[1841,422,172,109,75,406,1043]), ([672,44,178,144,136,28,16,18,709,32,194,98,96,81],[2084,2133,1821,499,1860,974,468,484,527,531]), ([144,136,505,28,16,216,288,32,194,98,96,81],[1841,2084,2144,17,2140,2133,1861,2137,2136,627,571,596,816,807,1821,499,359,2145,2146,345,370,2147,1327,485,495,531,468,527]), ([649,179,145,136,505,16,18,709,269,32,100,98,96,81],[1821,359,591,499,258,1843,489,468,803]),
  ([505,506,16,216,288,32,194,98,96,81],[2084,1841,328,2144,17,2133,1861,2137,2136,627,826,816,620,812,1821,499,359,52,332,2148,591,349,109,547,2149,1327,1860,509,468,484,2098]), ([648,146,504,506,216,288,32,194,98,96,81],[1841,2133,1861,2137,1863,2136,627,1821,499,359,1327,1867,1860,1441,1038]), ([179,176,145,506,16,216,288,32,194,98,96,81],[2133,1861,2137,2150,1863,328,2144,17,2136,607,596,611,812,1821,499,422,359,258,52,547,801,344,409,783,411,444,1895,1925,782,1897,1676,2151,1843,489,471,1957,527,614]), ([176,145,506,16,216,288,32,194,98,96,81],[2150,2140,2136,807,620,2133,1821,499,172,2152,948,75,2151,167]), ([145,506,16,216,288,32,194,98,96,81],[2084,2133,1861,2137,2150,1863,2140,2136,1821,499,359,172,2153,615,2114,1867,2151,1860,567,884,974,344,484,1776]),
  ([648,178,504,506,216,288,32,194,98,96,81],[2084,1821,359,2133,1861,2137,1863,884,344,2136,499,1327,1867,1860,974,1776,484]), ([506,16,216,288,32,194,98,96,81],[2084,2144,17,2140,2133,1861,2137,2136,627,607,571,816,807,611,1821,499,422,359,328,2150,1863,2154,1894,2145,884,2146,344,406,417,430,443,1895,1925,782,1897,1676,2155,485,495,614,471,531,527]), ([144,178,505,507,291,533,277,261,192,32,100,98,96,197],[2084,1841,359,2146,345,355,370]), ([178,505,507,291,533,277,261,192,32,100,98,96,197],[359,2157,591,349,109]), ([16,216,288,32,194,98,96,81],[1841,2133,1861,2137,2136,571,596,816,807,1821,359,2140,2144,17,2156,1450,1863,2158,351,2145]),
  ([216,288,32,194,98,96,81],[2136,620,812,2133,1821,499,2159,320,460,1860,1859,1862]), ([17,288,32,194,98,96,81],[1841,2084,2160,2136,627,596,816,807,620,812,2133,1821,499,172,320,460,9,133,1429,1353,1860,1862,1167,2158,2110,2114,1867,514,1914,484]), ([145,504,178,507,217,309,277,253,261,288,32,100,98,96,197],[1841,2084,422,172,52,998,546,75,61,109,157,412,984,182,782]), ([505,651,648,507,32,194,98,96,197],[1841,2084,499,359,1858,903,494]), ([179,507,288,32,194,98,96,81],[1841,2084,2161,2160,2136,627,596,816,620,812,2133,1821,499,359,592,1429,346,17,13,2124,2121,370,2142,484,351,532,1867]),
  ([305,108,144,504,178,507,589,277,541,288,32,98,96,580],[2084,1841,1944,1915,106]), ([504,178,507,217,589,309,277,253,261,541,269,288,32,100,98,96,81],[2084,1841,1821,422,359,307,52,2162,1869,109,2165,2121,186,48,302,88]), ([651,505,507,192,32,100,194,98,96,197],[620,812,1862,2163]), ([507,288,32,194,98,96,81],[1841,2084,2161,2160,2136,607,571,596,816,805,807,620,598,812,2133,1821,359,2164,2166,2158,137,2167,464,2142,903,355,354,109]), ([177,147,706,505,288,32,194,98,96,81],[2084,2160,2136,2133,1821,499,359,52,591,345,48,843,2124,484]),
  ([176,706,505,178,709,277,253,677,32,100,98,96,197],[2084,499,422,359,514,61,109,484,409,349,531]), ([706,505,178,288,32,194,98,96,81],[2084,1841,2136,627,596,816,805,620,2133,1821,359,2170,591,345,2169,370]), ([145,505,178,217,277,100,98,96,197],[359,52,546,349,109]), ([505,178,288,32,194,98,96,81],[1841,2084,2133,2168,324,2137,328,2161,2160,2136,816,620,1821,52,332,2171,527,468,2172,1158,2110,2124,514,48]), ([177,147,504,178,305,18,28,16,217,589,277,541,192,288,32,98,96,81],[2084,1841,1821,422,359,52,546,1159,48,17,102,1156,105,1915]),
  ([147,504,178,506,16,217,589,309,277,253,261,677,541,192,288,32,100,98,96,81],[2084,324,2137,328,1821,499,422,172,2174,514,75,61,484,494,167,409,1776,1867,1842,472]), ([176,146,504,178,305,589,277,253,261,288,32,100,194,98,96,197],[422,307,75,61,109,297,409,930,431,782]), ([178,288,32,194,98,96,81],[2084,1841,2133,2168,324,2137,2161,2160,2136,607,571,816,805,807,620,598,1821,422,52,2173,2175,2176,546,59,106,406,1915]), ([177,146,504,288,32,194,98,96,81],[2084,1841,2133,2168,324,2137,2160,2136,627,805,620,1821,499,422,52,546,2108,510,59,484,485,406,1867,1038,534]), ([218,531,18,28,16,217,81],[17,21,364]),
  ([108,146,504,288,32,194,98,96,81],[2084,1841,2178,2177,2133,2168,324,2137,328,2161,2160,2136,571,596,620,1821,499,52,372,2179,44,2145,2108,510,137,484,364,1957,472,1038,1867]), ([146,504,288,32,194,98,96,81],[2133,2168,324,2137,2136,607,1821,422,359,2180,344,406,930,431,782]), ([504,288,32,194,98,96,81],[2177,2133,2168,324,2137,328,2161,2160,2136,620,1821,499,172,52,2181,567,547,616,141,137,21,2179,468,1896,527,2141,1952,1867]), ([147,136,505,179,18,28,16,217,533,32,100,98,96,81],[1841,2084,1821,499,359,172,52,567,547,616,141,137,2179,468,1896,177,754,527,386,755]), ([218,288,32,194,98,96,81],[2084,1841,2133,2136,596,2160,2161,2168,328,324,2177,2182,332,2183,620,1821,499,359,2124,2179,484,754,510]),
  ([288,32,194,98,96,81],[2084,1841,2133,1821,359,307,52,2136,812,816,596,571,2160,2161,2168,328,324,2177,2182,332,2183,2184,44,2145,88,106,141,137,302,1817]), ([145,216,16,32,194,98,96,81],[1841,2084,2185,170,571,620,812,2133,1821,499,359,172,1169,566,162,137,187,1597,464,324,1860,1862,1157,1450,912,882]), ([144,16,146,32,194,98,96,81],[2084,1841,2185,170,571,816,805,620,2133,1821,499,422,359,172,510,183,59,106,484,158,406,1957,514,486,346,1094,2107,2145]), ([16,146,32,194,98,96,81],[2185,170,571,2133,1821,172,52,2187,1169,566,162,2186,841,187,842,44]), ([17,32,194,98,96,81],[2084,2185,2133,320,133,1893]),
  ([291,147,309,289,100,98,96,292],[168,167,567,187]), ([32,194,98,96,81],[2133,1821,499,359,172,2185,170,812,620,596,571,627,2189,2188,2190,137,1597,464,324,13,1860,1862,494,616,2167,354,1353,1163]), ([194,98,96,81],[1821,499,172,52,2133,2191,149,476,2124,1358,29,170,150,571,187]), ([177,81,98,96,33],[2192,171,976,320,324,51,17,1597,498,468,141,1821,52,27,499,28,477,1852]), ([81,98,96,33],[2084,1841,976,1821,320,328,324,2192,52,172,359,499,51,171,498,27,149,336,476,17,141,468,1318,1602,886,798,2193,837,1957,842,1745,1855])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s11 : List (List ℕ × List ℕ) := [
  ([289,24,20,16,176,197,100,98,96,33],[499,476,359,336,172,2194,1712,976,170,1113,1040,177,2036,620,514,151,1904,1123,147,1659]), ([93,137,288,305,20,216,16,508,100,18,98,96,506],[2084,1841,330,334,1318,1863]), ([192,194,24,648,20,216,16,176,197,100,98,96,33],[2194,1712,2195,1852,1848,470,1358,172,149,1602,1327,499,476,359,336,52,976,837,816,66,108,2196,1965,1708,654,1867]), ([194,24,648,20,216,16,176,197,100,98,96,33],[499,476,2194,1712,172,149,1602,2195,1327,1258,359,336,52,976,1848,2197,357,1863,1867,799,723,1653]), ([193,24,20,216,16,176,197,100,98,96,33],[2195,2194,1712,172,149,1602,499,476,359,336,52,976,357,497,1863,1867,2198,1327,799,723,498,1258,1653]),
  ([650,24,20,216,16,176,197,100,98,96,33],[976,2194,1712,359,172,149,1602,2195,2199,837,66,2196,499,476,336,1957,52,1679,2198,1852,1327,51,470,1965,1708,590,1867]), ([24,20,216,16,176,197,100,98,96,33],[2195,2200,498,1848]), ([651,288,197,100,98,96,33],[498,1848]), ([194,288,20,216,16,176,197,100,98,96,33],[2202,2201,499,476,359,336,172,149,52,2194,1712,1358,1359,151,142,1581,143,1621,1327,497,703,837,2047,1673,1686,471,504]), ([288,20,216,16,176,197,100,98,96,33],[2201,499,476,172,149,52,2194,1712,2202,2203,51,171,142,1581,143,1621,1327,497,703,837,2047,1673,1686,471,504]),
  ([20,216,16,176,197,100,98,96,33],[499,476,359,336,172,2194,1712,976,2201,2204,170,1113,1040,2036,620,514,151,142,1904,143,1659]), ([16,290,650,675,531,707,289,18,80,506],[1113,1904,1664,147,146,1659]), ([290,650,506,675,531,707,289,18,80],[2206,134,1629]), ([179,675,531,707,289,197,80,33],[499,172,1712,976,478,151,2207]), ([289,197,100,98,96,33],[499,476,359,336,172,149,2194,1712,976,170,150,1957,1040,1041,2208,187,571,171,498,2207]),
  ([168,84,508,16,305,218,275,307,259,283,100,98,96,707,675,650,531,506,290,18,80,288],[1664,1667,1659,1906,2196,139]), ([89,169,197,16,218,307,176,100,98,96,33,290,18],[139,143,2205,177,545]), ([137,169,84,283,110,108,305,16,218,100,98,96,707,650,531,506,18,80,288],[1686,1694,545,1867,1327,1863,1572,1644,470,330,526]), ([31,216,169,84,110,305,100,98,96,650,80,288],[471,470,1327,1572]), ([216,136,169,84,110,305,16,100,98,96,707,650,531,506,18,80,288],[2213,527,331,330,1863,1650]),
  ([169,84,283,259,16,307,195,176,100,98,96,33,707,675,650,531,506,290,18,80,288],[257,2043,499,476,359,336,51,1721,2211,2212,2214,1906,1693]), ([84,283,259,16,307,195,176,100,98,96,33,707,675,650,531,506,290,18,80,288],[257,2043,359,51,1721,2215,1664,1649,1659,1906,2196,139]), ([16,307,195,192,176,100,98,96,33,707,675,650,531,506,290,18,80,288],[306,257,51,2043,172,499,149,476,837,2047,2216,19,285,2205,177,23]), ([307,195,192,176,100,98,96,33,707,675,650,531,506,290,18,80,288],[51,2217,1677,1923,1661,831,1867,323]), ([306,192,176,100,98,96,33],[573,569,172,185,149]),
  ([17,110,104,218,100,98,96,675,650,290,80],[1661,1565]), ([505,169,16,275,110,305,218,100,98,96,707,650,506,18,80,288],[590,654,331,20,19,527,2213]), ([84,504,169,16,283,259,110,108,305,220,218,307,100,98,96,33,707,675,650,531,506,290,18,80,288],[2212,2214,1906,20,504,1044,1698,1708,1867]), ([85,16,218,197,307,176,100,98,96,33,290,18],[19,142,2205,177,23]), ([307,192,288,176,100,98,96,33,707,675,650,531,506,290,18,80],[2218,745,1358,816,52,172,359,499,149,1973,336,476,837,108,2047,2220,2223,2210,2222,2221]),
  ([192,176,100,98,96,33,707,675,650,531,506,290,18,80,288],[2219,2224]), ([194,307,193,176,707,675,33,100,98,96,650,506,290,18,80,288],[497,357,50,745,1358,172,359,499,149,336,476,1581,2220,1863,1327,1867,2223,1644,1572,330,470,526]), ([305,531,307,193,176,707,675,33,100,98,96,650,506,290,18,80,288],[2226,257,51,497,357,50,1863,1327,1867,1677,2043,2223,1650,1680,330,470,526]), ([304,195,307,290,18,80],[51,831,1721]), ([307,193,176,707,675,33,100,98,96,650,506,290,18,80,288],[497,357,50,2226,257,2228,1863,1867,2227,1677,799,2043,336,359]),
  ([196,264,16,80],[745,1767,257]), ([305,16,193,176,707,33,100,98,96,650,506,290,18,80,288],[497,357,256,50,1863,1237,1327,1867,2230,359,499,2205,336,476,138,1644,1572,330,470,526]), ([304,306,33,100,98,96],[572,797,172,149]), ([193,176,707,675,33,100,98,96,650,506,290,18,80,288],[357,497,2229,2232,1867,2231,1677]), ([192,176,100,98,96,33,707,675,650,288,506,290,18,80],[2225,597,1040,359,336]),
  ([176,707,288,675,33,100,98,96,650,506,290,18,80],[2233,2234]), ([304,197,192,33,100,98,96,290,18,80,288],[172,149,1973,797,2228,1358]), ([197,675,192,177,707,33,100,98,96,650,506,290,18,80,288],[52,359,499,28,336,337,477,2236,1863,1327,1867,799,1677,1653,138,1650,1680,330,470,526]), ([675,192,288,177,707,33,100,98,96,650,506,290,18,80],[2237,745,1803,257,2075,2043]), ([192,177,288,80,707,33,100,98,96,650,506,290,18],[2238,622,52,499,2236,28,476,477,1327,1258]),
  ([304,197,33,100,98,96,290,18,80,288],[172,149,797,2228,1581,1358]), ([707,675,531,704,672,528,650,506,290,18,80],[1677,1653,138,1650,1680,330,470,526]), ([197,193,33,100,98,96,290,18,80,288],[497,357,50,976,52,359,499,2202,336,476,2240,1863,1327,1867,799,1258,2241,723]), ([196,195,80,216,288],[1824,257,2043]), ([193,33,100,98,96,290,18,80,288],[50,2242,745,2243]),
  ([196,80,288],[745,257,2243,2043,1823]), ([264,16,32,96,362,98,80],[877,2054]), ([267,361,18,16,195,217,80],[257,51,1150,1702,20,225,1672]), ([370,100,266,361,364,32,96,192],[1841,2084,810,1213,1865,764,1472,248,1001]), ([21,84,168,266,361,197,32,195,217,80],[2084,1841,50,1321,258,172,52,257,171,660,1670,698,2248]),
  ([371,20,84,168,18,361,16,362,80],[1696,1671,262,229]), ([370,168,266,361,197,32,195,217,80],[2084,1841,50,810,1321,499,359,307,258,172,52,498,51,1885,358,171,1213,1865,2248,40,342,482,1907,1910,698,777,843,86,776,1906,302,841]), ([84,168,266,361,32,195,217,80],[2084,498,51,1885,1769,2251,257,2249,1671,2250,221]), ([168,266,361,32,195,217,80],[2084,498,51,1885,1769,257,2251,1696,2252,15,19,228,262]), ([169,361,32,195,217,80],[2084,498,51,1885,1769,499,257,50,1913,20,1866]),
  ([361,32,195,217,80],[2084,498,51,1885,257,2254,2253,1555,2247]), ([649,100,96,137,84,652,168,192,98,32,650,80],[474,1668,618,2141]), ([289,137,84,168,290,80],[1113,147,1659]), ([304,96,24,20,18,197,98,16,32],[2084,172,1164,1844]), ([707,587,649,305,288,137,168,16,195,80],[498,421,1697,1679,1895]),
  ([96,137,24,84,20,18,168,217,265,360,32,195,80],[1841,2084,171,2257,498,51,1885,50,1909,499,307,52,1228,421,358,2258,1639,474,2256,1668,295,42,618,508,485,785,2259,702,1649,1694,1895]), ([20,168,217,267,360,32,195,80],[1841,2084,498,51,1885,50,1909,499,172,52,257,1555,2054,306,171,1638,1672,229,287,82,2257,2260,40,155,482,688,777,1639,1686]), ([168,217,267,360,32,195,80],[257,171,2261,138,225,1672]), ([649,86,169,217,98,32,195,80],[1841,2084,498,51,1885,171,16,1904,2245,499,1913,307,172,52,545,20,50,421,358,471,504,618,2141,295,42,696,508,1721,485,785,796,791,1950,782,668,331,702,364]), ([217,267,360,32,195,80],[2084,1841,498,51,1885,257,2054,1228,306,171,50,2262,16,1904,20,545,2245,82,52,172,499,1913,290,2263,1639,2228,569,696,797,180,157]),
  ([18,169,267,360,32,195,80],[2084,1841,2264,498,51,1885,257,2054,1228,171,1904,2245,1237,172,2228,568,180,155,156,157,1581]), ([19,265,195,80],[2084,1841,358,1711,1720,52,1719]), ([304,292,265,32,195,80],[2084,1841,2266,1228,171,51,2228,568,180,155,156,157,1581]), ([20,289,168,267,16,195,80],[1113,257,2054,2266,306,171,1123,1595,2257,177]), ([289,168,267,16,195,80],[171,2268,138,1699]),
  ([267,360,32,195,80],[2084,498,51,1885,257,2054,2264,2266,2265,2269,2245,1237,172,2267]), ([288,216,265,360,32,195,80],[2245,1237,172,2267]), ([21,289,290,80],[138,1699]), ([289,18,16,290,80],[1113,1904,2272,1123,2257,1659,177,143]), ([307,168,84,20,265,360,32,195,80],[2084,1841,171,498,51,1885,2266,2273,2245,172,2267,1639,2271,50,499,52,1659,143,177,2260,474,40,482,1668,776]),
  ([168,84,20,265,360,32,195,80],[2084,1841,171,498,51,1885,2266,2273,2245,172,2267,1639,2271,50,2270,1321,499,52,1228,2274,698,2256,1656,618,2141]), ([169,20,649,100,217,18,98,32,195,80],[2084,50,171,498,51,1885,2273,2245,499,545,1913,471,504,618,2141]), ([674,96,649,100,192,652,98,32],[618,2141]), ([531,576,44,38,110,176,145,675,96,136,168,20,305,192,18,32,195,80],[2084,171,498,51,1885,2273,2245,359,421,358,364,1664,330,400,1957,428,349,605,429,782]), ([586,584,44,38,192,32],[605,429]),
  ([145,96,250,136,20,649,305,217,18,98,266,32,195,80],[1841,2084,171,498,51,1885,2273,2245,499,50,1321,2277,804,2276,810,422,359,307,52,421,358,546,489,90,60,298,409,412,2278,594,754,782,2279,796,1945]), ([44,46,144,675,136,168,192,18,32,195,80],[1841,2084,498,51,1885,358,171,773,843,1664]), ([29,584,108,102,96,192,195,80],[421,400,640,793,605]), ([20,265,360,32,195,80],[1841,2084,171,498,51,1885,2266,2273,2245,172,2267,1639,2270,2271,50,810,1321,499,422,359,307,258,52,1228,306,2276,2275,142,281,23,177,56,698,804,2277,2280,86,58,301,1472,406,407,485,2281,345,782,2282,425,605,800]), ([39,504,450,96,86,305,100,192,288,98,195,80],[589,2245,422,307,406,296,297,298,310,407,782,791,793,605]),
  ([504,450,250,96,86,305,100,217,288,98,32,195,80],[1841,2084,50,804,2245,422,52,2284,58,546,60,409,412,782,2279,791]), ([145,505,675,136,96,168,649,100,217,18,16,195,80],[50,171,2273,2245,499,359,52,498,358,546,489,1239,349,1664,1957]), ([265,360,32,195,80],[2084,1841,2270,498,51,1885,306,257,171,1228,2266,2273,2245,2271,52,172,258,359,499,50,1321,2267,810,1639,2283,20,138,139,660,225,279,698,1674,1675,2256,2277,2285,2286,86,1472,485,345,2281]), ([217,360,32,195,80],[2084,1841,498,51,1885,2287,2230,499,2270,258,1215,241,877,482,359,342,172,155,52,358,171,50,40,1913,1907,1910,698,843,776,777,1906,806,70]), ([21,168,307,290,80],[138,139,1659]),
  ([84,137,283,675,20,305,216,288,18,16,650,80],[1652,1686,1327]), ([93,137,531,20,305,216,288,18,360,16,506],[330,334,363,1545]), ([144,20,168,305,192,360,32,195,80],[1841,2084,2288,498,51,1885,2287,2230,499,2270,258,1215,241,877,482,359,342,171,52,358,1717,2273,776,773,843,2281,2291,1658,1679,470,1327,503]), ([145,305,192,360,32,195,80],[1841,2084,2288,498,51,1885,2287,2230,499,2270,258,1215,241,877,482,171,52,358,1717,2273,359,487,347,1327,1545,1867,997,686,1165,2241]), ([168,307,192,360,32,195,80],[2084,498,51,1885,171,2287,2230,52,358,1717,1721,2293,2289,2292]),
  ([648,20,169,707,531,675,307,216,18,360,16,195,80],[51,171,1721,2273,498,358,1327,1652,503,142,470,177,590,2291,1867,1678]), ([20,169,707,531,675,307,216,18,360,16,195,80],[498,2295,614,471,504]), ([649,84,169,707,531,305,216,18,360,16,195,80],[171,2273,498,358,614,471,668,527,1545,330,1650]), ([29,84,169,531,305,216,97,288,360,506,80],[1912,330,1545,1650]), ([307,192,360,32,195,80],[1841,2084,2288,498,51,1885,2287,2230,499,2270,258,1215,241,877,482,359,342,171,52,358,1717,2273,1721,2293,776,773,843,2294,2296,138,2297,1327,1680,470,2298,527,526,590,1867]),
  ([192,360,32,195,80],[2084,1841,498,51,1885,2287,2230,172,2270,258,1215,241,877,155,2299,569,786,180,2293]), ([305,360,32,195,80],[1841,2084,2300,497,357,2288,498,51,1885,2287,2230,499,2270,258,1215,241,877,482,171,52,358,1717,2273,1545,1867,1327,686,1165,1217,2241]), ([306,304,40,32],[1841,2084,180,568]), ([360,32,195,80],[1841,2084,498,51,1885,358,171,2270,2287,2230,1215,52,172,258,1717,241,877,155,2301,2302,2228]), ([304,32,195,80],[2084,498,51,1885,2303,1769,172,52,256,1213,358,257,171,2267,2054,1717,877,2228,155,2302]),
  ([97,18,145,288,32,195,80],[1841,2084,2304,498,51,1885,2303,1769,499,359,2255,256,358,171,482,487,347,1327,1863,1867,997,686,1165,2241]), ([169,96,16,361,362,192,32],[2084,1866,226]), ([674,96,176,100,288,305,652,216,192,32],[1841,2084,1213,618,1041,2277,710,1327]), ([21,168,371,195],[257,171,138,1670]), ([18,145,288,32,195,80],[2084,498,51,1885,2303,1769,258,248,581,247,256,1213,257,2305,764,1696,2306,2308,2250,262,228]),
  ([19,197,195,80],[52,358,1717,2266]), ([306,32,195,80],[1841,2084,498,51,1885,2303,1769,2310,258,172,256,1213,257,1113,569,2309,786,155,156,157,2306,185,244,1865,1001,2308,1150,1702]), ([85,20,307,18,361,16,195],[257,171,142,232,177]), ([96,32,195,80],[2084,1841,2311,498,51,1885,2303,1769,2310,258,256,257,171,2306,2289,2312,1702,2250,1457,2248]), ([168,32,195,80],[1841,2084,171,498,51,1885,2303,1769,2310,2273,2309,256,499,2313,482,777,776,359,342,2311,2304,2255,2289,2281,2312,2290]),
  ([32,195,80],[1841,2084,498,257,171,51,1885,2303,256,1769,2255,499,2304,2310,2311,2273,2309,2313,482,776,2314,580,226,504,1044,2312,471,1705,1327]), ([177,288,195,80],[2315,1712,171,2245,52,25,26,27,2244,2240,499,359,498,358,2239,337,477,723,1867]), ([16,195,80],[2315,1712,498,358,171,51,2273,2245,52,172,359,499,25,27,26,149,336,476,2244,2316,2219,2223,837,1040,2047,1041,1957,2216]), ([195,80],[51,171,498,2315,1712,2317,134,2080,1629,52,172,499,2316,25,27,26,149,476,2244,2220,1041]), ([674,192,305,33,197],[52,25,26,27,2209,499,476,703,1041,1258,1327,28]),
  ([176,33,80],[2318,745,52,25,172,26,27,2209,149,499,359,336,1359,151,1712,1358,1581,2244,2319,1848,476,976,1957,2235]), ([33,80],[2318,745,499,359,172,52,976,1712,25,27,26,149,336,2209,1359,1848,1358,151,1581,2244,2320,2239,337,477,723,1867]), ([16,587,578,584,504,305,288,80],[1895,1945]), ([362,16,144,648,305,218,192,177,18,98,96,288,290,80],[1841,2084,2321,2318,745,258,2246,1639,2306,244,1865,1001,1150,1702,1670]), ([45,16,305,192,108,177,98,96,288,80],[2318,607,598,745,422,359,409,345,410,1915,782,411,433,2322]),
  ([46,44,305,192,706,177,288,80],[2084,2321,2318,745,499,359,843,1612,615,591,1867]), ([307,16,80,18,290,304],[1709,138,139,1690]), ([306,304,98,100,96,80],[2321,2318,745,172,797,2302,157]), ([307,304,80,18,290],[2326,134,135,1690]), ([304,18,98,100,96,290,80],[2327,2328]),
  ([264,16,100,98,96,80],[1841,2084,2321,2318,745,258,2246,1331,1330,956]), ([109,145,589,146,288,305,80],[2321,2318,745,422,359,344,406,930,349,431,782]), ([651,176,269,216,288,100,98,96,305,80],[2321,2318,745,499,258,1860,1843,1327]), ([137,361,100,96,192,80],[2084,1213,2321,2318,812,1864,745,258,232,1696,1701,2248]), ([530,176,100,96,144,192,80],[2084,1841,1213,2321,2318,745,359,1040,773,344]),
  ([674,176,100,96,144,192,80],[2084,1841,1213,2321,2318,745,499,1041,776,484]), ([179,176,144,219,504,93,305,96,192,288,16,80],[2084,1841,2318,607,816,2321,745,422,52,547,106,783,411,1895]), ([176,144,219,504,93,305,100,96,192,288,16,80],[2318,607,571,816,805,807,1213,2321,745,422,307,2336,2176,187,109,417,297,1895,785]), ([144,219,504,93,649,217,305,100,96,192,288,16,80],[2084,1841,2318,620,2321,745,499,52,2337,485,48,510]), ([137,168,506,650,707,305,100,96,192,288,16,80],[1213,2330,2318,620,2321,745,499,52,2333,1237,1639,1679,2256,334,23,2338,44,948]),
  ([530,176,145,506,305,100,96,192,288,16,80],[2318,607,596,1213,2321,745,422,359,754,1040,413,2331,782,1230]), ([674,176,20,85,305,100,96,192,288,18,16,80],[2084,1213,2330,2318,812,2321,745,499,2277,1639,1864,1382,1148]), ([176,85,145,136,506,650,707,100,96,192,18,16,290,80],[138,1213,2329,2330,2273,2340,364,330,2341,504,1664,1698,1247,1639]), ([177,145,305,265,288,197],[258,52,581,546,1237]), ([216,145,136,506,650,707,100,96,192,18,16,290,80],[2084,2273,1213,2329,2318,745,2330,2343,2340,812,2321,499,1237,2307,1864,1664,2306])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s12 : List (List ℕ × List ℕ) := [
  ([361,84,145,100,96,192,18,16,290,80],[2084,2318,745,2273,1213,2330,2329,2343,812,2321,258,1864,248,2306,90,764,1702,1670]), ([145,136,506,650,707,100,96,192,18,16,290,80],[1213,2329,2330,2318,620,2273,2321,745,499,52,2343,2340,2342,2344,2345,1639,2277,948,1664,44,471,20,504]), ([179,504,84,219,29,176,144,100,96,192,288,80],[2084,1841,2318,607,816,805,1213,2321,745,422,52,547,106,59,409,1591]), ([360,176,136,506,650,707,100,96,192,18,16,290,80],[2346,2334,2335,1664,1213,2329,2330,2318,607,816,805,807,2273,2321,745,422,1237,1639,471,504,527,20,138,331,2347,2176,109,417,1230,402,782]), ([176,136,506,650,707,100,96,192,18,16,290,80],[2084,2346,2318,812,1213,2321,2334,2335,1664,2348,1864,2306]),
  ([361,169,96,269,192,16,32],[2084,1213,1864,2306]), ([169,177,144,136,650,305,100,96,192,288,18,16,80],[2084,1841,1213,2330,2318,620,812,2321,745,499,52,2350,1237,1639,2277,471,485,504,510,20,48]), ([45,177,305,96,192,288,16,80],[1213,2318,745,359,344,2324]), ([136,506,650,707,100,96,192,18,16,290,80],[1841,2084,1213,2329,2330,2318,596,620,812,2273,2321,745,499,52,2346,2349,2351,2352,370,773,1664,789,776,1639,484,1864,1258,2323,1327,48]), ([506,650,707,100,96,192,18,16,290,80],[1213,2329,2330,2273,2353,2333,2339,1639,614]),
  ([137,507,650,707,305,100,96,192,288,16,80],[2084,1841,1213,2330,2318,596,816,620,2321,745,499,359,2333,1237,1639,2277,1679,474,614,1668,23,1429,948,1869,2338,374,345,355,370]), ([177,144,507,305,96,192,288,16,80],[2084,1841,2318,596,2321,745,359,2352,370,1944,355]), ([144,507,305,100,96,192,288,16,80],[2084,1841,2318,816,1213,2321,745,359,1869,2356,109,592,346,106]), ([360,507,305,100,96,192,288,16,80],[2318,745,1213,2330,2357,2343,607,620,611,499,422,359,1237,1639,998,948,2331,351,1947,1948,1946]), ([650,707,100,96,192,18,16,290,80],[2084,1213,2329,2330,2318,812,2273,2321,745,258,2354,2355,2357,2343,2358,1864,248,2345,228,90,138,82]),
  ([145,651,100,96,192,18,16,290,80],[2084,1213,2329,2330,2318,812,2273,2321,745,258,2343,1843,1639,1864,2333,248,2345,228,90,138,82]), ([651,100,96,192,18,16,290,80],[1841,2084,1213,2329,2330,2318,620,812,2273,2321,745,499,52,1860,2360,1158,2110,616,514,495,1639,1327,1864,48,2323]), ([177,144,100,96,192,18,16,290,80],[1841,2084,2361,2359,1213,2329,2330,2318,596,812,2273,2321,745,499,52,2352,370,2325,484,485,1639,1864,2323,48,547,1327,974]), ([178,176,144,706,100,96,192,80],[2084,2318,805,620,1213,2321,745,499,422,514,61,484,409,843]), ([46,168,136,179,531,176,506,144,706,96,192,18,16,290,80],[1841,2084,2318,607,620,1213,2321,745,422,510,843,604,783,796,1649,1643,138,400,364]),
  ([361,144,100,96,192,18,16,290,80],[1841,2084,2361,2359,2362,2363,2334,2273,1213,2329,2357,2318,596,812,2321,745,499,422,359,2333,2350,2364,484,1957,344,406,370,785,604,796,1649,1643,138,400,364]), ([85,136,434,251,18,16,290],[138,281,56]), ([100,265,96,192,650,218,80,84,137,32,144,18,290,16],[1213,2318,745,499,2273,2329,2365,1237,1639,545,2256]), ([96,192,650,578,506,362,218,80,251,38,84,137,32,144,18,290,16],[1841,2084,2318,571,1213,745,499,258,172,2273,2246,2367,242,156,1001,181,1701,1721,1237,1639,545,474,1686,1674,1668,777,403,485,785,1897,782,1694,334,702,1679]), ([192,650,578,506,362,218,80,251,38,84,137,32,144,18,290,16],[1841,2084,2318,745,359,172,2273,611,571,607,2368,155,342,181,773,430,443,1721,1694,2322,1925,782]),
  ([305,97,193,650,506,288,80,32,18,290],[1841,2084,2318,745,499,482,497,357,50,1327,1863,1867,1217,686,1165,2241]), ([97,193,650,506,218,80,32,18,290,16],[2318,745,172,2273,155,2370,1721,2302]), ([99,362,80,32,16],[1841,2084,2318,745,258,241,1228,1215,2054]), ([193,650,506,362,218,80,32,18,290,16],[2372,2318,745,172,2273,50,256,2371,2246,1237,1721,2329,2302,156]), ([304,96,98,218,80,32,18,290,16],[2318,745,172,1721,2329,2302,156]),
  ([306,101,305,265,192,364,292,220,288,32],[1841,2084,156,696,786,1237,247]), ([361,101,96,192,362,218,80,32,18,290,16],[2084,1841,2273,2318,745,52,172,258,2372,2246,2374,2375,812,2350,1457,2289,1150,1702]), ([168,136,84,371,307,362,80,18,290,16],[2289,1671,262,229]), ([84,101,96,650,578,506,362,218,80,32,18,290,16],[1841,2084,2318,745,307,295,2373,805,52,2273,2372,2246,2374,2376,1237,42,58,258,242,1154,1639,172,2375,499,2369,2377,471,20,115,504,56,777,397,398,399,485,785,427,782,331,364,527,702]), ([101,96,650,578,506,362,218,80,32,18,290,16],[1841,2372,2374,2246,2373,2318,745,2273,2376,1237,1321,2378,138,1638]),
  ([264,96,98,80,32,16],[1841,2318,745,258,52,2246,2330,1329]), ([579,176,147,96,589,580],[417,604,416,436]), ([177,649,305,706,96,192,288,80,16],[2318,745,499,2352,485,2325]), ([361,176,145,19,100,96,192,80,32,16],[2084,2318,812,1213,745,258,1864,2350,248,220,221,90,1672]), ([704,218,179,176,146,217,507,19,100,96,192,80,32],[2084,16,1213,2318,745,499,1914,1157,484,1665,1041]),
  ([145,305,217,507,19,100,96,192,80,32,16],[1213,2380,2318,807,620,812,745,499,359,172,52,998,546,2383,2358,162,75,351,44,2384,917,1862,2071,2277]), ([179,144,507,533,508,32],[2084,1841,592,346,370]), ([146,177,178,144,100,96,192,80,32,16],[2084,1841,2318,571,596,1213,745,172,183,370,157,158,2352,186]), ([111,168,218,147,144,19,192,80,32],[2084,1841,2318,745,499,484,494,776,1665]), ([649,168,218,507,19,100,96,192,80,32],[2318,620,812,1213,745,499,1862,2277,1665]),
  ([144,217,507,19,100,96,192,80,32,16],[2084,1213,2380,2318,627,596,816,812,745,359,258,52,1869,2386,374,2387,355,48,15,16,2388,536,2389,917,1864,1865,221,1671]), ([217,507,19,100,96,192,80,32,16],[1841,2084,1213,2380,2318,571,805,745,359,307,52,2390,998,546,2385,2383,182,299,61,351,44,16,2384,2389,917]), ([672,84,19,677,80,100,96,98,32],[2084,2318,745,499,1860,1891,466]), ([649,168,218,19,80,176,100,96,192,32],[2318,745,499,258,812,1213,2277,1843,1665]), ([507,176,648,505,508,533,100,96,98,32],[1841,2084,903,592,354,374]),
  ([177,505,84,19,80,192,32],[2084,1841,2318,745,359,816,591,345,106,773,355,326,327,1649]), ([144,706,363,80,176,100,96,192,32],[2318,584,890,2363]), ([506,80,176,649,504,19,100,96,192,32],[2084,1841,1213,2318,812,1803,258,1843,467,499,2277,466,1668,220,1864,2071,359,52,620,326,1717,1658,2396,948,489,582,44,1957,1020,344,966]), ([363,504,179,507,168,80,176,19,100,96,192,32],[2084,1841,2318,745,359,592,1213,1450,258,816,812,1864,245,956,1020,1429,2384,2393,917]), ([179,145,507,168,80,176,19,100,96,192,32],[2084,1841,1213,2318,745,359,1450,258,816,592,351,2398,220,221,1672,1671,877,2248,1020,1429,2384,2393,917]),
  ([145,507,168,80,176,19,100,96,192,32],[1841,1213,2318,745,359,1450,499,422,172,571,596,620,2399,948,374,187,2394,413,984,162,1000]), ([507,168,80,176,19,100,96,192,32],[2084,2318,745,359,596,816,1213,2400,1869,2386,109]), ([144,168,80,176,19,100,96,192,32],[1841,2401,326,2318,745,307,258,584,823,812,1213,2334,1649,220,890,852,92]), ([178,145,506,533,677,80,176,19,100,96,98,32],[2084,2318,745,52,1717,499,359,948,374,514,862,344,349,484,917,1777,925,1223]), ([360,109,168,80,176,19,100,96,192,32],[2084,1841,2401,2402,2318,745,359,349,2397,344,1213,620,596,2403,52,1717,499,917,924,1223,1612,484,1041,1665,547,44,966,1020]),
  ([361,168,80,176,19,100,96,192,32],[2084,2402,2318,745,258,812,1213,1864,248,220,221,90,1672]), ([672,168,80,176,19,100,96,192,32],[1841,2084,2318,745,52,1213,620,596,2401,2402,2403,326,2405,2404,1040,1649,15,547,499,1860,965,466,484,1658,1957]), ([168,80,176,19,100,96,192,32],[2318,745,499,258,52,596,620,812,1213,2401,326,1717,2402,2403,2405,2404,1040,1649,15,44,2406,904,1843,489,466,1957,1658]), ([649,169,364,269,176,19,100,96,98,32],[1843,467]), ([505,648,169,508,533,176,19,100,96,98,32],[2394,327]),
  ([216,706,650,92,265,360,169,709,533,677,269,80,176,19,100,96,98,32],[1841,2318,745,258,2408,359,2409,917,499,52,904,1020,1552,1441,15,220,547,253,92]), ([145,219,217,506,533,677,80,176,19,100,96,98,32],[2318,745,52,2403,44]), ([650,506,265,360,80,176,19,100,96,192,32],[2084,1841,326,1213,2318,812,745,258,2407,2408,596,359,2409,917,499,52,627,620,1223,2410,16,2411,2363,547,370,510,344,484,535]), ([506,265,360,80,176,19,100,96,192,32],[2084,1841,1213,2318,812,745,258,2407,2408,499,52,596,620,2412,1860,904,16,2411,1158,514,547,486,510]), ([265,360,80,176,19,100,96,192,32],[1841,2084,1213,2318,596,745,359,2407,812,258,2408,2409,499,627,816,620,917,2413,1450,1020,16,1429,374,514,344,354,484,532]),
  ([264,80,19,100,96,98,32],[1841,2084,2318,745,258,877,1681,1331,1330,956]), ([80,176,19,100,96,192,32],[2084,1213,2318,812,2407,2415,2414,1864,222]), ([81,19,96,98],[324,2192,358]), ([361,177,19,96,192,32],[2084,1213,2417,2318,745,258,812,1864,1865,220,221,222,1671]), ([289,17,84,507,80,100,96,98,32],[2084,2318,1629,1893]),
  ([84,507,19,100,96,192,32],[1841,2084,1213,2417,2318,745,359,1450,2416,2418,422,172,52,607,596,816,598,2415,2395,1020,2391,546,1869,2386,2419,2165,1167,2327,135,1690]), ([217,507,19,100,96,192,32],[1841,2084,2420,15,1213,2417,2318,745,422,359,172,52,607,596,816,807,598,2416,2391,546,48,1429,134,1869,370,1167,1892,2158,1915]), ([507,19,100,96,192,32],[2084,1841,1213,2417,2416,2418,2318,745,359,816,2415,1450,2421,1020,591,345,355,106]), ([111,44,144,168,92,80,19,192,32],[1841,2084,2318,745,499,620,484,1158,843,466,1658]), ([505,216,19,100,96,192,32],[1841,2084,2422,326,1213,2417,2416,2418,2318,745,499,359,584,816,2415,2395,327,591,345,220,890,106,2423,974,904,485,843,495,1658,466]),
  ([168,44,177,144,506,19,96,192,32],[1841,2084,773,1213,2417,2318,816,106,2418,745,52,1717,326,499,1649,2423,15,47,547,48,974,904,485,495,843,466,1658]), ([650,707,169,360,504,506,80,19],[2318,745,52,1717,467,1223,917]), ([217,169,147,177,220,19],[48,16]), ([649,169,147,177,652,19],[467,495]), ([44,177,144,504,506,19,96,192,32],[1841,2084,2418,1213,2417,2318,745,52,1717,326,499,816,823,620,106,2425,2427,1020,1716,15,853,547,2428,917,904,1860,513,1223,484,1612]),
  ([219,147,528,108,220,533,96,98],[47,547,373]), ([650,84,672,528,704,506,80,19],[1841,2084,326,1650,466,1223,1680,690]), ([147,672,528,704,108,506,709,533,19,96,98],[1841,2084,2417,2318,745,499,52,2430,15,2431,1326,616,536]), ([144,146,649,80,19,96],[2084,1841,2318,497,571,620,745,499,172,2321,183,510,156,485,2416]), ([146,649,80,19,96],[1841,2084,497,2318,745,499,172,2321,2433,615,2416,959,2092,161]),
  ([145,45,649,709,92,98,19,96],[2417,2318,745,422,409,359,344,2434,497,607,499,615,489,436,535,616,466,467,1658]), ([176,144,649,98,19,96],[2084,1841,2417,2318,497,627,826,823,620,812,2434,745,499,359,258,2321,2416,242,853,252,86,15,1681,1555,222,467,16,1158,616,787,391,326,327,344,1020,1716]), ([144,649,98,19,96],[2084,1841,2417,2318,497,596,2434,745,499,359,52,2321,2436,2418,485,2428,495,776,1665,47,547,48,2422,2415,2424,2425,1020,344,373]), ([649,98,19,96],[2084,1841,2417,2318,745,499,359,258,52,2321,497,2434,826,627,2437,615,489,2416,787,47,42,247,326,1717,15,2435,1716,1020,327,349,391,535,616,1658,466]), ([46,706,650,44,265,360,176,145,147,98,19,96],[1841,2084,2438,2417,2318,745,52,2321,1777,1379,2416,47,42,1706,904]),
  ([101,504,44,506,360,145,147,80,19],[2084,1841,2318,745,52,1717,326,2321,47,42,15,1020,1716]), ([650,168,44,506,360,176,145,147,98,19,96],[2084,1841,2417,2318,745,52,1717,960,326,2438,499,359,2321,466,1658,2439,484,535,349,2440,2416,50,1309,904,1716,619,513,15,547]), ([651,44,506,360,176,145,147,98,19,96],[2417,2318,745,52,1717,2438,499,359,2321,616,962,349,2440,2416,1860,50,904]), ([44,506,360,176,145,147,98,19,96],[2084,1841,2417,2318,745,52,1717,326,2438,499,2321,2442,2441,327,2440,2426,2416,2439,50,1309,484,904,1716,619,513,15,547]), ([193,108,506,360,147,98,19,96],[2417,2318,745,52,1717,960,2438,50,1379,1309,904,595,2432]),
  ([506,360,176,145,147,98,19,96],[1841,2084,2438,2417,2318,745,499,422,359,258,52,2321,1717,960,2443,344,409,2444,598,620,2416,381,47,42,252,616,15,904,2067,466,1680,535,710]), ([193,265,507,360,147,98,19,96],[1841,2084,2417,2318,960,745,359,354,592,2438,499,52,2321,50,1379,1309,904,536,595,2430,484,494,1706]), ([110,265,108,178,507,360,648,32,194,98,96],[2084,960,745,359,1858,536,917]), ([265,507,360,147,98,19,96],[2084,1841,2417,2318,745,359,354,592,2438,499,258,52,2321,2446,2422,47,252,2447,484,494,1706,904,16,1321,1555]), ([264,98,19,96],[1841,2417,2318,745,258,52,2321,877,2415,1329,1681]),
  ([169,218,360,147,98,19,96],[2084,1841,15,2449,2448,326,2417,2318,960,2438,745,359,2321,327,16,917,1020,904,595,1716,2432,344]), ([109,530,266,101,360,265,197,32],[1841,2084,258,242,359,685,1309,1321,1001,1020,349]), ([101,360,147,98,19,96],[1841,2084,2449,2448,326,2417,2318,960,2438,745,359,258,52,2321,242,47,252,15,2450,1555,1649,2451,2444,596,1321,1001,904,2445,591,917,1020,2432]), ([108,362,360,147,98,19,96],[220,2452,2449,2448,2417,2318,960,2438,745,499,52,2321,2444,620,2416,2392,2395,904,917,2427,48,546,2388,536,534,616,2067]), ([362,360,147,98,19,96],[2084,1841,2452,2449,2448,326,2438,2417,2318,745,359,52,2321,220,2453,344,1716,1309,620,2416,2392,2395,904,2429,546]),
  ([217,44,100,506,147,80,19,96],[2318,745,52,2321,50,2416,2427,546,2425]), ([704,46,650,44,506,80,19],[2084,2321,1223,1777]), ([44,360,147,98,19,96],[2417,2318,745,258,2454,582,2452,2449,2448,2438,499,2321,2455,904,619,1860,513,484,2456,1379,917,2424]), ([360,147,98,19,96],[2449,2438,2417,2318,745,422,359,258,52,2321,960,2448,2452,2454,582,2457,344,409,2444,884,1933,2416,410,345,923,917,2427,48,546,536,2388]), ([147,98,19,96],[2084,1841,2417,2318,745,258,52,2321,2458,256,2418,812,2416,1864,47,1457,222,1555]),
  ([361,98,19,96],[2084,2459,2417,2318,745,2321,256,2418,587,2416,1951]), ([101,360,146,32,194],[2084,1841,745,258,172,242,156,959,2132,170,161,571,183]), ([216,192,98,19,96],[1841,2417,2321,2318,2459,2460,2461,2422,2449,960,2438,745,499,359,904,2424,1860,917,1020,1223,1441]), ([192,98,19,96],[2084,1841,2417,2318,2321,2459,2460,2461,2449,960,2438,745,499,422,359,172,52,620,805,596,571,584,2422,2416,2462,546,183,510,59,370,157,158,484,406,345,1639,917,186,534,890,486,2067]), ([98,19,96],[1841,2417,2318,2321,745,359,499,2438,2449,2459,2460,960,2461,2463,50,1379,1309,904,1450,1441,1860,1223]),
  ([80,99,19],[2084,1841,1228,1710,52,258,1713]), ([19,96],[2084,1841,2464,1228,2465,1821,324,258,359,358,976,353,241,956]), ([704,195,81,99],[498,358,1821,499,359,52,1038,747]), ([528,195,81,99],[2084,1841,1821,664,687]), ([195,81,99,18],[1841,2084,1821,52,26,1213,497,51,498,1885,17,468,2467,2468,2078,1222,503]),
  ([672,81,99,18],[1841,2084,1821,499,258,241,52,26,1228,2469,956,493,468,751,17,9,1222,503]), ([81,99,18],[2084,1841,1213,497,357,50,1228,1821,52,258,359,499,26,241,2469,956,751,493,353,750,2470,882,1038,747]), ([99,18],[1841,2084,1213,1228,170,50,357,497,2471,2318,2321,2245,811,52,258,359,499,1333,241,2372,956,751,493,353,11,322,1886]), ([304,504,216,92,218,650,147,17,648,80,18],[2084,2318,745,172,2321,1888,156,166,2302,2328]), ([288,305,504,216,506,84,650,17,648,80],[1841,2084,322,462,1863,1867,1327,1650,1677,1680,690]),
  ([289,84,147,17,80,96],[2318,745,172,2466,2472,170,1629,571,2088,2190]), ([504,216,506,288,218,650,147,17,648,80,18],[322,11,2473,2474]), ([672,674,706,168,505,84,94,42,264,80,96],[1841,2084,2318,357,627,620,811,2321,2466,2472,2380,745,499,359,172,1891,710,1875,349,591,535]), ([216,506,218,650,42,147,264,648,80,96],[2084,2321,2466,2472,2380,322,11,2475,462,2318,745,258,172,2476,357,323,571,1658,1663,2477,1327,1887,1872]), ([304,217,218,264,80,96],[2084,2318,50,571,2321,2466,2472,2380,12,11,745,258,172,1887,1872]),
  ([101,168,217,84,42,269,17,80],[2084,50,2318,745,172,52,2321,1875,42]), ([505,100,530,192,80,96],[2084,1841,2318,745,359,2321,1239,2334,773,345]), ([506,218,650,42,147,264,648,80,96],[1841,2321,2466,2472,2380,11,2475,462,2318,811,322,2478,50,1868,12,1658,1649,2479,2480,697,2481,1867]), ([218,650,42,147,264,648,80,96],[1841,2084,2321,2466,2472,2380,462,2318,745,499,359,11,2475,2482,592,354,1890,1944,2099,357,355,484,596,374,1705,1929,1327]), ([304,100,80,96],[1841,2084,2318,745,172,2321,2466,2472,1167,2329]),
  ([505,177,709,46,94,147,17,80],[2084,2318,745,359,2321,355,323,591,345,322,1658,531]), ([192,288,216,219,650,147,17,648,80,96],[2084,2318,745,172,52,47,499,2466,2472,2484,1327,462,619,1891,134,167,547,974,484,359,2321,807,596,627,75,2485,1944,1867,1863,1633,2430,344]), ([288,216,219,650,147,17,648,80,96],[2084,2318,745,52,47,2484,547,499,359,2321,2466,2472,1327,974,484,2486,256,357,1545,1944,1867,595,2430,1633,344]), ([289,100,147,17,80,96],[2318,745,172,2466,2472,170,2475,571,134,2190]), ([650,42,147,264,648,80,96],[2084,2321,2466,2472,2380,2318,745,499,359,52,462,2483,47,547,2484,2488,2487,50,48,620,805,816,596,627,514,374,484,344,354,1633,322,1867,323,2170,1658]),
  ([100,651,147,17,648,80,96],[2084,1841,2318,745,499,616,494,422,359,52,2321,2466,2472,2484,2488,1860,2099,1327,322,50,598,620,607,514,2114,48,11,12,1649,2481,773,344,1915]), ([217,218,101,42,269,17,80],[11,2480,12]), ([304,290,40,80,18],[2321,2302,2328]), ([504,709,305,216,288,84,178,110,17,648,80,96],[2084,2318,745,359,2321,2466,2472,1867,1863,536,1878]), ([192,506,305,216,288,84,101,178,110,42,264,648,80,96],[2084,2318,811,2321,2466,2472,2380,745,359,172,627,2493,323,1875,349,591,537])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s13 : List (List ℕ × List ℕ) := [
  ([42,147,264,648,80,96],[2318,811,2321,2466,2472,2380,745,499,359,172,52,2489,494,616,2490,156,47,166,11,2475,2491,2492,2099,2494,357,2493,1867,626]), ([504,506,218,650,288,100,17,648,80,96],[1841,322,11,2484,2466,2472,2474,1867,12,1868,1677,1649,697]), ([147,264,648,80,96],[2321,2466,2472,2380,2318,745,359,258,52,2495,242,243,2488,2490,941,547,592,11,322,2496,357,2481,323,1649]), ([505,288,264,648,80,96],[1841,2084,2318,2466,2472,745,258,2321,2497,956,242,1330,243,1993,941,2484,811,2380,499,359,52,357,903,2481,323,571,627,322,1649,1027,134,2145,349,591,44,2332,1327,462,965,1658,484,535]), ([672,46,32,146,194],[2084,1841,965]),
  ([528,44,194,146,32],[1841,2084,966]), ([28,528,20,109,16,18,508],[2084,1841,961]), ([144,370,32,42,373],[1841,2084,265]), ([528,109,530,508],[2084,1841,685]), ([146,42,264,32,194],[2084,1841,956]),
  ([306,144,32,40,192],[2084,1841,786]), ([144,40,32,309,146],[1841,2084,183]), ([144,40,146,32,261],[1841,2084,72]), ([258,144,32,40,261],[1841,2084,70]), ([304,40,309,146,32],[2084,1841,182]),
  ([144,146,269,32,42],[1841,2084,88]), ([144,373,32,42,146],[2084,1841,266]), ([144,38,146,32,253],[1841,2084,59]), ([594,44,597,38,144],[2084,443]), ([250,144,32,253,38],[2084,1841,58]),
  ([144,46,32,677,146],[1841,2084,510]), ([651,97,32],[1841,967]), ([651,97,44,144,32,652,192],[1841,2084,788]), ([528,530,197,97],[2084,1841,686]), ([530,44,144,192,32],[1841,2084,773]),
  ([306,674,570,32,706,505,144,508,96,530,652,533],[2084,1841,755]), ([706,530,217,674,98,100,96,704],[1841,697]), ([144,101,341,32,219],[1841,853]), ([651,44,179,704,32],[2084,924]), ([46,44,146,704,709,32],[2084,532]),
  ([505,507,146,32,648],[2084,1841,903]), ([306,217,101,292,220],[2084,1841,696]), ([306,217,220,97,292],[1841,2084,698]), ([101,217,194,32,146],[2084,1841,959]), ([107,361,194,146,32],[1841,2084,957]),
  ([256,40,261,32,146],[1841,2084,71]), ([706,44,144,46,32,192],[2084,843]), ([674,46,144,192,32],[1841,2084,776]), ([672,111,652,674,677],[2084,1841,710]), ([144,266,192,42,32],[2084,1841,1001]),
  ([282,46,192,32,144],[2084,1841,777]), ([274,44,144,277,32],[1841,2084,105]), ([256,258,261,32,40],[2084,1841,69]), ([97,649,92,650,19,652,44,80],[2084,1715]), ([704,97,19,650,32,506,80],[2084,1274]),
  ([704,706,97,32],[2084,1165]), ([528,44,32,92,194,84,80],[1841,2084,1716]), ([146,46,217,97,194,220,32],[1841,2084,1275]), ([46,506,97,94,19,505,508,80],[2084,1714]), ([257,44,288,651,305,709,179,32,652,504],[2084,1583]),
  ([528,507,100,194,96,508,32,98],[1841,1450]), ([507,651,179,32,704],[2084,1157]), ([528,706,709,704,98,194,652,508,146,672,32,96],[1841,1441]), ([46,672,32,674],[2084,1841,1217]), ([530,110,649,674,108,706,98,96,652,32],[1841,2084,1294]),
  ([291,97,289,197,32],[1841,1170]), ([219,217,179,277,507,197,32],[1841,2084,1429]), ([266,101,361,364,192,32],[1841,2084,1457]), ([44,46,32,704,17,650,194,506],[2084,1633]), ([363,361,269,192,32,98,96],[2084,1864]),
  ([144,168,42,269,32,292,17,192,80,101,84],[2084,1875]), ([528,109,194,32,508,84,80,17],[2084,1878]), ([168,192,650,218,101,32,504,17],[2084,1880]), ([17,195,32,218,650],[2084,1885]), ([672,94,677,96,84,98,652,100,80],[2084,1891]),
  ([291,177,289,144,261,32,292],[2084,1892]), ([136,44,92,20,144,80,650,168,192,46,32,16],[2084,1908]), ([650,672,46,218,19,32],[2084,1920]), ([144,649,136,28,218,650,32,81,16],[2084,1955]), ([216,706,288,264,648,80,96],[2318,745,258,2321,2497,2504,242,2484,2498,1867,626,499,359,2466,2472,1327,1863,2547]),
  ([216,650,288,264,648,80,96],[2318,745,258,2321,2497,2504,242,2484,2498,1867,2466,2472,2380,359,1863,2564,2545,1677]), ([144,533,253,677,650,704,179,146,17,80,96],[2318,626,745,499,422,359,2321,2466,2472,2515,2512,2386,484,406,1677,534]), ([650,288,264,648,80,96],[2318,745,258,2321,2497,2504,242,2484,2498,1867,2466,2472,243,941,2380,499,52,2565,50,620,805,596,2566,546,44,2496,1868,1914,1041,484]), ([288,264,648,80,96],[2318,745,258,2321,2497,2504,242,2466,2472,243,941,2484,2380,499,359,52,2498,1867,2567,1860,2523,2546,1327,344,322,50,816,2110,44,2114,11,12,108,1667]), ([291,289,179,100,146,80,96],[2318,170,807,745,172,2321,2466,2472,1169,159,2507]),
  ([264,648,80,96],[2318,745,258,2321,2466,2472,2380,2497,2504,242,243,941,2568,2569,134,1629]), ([290,17,289,80],[134,1629]), ([291,179,289,146,80,96],[2318,745,2088,2569]), ([290,289,80,18],[2273,2571]), ([289,146,80,96],[2318,745,499,172,2321,2466,2472,170,620,807,2573,2088,1169,2572,2515,2560,484,514]),
  ([100,178,146,648,80,96],[2574,2570,2318,745,258,2321,2466,2472,2484,1639,256,2529,812,92,244,2343,2510]), ([101,291,288,146,648,80],[2318,745,2321,2528,2093]), ([504,17,707,650,216,100,288,648,80,96],[2484,2318,745,359,2321,2466,2472,1867,1863,1677,2545]), ([17,707,650,216,100,146,648,80,96],[2574,2321,462,2577,2525,323,322,1658]), ([85,16,267,362,361,18],[224,1148]),
  ([216,291,146,648,80,96],[2321,2318,2570,2574,2576,2484,1639,2529,2466,2472,256,812,745,172,2575,159,807,2507,2343,90,607,2331,2554,627,2333,499,1327,2332,2307,2499,484,535,2578,2350,2579,1672,1656,225]), ([16,267,371,361,80,96],[2466,2472,2321,256,2318,812,2554,2350,2579,1672,2250,225]), ([291,146,648,80,96],[2574,2570,2318,745,499,359,172,52,2321,2466,2472,2576,2484,2575,1639,159,256,2529,812,807,816,607,627,2507,2530,2331,2343,108,764,90,2580,44,2581,11,12,1667,322,2525,346,1867,2544,2524,1868,484,1041]), ([168,176,100,146,648,80,96],[2582,2570,2574,2484,1639,2466,2472,2321,2318,2529,256,764,812,90,2581,135,134,627,607,571,807,2575,745,499,359,258,172,52,1659,185,157,2507,2530,2331,1297,1649,322,2525,2545,346,1867,1863,2544,2524,44,1868,484,1041]), ([217,176,100,146,648,80,96],[2583,2570,2574,2484,1639,2466,2472,2321,2318,2529,256,764,812,90,2581,596,816,805,620,2575,745,52,12,44,2551,2110,323,2566,1867]),
  ([176,100,146,648,80,96],[2318,2570,2574,2484,1639,256,620,812,2321,2529,2582,745,499,2466,2472,764,90,2581,134,2584,1327,2332,2559,462]), ([100,146,648,80,96],[2574,2570,2318,745,258,2321,2484,1639,256,812,2585,244,2343,2510]), ([146,648,80,96],[2318,745,2321,2574,2586,2528,2461,2092,256]), ([650,101,288,648,80,96],[2466,2318,745,172,2587,166,156,2492,2570,1639,256,812,52,47,258,242,584,2321,247,2502,2552,2581,2491,1327,134,2555,620,499,359,2472,462,1680,2533,2099,2474,323]), ([101,288,648,80,96],[2587,2570,2318,745,499,359,258,172,52,2321,2466,2472,242,156,47,166,2492,1639,256,247,812,627,584,2552,2502,2581,134,2491,2555,2588,494,616,2099,2493,323]),
  ([17,216,288,648,80,96],[2318,745,499,2466,2472,2321,2589,2484,1327,1860,2570,1639,256,620,2587,2487,462,11,2559]), ([90,84,168,361,100,80,96],[256,2318,745,258,2321,1672,1671,2248]), ([84,16,672,361,100,80,96],[2321,256,2318,812,2350,745,499,2466,2472,1860,2554,620,2559,470,2591,225,1652,886,2533]), ([216,288,648,80,96],[2466,2472,2321,2570,2589,2484,1639,256,2318,812,2554,2333,745,258,1327,2590,2592,224,228,2579,262,2248]), ([85,16,361,100,80,96],[2466,2472,2321,256,2318,812,2554,2333,745,258,224,228,2579,262,2248]),
  ([16,361,100,80,96],[2466,2472,2321,256,2318,812,2554,745,258,2350,2594,2591,225,1702,2250,2248]), ([176,144,84,288,648,80,96],[2589,2587,2570,2484,1639,2595,2490,462,2593,2318,256,596,620,745,499,359,52,2321,2466,2472,2335,1868,1668,547,514,374,484,344,354,2553,323,1867]), ([144,84,288,648,80,96],[2589,2587,2570,2484,1639,2595,2490,2593,256,2318,745,499,359,52,2321,2466,2472,2596,48,12,1868,2532,484,2099,2496,322,2481,1649]), ([84,288,648,80,96],[2589,2587,2570,2484,1639,2595,2490,2593,2318,256,812,745,258,52,2466,2472,2597,998,248,2343,322,92,547,12,2496,1649,2481]), ([288,648,80,96],[2587,2570,2318,745,172,52,2466,2472,2589,2484,1639,256,571,2593,2595,2598,11,134,547,48,167,187]),
  ([648,80,96],[2318,745,172,2466,2472,2587,2599,170,2573,571,2088,2190]), ([289,80,96],[2318,2600,497,571,745,172,2466,2472,2573,2574,2088,2190]), ([17,177,147,100,80,96],[2318,745,499,2600,495,485,2484,2321,2466,2472,497,2277,2601,627,596,359,52,463,462,1923,2485,48,1944,1863,322,2430,1658,344,2325]), ([92,168,218,44,707,16,650,46,144,649,80],[2321,497,2519,1649,1679,2561,19]), ([85,28,218,531,217,16,18],[19,23,364]),
  ([168,218,44,707,16,650,46,144,100,80,96],[2321,2600,497,2519,2601,2466,2472,2380,2484,2595,1237,2357,2318,745,499,2277,2603,330,2604,2256,1707]), ([291,147,100,80,96],[2484,2321,2466,2472,2318,745,499,2600,497,2277,2601,571,620,172,52,167,567,187,948,485,495,2602,2380,2382,2595,2352,1237,48,2605,614,471,20,504]), ([177,147,100,80,96],[2606,2484,2601,2600,497,2318,745,499,2466,495,2602,2382,2359]), ([136,587,251,585,434,275,531,218,506,217,16,578,290,305,288,80,18],[2366,796,1649,1950,20,654,782]), ([144,44,218,16,147,100,80,96],[2601,2600,497,2484,2595,2358,2321,2466,2472,2380,1237,2606,2318,745,258,812,2607,1843,2359,422,607,2381,627,816,805,499,307,2363,2334,2531,2536,588,484,535,2047,406,1230,2514,785,2608,23,1686]),
  ([145,506,706,16,176,147,305,80,96],[2601,2318,2600,497,627,745,499,422,359,2321,2466,2472,489,1953,535,1230,349,782]), ([137,283,218,217,650,649,80],[23,1686]), ([218,16,147,100,80,96],[2318,745,307,2606,2600,497,2466,2472,258,812,2321,2607,1843,2359,2484,2601,2595,2358,2610,2363,588,2334,2380,1237,422,607,2381,627,816,805,499,359,2609,344,409,783,108,535,60,484,2535,2611,796,2608,1945]), ([16,147,100,80,96],[2600,2466,2472,2318,745,258,497,812,2321,2607,1843,2606,2484,2601,52,2595,2359,2358,2610,2363,2612,547]), ([147,100,80,96],[2321,2466,2472,2318,745,499,2600,497,2277,812,258,2606,2607,1843,2613,463,1660]),
  ([144,17,176,100,80,96],[2321,2466,2472,2318,745,499,2600,497,2277,258,812,1843,463,1660,1923,2614,584,571,307,2511,2145,302,187]), ([17,176,100,80,96],[2600,2466,2472,2318,745,258,497,812,2321,1843,2614,2484,499,2277,2601,607,826,620,359,52,463,462,1923,2615,489,2331,948,390,44,1666,322,2545,351,1863]), ([145,219,217,100,80,96],[2318,2600,497,620,745,499,52,2466,2472,948,44]), ([144,176,100,80,96],[2616,2600,2466,2472,2318,745,258,497,812,2321,1843,2614,627,805,807,620,499,422,172,2515,2512,2507,484,406,537,535,159,2359]), ([92,176,100,80,96],[2600,2466,2472,2318,745,258,497,812,2321,1843,2601,2616,2380,2484,2595,1237,2618,2617,499,489,2047,2611,627,2614,607,2331,535,2277,1698,1977,504,20]),
  ([176,100,80,96],[2614,2484,2321,2466,2472,2318,745,499,2600,497,2277,2601,627,607,812,258,1843,2616,2380,2595,1237,2358,2618,489,2331,2617,2047,1040,535,2611,2619,330,2604,364,1707,20]), ([100,80,96],[2318,2600,497,620,745,499,2321,2614,2620,615,485,2515]), ([177,80,96],[2318,745,307,2621,295,172,156,258,242,2601,2600,497,584,805,823,499,2321,2466,2472,615,485,2511,2522,2534,2502,2505,2514,2532,2535,303,166,252,495,1923,1721,2581,2380,1237,2611,2366,2377,471,20,504]), ([650,16,217,283,675,362,290,434,251,307,371,218,649,80,18],[2611,2366,2377,471,20,504]), ([217,46,144,80,96],[2600,497,2321,2535,2532,2318,745,172,2621,584,258,242,2511,166,2466,156,2505,2328,422,607,2622,2381,252,307,303,295,785,805,2514,2502,823,2522,2601,627,816,611,812,499,359,2472,2491,2623,494,616,787,537,344,1230,2536,2519,2513,2608,23,1694,1925,782]),
  ([16,216,144,80,96],[2318,745,172,2621,2600,497,584,258,242,2321,2511,166,2466,156,2505,2328,2502,2534,2601,2472,2380,2581,1237]), ([46,144,80,96],[2318,745,172,2621,2600,497,584,258,242,2321,2511,166,2466,156,2505,2328,823,2522,2622,2601,627,812,499,359,2472,2532,2624,2625,1923,11,494,616,2555,787,537,323,2556,1863]), ([216,144,80,96],[2318,2600,497,584,745,258,2621,242,2321,2511,2466,2472,359,2622,627,499,2626,484,787,172,166,156,2505,2328,823,2522,2601,812,2625,11,2555,463,323,616,1863,537,2556]), ([585,251,18,506,434,275,531,218,587,217,16,578,290,305,288,80],[2608,23,545,1694,1649,1895]), ([144,80,96],[2622,2318,745,307,2621,295,172,156,258,242,2601,2600,497,584,627,607,816,805,823,812,499,422,359,2321,2466,2472,2511,2522,2505,2514,785,303,166,252,2381,2328,2626,484,787,2627,2491,2379,616,537,344,1230,2536,2519,2628]),
  ([531,84,17,305,506,216,288,80],[322,1649,1650,323,1863]), ([504,80,96],[2318,745,52,2621,2601,2600,497,2629,42,2092,47,2321,2466,2472,258,247,172,156,166,2492,1237,2380,11,499,489,2622,627,359,1863,2556,537,616,463,2557]), ([80,96],[2466,2472,2318,2321,745,52,172,258,359,499,2600,497,627,2601,2621,156,2622,2629,489,42,247,2092,166,787,2492,1237,2380,322,2631,323,349,535,537,1658,616,462]), ([707,504,96],[2466,2472,2632,2194,2192,498,51,2558,1821,17,171,141,2258,1597,358,1745,1038,1867]), ([504,708,96],[2466,2472,2632,2194,2192,498,51,2558,1821,17,171,141,2258,1597,2633,625,624,497,1867]),
  ([708,96],[2466,2472,2632,2192,498,51,2194,2558,358,2634,357,332,625,770]), ([193,110,96],[2635,2466,2472,2632,2194,2192,498,51,2558,1821,17,171,141,2258,1597,359,357,497,798,2633,1867,664,2503,534]), ([504,648,110,216,96],[2635,2466,2472,2632,2194,2192,498,51,2558,1821,17,171,141,2258,1597,359,1863,2633,1867,664,2503,534]), ([505,192,177,40,96],[2632,1821,359,2466,2472,2194,2192,656,591,2505]), ([649,110,216,96],[2466,2472,2632,2194,2192,498,51,2558,1821,17,171,141,2258,358,328,1597,499,359,1745,472,1896,2563,364,2549,349,2501,1863]),
  ([110,40,216,96],[2466,2472,2632,2192,498,51,2194,2558,358,1821,359,2636,2639,2637,656,332,2638,2505,770,1957,349]), ([672,46,96],[2632,2466,2472,2192,498,468,51,17,2194,2558,503,2548]), ([111,216,96],[2466,2472,2632,2194,2192,498,51,2558,1821,17,171,141,2258,358,328,1597,499,484,2641,1327,472,489,2563]), ([216,96],[2466,2472,2632,2194,2192,498,51,2558,1821,17,171,141,2258,468,1597,172,2642,2639,2640,1327,156,886]), ([96],[2466,2472,2632,1821,2192,2194,52,172,359,499,51,171,358,498,2558,17,141,1597,328,468,2258,2643,50,21,1898,2179,770,386,177,594,2526,2277,2521,1867,754,2520])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s14 : List (List ℕ × List ℕ) := [
  ([197,16,217],[2644,846,50,52,172,359,499,25,40,155,2527,342,482,2517,1907,2531,1911,2532,2535,1898,2318,1913,807,1910,2508,1906,2542,352]), ([196],[745,1821,2318]), ([221],[2646,52]), ([293],[2646,172]), ([509],[2646,359]),
  ([653],[2646,499]), ([33],[2647,2644,25]), ([41],[2648,2644,155]), ([45],[2649,2644,342]), ([47],[2650,2644,482]),
  ([217],[2646,2647,2644,2653,2650,2651,2654,50,846,2645,40,2517,1868,2532]), ([651],[2651,2644,2516]), ([80,289],[2646,2648,2647,2649,2654,2656,2644,2655,2653,2651,170,160,2532,2550,2318,2573,620,466,2515,45,352,15,2071,2562,326,2543,2539,882,2541]), ([289],[2646,2644,2651,2656,2550,2657,464,137,460,1597]), ([307,304,81,218,18],[2652,2651,2644,2648,2656,1303,171,165,570,2509]),
  ([304,218,81],[2656,2651,2652,464,2302,2659]), ([672,20,16,18,30],[2651,2654,503,2548]), ([218,144,81],[2658,2655,2651,2654,2656,460,468,464,17,2660,2661,1327,497,472,2532,1896]), ([144,81],[2655,2658,2651,2654,2652,2644,2647,2662,51,45,2507,2506,2499,807,570,1327,497]), ([304,81],[2652,2651,2644,2647,2660,51,45,570,2509]),
  ([81],[2656,2650,2649,2655,2658,2646,2651,2653,2648,2644,464,468,460,2663,487,347,2664,1327,1863,2661,2518,664,2500,137,165]), ([195],[2665,2318]), ([649,146],[2644,2650,2666,2652,2651,497,487,807,2507]), ([146],[2654,2658,2655,2666,2651,2652,2499,2667,1327,570,2509]), ([291],[2668,2644,2648,165]),
  ([219],[2668,2644,2647,45]), ([507],[2668,2649,2644,352]), ([19],[2670,2649,2671,2654,2666,2651,2650,2653,2644,2656,2665,2655,466,15,2562,326,2539,2543,2541,2538,882]), ([304],[2672,2652,2669,2665,2492]), ([193],[2673,2644,2656,2671,2658,2665,2651,2672,2669,2370]),
  ([260],[2674,2666,807]), ([21,649],[2652,2650,2654,2674,2670,2669,2656,2672,2644,2671,2673,2655,2658,2665,2653,2666,2651,487,2532,1923,2535,2531,2505,138,139,2289,1686,790,527,1912,330,1863,2541]), ([137,649],[2653,2650,2654,2674,2651,2670,2656,2665,2671,2668,2672,2646,2644,2673,2655,2658,2676,487,2532,1923,2535,2531,2290,1679,330,334,1231,1863]), ([649],[2644,2650,2674,2651,2654,2653,2670,2672,2671,2665,2656,487,2519,2532,2531,1923,2676,2677,364,504,330,1698]), ([673],[2678,2673,2655,2658,1327]),
  ([674],[2679,2651,2654,2548]), ([136,20,16,24],[2665,2656,2680,2679,2672,2671,2646,2644,2651,2658,2655,2673,2678,2649,2675,2652,2674,177,66,2505,2537,347,1155,1863,2540,2518,1653]), ([504,20,16],[2655,2678,2658,2673,2646,2651,2644,2671,2672,2679,2680,2656,2665,1863,1867,2518,2540,1653]), ([20,16],[2665,2653,2654,2651,2674,2671,2644,2649,2669,2656,2680,2672,2679,2661,1652,470,142,2681,2682,347,334,590,2531,1658]), ([505,16],[2679,2680,2656,2649,2652,2674,2651,2654,2653,2669,2671,2665,2644,2672,2683,138,1680,470,347,2505,2519,2531,2289,1694,1912,527]),
  ([504],[2655,2678,2658,2673,2646,2651,2644,2672,2679,2656,2671,2680,2669,2665,1863,1867,2518,2540,2241]), ([145],[2685,2644,2649,347]), ([16],[2685,2684]), ([530],[2686,2653,2674,2651,2519]), ([85],[2687,2670,11]),
  ([],[2687,2689,2688,2673,2671,2655,2658,2665,2630])]

def T0 : Tr := baseT 3 misList tagList
def T1 : Tr := insAll 14 T0 545 s0
def T2 : Tr := insAll 14 T1 695 s1
def T3 : Tr := insAll 14 T2 845 s2
def T4 : Tr := insAll 14 T3 995 s3
def T5 : Tr := insAll 14 T4 1145 s4
def T6 : Tr := insAll 14 T5 1295 s5
def T7 : Tr := insAll 14 T6 1445 s6
def T8 : Tr := insAll 14 T7 1595 s7
def T9 : Tr := insAll 14 T8 1745 s8
def T10 : Tr := insAll 14 T9 1895 s9
def T11 : Tr := insAll 14 T10 2045 s10
def T12 : Tr := insAll 14 T11 2195 s11
def T13 : Tr := insAll 14 T12 2345 s12
def T14 : Tr := insAll 14 T13 2495 s13
def T15 : Tr := insAll 14 T14 2645 s14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 14 T0 545 s0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1 : chk 14 T1 695 s1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2 : chk 14 T2 845 s2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3 : chk 14 T3 995 s3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4 : chk 14 T4 1145 s4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5 : chk 14 T5 1295 s5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6 : chk 14 T6 1445 s6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7 : chk 14 T7 1595 s7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p8 : chk 14 T8 1745 s8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9 : chk 14 T9 1895 s9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10 : chk 14 T10 2045 s10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11 : chk 14 T11 2195 s11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12 : chk 14 T12 2345 s12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13 : chk 14 T13 2495 s13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14 : chk 14 T14 2645 s14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pe : nilAt T15 2690 = true := by decide +kernel

end PEqualNP.Outside.L_meta_138263_aux

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_138263 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  dsimp only
  exact PEqualNP.Outside.L_meta_138263_aux.refute (fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)) 3 PEqualNP.Outside.L_meta_138263_aux.misList PEqualNP.Outside.L_meta_138263_aux.T15 2690 (by decide +kernel)
    (fun C hs hn hp => PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s14 PEqualNP.Outside.L_meta_138263_aux.T14 2645
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s13 PEqualNP.Outside.L_meta_138263_aux.T13 2495
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s12 PEqualNP.Outside.L_meta_138263_aux.T12 2345
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s11 PEqualNP.Outside.L_meta_138263_aux.T11 2195
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s10 PEqualNP.Outside.L_meta_138263_aux.T10 2045
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s9 PEqualNP.Outside.L_meta_138263_aux.T9 1895
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s8 PEqualNP.Outside.L_meta_138263_aux.T8 1745
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s7 PEqualNP.Outside.L_meta_138263_aux.T7 1595
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s6 PEqualNP.Outside.L_meta_138263_aux.T6 1445
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s5 PEqualNP.Outside.L_meta_138263_aux.T5 1295
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s4 PEqualNP.Outside.L_meta_138263_aux.T4 1145
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s3 PEqualNP.Outside.L_meta_138263_aux.T3 995
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s2 PEqualNP.Outside.L_meta_138263_aux.T2 845
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s1 PEqualNP.Outside.L_meta_138263_aux.T1 695
      (PEqualNP.Outside.L_meta_138263_aux.chk_sound C PEqualNP.Outside.L_meta_138263_aux.misList 14 PEqualNP.Outside.L_meta_138263_aux.s0 PEqualNP.Outside.L_meta_138263_aux.T0 545
      (PEqualNP.Outside.L_meta_138263_aux.baseT_all C 3 PEqualNP.Outside.L_meta_138263_aux.misList PEqualNP.Outside.L_meta_138263_aux.tagList hs hn hp) PEqualNP.Outside.L_meta_138263_aux.p0) PEqualNP.Outside.L_meta_138263_aux.p1) PEqualNP.Outside.L_meta_138263_aux.p2) PEqualNP.Outside.L_meta_138263_aux.p3) PEqualNP.Outside.L_meta_138263_aux.p4) PEqualNP.Outside.L_meta_138263_aux.p5) PEqualNP.Outside.L_meta_138263_aux.p6) PEqualNP.Outside.L_meta_138263_aux.p7) PEqualNP.Outside.L_meta_138263_aux.p8) PEqualNP.Outside.L_meta_138263_aux.p9) PEqualNP.Outside.L_meta_138263_aux.p10) PEqualNP.Outside.L_meta_138263_aux.p11) PEqualNP.Outside.L_meta_138263_aux.p12) PEqualNP.Outside.L_meta_138263_aux.p13) PEqualNP.Outside.L_meta_138263_aux.p14)
    PEqualNP.Outside.L_meta_138263_aux.pe
