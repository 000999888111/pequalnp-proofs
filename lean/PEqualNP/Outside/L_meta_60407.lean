import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_60407
open PEqualNP.CircuitLowerBounds
abbrev W := BitVec 6
private def bit (k : Fin 6) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 6) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 6) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#6)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def base : List W := [62,60,56,48,32,0,63]

def addUniq (v : W) (acc : List W) : List W :=
  if acc.contains v then acc else v :: acc

def bchoicesAux (s : List W) : List W → List W → List W
  | [], acc => acc
  | a :: t, acc =>
    let acc1 := t.foldl (fun r b =>
      let r1 := if s.contains (a &&& b) then r else addUniq (a &&& b) r
      if s.contains (a ||| b) then r1 else addUniq (a ||| b) r1) acc
    bchoicesAux s t acc1

def bchoices (s : List W) : List W := bchoicesAux s s []

def nchoices (s : List W) : List W :=
  s.foldl (fun r a => if s.contains (~~~a) then r else addUniq (~~~a) r) []

def won (s : List W) : Bool := s.contains 13 && s.contains 14 && s.contains 41

def missingList (s : List W) : List W := ([13,14,41] : List W).filter (fun x => !(s.contains x))

def scan : Nat → Nat → List W → Bool
  | 0, _, s => won s
  | k+1, n, s =>
    won s || (decide ((missingList s).length ≤ k+1) &&
      ((bchoices s).any (fun v => scan k n (v::s)) ||
       (decide (0 < n) && (nchoices s).any (fun v => scan k (n-1) (v::s)))))

theorem mem_addUniq_self (v : W) (acc : List W) : v ∈ addUniq v acc := by
  unfold addUniq
  split <;> simp_all [List.contains_iff_mem]

theorem mem_addUniq_of_mem {x v : W} {acc : List W} (h : x ∈ acc) : x ∈ addUniq v acc := by
  unfold addUniq
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem foldl_b_mem_of_mem (s : List W) (a : W) (t acc : List W) {x : W} (hx : x ∈ acc) :
    x ∈ t.foldl (fun r b =>
      let r1 := if s.contains (a &&& b) then r else addUniq (a &&& b) r
      if s.contains (a ||| b) then r1 else addUniq (a ||| b) r1) acc := by
  induction t generalizing acc with
  | nil => exact hx
  | cons b tb ih =>
    simp only [List.foldl_cons]
    apply ih
    have h1 : x ∈ (if s.contains (a &&& b) then acc else addUniq (a &&& b) acc) := by
      by_cases hc : s.contains (a &&& b) = true
      · simp only [hc, ↓reduceIte]; exact hx
      · simp only [hc, ↓reduceIte]; exact mem_addUniq_of_mem hx
    by_cases hc2 : s.contains (a ||| b) = true
    · simp only [hc2, ↓reduceIte]; exact h1
    · simp only [hc2, ↓reduceIte]; exact mem_addUniq_of_mem h1

theorem foldl_b_and_or (s : List W) (a b : W) (t acc : List W) (hb : b ∈ t) :
    ((a &&& b) ∈ s ∨ (a &&& b) ∈ t.foldl (fun r c =>
      let r1 := if s.contains (a &&& c) then r else addUniq (a &&& c) r
      if s.contains (a ||| c) then r1 else addUniq (a ||| c) r1) acc) ∧
    ((a ||| b) ∈ s ∨ (a ||| b) ∈ t.foldl (fun r c =>
      let r1 := if s.contains (a &&& c) then r else addUniq (a &&& c) r
      if s.contains (a ||| c) then r1 else addUniq (a ||| c) r1) acc) := by
  induction t generalizing acc with
  | nil => cases hb
  | cons c tc ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · constructor
      · by_cases h : (a &&& b) ∈ s
        · exact Or.inl h
        · right
          apply foldl_b_mem_of_mem
          have hc : s.contains (a &&& b) = false := by simp [List.contains_iff_mem, h]
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          by_cases hc2 : s.contains (a ||| b) = true
          · simp only [hc2, ↓reduceIte]; exact mem_addUniq_self _ _
          · simp only [hc2, ↓reduceIte]; exact mem_addUniq_of_mem (mem_addUniq_self _ _)
      · by_cases h : (a ||| b) ∈ s
        · exact Or.inl h
        · right
          apply foldl_b_mem_of_mem
          have hc : s.contains (a ||| b) = false := by simp [List.contains_iff_mem, h]
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact mem_addUniq_self _ _
    · exact ih _ hb'

theorem bchoicesAux_mem_of_mem (s t acc : List W) {x : W} (hx : x ∈ acc) :
    x ∈ bchoicesAux s t acc := by
  induction t generalizing acc with
  | nil => exact hx
  | cons a ta ih => exact ih _ (foldl_b_mem_of_mem s a ta acc hx)

theorem w_and_self : ∀ a : W, a &&& a = a := by decide
theorem w_or_self : ∀ a : W, a ||| a = a := by decide
theorem w_and_comm : ∀ a b : W, a &&& b = b &&& a := by decide
theorem w_or_comm : ∀ a b : W, a ||| b = b ||| a := by decide

theorem bchoicesAux_mem (s t acc : List W) (ht : ∀ x ∈ t, x ∈ s) {a b : W} (ha : a ∈ t) (hb : b ∈ t) :
    ((a &&& b) ∈ s ∨ (a &&& b) ∈ bchoicesAux s t acc) ∧
    ((a ||| b) ∈ s ∨ (a ||| b) ∈ bchoicesAux s t acc) := by
  induction t generalizing acc with
  | nil => cases ha
  | cons c tc ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨Or.inl (by rw [w_and_self]; exact ht _ (List.mem_cons.mpr (.inl rfl))),
               Or.inl (by rw [w_or_self]; exact ht _ (List.mem_cons.mpr (.inl rfl)))⟩
      · have ⟨h1, h2⟩ := foldl_b_and_or s a b tc acc hb'
        exact ⟨h1.imp id (bchoicesAux_mem_of_mem s tc _), h2.imp id (bchoicesAux_mem_of_mem s tc _)⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have ⟨h1, h2⟩ := foldl_b_and_or s b a tc acc ha'
        rw [w_and_comm b a] at h1
        rw [w_or_comm b a] at h2
        exact ⟨h1.imp id (bchoicesAux_mem_of_mem s tc _), h2.imp id (bchoicesAux_mem_of_mem s tc _)⟩
      · exact ih _ (fun x hx => ht x (List.mem_cons_of_mem _ hx)) ha' hb'

theorem bchoices_mem {s : List W} {a b : W} (ha : a ∈ s) (hb : b ∈ s) :
    ((a &&& b) ∈ s ∨ (a &&& b) ∈ bchoices s) ∧ ((a ||| b) ∈ s ∨ (a ||| b) ∈ bchoices s) :=
  bchoicesAux_mem s s [] (fun _ h => h) ha hb

theorem foldl_n_mem_of_mem (s t acc : List W) {x : W} (hx : x ∈ acc) :
    x ∈ t.foldl (fun r a => if s.contains (~~~a) then r else addUniq (~~~a) r) acc := by
  induction t generalizing acc with
  | nil => exact hx
  | cons a ta ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hc : s.contains (~~~a) = true
    · simp only [hc, ↓reduceIte]; exact hx
    · simp only [hc, ↓reduceIte]; exact mem_addUniq_of_mem hx

theorem nchoices_mem {s : List W} {a : W} (ha : a ∈ s) : (~~~a) ∈ s ∨ (~~~a) ∈ nchoices s := by
  have aux : ∀ t acc : List W, a ∈ t → (~~~a) ∈ s ∨ (~~~a) ∈ t.foldl (fun r x => if s.contains (~~~x) then r else addUniq (~~~x) r) acc := by
    intro t
    induction t with
    | nil => intro _ h; cases h
    | cons c tc ih =>
      intro acc h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · by_cases hs : (~~~a) ∈ s
        · exact Or.inl hs
        · right
          apply foldl_n_mem_of_mem
          have hc : s.contains (~~~a) = false := by simp [List.contains_iff_mem, hs]
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact mem_addUniq_self _ _
      · exact ih _ h'
  exact aux s [] ha

theorem canRead {s w : List W} (hz : (0 : W) ∈ s) (hw : ∀ a ∈ w, a ∈ s) (i : Nat) :
    w.getD i 0 ∈ s := by
  by_cases h : i < w.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact hw _ (List.getElem_mem h)
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)] using hz

theorem action_mem_bin (w s : List W) (g : Gate) (hg : legal g) (hnot : g.op ≠ .not)
    (hz : (0 : W) ∈ s) (ht : (~~~(0 : W)) ∈ s) (hw : ∀ a ∈ w, a ∈ s) :
    action w g ∈ s ∨ action w g ∈ bchoices s := by
  have topAnd : ∀ x : W, x &&& 63#6 = x := by decide
  rcases g with ⟨op,args⟩
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change op ≠ .not at hnot
  change args.length ≤ 2 at cap
  rcases hop with rfl | rfl | rfl
  · rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
    · exact Or.inl ht
    · simp [action, topAnd]; exact Or.inl (canRead hz hw i)
    · simp [action, topAnd]; exact (bchoices_mem (canRead hz hw i) (canRead hz hw j)).1
  · rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
    · exact Or.inl hz
    · simp [action]; exact Or.inl (canRead hz hw i)
    · simp [action]; exact (bchoices_mem (canRead hz hw i) (canRead hz hw j)).2
  · exact absurd rfl hnot

theorem action_mem_not (w s : List W) (g : Gate) (hg : g.op = .not)
    (hz : (0 : W) ∈ s) (hw : ∀ a ∈ w, a ∈ s) :
    action w g ∈ s ∨ action w g ∈ nchoices s := by
  rcases g with ⟨op,args⟩
  change op = .not at hg
  subst hg
  rcases args with _ | ⟨i, _⟩
  · simp [action]; exact nchoices_mem hz
  · simp [action]; exact nchoices_mem (canRead hz hw i)

def run (gs : List Gate) (w : List W) := gs.foldl (fun l g => l ++ [action l g]) w

theorem simulate (gs : List Gate) (w : List W) (hg : ∀ g ∈ gs, legal g) (t : Fin 6) :
    gs.foldl step (w.map (bit t)) = (run gs w).map (bit t) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons,action_spec w g (hg g (by simp)) t]
    exact ih _ (fun a ha => hg a (by simp [ha]))

theorem run_tail (gs : List Gate) (w : List W) :
    ∃ u, run gs w = w ++ u ∧ u.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[],by simp [run],rfl⟩
  | cons g gs ih =>
    obtain ⟨u,e,sz⟩ := ih (w ++ [action w g])
    refine ⟨action w g :: u,?_,by simp [sz]⟩
    change run gs (w ++ [action w g]) = _
    simpa using e

theorem missing_le (gs : List Gate) (w s : List W)
    (hw : ∀ a ∈ w, a ∈ s) (hwin : ∀ a ∈ ([13,14,41] : List W), a ∈ run gs w) :
    (missingList s).length ≤ gs.length := by
  obtain ⟨u,e,sz⟩ := run_tail gs w
  have nd : (missingList s).Nodup := (show ([13,14,41] : List W).Nodup by decide).filter _
  have sub : (missingList s).toFinset ⊆ u.toFinset := by
    intro a ha
    have h := List.mem_filter.mp (List.mem_toFinset.mp ha)
    have h' := hwin a h.1
    rw [e] at h'
    apply List.mem_toFinset.mpr
    apply (List.mem_append.mp h').resolve_left
    intro ha
    simpa [hw a ha] using h.2
  have h := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd] at h
  exact (h.trans (List.toFinset_card_le _)).trans_eq sz

def isNotOp : GateOp → Bool
  | .not => true
  | _ => false

def gNotCount (gs : List Gate) : Nat :=
  (gs.filter fun g => isNotOp g.op).length

theorem gNotCount_eq (D : Circuit) : gNotCount D.gates = PEqualNP.NotBracket.notCount D := by
  unfold gNotCount PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g _
  cases g.op <;> rfl

theorem scan_step_k {k n : Nat} {s : List W} (h : scan k n s = true) : scan (k + 1) n s = true := by
  induction k generalizing n s with
  | zero =>
    change won s = true at h
    rw [scan]
    simp [h]
  | succ k ih =>
    rw [scan] at h ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h ⊢
    rcases h with hwon | ⟨hml, hbr⟩
    · exact Or.inl hwon
    · right
      refine ⟨by omega, ?_⟩
      rcases hbr with ⟨v, hv, hs⟩ | ⟨hn, ⟨v, hv, hs⟩⟩
      · exact Or.inl ⟨v, hv, ih hs⟩
      · exact Or.inr ⟨hn, v, hv, ih hs⟩

theorem scan_mono_k {k1 k2 n : Nat} {s : List W} (hle : k1 ≤ k2) (h : scan k1 n s = true) :
    scan k2 n s = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact scan_step_k ih

theorem winning (k n : Nat) (gs : List Gate) (w s : List W)
    (hl : gs.length ≤ k) (hnc : gNotCount gs ≤ n)
    (hg : ∀ g ∈ gs, legal g) (hz : (0 : W) ∈ s) (ht : (~~~(0 : W)) ∈ s)
    (hw : ∀ a ∈ w, a ∈ s) (hwin : ∀ a ∈ ([13,14,41] : List W), a ∈ run gs w) :
    scan k n s = true := by
  induction gs generalizing k n w s with
  | nil =>
    have hw1 : won s = true := by
      simp only [won, Bool.and_eq_true, List.contains_iff_mem]
      exact ⟨⟨hw _ (hwin _ (by simp)), hw _ (hwin _ (by simp))⟩, hw _ (hwin _ (by simp))⟩
    cases k with
    | zero => exact hw1
    | succ k => simp [scan, hw1]
  | cons g gs ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have bound : (missingList s).length ≤ k + 1 := (missing_le (g :: gs) w s hw hwin).trans hl
      have hs : gs.length ≤ k := by simpa using hl
      have hgs : ∀ a ∈ gs, legal a := fun a ha => hg a (by simp [ha])
      let z := action w g
      have htail : ∀ a ∈ ([13,14,41] : List W), a ∈ run gs (w ++ [z]) := hwin
      have hnc_tail : gNotCount gs ≤ n := by
        have hle : gNotCount gs ≤ gNotCount (g :: gs) := by
          unfold gNotCount
          rw [List.filter_cons]
          split <;> simp
        exact hle.trans hnc
      by_cases hmem : z ∈ s
      · apply scan_step_k
        exact ih k n (w ++ [z]) s hs hnc_tail hgs hz ht (by
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hw a ha
          · simpa only [List.mem_singleton.mp ha] using hmem) htail
      · simp only [scan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
        right
        refine ⟨bound, ?_⟩
        by_cases hnot : g.op = .not
        · have hnc1 : gNotCount (g :: gs) = gNotCount gs + 1 := by
            unfold gNotCount
            rw [List.filter_cons, hnot]
            rfl
          have hnpos : 0 < n := by omega
          have hnc' : gNotCount gs ≤ n - 1 := by omega
          have hv : z ∈ nchoices s := (action_mem_not w s g hnot hz hw).resolve_left hmem
          right
          refine ⟨hnpos, z, hv, ih k (n - 1) (w ++ [z]) (z :: s) hs hnc' hgs
            (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ ht) ?_ htail⟩
          intro a ha
          rcases List.mem_append.mp ha with h1 | h1
          · exact List.mem_cons_of_mem _ (hw a h1)
          · exact List.mem_cons.mpr (.inl (by simpa using h1))
        · have hv : z ∈ bchoices s := (action_mem_bin w s g (hg g (by simp)) hnot hz ht hw).resolve_left hmem
          left
          refine ⟨z, hv, ih k n (w ++ [z]) (z :: s) hs hnc_tail hgs
            (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ ht) ?_ htail⟩
          intro a ha
          rcases List.mem_append.mp ha with h1 | h1
          · exact List.mem_cons_of_mem _ (hw a h1)
          · exact List.mem_cons.mpr (.inl (by simpa using h1))

theorem rejectStep (k n : Nat) (s bL nL : List W)
    (hwon : won s = false)
    (hb : (bchoices s).all (fun v => bL.contains v) = true)
    (hn : 0 < n → (nchoices s).all (fun v => nL.contains v) = true)
    (hbc : ∀ v ∈ bL, scan k n (v :: s) = false)
    (hnc : 0 < n → ∀ v ∈ nL, scan k (n - 1) (v :: s) = false) :
    scan (k + 1) n s = false := by
  cases h : scan (k + 1) n s with
  | false => rfl
  | true =>
    simp only [scan, hwon, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h.2 with ⟨v, hv, hsv⟩ | ⟨hnpos, v, hv, hsv⟩
    · have hm : v ∈ bL := List.contains_iff_mem.mp (List.all_eq_true.mp hb v hv)
      simp [hbc v hm] at hsv
    · have hm : v ∈ nL := List.contains_iff_mem.mp (List.all_eq_true.mp (hn hnpos) v hv)
      simp [hnc hnpos v hm] at hsv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2 : scan 5 1 [33,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3 : scan 5 1 [49,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : scan 5 1 [57,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5 : scan 5 1 [61,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6 : scan 5 0 [3,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7 : scan 5 0 [7,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : scan 5 0 [15,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9 : scan 5 0 [31,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block1 : scan 6 1 [1,62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 1 [1,62,60,56,48,32,0,63] [33,49,57,61] [3,7,15,31] (by decide) (by decide) (fun _ => by decide)
  · intro v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact block2
    · exact block3
    · exact block4
    · exact block5
  · intro _ v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact block6
    · exact block7
    · exact block8
    · exact block9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11 : scan 5 1 [2,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : scan 5 1 [35,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13 : scan 5 1 [51,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14 : scan 5 1 [59,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15 : scan 5 0 [1,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : scan 5 0 [7,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17 : scan 5 0 [15,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18 : scan 5 0 [31,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block10 : scan 6 1 [3,62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 1 [3,62,60,56,48,32,0,63] [2,35,51,59] [1,7,15,31] (by decide) (by decide) (fun _ => by decide)
  · intro v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact block11
    · exact block12
    · exact block13
    · exact block14
  · intro _ v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact block15
    · exact block16
    · exact block17
    · exact block18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : scan 5 1 [4,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21 : scan 5 1 [6,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22 : scan 5 1 [39,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23 : scan 5 1 [55,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : scan 5 0 [1,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25 : scan 5 0 [3,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26 : scan 5 0 [15,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27 : scan 5 0 [31,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block19 : scan 6 1 [7,62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 1 [7,62,60,56,48,32,0,63] [4,6,39,55] [1,3,15,31] (by decide) (by decide) (fun _ => by decide)
  · intro v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact block20
    · exact block21
    · exact block22
    · exact block23
  · intro _ v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact block24
    · exact block25
    · exact block26
    · exact block27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29 : scan 5 1 [8,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block30 : scan 5 1 [12,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block31 : scan 5 1 [14,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : scan 5 1 [47,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block33 : scan 5 0 [1,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block34 : scan 5 0 [3,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block35 : scan 5 0 [7,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : scan 5 0 [31,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block28 : scan 6 1 [15,62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 1 [15,62,60,56,48,32,0,63] [8,12,14,47] [1,3,7,31] (by decide) (by decide) (fun _ => by decide)
  · intro v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact block29
    · exact block30
    · exact block31
    · exact block32
  · intro _ v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact block33
    · exact block34
    · exact block35
    · exact block36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block38 : scan 5 1 [16,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block39 : scan 5 1 [24,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : scan 5 1 [28,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block41 : scan 5 1 [30,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block42 : scan 5 0 [1,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block43 : scan 5 0 [3,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : scan 5 0 [7,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block45 : scan 5 0 [15,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block37 : scan 6 1 [31,62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 1 [31,62,60,56,48,32,0,63] [16,24,28,30] [1,3,7,15] (by decide) (by decide) (fun _ => by decide)
  · intro v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact block38
    · exact block39
    · exact block40
    · exact block41
  · intro _ v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact block42
    · exact block43
    · exact block44
    · exact block45

theorem block0 : scan 7 2 [62,60,56,48,32,0,63] = false := by
  apply rejectStep 6 2 [62,60,56,48,32,0,63] [] [1,3,7,15,31] (by decide) (by decide) (fun _ => by decide)
  · intro v hv; cases hv
  · intro _ v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact block1
    · exact block10
    · exact block19
    · exact block28
    · exact block37

theorem exhausted : scan 7 2 base = false := block0


theorem eqMask {w : W} {n : Nat} (h : ∀ t : Fin 6, bit t w = n.testBit t.val) :
    w = BitVec.ofNat 6 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_ofNat]
  simpa [hj,bit] using h ⟨j,hj⟩

theorem finish (D : Circuit) (p q r : Fin (7+D.size)) (hf : PEqualNP.MetaComplexity.FanInTwo D)
    (hnc : PEqualNP.NotBracket.notCount D ≤ 2)
    (hs : D.size ≤ 7) (he : ∀ t : Fin 6,
      let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
      let w := D.wires xs
      w.getD p.val false = (13 : Nat).testBit t.val ∧
      w.getD q.val false = (14 : Nat).testBit t.val ∧
      w.getD r.val false = (41 : Nat).testBit t.val) : False := by
  have hg : ∀ g ∈ D.gates, legal g := fun g h => ⟨(hf g h).1,(hf g h).2⟩
  have sample : ∀ t : Fin 6, base.map (bit t) =
      List.ofFn (fun i : Fin 5 => decide (i.val < t.val)) ++ [false,true] := by decide +kernel
  let l := run D.gates base
  have out (i : Nat) (t : Fin 6) :
      (D.wires (List.ofFn (fun j : Fin 5 => decide (j.val < t.val)) ++ [false,true])).getD i false =
      bit t (l.getD i 0) := by
    rw [← sample t]
    change (D.gates.foldl step _).getD i false = _
    rw [simulate D.gates base hg t,read_bit]
  have a : l.getD p.val 0 = 13 := eqMask (n:=13) (fun t => (out p t).symm.trans (he t).1)
  have b : l.getD q.val 0 = 14 := eqMask (n:=14) (fun t => (out q t).symm.trans (he t).2.1)
  have c : l.getD r.val 0 = 41 := eqMask (n:=41) (fun t => (out r t).symm.trans (he t).2.2)
  have mem (i : Nat) (hn : l.getD i 0 ≠ 0) : l.getD i 0 ∈ l := by
    by_cases hi : i < l.length
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi)] at hn
  have hnc' : gNotCount D.gates ≤ 2 := by rw [gNotCount_eq]; exact hnc
  have win := winning 7 2 D.gates base base hs hnc' hg (by decide) (by decide) (fun _ h => h) (by
    intro j hj
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact a ▸ mem p (by rw [a]; decide)
    · exact b ▸ mem q (by rw [b]; decide)
    · exact c ▸ mem r (by rw [c]; decide))
  exact Bool.noConfusion (exhausted.symm.trans win)
end PEqualNP.Outside.L_meta_60407
theorem PEqualNP.Outside.L_meta_60407 : (¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (13 : Nat).testBit t.val ∧
    w.getD q.val false = (14 : Nat).testBit t.val ∧
    w.getD r.val false = (41 : Nat).testBit t.val)) := by
  rintro ⟨D,p,q,r,hf,_,hnc,hs,he⟩
  exact PEqualNP.Outside.L_meta_60407.finish D p q r hf hnc hs he
