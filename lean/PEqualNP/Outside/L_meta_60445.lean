import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_60445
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
def choices (s : List W) : List W :=
  (s.flatMap fun a => (~~~a) :: s.flatMap (fun b => [a &&& b, a ||| b])).eraseDups
def won (s : List W) : Bool := s.contains 38 && s.contains 44 && s.contains 52
def missing (s : List W) := ([38,44,52] : List W).filter (fun x => !(s.contains x))
def allowed (s : List W) (v : W) : Bool :=
  s.any fun a => ~~~a == v || s.any (fun b => (a &&& b) == v || (a ||| b) == v)

theorem allowed_of {s : List W} {v : W} (h : v ∈ choices s) : allowed s v = true := by
  simp only [choices,List.mem_eraseDups,List.mem_flatMap,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with ⟨a,ha,h | ⟨b,hb,h | h⟩⟩
  · subst v
    exact List.any_eq_true.mpr ⟨a,ha,by simp⟩
  · subst v
    apply List.any_eq_true.mpr
    refine ⟨a,ha,?_⟩
    simp only [Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨b,hb,by simp⟩)
  · subst v
    apply List.any_eq_true.mpr
    refine ⟨a,ha,?_⟩
    simp only [Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨b,hb,by simp⟩)

def candidates (k : Nat) (s : List W) : List W :=
  if (missing s).length ≤ k then choices s else (missing s).filter (allowed s)

def scan : Nat → List W → Bool
  | 0, s => won s
  | k+1, s => decide ((missing s).length ≤ k+1) && (scan k s || (candidates k s).any (fun v => !(s.contains v) && scan k (v::s)))

theorem next_ok {k : Nat} {v : W} {s : List W} (bound : (missing s).length ≤ k+1)
    (later : (missing (v :: s)).length ≤ k) (hv : v ∈ choices s) (hn : v ∉ s)
    (h : scan k (v::s) = true) : scan (k+1) s = true := by
  simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨bound, Or.inr (List.any_eq_true.mpr ⟨v,?_,by simp [hn,h]⟩)⟩
  unfold candidates
  split
  · exact hv
  · rename_i hb
    apply List.mem_filter.mpr
    refine ⟨?_,allowed_of hv⟩
    by_contra hv'
    have eq : missing (v::s) = missing s := by
      unfold missing
      apply List.filter_congr
      intro a ha
      have ne : a ≠ v := by
        rintro rfl
        exact hv' (List.mem_filter.mpr ⟨ha,by simpa using hn⟩)
      simp [ne]
    rw [eq] at later
    exact hb later

theorem ops_mem {s : List W} {a b : W} (ha : a ∈ s) (hb : b ∈ s) :
    (~~~a) ∈ choices s ∧ (a &&& b) ∈ choices s ∧ (a ||| b) ∈ choices s := by
  simp only [choices,List.mem_eraseDups,List.mem_flatMap,List.mem_cons,List.mem_nil_iff,or_false]
  exact ⟨⟨a,ha,Or.inl rfl⟩,⟨a,ha,Or.inr ⟨b,hb,Or.inl rfl⟩⟩,⟨a,ha,Or.inr ⟨b,hb,Or.inr rfl⟩⟩⟩

theorem canRead {s w : List W} (hz : (0 : W) ∈ s) (hw : ∀ a ∈ w, a ∈ s) (i : Nat) :
    w.getD i 0 ∈ s := by
  by_cases h : i < w.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact hw _ (List.getElem_mem h)
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)] using hz

theorem action_mem (w s : List W) (g : Gate) (hg : legal g) (hz : (0 : W) ∈ s)
    (ht : (~~~(0 : W)) ∈ s) (hw : ∀ a ∈ w, a ∈ s) : action w g ∈ s ∨ action w g ∈ choices s := by
  have topAnd : ∀ x : W, x &&& 63#6 = x := by decide
  rcases g with ⟨op,args⟩
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp [action,topAnd] <;> first
    | exact Or.inl ht
    | exact Or.inl hz
    | exact Or.inl (canRead hz hw _)
    | exact Or.inr (ops_mem (canRead hz hw _) hz).1
    | exact Or.inr (ops_mem (canRead hz hw _) (canRead hz hw _)).2.1
    | exact Or.inr (ops_mem (canRead hz hw _) (canRead hz hw _)).2.2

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
    (hw : ∀ a ∈ w, a ∈ s) (hwin : ∀ a ∈ ([38,44,52] : List W), a ∈ run gs w) :
    (missing s).length ≤ gs.length := by
  obtain ⟨u,e,sz⟩ := run_tail gs w
  have nd : (missing s).Nodup := (show ([38,44,52] : List W).Nodup by decide).filter _
  have sub : (missing s).toFinset ⊆ u.toFinset := by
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

theorem winning (k : Nat) (gs : List Gate) (w s : List W) (hl : gs.length ≤ k)
    (hg : ∀ g ∈ gs, legal g) (hz : (0 : W) ∈ s) (ht : (~~~(0 : W)) ∈ s)
    (hw : ∀ a ∈ w, a ∈ s) (hwin : ∀ a ∈ ([38,44,52] : List W), a ∈ run gs w) : scan k s = true := by
  induction k generalizing gs w s with
  | zero =>
    have : gs = [] := List.length_eq_zero_iff.mp (by omega)
    subst gs
    change won s = true
    simp only [won,Bool.and_eq_true,List.contains_iff_mem]
    exact ⟨⟨hw _ (hwin _ (by simp)),hw _ (hwin _ (by simp))⟩,hw _ (hwin _ (by simp))⟩
  | succ k ih =>
    have bound := (missing_le gs w s hw hwin).trans hl
    cases gs with
    | nil =>
      simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      exact ⟨bound, .inl (ih [] w s (by simp) hg hz ht hw hwin)⟩
    | cons g gs =>
      let z := action w g
      have hs : gs.length ≤ k := by simpa using hl
      have hgs : ∀ a ∈ gs, legal a := fun a ha => hg a (by simp [ha])
      have htail : ∀ a ∈ ([38,44,52] : List W), a ∈ run gs (w++[z]) := hwin
      by_cases h : z ∈ s
      · simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
        refine ⟨bound,?_⟩
        exact .inl (ih gs (w++[z]) s hs hgs hz ht (by
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hw a ha
          · simpa only [List.mem_singleton.mp ha] using h) htail)
      · refine next_ok bound ?_ ((action_mem _ _ _ (hg g (by simp)) hz ht hw).resolve_left h) h ?_
        · apply (missing_le gs (w++[z]) (z::s) ?_ htail).trans hs
          intro a ha
          rcases List.mem_append.mp ha with ha|ha
          · exact List.mem_cons_of_mem _ (hw a ha)
          · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ha))
        apply ih gs (w++[z]) (z::s) hs hgs (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ ht) _ htail
        intro a ha
        rcases List.mem_append.mp ha with h1|h1
        · exact List.mem_cons_of_mem _ (hw a h1)
        · exact List.mem_cons.mpr (.inl (by simpa using h1))

theorem rejectStep (k : Nat) (s rest : List W)
    (hrest : (candidates k s).all (fun v => s.contains v || rest.contains v) = true)
    (skip : scan k s = false)
    (children : ∀ v ∈ rest, scan k (v :: s) = false) : scan (k+1) s = false := by
  cases h : scan (k+1) s with
  | false => rfl
  | true =>
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h | h
    · simp [skip] at h
    · obtain ⟨v, hv, hp⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at hp
      obtain ⟨hn, hs⟩ := hp
      have u := List.all_eq_true.mp hrest v hv
      simp only [Bool.or_eq_true] at u
      have hm : v ∈ rest := List.contains_iff_mem.mp (u.resolve_left (by simpa using hn))
      simp [children v hm] at hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2 : scan 5 [62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3 : scan 5 [1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : scan 5 [3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5 : scan 5 [7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6 : scan 5 [15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7 : scan 5 [31,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block1 : scan 6 [62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 [62,60,56,48,32,0,63] [1, 3, 7, 15, 31] (by decide) block2
  intro v hv
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9 : scan 5 [3,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10 : scan 5 [7,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11 : scan 5 [15,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : scan 5 [31,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13 : scan 5 [33,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14 : scan 5 [49,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15 : scan 5 [57,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : scan 5 [61,1,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block8 : scan 6 [1,62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 [1,62,60,56,48,32,0,63] [3, 7, 15, 31, 33, 49, 57, 61] (by decide) block3
  intro v hv
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18 : scan 5 [1,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19 : scan 5 [2,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : scan 5 [7,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21 : scan 5 [15,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22 : scan 5 [31,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23 : scan 5 [35,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : scan 5 [51,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25 : scan 5 [59,3,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block17 : scan 6 [3,62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 [3,62,60,56,48,32,0,63] [1, 2, 7, 15, 31, 35, 51, 59] (by decide) block4
  intro v hv
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27 : scan 5 [1,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : scan 5 [3,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29 : scan 5 [4,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block30 : scan 5 [6,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block31 : scan 5 [15,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : scan 5 [31,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block33 : scan 5 [39,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block34 : scan 5 [55,7,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block26 : scan 6 [7,62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 [7,62,60,56,48,32,0,63] [1, 3, 4, 6, 15, 31, 39, 55] (by decide) block5
  intro v hv
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : scan 5 [1,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block37 : scan 5 [3,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block38 : scan 5 [7,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block39 : scan 5 [8,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : scan 5 [12,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block41 : scan 5 [14,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block42 : scan 5 [31,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block43 : scan 5 [47,15,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block35 : scan 6 [15,62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 [15,62,60,56,48,32,0,63] [1, 3, 7, 8, 12, 14, 31, 47] (by decide) block6
  intro v hv
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block45 : scan 5 [1,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block46 : scan 5 [3,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block47 : scan 5 [7,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : scan 5 [15,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block49 : scan 5 [16,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block50 : scan 5 [24,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block51 : scan 5 [28,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : scan 5 [30,31,62,60,56,48,32,0,63] = false := by
  decide +kernel

theorem block44 : scan 6 [31,62,60,56,48,32,0,63] = false := by
  apply rejectStep 5 [31,62,60,56,48,32,0,63] [1, 3, 7, 15, 16, 24, 28, 30] (by decide) block7
  intro v hv
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52

theorem block0 : scan 7 [62,60,56,48,32,0,63] = false := by
  apply rejectStep 6 [62,60,56,48,32,0,63] [1, 3, 7, 15, 31] (by decide) block1
  intro v hv
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact block8
  · exact block17
  · exact block26
  · exact block35
  · exact block44

theorem exhausted : scan 7 base = false := block0

theorem eqMask {w : W} {n : Nat} (h : ∀ t : Fin 6, bit t w = n.testBit t.val) :
    w = BitVec.ofNat 6 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_ofNat]
  simpa [hj,bit] using h ⟨j,hj⟩

theorem finish (D : Circuit) (p q r : Fin (7+D.size)) (hf : PEqualNP.MetaComplexity.FanInTwo D)
    (hs : D.size ≤ 7) (he : ∀ t : Fin 6,
      let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
      let w := D.wires xs
      w.getD p.val false = (38 : Nat).testBit t.val ∧
      w.getD q.val false = (44 : Nat).testBit t.val ∧
      w.getD r.val false = (52 : Nat).testBit t.val) : False := by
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
  have a : l.getD p.val 0 = 38 := eqMask (n:=38) (fun t => (out p t).symm.trans (he t).1)
  have b : l.getD q.val 0 = 44 := eqMask (n:=44) (fun t => (out q t).symm.trans (he t).2.1)
  have c : l.getD r.val 0 = 52 := eqMask (n:=52) (fun t => (out r t).symm.trans (he t).2.2)
  have mem (i : Nat) (hn : l.getD i 0 ≠ 0) : l.getD i 0 ∈ l := by
    by_cases hi : i < l.length
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi)] at hn
  have win := winning 7 D.gates base base hs hg (by decide) (by decide) (fun _ h => h) (by
    intro j hj
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact a ▸ mem p (by rw [a]; decide)
    · exact b ▸ mem q (by rw [b]; decide)
    · exact c ▸ mem r (by rw [c]; decide))
  exact Bool.noConfusion (exhausted.symm.trans win)
end PEqualNP.Outside.L_meta_60445
theorem PEqualNP.Outside.L_meta_60445 : (¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (38 : Nat).testBit t.val ∧
    w.getD q.val false = (44 : Nat).testBit t.val ∧
    w.getD r.val false = (52 : Nat).testBit t.val)) := by
  rintro ⟨D,p,q,r,hf,_,_,hs,he⟩
  exact PEqualNP.Outside.L_meta_60445.finish D p q r hf hs he
