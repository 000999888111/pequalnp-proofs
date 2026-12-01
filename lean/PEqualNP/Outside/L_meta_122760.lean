import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_122760

open PEqualNP.CircuitLowerBounds

def pairs : List ℕ := [0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7]

def goal (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < pairs.length / 2,
    (List.ofFn x).getD (pairs.getD (2*i) 0) false = true ∧
    (List.ofFn x).getD (pairs.getD (2*i+1) 0) false = true)

def witness : Circuit :=
  ⟨[⟨.or,[6,7]⟩, ⟨.or,[5,8]⟩, ⟨.or,[4,9]⟩, ⟨.or,[2,3]⟩, ⟨.or,[1,11]⟩, ⟨.or,[0,12]⟩, ⟨.and,[10,13]⟩, ⟨.and,[4,8]⟩, ⟨.and,[6,7]⟩, ⟨.or,[15,16]⟩, ⟨.or,[14,17]⟩],18⟩

theorem upper : (∀ g ∈ witness.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
    witness.gates.length = 11 ∧ ∀ x : Fin 8 → Bool,
      witness.eval (List.ofFn x) = goal x := by
  refine ⟨?_, by decide, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
  · decide +kernel

def slice (f : (Fin 8 → Bool) → Bool) (i j : Fin 8) (background : Fin 8 → Bool)
    (a b : Bool) : Bool :=
  f (Function.update (Function.update background i a) j b)

def conflict (f : (Fin 8 → Bool) → Bool) (i j : Fin 8) : Prop :=
  ∃ x y : Fin 8 → Bool,
    (∀ a b, slice f i j x a b = (a && b)) ∧
    (∀ a b, slice f i j y a b = (a || b))

def central : Finset (Fin 8) := {0, 4, 6, 7}

def onMask (m : ℕ) (k : Fin 8) : Bool := m.testBit k.val

def bg (i j : Fin 8) : Nat :=
  if i = 0 then (if j = 4 then 64 else 16) else 1

theorem concreteSlices :
    ∀ i j : Fin 8, i ∈ central → j ∈ central → i < j →
      (∀ a b, slice goal i j (onMask 0) a b = (a && b)) ∧
      (∀ a b, slice goal i j (onMask (bg i j)) a b = (a || b)) := by
  decide +kernel

theorem centralConflict (i j : Fin 8) (hi : i ∈ central) (hj : j ∈ central)
    (hij : i < j) : conflict goal i j :=
  ⟨onMask 0, onMask (bg i j), concreteSlices i j hi hj hij⟩

theorem concreteEssential :
    ∀ i : Fin 8, ∃ x : Fin 8 → Bool,
      goal (Function.update x i false) ≠ goal (Function.update x i true) := by
  decide +kernel

def sign (flip x : Bool) : Bool := if flip then !x else x

def muxUnary (kill keep : Bool) (x : Bool) : Bool := if x then keep else kill

def junc (useAnd leftFlip rightFlip : Bool) (a b : Bool) : Bool :=
  if useAnd then sign leftFlip a && sign rightFlip b
  else sign leftFlip a || sign rightFlip b

theorem fixedShapeNoBoth :
    ∀ o l r c0 c1 d0 d1 : Bool,
      (∀ a b, muxUnary c0 c1 (junc o l r a b) = (a && b)) →
      ¬ (∀ a b, muxUnary d0 d1 (junc o l r a b) = (a || b)) := by
  decide +kernel

theorem fourComponents (m : ℕ) (component : Fin 8 → Fin m)
    (compatible : ∀ i j : Fin 8, i < j → component i = component j → ¬ conflict goal i j) :
    4 ≤ m := by
  classical
  have inj : Set.InjOn component (↑central : Set (Fin 8)) := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim (compatible i j hij heq (centralConflict i j hi hj hij))
    · exact hij
    · exact False.elim (compatible j i hij heq.symm (centralConflict j i hj hi hij))
  have card : (central.image component).card = 4 := by
    rw [Finset.card_image_of_injOn inj]
    decide
  have h : (central.image component).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
  rwa [card, Fintype.card_fin] at h

end PEqualNP.Outside.L_meta_122760

namespace PEqualNP.Outside.L_meta_122760

open PEqualNP.CircuitLowerBounds

def liveParents (g : Gate) (v : ℕ) : List ℕ :=
  (match g.op with
    | .not => g.inputs.take 1
    | _ => g.inputs).filter (· < v)

theorem parents_earlier (g : Gate) (v u : ℕ) (hu : u ∈ liveParents g v) : u < v := by
  exact of_decide_eq_true (List.mem_filter.mp hu).2

theorem parents_fanIn (g : Gate) (v : ℕ) (h : g.inputs.length ≤ 2) :
    (liveParents g v).length ≤ 2 := by
  cases hOp : g.op <;> simp only [liveParents, hOp]
  all_goals
    refine (List.length_filter_le _ _).trans ?_
    first | exact h | simp

theorem parents_not (g : Gate) (v : ℕ) (h : g.op = .not) :
    (liveParents g v).length ≤ 1 := by
  rw [liveParents, h]
  exact (List.length_filter_le _ _).trans (by simp)

theorem parents_noGain (g : Gate) (v : ℕ) :
    (liveParents g v).length ≤ g.inputs.length := by
  cases hOp : g.op <;> simp only [liveParents, hOp]
  all_goals
    refine (List.length_filter_le _ _).trans ?_
    first | exact le_rfl | simp

def AllowedOp (g : Gate) : Prop :=
  g.op = .and ∨ g.op = .or ∨ g.op = .not

theorem eq_gateEval (g : Gate) (v : ℕ) (x y : List Bool)
    (hx : x.length = v) (hy : y.length = v) (hop : AllowedOp g)
    (agree : ∀ u ∈ liveParents g v, x.getD u false = y.getD u false) :
    g.op.eval (g.inputs.map fun i => x.getD i false) =
    g.op.eval (g.inputs.map fun i => y.getD i false) := by
  have common (k : ℕ) (hk : k ∈ (match g.op with
    | .not => g.inputs.take 1
    | _ => g.inputs)) : x.getD k false = y.getD k false := by
    by_cases h : k < v
    · exact agree k (List.mem_filter.mpr ⟨hk, by simpa⟩)
    · rw [List.getD_eq_default, List.getD_eq_default] <;> omega
  rcases hop with ha | ho | hn
  · rw [ha]
    congr 1
    apply List.map_congr_left
    intro k hk
    exact common k (by simpa [ha])
  · rw [ho]
    congr 1
    apply List.map_congr_left
    intro k hk
    exact common k (by simpa [ho])
  · rw [hn]
    cases he : g.inputs with
    | nil => simp [GateOp.eval]
    | cons i is =>
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      rw [common i (by simp [hn, he])]

theorem branch_card (V : Finset ℕ) (o : ℕ) (deg : ℕ → ℕ) (ho : o ∈ V)
    (nonzero : ∀ u ∈ V, u ≠ o → 0 < deg u) :
    V.card - 1 + (V.filter fun u => u ≠ o ∧ 2 ≤ deg u).card ≤ ∑ u ∈ V, deg u := by
  classical
  have H (u : ℕ) (hu : u ∈ V) :
      (if u ≠ o then 1 else 0) + (if u ≠ o ∧ 2 ≤ deg u then 1 else 0) ≤ deg u := by
    by_cases h : u = o
    · simp [h]
    · have hpos := nonzero u hu h
      by_cases h2 : 2 ≤ deg u <;> simp [h,h2] <;> omega
  have hi : ∑ u ∈ V, (if u ≠ o then 1 else 0) = V.card - 1 := by
    rw [← Finset.sum_filter]
    simpa [Finset.filter_ne'] using Finset.card_erase_of_mem ho
  have hj : ∑ u ∈ V, (if u ≠ o ∧ 2 ≤ deg u then 1 else 0) =
      (V.filter fun u => u ≠ o ∧ 2 ≤ deg u).card := by
    rw [← Finset.sum_filter]
    simp
  rw [← hi, ← hj, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum H

noncomputable def succs (V : Finset ℕ) (E : ℕ → ℕ → Prop) (u : ℕ) : Finset ℕ := by
  classical
  exact V.filter (E u)

def cutEdge (V : Finset ℕ) (E : ℕ → ℕ → Prop) (o u v : ℕ) : Prop :=
  u ≠ o ∧ (succs V E u).card = 1 ∧ v ∈ succs V E u

noncomputable def cutRoots (V : Finset ℕ) (E : ℕ → ℕ → Prop) (o : ℕ) : Finset ℕ := by
  classical
  exact V.filter (fun u => u = o ∨ 2 ≤ (succs V E u).card)

theorem successor_inj (V : Finset ℕ) (E : ℕ → ℕ → Prop) (o u v w : ℕ)
    (hv : cutEdge V E o u v) (hw : cutEdge V E o u w) : v = w := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hv.2.1
  have hvi := hv.2.2
  have hwi := hw.2.2
  rw [hi] at hvi hwi
  exact (Finset.mem_singleton.mp hvi).trans (Finset.mem_singleton.mp hwi).symm

theorem reach_cut_root (V : Finset ℕ) (E : ℕ → ℕ → Prop) (o M : ℕ)
    (hM : ∀ u ∈ V, u ≤ M) (hUp : ∀ {u v}, E u v → u < v)
    (hNZ : ∀ u ∈ V, u ≠ o → 0 < (succs V E u).card)
    (u : ℕ) (hu : u ∈ V) :
    ∃ r ∈ cutRoots V E o, Relation.ReflTransGen (cutEdge V E o) u r := by
  classical
  have go : ∀ k u, M - u = k → u ∈ V →
      ∃ r ∈ cutRoots V E o, Relation.ReflTransGen (cutEdge V E o) u r := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hk hu
      by_cases hor : u ∈ cutRoots V E o
      · exact ⟨u,hor,Relation.ReflTransGen.refl⟩
      have hh : ¬ (u = o ∨ 2 ≤ (succs V E u).card) := by
        intro h
        exact hor (Finset.mem_filter.mpr ⟨hu,h⟩)
      have hno : u ≠ o := fun h => hh (Or.inl h)
      have hpos := hNZ u hu hno
      have hn2 : ¬ 2 ≤ (succs V E u).card := fun h => hh (Or.inr h)
      have hcard : (succs V E u).card = 1 := by omega
      obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
      have hEdge : cutEdge V E o u v := ⟨hno,hcard,hv⟩
      have hmem : v ∈ V ∧ E u v := Finset.mem_filter.mp hv
      have hlt : M - v < k := by
        have := hUp hmem.2
        have := hM v hmem.1
        omega
      obtain ⟨r, hr, hp⟩ := ih (M-v) hlt v rfl hmem.1
      exact ⟨r, hr, (Relation.ReflTransGen.single hEdge).trans hp⟩
  exact go (M-u) u rfl hu

noncomputable def preds (V : Finset ℕ) (E : ℕ → ℕ → Prop) (v : ℕ) : Finset ℕ := by
  classical
  exact V.filter (fun u => E u v)

theorem deg_sum_eq (V : Finset ℕ) (E : ℕ → ℕ → Prop) :
    (∑ u ∈ V, (succs V E u).card) = ∑ v ∈ V, (preds V E v).card := by
  classical
  simp only [succs, preds, Finset.card_filter]
  exact Finset.sum_comm

theorem roots_bound (V : Finset ℕ) (E : ℕ → ℕ → Prop) (o : ℕ) (ho : o ∈ V)
    (hNZ : ∀ u ∈ V, u ≠ o → 0 < (succs V E u).card) :
    (cutRoots V E o).card + V.card ≤ (∑ v ∈ V, (preds V E v).card) + 2 := by
  classical
  let B := V.filter (fun u => u ≠ o ∧ 2 ≤ (succs V E u).card)
  have he : cutRoots V E o = insert o B := by
    ext x
    simp only [cutRoots, B, Finset.mem_filter, Finset.mem_insert]
    by_cases h : x = o
    · simp [h,ho]
    · simp [h]
  have hb : o ∉ B := by simp [B]
  rw [he, Finset.card_insert_of_notMem hb, ← deg_sum_eq]
  have H := branch_card V o (fun u => (succs V E u).card) ho hNZ
  change V.card - 1 + B.card ≤ ∑ v ∈ V, (succs V E v).card at H
  have H' := Finset.card_pos.mpr ⟨o,ho⟩
  omega

def edge (gs : List Gate) (u v : ℕ) : Prop :=
  ∃ g, 8 ≤ v ∧ gs[v - 8]? = some g ∧ u ∈ liveParents g v

theorem edge_up (gs : List Gate) {u v : ℕ} (h : edge gs u v) : u < v := by
  obtain ⟨g, _, _, hp⟩ := h
  exact parents_earlier g v u hp

def anc (gs : List Gate) (u v : ℕ) : Prop := Relation.ReflTransGen (edge gs) u v

theorem anc_le (gs : List Gate) {u v : ℕ} (h : anc gs u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hv ih => exact ih.trans (edge_up gs hv).le

noncomputable def vertices (gs : List Gate) (o : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (8 + gs.length)).filter (fun u => anc gs u o)

theorem mem_vertices (gs : List Gate) (o u : ℕ) :
    u ∈ vertices gs o ↔ u < 8 + gs.length ∧ anc gs u o := by
  classical
  simp [vertices]

theorem vertices_backward (gs : List Gate) (o u v : ℕ)
    (hv : v ∈ vertices gs o) (he : edge gs u v) : u ∈ vertices gs o := by
  have H := (mem_vertices gs o v).mp hv
  exact (mem_vertices gs o u).mpr
    ⟨(edge_up gs he).trans H.1, (Relation.ReflTransGen.single he).trans H.2⟩

theorem vertices_nonzero (gs : List Gate) (o u : ℕ)
    (hu : u ∈ vertices gs o) (hne : u ≠ o) :
    0 < (succs (vertices gs o) (edge gs) u).card := by
  classical
  obtain ⟨hb, ha⟩ := (mem_vertices gs o u).mp hu
  rcases Relation.ReflTransGen.cases_head ha with e | ⟨v, h, hR⟩
  · exact False.elim (hne e)
  · refine Finset.card_pos.mpr ⟨v, ?_⟩
    have hv : v < 8 + gs.length := by
      obtain ⟨g,h8, hg,_⟩ := h
      have hd : v - 8 < gs.length := by
        by_contra hbad
        rw [List.getElem?_eq_none (by omega)] at hg
        contradiction
      omega
    exact Finset.mem_filter.mpr ⟨(mem_vertices gs o v).mpr ⟨hv,hR⟩, h⟩

theorem live_of_live_ancestor (gs : List Gate) (o u v : ℕ)
    (hv : v ∈ vertices gs o) (ha : anc gs u v) : u ∈ vertices gs o := by
  obtain ⟨hb, hp⟩ := (mem_vertices gs o v).mp hv
  exact (mem_vertices gs o u).mpr ⟨(anc_le gs ha).trans_lt hb, ha.trans hp⟩

theorem follow_cut (gs : List Gate) (o u m : ℕ)
    (hc : Relation.ReflTransGen (cutEdge (vertices gs o) (edge gs) o) u m)
    (v : ℕ) (hv : v ∈ vertices gs o) (ha : anc gs u v) :
    Relation.ReflTransGen (cutEdge (vertices gs o) (edge gs) o) u v ∨ anc gs m v := by
  classical
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inr ha
  | @head a b hab _ ih =>
    rcases Relation.ReflTransGen.cases_head ha with e | ⟨c, he, hrest⟩
    · left
      subst v
      exact Relation.ReflTransGen.refl
    · have hcv := live_of_live_ancestor gs o c v hv hrest
      have hac : cutEdge (vertices gs o) (edge gs) o a c := by
        exact ⟨hab.1, hab.2.1, Finset.mem_filter.mpr ⟨hcv,he⟩⟩
      have eq := successor_inj (vertices gs o) (edge gs) o a b c hab hac
      subst c
      rcases ih hrest with hvc | hm
      · exact Or.inl (hvc.head hab)
      · exact Or.inr hm

theorem input_degree_zero (gs : List Gate) (o v : ℕ) (hv : v < 8) :
    (preds (vertices gs o) (edge gs) v).card = 0 := by
  classical
  have he : preds (vertices gs o) (edge gs) v = ∅ := by
    ext x
    simp only [preds, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, g, h, _, _⟩
    omega
  simp [he]

theorem pred_fanIn (gs : List Gate) (o v : ℕ) (g : Gate) (hg : gs[v-8]? = some g) :
    (preds (vertices gs o) (edge gs) v).card ≤ (liveParents g v).length := by
  classical
  have hs : preds (vertices gs o) (edge gs) v ⊆ (liveParents g v).toFinset := by
    intro x hx
    obtain ⟨_, g', _h8, hg', hm⟩ := Finset.mem_filter.mp hx
    have H : g' = g := Option.some.inj (hg'.symm.trans hg)
    subst g'
    exact List.mem_toFinset.mpr hm
  exact (Finset.card_le_card hs).trans (List.toFinset_card_le _)

theorem oneSpecial_sum (V : Finset ℕ) (n k t : ℕ) (d : ℕ → ℕ)
    (hV : V ⊆ Finset.range (n+k))
    (hI : Finset.range n ⊆ V) (ht : n ≤ t ∧ t < n+k)
    (hZ : ∀ v ∈ V, v < n → d v = 0)
    (hD : ∀ v ∈ V, n ≤ v → d v ≤ if v = t then 1 else 2) :
    (∑ v ∈ V, d v) ≤ V.card - n + (k-1) := by
  classical
  let G := V.filter (fun v => n ≤ v)
  let T := (Finset.range (n+k)).filter (fun v => n ≤ v)
  have he (m : ℕ) (S : Finset ℕ) (hs : Finset.range n ⊆ S) :
      (S.filter fun v => n ≤ v).card = S.card - n := by
    have hi : S.filter (fun v => ¬ n ≤ v) = Finset.range n := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, not_le]
      exact ⟨And.right, fun hh => ⟨hs (Finset.mem_range.mpr hh),hh⟩⟩
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun v => n ≤ v)
    rw [hi, Finset.card_range] at h
    omega
  have hg : G.card = V.card - n := he n V hI
  have htAll : T.card = k := by
    have hs : Finset.range n ⊆ Finset.range (n+k) := fun x hx =>
      Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le (by omega))
    dsimp [T]
    rw [he n _ hs, Finset.card_range]
    omega
  have htm : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht.2,ht.1⟩
  have hsub : G.erase t ⊆ T.erase t := by
    intro v hv
    obtain ⟨hne,hn⟩ := Finset.mem_erase.mp hv
    obtain ⟨hvv,hge⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨hV hvv,hge⟩⟩
  have hcard : (G.erase t).card ≤ k-1 := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem htm, htAll] at h
  have hs : (∑ v ∈ V, d v) = ∑ v ∈ G, d v := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : n ≤ v
    · simp [h]
    · simp [h, hZ v hv (by omega)]
  rw [hs]
  calc
    (∑ v ∈ G, d v) ≤ ∑ v ∈ G, (1 + if v ≠ t then 1 else 0) := by
      apply Finset.sum_le_sum
      intro v hv
      have hh := Finset.mem_filter.mp hv
      have hd := hD v hh.1 hh.2
      by_cases vv : v = t <;> simpa [vv] using hd
    _ = G.card + (G.erase t).card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [Finset.filter_ne']
    _ ≤ V.card - n + (k-1) := by omega

private def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private theorem run_append (a b : List Gate) (x : List Bool) :
    run (a ++ b) x = run b (run a x) := by
  simp [run, List.foldl_append]

private theorem run_extends (gs : List Gate) (x : List Bool) :
    ∃ ys, run gs x = x ++ ys ∧ ys.length = gs.length := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp [run], rfl⟩
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun i => x.getD i false)
    obtain ⟨ys,hy,hlen⟩ := ih (x ++ [b])
    exact ⟨b::ys, by simpa [run, b] using hy, by simp [hlen]⟩

private theorem run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  obtain ⟨ys,hy,hlen⟩ := run_extends gs x
  simp [hy,hlen]

private theorem run_get_old (gs : List Gate) (x : List Bool) (k : ℕ) (hk : k < x.length) :
    (run gs x).getD k false = x.getD k false := by
  obtain ⟨ys,hy,_⟩ := run_extends gs x
  rw [hy, List.getD_append _ _ _ _ hk]

def value (gs : List Gate) (x : Fin 8 → Bool) (v : ℕ) : Bool :=
  (Circuit.wires ⟨gs, v⟩ (List.ofFn x)).getD v false

theorem value_input (gs : List Gate) (x : Fin 8 → Bool) (u : Fin 8) :
    value gs x u = x u := by
  change (run gs (List.ofFn x)).getD u false = x u
  rw [run_get_old _ _ _ (by simpa using u.isLt)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos u.isLt]
  rfl

theorem value_gate (gs : List Gate) (x : Fin 8 → Bool) (v : ℕ) (hv : 8 ≤ v)
    (g : Gate) (hg : gs[v-8]? = some g) :
    value gs x v = g.op.eval (g.inputs.map fun u => if u < v then value gs x u else false) := by
  let j := v-8
  obtain ⟨hj,hjg⟩ := List.getElem?_eq_some_iff.mp hg
  have split : gs = gs.take j ++ g :: gs.drop (j+1) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    rw [List.drop_eq_getElem_cons hj, hjg]
  let pre := run (gs.take j) (List.ofFn x)
  have hpre : pre.length = v := by
    simp [pre, run_length, List.length_take, Nat.min_eq_left hj.le, j]
    omega
  let b := g.op.eval (g.inputs.map fun u => pre.getD u false)
  have hgs : run gs (List.ofFn x) = run (gs.drop (j+1)) (pre ++ [b]) := by
    calc
      run gs (List.ofFn x) = run (gs.take j ++ g :: gs.drop (j+1)) (List.ofFn x) :=
        congrArg (fun l => run l (List.ofFn x)) split
      _ = run (gs.drop (j+1)) (pre ++ [b]) := by
        rw [run_append]
        rfl
  change (run gs (List.ofFn x)).getD v false = _
  rw [hgs, run_get_old _ _ _ (by simp [hpre])]
  have hget : (pre ++ [b]).getD v false = b := by
    simp [List.getD_eq_getElem?_getD, hpre]
  rw [hget]
  unfold b
  congr 1
  apply List.map_congr_left
  intro u hu
  by_cases hu' : u < v
  · simp only [hu', ↓reduceIte]
    change pre.getD u false = (run gs (List.ofFn x)).getD u false
    have hp : u < pre.length := by simpa [hpre] using hu'
    have hpp : u < (pre ++ [b]).length := by simp; omega
    exact (calc
      (run gs (List.ofFn x)).getD u false = (run (gs.drop (j+1)) (pre ++ [b])).getD u false := by rw [hgs]
      _ = (pre ++ [b]).getD u false := run_get_old _ _ _ hpp
      _ = pre.getD u false := List.getD_append _ _ _ _ hp).symm
  · simp only [hu', ↓reduceIte]
    rw [List.getD_eq_default]
    omega

theorem gate_fun_eq (g : Gate) (v : ℕ) (x y : ℕ → Bool) (hop : AllowedOp g)
    (hee : ∀ u ∈ liveParents g v, x u = y u) :
    g.op.eval (g.inputs.map fun u => if u < v then x u else false) =
    g.op.eval (g.inputs.map fun u => if u < v then y u else false) := by
  have zz (u : ℕ) (hu : u ∈ (match g.op with | .not => g.inputs.take 1 | _ => g.inputs)) :
      (if u < v then x u else false) = (if u < v then y u else false) := by
    by_cases h : u < v
    · simpa only [if_pos h] using hee u (List.mem_filter.mpr ⟨hu, by simpa⟩)
    · simp [h]
  rcases hop with ho | ho | ho
  · rw [ho]
    congr 1
    exact List.map_congr_left (fun u hu => zz u (by simpa [ho]))
  · rw [ho]
    congr 1
    exact List.map_congr_left (fun u hu => zz u (by simpa [ho]))
  · rw [ho]
    cases he : g.inputs with
    | nil => simp [GateOp.eval]
    | cons i is =>
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      rw [zz i (by simp [ho,he])]

theorem value_depends (gs : List Gate) (hop : ∀ g ∈ gs, AllowedOp g) (x y : Fin 8 → Bool)
    (v : ℕ) (h : ∀ i : Fin 8, anc gs i v → x i = y i) : value gs x v = value gs y v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hraw : v < 8
    · let i : Fin 8 := ⟨v,hraw⟩
      change value gs x i = value gs y i
      rw [value_input, value_input]
      exact h i Relation.ReflTransGen.refl
    by_cases hout : 8 + gs.length ≤ v
    · have hFalse (z : Fin 8 → Bool) : value gs z v = false := by
        change (run gs (List.ofFn z)).getD v false = false
        rw [List.getD_eq_default]
        simpa [run_length] using hout
      rw [hFalse x, hFalse y]
    have hj : v - 8 < gs.length := by omega
    let g : Gate := gs[v-8]
    have hg : gs[v-8]? = some g := by simp [g,hj]
    rw [value_gate gs x v (by omega) g hg, value_gate gs y v (by omega) g hg]
    refine gate_fun_eq g v _ _ (hop g (List.getElem_mem hj)) ?_
    intro u hu
    have e : edge gs u v := ⟨g,by omega,hg,hu⟩
    exact ih u (edge_up gs e) (fun i hi => h i (hi.tail e))

abbrev Cut (gs : List Gate) (o : ℕ) := cutEdge (vertices gs o) (edge gs) o

theorem cut_anc (gs : List Gate) (o : ℕ) {u v : ℕ}
    (h : Relation.ReflTransGen (Cut gs o) u v) : anc gs u v := by
  classical
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hv ih =>
    exact ih.tail (Finset.mem_filter.mp hv.2.2).2

theorem avoiding_before (gs : List Gate) (o t u : ℕ)
    (hc : Relation.ReflTransGen (Cut gs o) u t)
    (v : ℕ) (hv : v ∈ vertices gs o)
    (ha : Relation.ReflTransGen (fun a b => edge gs a b ∧ b ≠ t) u v) :
    u = t ∨ v < t := by
  classical
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head a b hab hc ih =>
    rcases Relation.ReflTransGen.cases_head ha with e | ⟨c,he,hrest⟩
    · right
      rw [← e]
      exact (edge_up gs (Finset.mem_filter.mp hab.2.2).2).trans_le (anc_le gs (cut_anc gs o hc))
    · have hanc : anc gs c v :=
        Relation.ReflTransGen.mono (r := fun a b => edge gs a b ∧ b ≠ t) (p := edge gs) (fun _ _ h => h.1) c v hrest
      have hcv := live_of_live_ancestor gs o c v hv hanc
      have hac : Cut gs o a c := ⟨hab.1,hab.2.1,Finset.mem_filter.mpr ⟨hcv,he.1⟩⟩
      have heq := successor_inj (vertices gs o) (edge gs) o a b c hab hac
      subst c
      exact Or.inr ((ih hrest).resolve_left he.2)

theorem roots_have_budget (gs : List Gate) (o : ℕ)
    (ho : o < 8 + gs.length)
    (hDeps : Finset.range 8 ⊆ vertices gs o)
    (hfi : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (notg : ∃ (t : ℕ) (g : Gate), gs[t]? = some g ∧ g.op = .not) :
    (cutRoots (vertices gs o) (edge gs) o).card + 7 ≤ gs.length := by
  classical
  obtain ⟨t,g,ht,hnot⟩ := notg
  obtain ⟨htl,_⟩ := List.getElem?_eq_some_iff.mp ht
  let V := vertices gs o
  let D v := (preds V (edge gs) v).card
  have vsub : V ⊆ Finset.range (8 + gs.length) := by
    intro v hv
    exact Finset.mem_range.mpr ((mem_vertices gs o v).mp hv).1
  have vd : ∀ v ∈ V, 8 ≤ v → D v ≤ if v = 8+t then 1 else 2 := by
    intro v hv h8
    by_cases h : v = 8+t
    · subst v
      simp only [↓reduceIte]
      have htg : gs[8 + t - 8]? = some g := by simpa using ht
      exact (pred_fanIn gs o (8+t) g htg).trans (parents_not g (8+t) hnot)
    · simp only [h, ↓reduceIte]
      have hvb := (mem_vertices gs o v).mp hv
      have hvl : v - 8 < gs.length := by omega
      let g' := gs[v-8]
      have hh : gs[v-8]? = some g' := by simp [g',hvl]
      exact (pred_fanIn gs o v g' hh).trans (parents_fanIn g' v (hfi g' (List.getElem_mem hvl)))
  have he := oneSpecial_sum V 8 gs.length (8+t) D vsub hDeps (by omega)
    (fun v _ hv => input_degree_zero gs o v hv) vd
  have hoV : o ∈ V :=
    (mem_vertices gs o o).mpr ⟨ho,Relation.ReflTransGen.refl⟩
  have hc := roots_bound V (edge gs) o hoV (vertices_nonzero gs o)
  change (cutRoots V (edge gs) o).card + V.card ≤ (∑ v ∈ V, D v) + 2 at hc
  change (cutRoots V (edge gs) o).card + 7 ≤ gs.length
  have hin := Finset.card_le_card hDeps
  simp only [Finset.card_range] at hin
  change 8 ≤ V.card at hin
  omega

theorem value_depends_except (gs : List Gate) (hop : ∀ g ∈ gs, AllowedOp g)
    (x y : Fin 8 → Bool) (t : ℕ) (hm : value gs x t = value gs y t)
    (v : ℕ) (h : ∀ i : Fin 8,
        Relation.ReflTransGen (fun a b => edge gs a b ∧ b ≠ t) i v → x i = y i) :
    value gs x v = value gs y v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hvt : v = t
    · simpa [hvt] using hm
    by_cases hraw : v < 8
    · let i : Fin 8 := ⟨v,hraw⟩
      change value gs x i = value gs y i
      rw [value_input,value_input]
      exact h i Relation.ReflTransGen.refl
    by_cases hout : 8 + gs.length ≤ v
    · have hFalse (z : Fin 8 → Bool) : value gs z v = false := by
        change (run gs (List.ofFn z)).getD v false = false
        rw [List.getD_eq_default]
        simpa [run_length] using hout
      rw [hFalse x,hFalse y]
    have hj : v - 8 < gs.length := by omega
    let g : Gate := gs[v-8]
    have hg : gs[v-8]? = some g := by simp [g,hj]
    rw [value_gate gs x v (by omega) g hg,value_gate gs y v (by omega) g hg]
    refine gate_fun_eq g v _ _ (hop g (List.getElem_mem hj)) ?_
    intro u hu
    have e : edge gs u v := ⟨g,by omega,hg,hu⟩
    exact ih u (edge_up gs e) (fun i hi => h i (hi.tail ⟨e,hvt⟩))

theorem intercept_pair (gs : List Gate) (o m : ℕ) {i j : Fin 8}
    (ho : o ∈ vertices gs o) (hmo : m ≤ o)
    (hi : Relation.ReflTransGen (Cut gs o) i m)
    (hj : Relation.ReflTransGen (Cut gs o) j m)
    (hmi : (i : ℕ) ≠ m) (hmj : (j : ℕ) ≠ m)
    (hops : ∀ g ∈ gs, AllowedOp g) (x y : Fin 8 → Bool)
    (hag : ∀ k : Fin 8, k ≠ i → k ≠ j → x k = y k)
    (hm : value gs x m = value gs y m) :
    value gs x o = value gs y o := by
  apply value_depends_except gs hops x y m hm o
  intro k hk
  by_cases hki : k = i
  · subst k
    exact False.elim ((avoiding_before gs o m i hi o ho hk).elim hmi (not_lt.mpr hmo))
  by_cases hkj : k = j
  · subst k
    exact False.elim ((avoiding_before gs o m j hj o ho hk).elim hmj (not_lt.mpr hmo))
  exact hag k hki hkj

theorem unique_stem_parent (gs : List Gate) (o i p v : ℕ)
    (path : Relation.ReflTransGen (Cut gs o) i p) (hpv : Cut gs o p v)
    (q : ℕ) (hiq : anc gs i q) (hqv : edge gs q v) : q = p := by
  classical
  have hv : v ∈ vertices gs o := (Finset.mem_filter.mp hpv.2.2).1
  have hq : q ∈ vertices gs o := vertices_backward gs o q v hv hqv
  have hqv' := edge_up gs hqv
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases Relation.ReflTransGen.cases_head hiq with h | ⟨b,he,hr⟩
    · exact h.symm
    · have hbc := live_of_live_ancestor gs o b q hq hr
      have hb : Cut gs o p b := ⟨hpv.1,hpv.2.1,Finset.mem_filter.mpr ⟨hbc,he⟩⟩
      have eb := successor_inj (vertices gs o) (edge gs) o p b v hb hpv
      subst b
      exact False.elim ((not_le.mpr hqv') (anc_le gs hr))
  | @head a b hab hbp ih =>
    rcases Relation.ReflTransGen.cases_head hiq with h | ⟨c,he,hr⟩
    · subst q
      have hf : Cut gs o a v := ⟨hab.1,hab.2.1,Finset.mem_filter.mpr ⟨hv,hqv⟩⟩
      have eb := successor_inj (vertices gs o) (edge gs) o a b v hab hf
      have hl := anc_le gs (cut_anc gs o hbp)
      have hr := edge_up gs (Finset.mem_filter.mp hpv.2.2).2
      omega
    · have hcv := live_of_live_ancestor gs o c q hq hr
      have hac : Cut gs o a c := ⟨hab.1,hab.2.1,Finset.mem_filter.mpr ⟨hcv,he⟩⟩
      have eb := successor_inj (vertices gs o) (edge gs) o a b c hab hac
      subst c
      exact ih hr

end PEqualNP.Outside.L_meta_122760

namespace PEqualNP.Outside.L_meta_122760

open PEqualNP.CircuitLowerBounds

def stemValue (g : Gate) (v p : ℕ) (bg : ℕ → Bool) (x : Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => if i < v then (if i = p then x else bg i) else false)

def isNeg (g : Gate) : Bool := match g.op with | .not => true | _ => false

def stemSign (s : Bool) (x : Bool) : Bool := if s then !x else x

theorem all_mono_map (l : List ℕ) (a b : ℕ → Bool)
    (h : ∀ i, a i = true → b i = true) :
    (l.map a).all id = true → (l.map b).all id = true := by
  intro ha
  simp only [List.all_eq_true, List.mem_map, id_eq] at ha ⊢
  rintro _ ⟨i,hi,rfl⟩
  exact h i (ha _ ⟨i,hi,rfl⟩)

theorem any_mono_map (l : List ℕ) (a b : ℕ → Bool)
    (h : ∀ i, a i = true → b i = true) :
    (l.map a).any id = true → (l.map b).any id = true := by
  intro ha
  simp only [List.any_eq_true, List.mem_map, id_eq] at ha ⊢
  obtain ⟨_,⟨i,hi,rfl⟩,hei⟩ := ha
  exact ⟨b i,⟨i,hi,rfl⟩,h i hei⟩

theorem stemMonotone (g : Gate) (v p : ℕ) (bg : ℕ → Bool)
    (hop : g.op = .and ∨ g.op = .or) :
    stemValue g v p bg false = true → stemValue g v p bg true = true := by
  have hh (i : ℕ) :
      (if i < v then (if i = p then false else bg i) else false) = true →
      (if i < v then (if i = p then true else bg i) else false) = true := by
    by_cases h : i < v <;> by_cases q : i = p <;> simp [h,q]
  rcases hop with ho | ho
  · simpa [stemValue,ho,GateOp.eval] using all_mono_map g.inputs _ _ hh
  · simpa [stemValue,ho,GateOp.eval] using any_mono_map g.inputs _ _ hh

theorem mono_unary (f : Bool → Bool) (hf : f false = true → f true = true) :
    (∃ c, ∀ b, f b = c) ∨ ∀ b, f b = b := by
  cases h0 : f false <;> cases h1 : f true
  · exact Or.inl ⟨false, fun b => by cases b <;> assumption⟩
  · exact Or.inr (fun b => by cases b <;> assumption)
  · exact False.elim (Bool.noConfusion (h1.symm.trans (hf h0)))
  · exact Or.inl ⟨true, fun b => by cases b <;> assumption⟩

theorem stemShape (g : Gate) (v p : ℕ) (bg : ℕ → Bool)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hp : p < v)
    (hn : g.op = .not → g.inputs.head? = some p) :
    (∃ c, ∀ b, stemValue g v p bg b = c) ∨
      ∀ b, stemValue g v p bg b = stemSign (isNeg g) b := by
  rcases hop with ho | ho | ho
  · simpa [stemSign,isNeg,ho] using
      mono_unary (stemValue g v p bg) (stemMonotone g v p bg (Or.inl ho))
  · simpa [stemSign,isNeg,ho] using
      mono_unary (stemValue g v p bg) (stemMonotone g v p bg (Or.inr ho))
  · right
    intro b
    have hh := hn ho
    cases he : g.inputs with
    | nil => simp [he] at hh
    | cons x xs =>
      simp only [he,List.head?_cons,Option.some.injEq] at hh
      subst x
      simp [stemValue,stemSign,isNeg,ho,he,GateOp.eval,hp]

theorem stemSign_comp (s t x : Bool) :
    stemSign s (stemSign t x) = stemSign (Bool.xor s t) x := by
  cases s <;> cases t <;> cases x <;> rfl

end PEqualNP.Outside.L_meta_122760
namespace PEqualNP.Outside.L_meta_122760

open PEqualNP.CircuitLowerBounds

def assign2 (x : Fin 8 → Bool) (i j : Fin 8) (a b : Bool) : Fin 8 → Bool :=
  Function.update (Function.update x i a) j b

theorem assign2_eq (x : Fin 8 → Bool) (i j k : Fin 8) (a b : Bool)
    (hi : k ≠ i) (hj : k ≠ j) :
    assign2 x i j a b k = x k := by simp [assign2,hi,hj]

theorem stem_realize (gs : List Gate) (o : ℕ)
    (hops : ∀ g ∈ gs, AllowedOp g) {i j : Fin 8} (hne : i ≠ j) (p : ℕ)
    (hpath : Relation.ReflTransGen (Cut gs o) i p) (hno : ¬ anc gs j p) :
    ∃ s : Bool, ∀ bg : Fin 8 → Bool,
      (∃ c : Bool, ∀ a b, value gs (assign2 bg i j a b) p = c) ∨
      ∀ a b, value gs (assign2 bg i j a b) p = stemSign s a := by
  classical
  induction hpath with
  | refl =>
    refine ⟨false, fun bg => Or.inr fun a b => ?_⟩
    rw [value_input]
    simp [assign2,hne,stemSign]
  | @tail p v hpath htv ih =>
    have ev := (Finset.mem_filter.mp htv.2.2).2
    have old_hno : ¬ anc gs j p := fun hj => hno (hj.tail ev)
    obtain ⟨old_s,old⟩ := ih old_hno
    obtain ⟨g,h8,hg,hp⟩ := ev
    have gl : g ∈ gs := by
      obtain ⟨hg', he⟩ := List.getElem?_eq_some_iff.mp hg
      exact he ▸ List.getElem_mem hg'
    have ho := hops g gl
    have hhead : g.op = .not → g.inputs.head? = some p := by
      intro hnot
      have hh := (List.mem_filter.mp hp).1
      rw [hnot] at hh
      cases hgi : g.inputs with
      | nil => simp [hgi] at hh
      | cons q qs =>
        have he : p = q := by simpa [hgi] using hh
        simp [hgi,he]
    refine ⟨Bool.xor (isNeg g) old_s, fun bg => ?_⟩
    have he (a b : Bool) : value gs (assign2 bg i j a b) v =
        stemValue g v p (value gs bg) (value gs (assign2 bg i j a b) p) := by
      rw [value_gate gs _ v h8 g hg]
      unfold stemValue
      apply gate_fun_eq
      · exact ho
      intro q hq
      by_cases hqp : q = p
      · simp [hqp]
      · simp only [hqp, ↓reduceIte]
        apply value_depends gs hops
        intro k hk
        have hqv : edge gs q v := ⟨g,h8,hg,hq⟩
        have hki : k ≠ i := by
          intro h
          subst k
          exact hqp (unique_stem_parent gs o i p v hpath htv q hk hqv)
        have hkj : k ≠ j := by
          intro h
          subst k
          exact hno (hk.tail hqv)
        exact assign2_eq bg i j k a b hki hkj
    rcases old bg with ⟨c,hc⟩ | hn
    · exact Or.inl ⟨_, fun a b => (he a b).trans (congrArg _ (hc a b))⟩
    rcases stemShape g v p (value gs bg) ho (parents_earlier g v p hp) hhead with ⟨c,hc⟩ | hs
    · exact Or.inl ⟨c, fun a b => (he a b).trans (hc _)⟩
    · right
      intro a b
      rw [he, hn, hs, stemSign_comp]

end PEqualNP.Outside.L_meta_122760
namespace PEqualNP.Outside.L_meta_122760

open PEqualNP.CircuitLowerBounds

theorem raw_not_edge (gs : List Gate) (v : ℕ) (hv : v < 8) :
    ∀ u, ¬ edge gs u v := by
  rintro u ⟨_,h,_,_⟩
  omega

theorem raw_anc (gs : List Gate) {u v : ℕ} (hv : v < 8) (ha : anc gs u v) : u = v := by
  rcases Relation.ReflTransGen.cases_tail ha with e | ⟨c,_,he⟩
  · exact e.symm
  · exact False.elim (raw_not_edge gs v hv c he)

theorem earliest_merge (gs : List Gate) (o r : ℕ) {i j : Fin 8} (hne : i ≠ j)
    (hi : Relation.ReflTransGen (Cut gs o) i r)
    (hj : Relation.ReflTransGen (Cut gs o) j r) :
    ∃ m p q : ℕ,
      (i : ℕ) ≠ m ∧ (j : ℕ) ≠ m ∧ m ≤ o ∧ p ≠ q ∧
      Relation.ReflTransGen (Cut gs o) i p ∧
      Relation.ReflTransGen (Cut gs o) j q ∧ Cut gs o p m ∧ Cut gs o q m ∧
      ¬ anc gs j p ∧ ¬ anc gs i q := by
  classical
  let R (u v : ℕ) := Relation.ReflTransGen (Cut gs o) u v
  let S := (Finset.range (r+1)).filter (fun w => R i w ∧ R j w)
  have hr : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi,hj⟩
  let m := S.min' ⟨r,hr⟩
  have hm : m ∈ S := Finset.min'_mem _ _
  obtain ⟨hmr,him,hjm⟩ := Finset.mem_filter.mp hm
  have hmr' : m ≤ r := by
    have H := Finset.mem_range.mp hmr
    omega
  have hmi : (i : ℕ) ≠ m := by
    intro h
    have hrw := raw_anc gs (v := m) (by rw [← h]; exact i.isLt) (cut_anc gs o hjm)
    exact hne (Fin.ext (h.trans hrw.symm))
  have hmj : (j : ℕ) ≠ m := by
    intro h
    have hrw := raw_anc gs (v := m) (by rw [← h]; exact j.isLt) (cut_anc gs o him)
    exact hne (Fin.ext (hrw.trans h.symm))
  rcases Relation.ReflTransGen.cases_tail him with he | ⟨p,hip,hpm⟩
  · exact False.elim (hmi he.symm)
  rcases Relation.ReflTransGen.cases_tail hjm with he | ⟨q,hjq,hqm⟩
  · exact False.elim (hmj he.symm)
  have hmV : m ∈ vertices gs o := (Finset.mem_filter.mp hpm.2.2).1
  have hpV : p ∈ vertices gs o := vertices_backward gs o p m hmV (Finset.mem_filter.mp hpm.2.2).2
  have hqV : q ∈ vertices gs o := vertices_backward gs o q m hmV (Finset.mem_filter.mp hqm.2.2).2
  have hpm' := edge_up gs (Finset.mem_filter.mp hpm.2.2).2
  have hqm' := edge_up gs (Finset.mem_filter.mp hqm.2.2).2
  have hnoj : ¬ anc gs j p := by
    intro h
    rcases follow_cut gs o j r hj p hpV h with hjp | hbad
    · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hip,hjp⟩
      have hh := Finset.min'_le S p hpS
      change m ≤ p at hh
      omega
    · have hh := anc_le gs hbad
      omega
  have hnoi : ¬ anc gs i q := by
    intro h
    rcases follow_cut gs o i r hi q hqV h with hiq | hbad
    · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hiq,hjq⟩
      have hh := Finset.min'_le S q hqS
      change m ≤ q at hh
      omega
    · have hh := anc_le gs hbad
      omega
  have hpq : p ≠ q := by
    intro he
    subst q
    exact hnoj (cut_anc gs o hjq)
  exact ⟨m,p,q,hmi,hmj,anc_le gs ((mem_vertices gs o m).mp hmV).2,hpq,hip,hjq,hpm,hqm,hnoj,hnoi⟩

theorem parent_mem (g : Gate) (v p : ℕ) (hp : p ∈ liveParents g v) :
    p ∈ g.inputs := by
  have h := (List.mem_filter.mp hp).1
  cases he : g.op <;> simp only [he] at h
  all_goals first | exact h | exact List.mem_of_mem_take h

theorem two_gate (g : Gate) (v p q : ℕ) (hpq : p ≠ q)
    (hp : p ∈ liveParents g v) (hq : q ∈ liveParents g v)
    (hf : g.inputs.length ≤ 2) (hop : AllowedOp g) :
    ∃ s : Bool, ∀ xs : ℕ → Bool,
      g.op.eval (g.inputs.map fun u => if u < v then xs u else false) =
       if s then (xs p && xs q) else (xs p || xs q) := by
  have hvp := parents_earlier g v p hp
  have hvq := parents_earlier g v q hq
  have hnot : g.op ≠ .not := by
    intro ho
    have hs : {p,q} ⊆ (liveParents g v).toFinset := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with e | e
      · exact List.mem_toFinset.mpr (e.symm ▸ hp)
      · exact List.mem_toFinset.mpr (e.symm ▸ hq)
    have hc := (Finset.card_le_card hs).trans (List.toFinset_card_le _)
    have hd := parents_not g v ho
    simp [Finset.card_insert_of_notMem, hpq] at hc
    omega
  have hP := parent_mem g v p hp
  have hQ := parent_mem g v q hq
  have hList : g.inputs = [p,q] ∨ g.inputs = [q,p] := by
    cases hL : g.inputs with
    | nil => simp [hL] at hP
    | cons a t =>
      cases t with
      | nil =>
        simp [hL] at hP hQ
        exact False.elim (hpq (hP.trans hQ.symm))
      | cons b tt =>
        have ht : tt = [] := by
          simp [hL] at hf
          exact hf
        subst tt
        simp [hL] at hP hQ
        rcases hP with e | e <;> rcases hQ with e' | e'
        · exact False.elim (hpq (e.trans e'.symm))
        · exact Or.inl (by simp [e,e'])
        · exact Or.inr (by simp [e,e'])
        · exact False.elim (hpq (e.trans e'.symm))
  rcases hop with ha | ho | hn
  · refine ⟨true, fun xs => ?_⟩
    rcases hList with l | l <;> simp [ha,l,GateOp.eval,hvp,hvq,Bool.and_comm]
  · refine ⟨false,fun xs => ?_⟩
    rcases hList with l | l <;> simp [ho,l,GateOp.eval,hvp,hvq,Bool.or_comm]
  · exact False.elim (hnot hn)

end PEqualNP.Outside.L_meta_122760
namespace PEqualNP.Outside.L_meta_122760

open PEqualNP.CircuitLowerBounds

theorem assign2_comm (x : Fin 8 → Bool) (i j : Fin 8) (hne : i ≠ j) (a b : Bool) :
    assign2 x j i b a = assign2 x i j a b := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [assign2,hne]
  by_cases hj : k = j
  · subst k
    simp [assign2,hne.symm]
  simp [assign2,hi,hj]

theorem boolFactor (f s : Bool → Bool → Bool)
    (h : ∀ a b c d, s a b = s c d → f a b = f c d) :
    ∃ c0 c1, ∀ a b, f a b = muxUnary c0 c1 (s a b) := by
  classical
  let t (r : Bool) : Bool :=
    if e : ∃ v : Bool × Bool, s v.1 v.2 = r then
      f (Classical.choose e).1 (Classical.choose e).2
    else false
  refine ⟨t false,t true,fun a b => ?_⟩
  have he : ∃ v : Bool × Bool, s v.1 v.2 = s a b := ⟨(a,b),rfl⟩
  have hm : f a b = t (s a b) := by
    unfold t
    rw [dif_pos he]
    exact h a b _ _ (Classical.choose_spec he).symm
  rw [hm]
  cases s a b <;> rfl

theorem no_same_root (gs : List Gate) (o r : ℕ)
    (hops : ∀ g ∈ gs, AllowedOp g) (hf : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (ho : o ∈ vertices gs o) {i j : Fin 8} (hne : i ≠ j)
    (hi : Relation.ReflTransGen (Cut gs o) i r)
    (hj : Relation.ReflTransGen (Cut gs o) j r) :
    ¬ conflict (fun x => value gs x o) i j := by
  classical
  rintro ⟨x,y,hx,hy⟩
  obtain ⟨m,p,q,hmi,hmj,hmo,hpq,hip,hjq,hpm,hqm,hnjp,hniq⟩ :=
    earliest_merge gs o r hne hi hj
  obtain ⟨g,hm8,hgs,hp⟩ := (Finset.mem_filter.mp hpm.2.2).2
  obtain ⟨g',_,hgs',hq'⟩ := (Finset.mem_filter.mp hqm.2.2).2
  have hh : g' = g := Option.some.inj (hgs'.symm.trans hgs)
  subst g'
  have hgmem : g ∈ gs := by
    obtain ⟨h,hg⟩ := List.getElem?_eq_some_iff.mp hgs
    exact hg ▸ List.getElem_mem h
  obtain ⟨useAnd,hmerge⟩ := two_gate g m p q hpq hp hq' (hf g hgmem) (hops g hgmem)
  obtain ⟨sp,hsp⟩ := stem_realize gs o hops hne p hip hnjp
  obtain ⟨sq,hsq⟩ := stem_realize gs o hops hne.symm q hjq hniq
  have factor (bg : Fin 8 → Bool) (f : Bool → Bool → Bool)
      (hs : ∀ a b, value gs (assign2 bg i j a b) o = f a b)
      (hea : ∃ b, f false b ≠ f true b)
      (heb : ∃ a, f a false ≠ f a true) :
      ∃ c0 c1, ∀ a b, f a b = muxUnary c0 c1 (junc useAnd sp sq a b) := by
    have vm (a b : Bool) : value gs (assign2 bg i j a b) m =
        (if useAnd then
          value gs (assign2 bg i j a b) p && value gs (assign2 bg i j a b) q
         else
          value gs (assign2 bg i j a b) p || value gs (assign2 bg i j a b) q) := by
      rw [value_gate gs _ m hm8 g hgs, hmerge]
    have pass (a b c d : Bool)
        (hpq : value gs (assign2 bg i j a b) m = value gs (assign2 bg i j c d) m) :
        f a b = f c d := by
      rw [← hs a b, ← hs c d]
      refine intercept_pair gs o m ho hmo (hip.tail hpm) (hjq.tail hqm) hmi hmj hops _ _ ?_ hpq
      intro k hki hkj
      rw [assign2_eq _ _ _ _ _ _ hki hkj, assign2_eq _ _ _ _ _ _ hki hkj]
    have right (a b : Bool) :
        value gs (assign2 bg i j a b) q = value gs (assign2 bg j i b a) q := by
      rw [assign2_comm _ i j hne]
    have hrStable (a c b : Bool) :
        value gs (assign2 bg i j a b) q = value gs (assign2 bg i j c b) q := by
      rw [right a b,right c b]
      rcases hsq bg with ⟨k,hk⟩ | he
      · rw [hk,hk]
      · rw [he,he]
    have hlStable (a b d : Bool) :
        value gs (assign2 bg i j a b) p = value gs (assign2 bg i j a d) p := by
      rcases hsp bg with ⟨k,hk⟩ | he
      · rw [hk,hk]
      · rw [he,he]
    have hpSign : ∀ a b, value gs (assign2 bg i j a b) p = stemSign sp a := by
      rcases hsp bg with ⟨k,hk⟩ | he
      · obtain ⟨b,hb⟩ := hea
        exact False.elim (hb (pass false b true b (by rw [vm,vm,hk,hk,hrStable])))
      · exact he
    have hqSign : ∀ a b, value gs (assign2 bg i j a b) q = stemSign sq b := by
      rcases hsq bg with ⟨k,hk⟩ | he
      · obtain ⟨a,ha⟩ := heb
        exact False.elim (ha (pass a false a true (by rw [vm,vm,right a false,right a true,hk,hk,hlStable])))
      · intro a b
        rw [right,he]
    have hz (a b : Bool) :
        value gs (assign2 bg i j a b) m = junc useAnd sp sq a b := by
      rw [vm,hpSign,hqSign]
      rfl
    exact boolFactor f (junc useAnd sp sq) (fun a b c d h =>
      pass a b c d (by rwa [hz,hz]))
  change (∀ a b, value gs (assign2 x i j a b) o = (a && b)) at hx
  change (∀ a b, value gs (assign2 y i j a b) o = (a || b)) at hy
  obtain ⟨a0,a1,ha⟩ := factor x (· && ·) hx ⟨true,by decide⟩ ⟨true,by decide⟩
  obtain ⟨b0,b1,hb⟩ := factor y (· || ·) hy ⟨false,by decide⟩ ⟨false,by decide⟩
  exact fixedShapeNoBoth useAnd sp sq a0 a1 b0 b1
    (fun a b => (ha a b).symm) (fun a b => (hb a b).symm)

end PEqualNP.Outside.L_meta_122760
namespace PEqualNP.Outside.L_meta_122760

open PEqualNP.CircuitLowerBounds

theorem completed : ∀ (gs : List Gate) (o : ℕ),
    (∀ g ∈ gs, AllowedOp g ∧ g.inputs.length ≤ 2) →
    (∀ i j : Fin gs.length, (gs.get i).op = .not → (gs.get j).op = .not → i = j) →
    (∀ x : Fin 8 → Bool, (⟨gs,o⟩ : Circuit).eval (List.ofFn x) = goal x) →
    ∃ (gs' : List Gate) (o' : ℕ),
      (∀ g ∈ gs', (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      gs'.length ≤ gs.length ∧
      ∀ x : Fin 8 → Bool, (⟨gs',o'⟩ : Circuit).eval (List.ofFn x) = goal x := by
  classical
  intro gs o hall _ hgoal
  let V := vertices gs o
  have ops : ∀ g ∈ gs, AllowedOp g := fun g hg => (hall g hg).1
  have fan : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g hg => (hall g hg).2
  by_cases hn : ∃ (t : ℕ) (g : Gate), gs[t]? = some g ∧ g.op = .not
  · have hel (x : Fin 8 → Bool) : value gs x o = goal x := hgoal x
    have ho : o < 8 + gs.length := by
      by_contra h
      have hv : value gs (onMask 255) o = false := by
        change (run gs (List.ofFn (onMask 255))).getD o false = false
        rw [List.getD_eq_default]
        simpa [run_length] using (not_lt.mp h)
      have he : goal (onMask 255) = true := by decide +kernel
      exact Bool.noConfusion (he.symm.trans ((hel _).symm.trans hv))
    have deps : Finset.range 8 ⊆ V := by
      intro i hi
      have il := Finset.mem_range.mp hi
      let k : Fin 8 := ⟨i,il⟩
      change (k : ℕ) ∈ V
      apply (mem_vertices gs o k).mpr
      refine ⟨by have := k.isLt; omega,?_⟩
      by_contra hno
      obtain ⟨x,hx⟩ := concreteEssential k
      apply hx
      rw [← hel,← hel]
      apply value_depends gs ops
      intro j hj
      have hne : j ≠ k := fun h => hno (h ▸ hj)
      simp [Function.update_of_ne hne]
    have hor : o ∈ V :=
      (mem_vertices gs o o).mpr ⟨ho,Relation.ReflTransGen.refl⟩
    let T := cutRoots V (edge gs) o
    have lab (i : Fin 8) : ∃ r ∈ T, Relation.ReflTransGen (Cut gs o) i r := by
      have hi := deps (Finset.mem_range.mpr i.isLt)
      refine reach_cut_root V (edge gs) o (8+gs.length)
        (fun u hu => ((mem_vertices gs o u).mp hu).1.le)
        (fun h => edge_up gs h)
        (vertices_nonzero gs o) i hi
    let lbl (i : Fin 8) : ℕ := Classical.choose (lab i)
    have hmap (i : Fin 8) : lbl i ∈ T := (Classical.choose_spec (lab i)).1
    have hpath (i : Fin 8) : Relation.ReflTransGen (Cut gs o) i (lbl i) :=
      (Classical.choose_spec (lab i)).2
    have hinj : Set.InjOn lbl (↑central : Set (Fin 8)) := by
      intro i hi j hj h
      rcases lt_trichotomy i j with hij | hij | hij
      · exfalso
        refine no_same_root gs o (lbl i) ops fan hor (ne_of_lt hij)
          (hpath i) (h.symm ▸ hpath j) ?_
        have hfun : (fun x => value gs x o) = goal := funext hel
        rw [hfun]
        exact centralConflict i j hi hj hij
      · exact hij
      · exfalso
        refine no_same_root gs o (lbl j) ops fan hor (ne_of_lt hij)
          (hpath j) (h ▸ hpath i) ?_
        have hfun : (fun x => value gs x o) = goal := funext hel
        rw [hfun]
        exact centralConflict j i hj hi hij
    have hc : central.card ≤ T.card :=
      Finset.card_le_card_of_injOn lbl (fun i _ => hmap i) hinj
    have hcard : central.card = 4 := by decide
    rw [hcard] at hc
    have hb : T.card + 7 ≤ gs.length := roots_have_budget gs o ho deps fan hn
    exact ⟨witness.gates,witness.output,upper.1,by rw [upper.2.1]; omega,upper.2.2⟩
  · refine ⟨gs,o,?_,le_rfl,hgoal⟩
    intro g hg
    refine ⟨?_,fan g hg⟩
    rcases ops g hg with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · apply False.elim
      rw [List.mem_iff_getElem] at hg
      obtain ⟨i,hi,he⟩ := hg
      exact hn ⟨i,g, List.getElem?_eq_some_iff.mpr ⟨hi,he⟩,h⟩

end PEqualNP.Outside.L_meta_122760

theorem PEqualNP.Outside.L_meta_122760 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  exact PEqualNP.Outside.L_meta_122760.completed

