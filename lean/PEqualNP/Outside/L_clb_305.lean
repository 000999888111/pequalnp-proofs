import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_305

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def bit (b : Bool) : Int := if b = true then 1 else 0

private def alt : List Bool → Int
  | [] => 0
  | b :: bs => bit b - alt bs

private theorem fold_alt (bs : List Bool) (a s : Int) :
    (bs.foldl (fun p b => (p.1 + p.2 * bit b, -p.2)) (a,s)).1 = a + s * alt bs := by
  induction bs generalizing a s with
  | nil => simp [alt]
  | cons b bs ih =>
    rw [List.foldl_cons, ih, alt]
    ring

private theorem alt_append (as bs : List Bool) :
    alt (as ++ bs) = alt as + if as.length % 2 = 0 then alt bs else -alt bs := by
  induction as with
  | nil => simp [alt]
  | cons a as ih =>
    simp only [List.cons_append, alt, ih, List.length_cons]
    by_cases h : as.length % 2 = 0
    · have h' : (as.length + 1) % 2 ≠ 0 := by omega
      simp only [h, h', ite_true, ite_false]
      omega
    · have h' : (as.length + 1) % 2 = 0 := by omega
      simp only [h, h', ite_true, ite_false]
      omega

private theorem alt_const (b : Bool) (k : Nat) :
    alt (List.replicate k b) = if k % 2 = 0 then 0 else bit b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, alt, ih]
    by_cases h : k % 2 = 0
    · have h' : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [h, h']

private def nested (bs : List Bool) := List.Pairwise (fun a b => b = true → a = true) bs

private theorem nest_const (b : Bool) (k : Nat) : nested (List.replicate k b) := by
  induction k with
  | zero => simp [nested]
  | succ k ih =>
    simp only [List.replicate_succ, nested, List.pairwise_cons] at ih ⊢
    exact ⟨fun a ha => by have := List.eq_of_mem_replicate ha; subst a; exact id, ih⟩

private theorem combine (as bs : List Bool) (q : Bool)
    (ha : nested as) (hb : nested bs) (odd : as.length % 2 = 1) :
    let cs := as.map (fun b => b || q) ++ q :: bs.map (fun b => b && q)
    nested cs ∧ alt cs = if q = true then alt bs else alt as := by
  cases q
  · simp only [Bool.or_false, Bool.and_false, List.map_id', Bool.false_eq_true, ite_false]
    have eq : bs.map (fun _ => false) = List.replicate bs.length false := List.map_const
    rw [eq, ← List.replicate_succ]
    exact ⟨List.pairwise_append.mpr ⟨ha, nest_const _ _, fun _ _ b hb h => by
      have := List.eq_of_mem_replicate hb; subst b; contradiction⟩, by
      rw [alt_append, alt_const]; simp [odd, bit]⟩
  · simp only [Bool.or_true, Bool.and_true, List.map_id', ite_true, List.map_const']
    have ap : List.replicate as.length true ++ true :: bs = List.replicate (as.length + 1) true ++ bs := by
      rw [List.replicate_add, List.append_assoc]; rfl
    rw [ap]
    exact ⟨List.pairwise_append.mpr ⟨nest_const _ _, hb, fun a ha _ _ _ => List.eq_of_mem_replicate ha⟩, by
      rw [alt_append, List.length_replicate, alt_const]
      have h : (as.length + 1) % 2 = 0 := by omega
      simp [h]⟩

private def value (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map (fun i => w.getD i false))

private def step (w : List Bool) (g : Gate) : List Bool := w ++ [value w g]

private def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

private theorem run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = _
    rw [ih]; simp [step]; omega

private theorem run_keep (gs : List Gate) (w : List Bool) (i : Nat) (h : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (step w g)).getD i false = _
    rw [ih (step w g) (by simp [step]; omega), step, List.getD_append _ _ _ _ h]

private def good (gs : List Gate) : Prop := Monotone2 ⟨gs, 0⟩

private theorem good_cons {g : Gate} {gs : List Gate}
    (h : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hs : good gs) : good (g :: gs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact h
  · exact hs a ha

private theorem good_append {as bs : List Gate} (ha : good as) (hb : good bs) : good (as ++ bs) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact ha g h
  · exact hb g h

private def evalPiece (w : List Bool) (p : List Gate × Nat) : Bool :=
  (run p.1 w).getD p.2 false

private def wrap (k a : Nat) (op : GateOp) (p : List Gate × Nat) : List Gate × Nat :=
  (p.1 ++ [⟨op, [p.2, a]⟩], k + p.1.length)

private def addGate (g : Gate) (p : List Gate × Nat) : List Gate × Nat := (g :: p.1, p.2)

private theorem eval_wrap (w : List Bool) {p : List Gate × Nat} {a : Nat} (ha : a < w.length) (op : GateOp) :
    evalPiece w (wrap w.length a op p) = op.eval [evalPiece w p, w.getD a false] := by
  unfold evalPiece wrap
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
  let v := run p.1 w
  have len : v.length = w.length + p.1.length := run_length _ _
  change (step v ⟨op, [p.2,a]⟩).getD (w.length + p.1.length) false = _
  rw [← len, step, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
  change op.eval [v.getD p.2 false, v.getD a false] = _
  rw [show v.getD a false = w.getD a false from run_keep _ _ _ ha]
  rfl

private def view (w : List Bool) (r : List Nat) := r.map (fun i => w.getD i false)

private theorem read_view (w : List Bool) (r : List Nat) {z : Nat} (hz : w.getD z false = false) (i : Nat) :
    (view w r).getD i false = w.getD (r.getD i z) false := by
  unfold view
  calc
    (r.map (fun a => w.getD a false)).getD i false =
        (r.map (fun a => w.getD a false)).getD i (w.getD z false) := by rw [hz]
    _ = w.getD (r.getD i z) false := List.getD_map r z (fun a => w.getD a false)

private def translate (z : Nat) (r : List Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (fun i => r.getD i z)⟩

private theorem value_translate (w : List Bool) (r : List Nat) {z : Nat}
    (hz : w.getD z false = false) (g : Gate) : value w (translate z r g) = value (view w r) g := by
  simp only [value, translate, List.map_map, Function.comp_def, read_view w r hz]

private theorem view_step (w : List Bool) (r : List Nat) (g : Gate) (z : Nat)
    (hz : w.getD z false = false) (hr : ∀ a ∈ r, a < w.length) :
    view (step w (translate z r g)) (r ++ [w.length]) = step (view w r) g := by
  unfold view step
  let b := value w (translate z r g)
  change (r ++ [w.length]).map (fun i => (w ++ [b]).getD i false) = _
  rw [List.map_append, List.map_cons, List.map_nil]
  rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self, List.getD_cons_zero]
  rw [show r.map (fun i => (w ++ [b]).getD i false) = r.map (fun i => w.getD i false) from
    List.map_congr_left (fun a ha => List.getD_append _ _ _ _ (hr a ha))]
  change _ ++ [value w (translate z r g)] = _ ++ [value (view w r) g]
  rw [value_translate w r hz g]

private theorem head_driver (w : List Bool) (r : List Nat) {z : Nat}
    (hz : w.getD z false = false) (ins : List Nat) :
    (ins.map (fun i => (view w r).getD i false)).headD false =
      w.getD (r.getD (ins.headD r.length) z) false := by
  cases ins with
  | nil => simpa [List.getD_eq_default r z (Nat.le_refl _)] using hz.symm
  | cons i ins => simpa using read_view w r hz i

private theorem ref_bound (w : List Bool) (r : List Nat) {z : Nat} (hz : z < w.length)
    (hr : ∀ a ∈ r, a < w.length) (i : Nat) : r.getD i z < w.length := by
  by_cases h : i < r.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hr _ (List.getElem_mem h)
  · rw [List.getD_eq_default r z (Nat.le_of_not_gt h)]
    exact hz

private def isNot (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

private theorem isNot_iff (g : Gate) : isNot g = true ↔ g.op = .not := by
  cases h : g.op <;> simp [isNot, h]

private def countNot (gs : List Gate) : Nat := (gs.filter isNot).length

private def make (out z o : Nat) : List Gate → Nat → List Nat → List (List Gate × Nat)
  | [], _, r => [([], r.getD out z)]
  | g :: gs, k, r =>
    if isNot g then
      let a := r.getD (g.inputs.headD r.length) z
      (make out z o gs k (r ++ [o])).map (wrap k a .or) ++
        ([], a) :: (make out z o gs k (r ++ [z])).map (wrap k a .and)
    else
      (make out z o gs (k+1) (r ++ [k])).map (addGate (translate z r g))

private theorem make_length (out z o : Nat) (gs : List Gate) (k : Nat) (r : List Nat) :
    (make out z o gs k r).length = 2 ^ (countNot gs + 1) - 1 := by
  induction gs generalizing k r with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : isNot g = true
    · simp only [make, h, ite_true, List.length_append, List.length_map, List.length_cons, ih,
        countNot, List.filter_cons, List.length_cons]
      rw [Nat.pow_succ]
      have pos : 0 < 2 ^ ((gs.filter isNot).length + 1) := Nat.pow_pos (by decide)
      omega
    · have h' : isNot g = false := Bool.eq_false_iff.mpr h
      simp [make, countNot, h', ih]

private theorem make_odd (out z o : Nat) (gs : List Gate) (k : Nat) (r : List Nat) :
    (make out z o gs k r).length % 2 = 1 := by
  rw [make_length, Nat.pow_succ]
  have pos : 0 < 2 ^ countNot gs := Nat.pow_pos (by decide)
  omega

private theorem make_good (out z o : Nat) (gs : List Gate)
    (hb : FanInTwo ⟨gs, out⟩) (k : Nat) (r : List Nat) (p : List Gate × Nat)
    (hp : p ∈ make out z o gs k r) : good p.1 ∧ p.1.length ≤ gs.length := by
  induction gs generalizing k r p with
  | nil =>
    simp only [make, List.mem_singleton] at hp
    subst p
    simp [good, Monotone2]
  | cons g gs ih =>
    have tl : FanInTwo ⟨gs, out⟩ := fun a h => hb a (List.mem_cons_of_mem _ h)
    by_cases h : isNot g = true
    · simp only [make,h,ite_true,List.mem_append,List.mem_cons,List.mem_map] at hp
      rcases hp with ⟨p, hm, rfl⟩ | rfl | ⟨p, hm, rfl⟩
      · have spec := ih tl _ _ _ hm
        exact ⟨good_append spec.1 (by simp [good, Monotone2]), by simpa [wrap] using spec.2⟩
      · simp [good, Monotone2]
      · have spec := ih tl _ _ _ hm
        exact ⟨good_append spec.1 (by simp [good, Monotone2]), by simpa [wrap] using spec.2⟩
    · have h' : isNot g = false := Bool.eq_false_iff.mpr h
      simp only [make,h',Bool.false_eq_true,ite_false,List.mem_map] at hp
      obtain ⟨p, hm, rfl⟩ := hp
      have spec := ih tl _ _ _ hm
      obtain ⟨op, sz⟩ := hb g (List.mem_cons_self ..)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op
      have two : g.op = .and ∨ g.op = .or := by
        rcases op with x | x | x
        · exact Or.inl x
        · exact Or.inr x
        · exact (h ((isNot_iff g).mpr x)).elim
      refine ⟨good_cons ?_ spec.1, by simpa [addGate] using spec.2⟩
      exact ⟨by simpa [translate], by simpa [translate] using sz⟩

private theorem map_wrap (w : List Bool) {a : Nat} (ha : a < w.length) (op : GateOp)
    (ps : List (List Gate × Nat)) :
    ((ps.map (wrap w.length a op)).map (evalPiece w)) =
      (ps.map (evalPiece w)).map (fun b => op.eval [b, w.getD a false]) := by
  simp only [List.map_map, Function.comp_def, eval_wrap w ha]

private theorem make_eval (out z o : Nat) (gs : List Gate) (w : List Bool) (r : List Nat)
    (zlt : z < w.length) (olt : o < w.length)
    (hz : w.getD z false = false) (ho : w.getD o false = true)
    (hr : ∀ a ∈ r, a < w.length) :
    let bs := (make out z o gs w.length r).map (evalPiece w)
    nested bs ∧ alt bs = bit ((run gs (view w r)).getD out false) := by
  induction gs generalizing w r with
  | nil =>
    refine ⟨by simp [make, nested], ?_⟩
    change bit (w.getD (r.getD out z) false) - 0 = bit ((view w r).getD out false)
    rw [sub_zero, read_view w r hz]
  | cons g gs ih =>
    by_cases h : isNot g = true
    · let a := r.getD (g.inputs.headD r.length) z
      have ha : a < w.length := ref_bound w r zlt hr _
      let q := w.getD a false
      let ts := make out z o gs w.length (r ++ [o])
      let fs := make out z o gs w.length (r ++ [z])
      have ht : ∀ i ∈ r ++ [o], i < w.length := by
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hr i hi
        · simpa using (List.mem_singleton.mp hi).symm ▸ olt
      have hf : ∀ i ∈ r ++ [z], i < w.length := by
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hr i hi
        · simpa using (List.mem_singleton.mp hi).symm ▸ zlt
      have ht' := ih w (r ++ [o]) zlt olt hz ho ht
      have hf' := ih w (r ++ [z]) zlt olt hz ho hf
      change nested (ts.map (evalPiece w)) ∧ _ at ht'
      change nested (fs.map (evalPiece w)) ∧ _ at hf'
      have odd : (ts.map (evalPiece w)).length % 2 = 1 := by
        rw [List.length_map]; exact make_odd _ _ _ _ _ _
      have cmb := combine (ts.map (evalPiece w)) (fs.map (evalPiece w)) q ht'.1 hf'.1 odd
      simp only [make,h,ite_true,List.map_append,List.map_cons]
      change nested (((ts.map (wrap w.length a .or)).map (evalPiece w)) ++
          q :: ((fs.map (wrap w.length a .and)).map (evalPiece w))) ∧ _
      rw [map_wrap w ha, map_wrap w ha]
      simp only [GateOp.eval, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
        Bool.or_false, Bool.and_true, id_eq]
      refine ⟨cmb.1, cmb.2.trans ?_⟩
      have nv : value (view w r) g = !q := by
        unfold value
        rw [(isNot_iff g).mp h]
        exact congrArg Bool.not (head_driver w r hz g.inputs)
      have eqt : view w (r ++ [o]) = view w r ++ [true] := by
        simp only [view, List.map_append, List.map_cons, List.map_nil, ho]
      have eqf : view w (r ++ [z]) = view w r ++ [false] := by
        simp only [view, List.map_append, List.map_cons, List.map_nil, hz]
      change (if q = true then alt (fs.map (evalPiece w)) else alt (ts.map (evalPiece w))) =
        bit ((run gs (step (view w r) g)).getD out false)
      rw [hf'.2, ht'.2, eqt, eqf, step, nv]
      cases q <;> rfl
    · let v := step w (translate z r g)
      have len : v.length = w.length + 1 := by simp [v, step]
      have zlt' : z < v.length := by omega
      have olt' : o < v.length := by omega
      have hz' : v.getD z false = false := (List.getD_append _ _ _ _ zlt).trans hz
      have ho' : v.getD o false = true := (List.getD_append _ _ _ _ olt).trans ho
      have hr' : ∀ a ∈ r ++ [w.length], a < v.length := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · have := hr a ha; omega
        · have := List.mem_singleton.mp ha; omega
      have spec := ih v (r ++ [w.length]) zlt' olt' hz' ho' hr'
      have h' : isNot g = false := Bool.eq_false_iff.mpr h
      simp only [make,h',Bool.false_eq_true,ite_false,List.map_map,Function.comp_def]
      change nested ((make out z o gs (w.length + 1) (r ++ [w.length])).map (evalPiece v)) ∧
        alt ((make out z o gs (w.length + 1) (r ++ [w.length])).map (evalPiece v)) =
          bit ((run gs (step (view w r) g)).getD out false)
      rw [← len, ← view_step w r g z hz hr]
      exact spec

private def indices : List Gate → Nat → List Nat
  | [], _ => []
  | g :: gs, k => if isNot g then k :: indices gs (k+1) else indices gs (k+1)

private theorem indices_length (gs : List Gate) (k : Nat) :
    (indices gs k).length = countNot gs := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    cases h : isNot g <;> simp [indices, countNot, h, ih]

private theorem indices_sound (gs : List Gate) (k i : Nat) (hi : i ∈ indices gs k) :
    ∃ j g, i = k+j ∧ gs[j]? = some g ∧ g.op = .not := by
  induction gs generalizing k with
  | nil => simp [indices] at hi
  | cons g gs ih =>
    have shift (h : i ∈ indices gs (k+1)) :
        ∃ j a, i = k+j ∧ (g :: gs)[j]? = some a ∧ a.op = .not := by
      obtain ⟨j, a, he, hg, hn⟩ := ih (k+1) h
      exact ⟨j+1, a, by omega, List.getElem?_cons_succ.trans hg, hn⟩
    cases h : isNot g
    · exact shift (by simpa [indices,h] using hi)
    · simp only [indices,h,ite_true,List.mem_cons] at hi
      rcases hi with rfl | ht
      · exact ⟨0, g, rfl, rfl, (isNot_iff g).mp h⟩
      · exact shift ht

private theorem indices_nodup (gs : List Gate) (k : Nat) : (indices gs k).Nodup := by
  induction gs generalizing k with
  | nil => simp [indices]
  | cons g gs ih =>
    cases h : isNot g
    · simpa [indices,h] using ih (k+1)
    · simp only [indices,h,ite_true,List.nodup_cons]
      refine ⟨?_, ih (k+1)⟩
      intro hk
      obtain ⟨j,a,e,_,_⟩ := indices_sound gs (k+1) k hk
      omega

private def baseGates : List Gate := [⟨.or, []⟩, ⟨.and, []⟩]

private def toCircuit (p : List Gate × Nat) : Circuit := ⟨baseGates ++ p.1, p.2⟩

private theorem eval_toCircuit (xs : List Bool) (p : List Gate × Nat) :
    (toCircuit p).eval xs = evalPiece (xs ++ [false,true]) p := by
  change (run (baseGates ++ p.1) xs).getD p.2 false = _
  simp only [run, List.foldl_append, baseGates, List.foldl_cons, List.foldl_nil,
    step, value, GateOp.eval, List.map_nil, List.any_nil, List.all_nil, List.append_assoc, List.singleton_append]
  rfl

private theorem initial_view (xs : List Bool) :
    view (xs ++ [false,true]) (List.range xs.length) = xs := by
  apply List.ext_getElem (by simp [view])
  intro i hi hj
  simp only [view, List.getElem_map, List.getElem_range]
  rw [List.getD_append _ _ _ _ hj, List.getD_eq_getElem _ _ hj]

end PEqualNP.Outside.L_clb_305

open PEqualNP.Outside.L_clb_305 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_clb_305 :
∀ (n : Nat) (c : PEqualNP.CircuitLowerBounds.Circuit) (cuts : List Nat),
  PEqualNP.MetaComplexity.FanInTwo c →
  List.Pairwise (fun a b : Nat => a < b) cuts →
  (∀ i : Nat, i ∈ cuts ↔ ∃ g : PEqualNP.CircuitLowerBounds.Gate,
    c.gates[i]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
  ∃ pieces : List PEqualNP.CircuitLowerBounds.Circuit,
    pieces.length ≤ 2 ^ (cuts.length + 1) - 1 ∧
    (∀ d ∈ pieces, PEqualNP.MetaComplexity.Monotone2 d ∧ d.size ≤ c.size + 2) ∧
    ∀ xs : List Bool, xs.length = n →
      (∀ (i : Nat) (left right : PEqualNP.CircuitLowerBounds.Circuit),
        pieces[i]? = some left → pieces[i + 1]? = some right →
        right.eval xs = true → left.eval xs = true) ∧
      (pieces.foldl (fun (acc : Int × Int) (d : PEqualNP.CircuitLowerBounds.Circuit) =>
        (acc.1 + acc.2 * (if d.eval xs = true then 1 else 0), -acc.2)) (0, 1)).1 =
        (if c.eval xs = true then 1 else 0) := by
  intro n c cuts hc _ hcuts
  obtain ⟨gs,out⟩ := c
  change FanInTwo ⟨gs,out⟩ at hc
  have sub : indices gs 0 ⊆ cuts := by
    intro i hi
    obtain ⟨j,g,e,hg,hn⟩ := indices_sound gs 0 i hi
    have eq : i = j := by omega
    exact (hcuts i).mpr ⟨g, by simpa only [eq] using hg, hn⟩
  have cut_bound : countNot gs ≤ cuts.length := by
    rw [← indices_length gs 0]
    exact ((indices_nodup gs 0).subperm sub).length_le
  let ps := make out n (n+1) gs (n+2) (List.range n)
  refine ⟨ps.map toCircuit, ?_, ?_, ?_⟩
  · rw [List.length_map, make_length]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    have goodp := make_good out n (n+1) gs hc (n+2) (List.range n) p hp
    have start : good baseGates := by simp [good, Monotone2, baseGates]
    refine ⟨good_append start goodp.1, ?_⟩
    have hlen : (toCircuit p).size = 2 + p.1.length := by
      simp [toCircuit, Circuit.size, baseGates]
      omega
    change (toCircuit p).size ≤ gs.length + 2
    omega
  · intro xs hxs
    let w := xs ++ [false,true]
    have wl : w.length = n + 2 := by simp [w,hxs]
    have zlt : n < w.length := by omega
    have olt : n+1 < w.length := by omega
    have hz : w.getD n false = false := by
      change (xs ++ [false,true]).getD n false = false
      rw [List.getD_append_right _ _ _ _ (by omega), show n - xs.length = 0 by omega]
      rfl
    have ho : w.getD (n+1) false = true := by
      change (xs ++ [false,true]).getD (n+1) false = true
      rw [List.getD_append_right _ _ _ _ (by omega), show n+1 - xs.length = 1 by omega]
      rfl
    have hr : ∀ a ∈ List.range n, a < w.length := by
      intro a ha
      have := List.mem_range.mp ha
      omega
    have spec := make_eval out n (n+1) gs w (List.range n) zlt olt hz ho hr
    have vieweq : view w (List.range n) = xs := by rw [← hxs]; exact initial_view xs
    rw [wl, vieweq] at spec
    have same : (ps.map toCircuit).map (fun p => p.eval xs) = ps.map (evalPiece w) := by
      simp only [List.map_map, Function.comp_def, eval_toCircuit, w]
    have pair : List.Pairwise (fun (a b : Circuit) => b.eval xs = true → a.eval xs = true)
        (ps.map toCircuit) := List.pairwise_map.mp (same ▸ spec.1)
    refine ⟨?_, ?_⟩
    · intro i left right hl hr
      obtain ⟨il, el⟩ := List.getElem?_eq_some_iff.mp hl
      obtain ⟨ir, er⟩ := List.getElem?_eq_some_iff.mp hr
      have rel := List.pairwise_iff_getElem.mp pair i (i+1) il ir (Nat.lt_succ_self i)
      rwa [el, er] at rel
    · have fold := fold_alt ((ps.map toCircuit).map (fun p => p.eval xs)) 0 1
      rw [same] at fold
      have altEq : alt (ps.map (evalPiece w)) = bit ((run gs xs).getD out false) := spec.2
      rw [altEq, ← same] at fold
      have ev : (Circuit.mk gs out).eval xs = (run gs xs).getD out false := rfl
      rw [ev]
      simpa only [List.foldl_map, zero_add, one_mul, bit] using fold
