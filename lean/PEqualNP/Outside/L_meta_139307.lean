import PEqualNP.Defs

/- The threshold table shares one row per input. Each halving takes one NOT,
   then passes a threshold table for the residual weight to the next level.
   Once the input complements are available, both rails of each original gate
   are simulated using only monotone gates. Missing wires keep the same defaults. -/
namespace PEqualNP.Outside.L_meta_139307.Local
open PEqualNP.CircuitLowerBounds
open scoped Classical
noncomputable section

private abbrev Sem := List Bool → Bool
private abbrev Gates := List Gate
private def value (x : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => x.getD i false)
private def opStep (x : List Bool) (g : Gate) : List Bool := x ++ [value x g]
private def run (G : Gates) (x : List Bool) : List Bool := G.foldl opStep x
private def Good (G : Gates) : Prop := ∀ g ∈ G,
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2
private def negs (G : Gates) : ℕ := PEqualNP.NotBracket.notCount (⟨G,0⟩ : Circuit)

private theorem len_run (G : Gates) (x : List Bool) : (run G x).length = x.length + G.length := by
  induction G generalizing x with
  | nil => simp [run]
  | cons g G ih =>
    rw [show run (g :: G) x = run G (opStep x g) by rfl, ih]
    simp [opStep]; omega

private theorem prefix_run {G H : Gates} (h : G <+: H) (x : List Bool) : run G x <+: run H x := by
  obtain ⟨R,rfl⟩ := h
  simp only [run, List.foldl_append]
  generalize (List.foldl opStep x G) = y
  induction R generalizing y with
  | nil => exact ⟨[],by simp⟩
  | cons g R ih => exact (List.prefix_append y _).trans (ih (opStep y g))

private theorem read_prefix {x y : List Bool} (h : x <+: y) {i : ℕ} (hi : i < x.length) :
    y.getD i false = x.getD i false := by
  obtain ⟨r,rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private def Read (n : ℕ) (G : Gates) (i : ℕ) (f : Sem) : Prop :=
  i < n + G.length ∧ ∀ x, x.length = n → (run G x).getD i false = f x

private theorem Read.up {n i : ℕ} {G H : Gates} {f : Sem} (r : Read n G i f) (p : G <+: H) :
    Read n H i f := by
  refine ⟨lt_of_lt_of_le r.1 (Nat.add_le_add_left p.length_le _), fun x hx => ?_⟩
  rw [read_prefix (prefix_run p x) (by simpa only [len_run,hx] using r.1)]
  exact r.2 x hx

private theorem Read.congr {n i : ℕ} {G : Gates} {f g : Sem} (r : Read n G i f)
    (h : ∀ x, x.length = n → f x = g x) : Read n G i g :=
  ⟨r.1, fun x hx => (r.2 x hx).trans (h x hx)⟩

private theorem rawRead (n : ℕ) (G : Gates) {i : ℕ} (hi : i < n) :
    Read n G i (fun x => x.getD i false) := by
  apply Read.up (G := []) _ List.nil_prefix
  exact ⟨by simpa using hi, by simp [run]⟩

private theorem good_append (G H : Gates) (a : Good G) (b : Good H) : Good (G ++ H) := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact a g h
  · exact b g h

private theorem negs_append (G H : Gates) : negs (G ++ H) = negs G + negs H := by
  simp [negs, PEqualNP.NotBracket.notCount, List.filter_append]

private def Flow (G H : Gates) (s k : ℕ) : Prop :=
  ∃ R, H = G ++ R ∧ Good R ∧ R.length ≤ s ∧ negs R ≤ k

private theorem Flow.refl (G : Gates) (s k : ℕ) : Flow G G s k := by
  exact ⟨[], by simp, by simp [Good], by simp, by simp [negs, PEqualNP.NotBracket.notCount]⟩

private theorem Flow.initial {G H : Gates} {s k : ℕ} (a : Flow G H s k) : G <+: H := by
  obtain ⟨R,rfl,_⟩ := a
  exact List.prefix_append _ _

private theorem Flow.thenDo {G H J : Gates} {a b c d : ℕ} (h : Flow G H a b) (j : Flow H J c d) :
    Flow G J (a+c) (b+d) := by
  obtain ⟨A,rfl,hA,xA,yA⟩ := h
  obtain ⟨B,rfl,hB,xB,yB⟩ := j
  refine ⟨A++B, by simp, good_append _ _ hA hB, ?_, ?_⟩
  · rw [List.length_append]; omega
  · rw [negs_append]; omega

private theorem Flow.widen {G H : Gates} {a b c d : ℕ} (h : Flow G H a b) (ha : a ≤ c) (hb : b ≤ d) :
    Flow G H c d := by
  obtain ⟨R,e,hR,p,q⟩ := h
  exact ⟨R,e,hR,p.trans ha,q.trans hb⟩

private theorem Flow.keep {G H : Gates} {a b n i : ℕ} {f : Sem} (h : Flow G H a b) (r : Read n G i f) :
    Read n H i f := r.up h.initial

private theorem emit (n : ℕ) (G : Gates) (op : GateOp) (ins : List ℕ) (f : Sem)
    (ho : op = .and ∨ op = .or ∨ op = .not) (hi : ins.length ≤ 2)
    (h : ∀ x, x.length = n → op.eval (ins.map fun i => (run G x).getD i false) = f x) :
    ∃ H i, Flow G H 1 (if op = .not then 1 else 0) ∧ Read n H i f := by
  let g : Gate := ⟨op,ins⟩
  refine ⟨G++[g], n+G.length, ⟨[g],rfl,?_,by simp,?_⟩, ?_⟩
  · simpa [Good,g] using (show (op = .and ∨ op = .or ∨ op = .not) ∧ ins.length ≤ 2 from ⟨ho,hi⟩)
  · by_cases eq : op = .not <;> simp [negs, PEqualNP.NotBracket.notCount,g,eq]
  · refine ⟨by simp, fun x hx => ?_⟩
    rw [show run (G++[g]) x = opStep (run G x) g by simp [run, List.foldl_append]]
    have he : (run G x).length = n + G.length := by rw [len_run,hx]
    rw [← he]
    simp only [opStep, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), Nat.sub_self]
    simpa [g, value, ← List.getD_eq_getElem?_getD] using h x hx

private theorem bit (n : ℕ) (G : Gates) (b : Bool) :
    ∃ H i, Flow G H 1 0 ∧ Read n H i (fun _ => b) := by
  cases b
  · simpa using emit n G .or [] (fun _ => false) (Or.inr (Or.inl rfl)) (by simp) (by simp [GateOp.eval])
  · simpa using emit n G .and [] (fun _ => true) (Or.inl rfl) (by simp) (by simp [GateOp.eval])

private theorem both {n i j : ℕ} {G : Gates} {f g : Sem} (a : Read n G i f) (b : Read n G j g) :
    ∃ H q, Flow G H 1 0 ∧ Read n H q (fun x => f x && g x) := by
  simpa using emit n G .and [i,j] (fun x => f x && g x) (Or.inl rfl) (by simp) (by
    intro x hx; simp [GateOp.eval, a.2 x hx, b.2 x hx, -List.getD_eq_getElem?_getD])

private theorem either {n i j : ℕ} {G : Gates} {f g : Sem} (a : Read n G i f) (b : Read n G j g) :
    ∃ H q, Flow G H 1 0 ∧ Read n H q (fun x => f x || g x) := by
  simpa using emit n G .or [i,j] (fun x => f x || g x) (Or.inr (Or.inl rfl)) (by simp) (by
    intro x hx; simp [GateOp.eval, a.2 x hx, b.2 x hx, -List.getD_eq_getElem?_getD])

private theorem invert {n i : ℕ} {G : Gates} {f : Sem} (a : Read n G i f) :
    ∃ H q, Flow G H 1 1 ∧ Read n H q (fun x => !(f x)) := by
  simpa using emit n G .not [i] (fun x => !(f x)) (Or.inr (Or.inr rfl)) (by simp) (by
    intro x hx; simp [GateOp.eval, a.2 x hx, -List.getD_eq_getElem?_getD])

private theorem collect (n : ℕ) (G : Gates) (l : List ℕ) (sz : ℕ) (p : ℕ → Sem)
    (one : ∀ H, G <+: H → ∀ i ∈ l, ∃ J o, Flow H J sz 0 ∧ Read n J o (p i)) :
    ∃ H, Flow G H (sz*l.length) 0 ∧ ∀ i ∈ l, ∃ o, Read n H o (p i) := by
  induction l generalizing G with
  | nil => exact ⟨G, Flow.refl _ _ _, by simp⟩
  | cons a l ih =>
    obtain ⟨H,j,h,hj⟩ := one G ⟨[],by simp⟩ a (by simp)
    obtain ⟨J,g,hg⟩ := ih H (by
      intro F hF i hi
      exact one F (h.initial.trans hF) i (List.mem_cons_of_mem _ hi))
    refine ⟨J, (h.thenDo g).widen (by simp [Nat.mul_succ, Nat.add_comm]) (by decide), ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨j,g.keep hj⟩
    · exact hg i hi

private def Table (n : ℕ) (G : Gates) (m : ℕ) (p : ℕ → Sem) : Prop :=
  ∀ j ≤ m, ∃ i, Read n G i (p j)

private theorem Table.up {n m : ℕ} {G H : Gates} {p : ℕ → Sem}
    (r : Table n G m p) (h : G <+: H) : Table n H m p := by
  intro j hj
  obtain ⟨i,hi⟩ := r j hj
  exact ⟨i,hi.up h⟩

private theorem tables (n : ℕ) (G : Gates) (m sz : ℕ) (p : ℕ → Sem)
    (one : ∀ H, G <+: H → ∀ j ≤ m, ∃ J o, Flow H J sz 0 ∧ Read n J o (p j)) :
    ∃ H, Flow G H (sz*(m+1)) 0 ∧ Table n H m p := by
  obtain ⟨H,h,hr⟩ := collect n G (List.range (m+1)) sz p (by
    intro H h j hj
    exact one H h j (Nat.le_of_lt_succ (List.mem_range.mp hj)))
  exact ⟨H, by simpa using h, fun j hj => hr j (List.mem_range.mpr (Nat.lt_succ_of_le hj))⟩

private abbrev Score := List Bool → ℕ
private def ge (w : Score) (j : ℕ) : Sem := fun x => decide (j ≤ w x)
private def lt (w : Score) (j : ℕ) : Sem := fun x => decide (w x < j)
private def weight (is : List ℕ) (x : List Bool) : ℕ :=
  (is.map fun i => x.getD i false).count true

private theorem weight_cons (i : ℕ) (is : List ℕ) (x : List Bool) :
    weight (i::is) x = weight is x + (if x.getD i false then 1 else 0) := by
  cases h : x.getD i false <;> simp [weight, h, -List.getD_eq_getElem?_getD]

private theorem weight_le (is : List ℕ) (x : List Bool) : weight is x ≤ is.length := by
  simpa [weight] using (List.count_le_length (a := true) (l := is.map fun i => x.getD i false))

-- Append one threshold row per input, reusing the preceding row's wires.
private theorem thresholds (n : ℕ) (G : Gates) (m : ℕ) (is : List ℕ)
    (hin : ∀ i ∈ is, i < n) :
    ∃ H, Flow G H (2*(m+1)*(is.length+1)) 0 ∧ Table n H m (ge (weight is)) := by
  induction is with
  | nil =>
    obtain ⟨H,h,tab⟩ := tables n G m 2 (ge (weight [])) (by
      intro J _ j _
      obtain ⟨J',o,h,r⟩ := bit n J (decide (j≤(0:ℕ)))
      exact ⟨J',o,h.widen (by decide) (by decide), r.congr (by simp [ge,weight])⟩)
    exact ⟨H,by simpa using h,tab⟩
  | cons i is ih =>
    obtain ⟨H,h,prev⟩ := ih (fun j hj => hin j (List.mem_cons_of_mem _ hj))
    have hi := hin i (by simp)
    obtain ⟨J,k,tab⟩ := tables n H m 2 (ge (weight (i::is))) (by
      intro K hk j hj
      cases j with
      | zero =>
        obtain ⟨F,u,f,r⟩ := bit n K true
        exact ⟨F,u,f.widen (by decide) (by decide),r.congr (by simp [ge])⟩
      | succ j =>
        obtain ⟨a,ra⟩ := prev.up hk j (by omega)
        obtain ⟨b,rb⟩ := prev.up hk (j+1) hj
        obtain ⟨K',o,f,ro⟩ := both (rawRead n K hi) ra
        obtain ⟨F,u,g,ru⟩ := either (f.keep rb) ro
        refine ⟨F,u,f.thenDo g,ru.congr ?_⟩
        intro x hx
        apply Bool.eq_iff_iff.mpr
        cases e : x.getD i false <;> simp [ge, weight_cons, e, -List.getD_eq_getElem?_getD]
        omega)
    refine ⟨J,(h.thenDo k).widen ?_ (by decide),tab⟩
    simp [Nat.mul_succ]

-- The one new negation selects the lower half. Rescale the weight into that half
-- using the two selector wires, recurse, and translate the inequalities back.
private theorem below (n k : ℕ) (G : Gates) (w : Score)
    (bound : ∀ x, x.length=n → w x < 2^k) (tab : Table n G (2^k) (ge w)) :
    ∃ H, Flow G H (16*2^k) k ∧ Table n H (2^k) (lt w) := by
  induction k generalizing G w with
  | zero =>
    obtain ⟨H,h,r⟩ := tables n G 1 1 (lt w) (by
      intro J _ j _
      obtain ⟨J',o,f,r⟩ := bit n J (decide ((0:ℕ)<j))
      refine ⟨J',o,f,r.congr ?_⟩
      intro x hx
      have hw := bound x hx
      have eq : w x = 0 := by simp at hw; omega
      simp [lt,eq])
    exact ⟨H,h.widen (by decide) (by decide),r⟩
  | succ k ih =>
    let p : ℕ := 2^k
    have hp : 0 < p := by dsimp [p]; positivity
    have he : 2^(k+1) = p*2 := Nat.pow_succ _ _
    have bnd (x) (hx : List.length x = n) : w x < p*2 := he ▸ bound x hx
    let w' : Score := fun x => if p ≤ w x then w x-p else w x
    have bnd' (x) (hx : List.length x = n) : w' x < 2^k := by
      change w' x < p
      have h := bnd x hx
      dsimp [w']; split <;> omega
    obtain ⟨a,ha⟩ := tab p (by rw [he]; omega)
    obtain ⟨A,b,f,hb⟩ := invert ha
    obtain ⟨B,h,small⟩ := tables n A p 3 (ge w') (by
      intro J hj j hJ
      obtain ⟨u,hu⟩ := tab j (by rw [he]; omega)
      obtain ⟨v,hv⟩ := tab (p+j) (by rw [he]; omega)
      have H := f.initial.trans hj
      obtain ⟨J',s,g,hs⟩ := both (hb.up hj) (hu.up H)
      obtain ⟨J'',t,g',ht⟩ := both (ha.up (H.trans g.initial)) (hv.up (H.trans g.initial))
      obtain ⟨T,o,g'',ho⟩ := either (g'.keep hs) ht
      refine ⟨T,o,(g.thenDo g').thenDo g'',ho.congr ?_⟩
      intro x hx
      apply Bool.eq_iff_iff.mpr
      by_cases h : p ≤ w x <;> simp [ge,w',h] <;> omega)
    obtain ⟨C,j,small'⟩ := ih B w' bnd' small
    obtain ⟨D,l,big⟩ := tables n C (2^(k+1)) 1 (lt w) (by
      intro J hJ m hm
      have lp := hb.up (h.initial.trans (j.initial.trans hJ))
      by_cases hp : m ≤ p
      · obtain ⟨s,hs⟩ := small'.up hJ m hp
        obtain ⟨F,o,g,ho⟩ := both lp hs
        refine ⟨F,o,g,ho.congr ?_⟩
        intro x hx
        apply Bool.eq_iff_iff.mpr
        by_cases h : p ≤ w x <;> simp [ge,lt,w',h] <;> omega
      · obtain ⟨s,hs⟩ := small'.up hJ (m-p) (by rw [he] at hm; omega)
        obtain ⟨F,o,g,ho⟩ := either lp hs
        refine ⟨F,o,g,ho.congr ?_⟩
        intro x hx
        apply Bool.eq_iff_iff.mpr
        by_cases h : p ≤ w x <;> simp [ge,lt,w',h] <;> omega)
    refine ⟨D,(((f.thenDo h).thenDo j).thenDo l).widen ?_ (by omega),big⟩
    change 1 + 3 * (p + 1) + 16 * p + 1 * (2 ^ (k + 1) + 1) ≤ 16 * 2 ^ (k + 1)
    rw [he]; omega

private theorem anyWire (n : ℕ) (G : Gates) (l : List ℕ) (q : ℕ → Sem)
    (r : ∀ j ∈ l, ∃ i, Read n G i (q j)) :
    ∃ H i, Flow G H (l.length+1) 0 ∧ Read n H i (fun x => l.any fun j => q j x) := by
  induction l with
  | nil => simpa using bit n G false
  | cons j l ih =>
    obtain ⟨H,i,a,hi⟩ := ih (fun z hz => r z (List.mem_cons_of_mem _ hz))
    obtain ⟨u,hu⟩ := r j (by simp)
    obtain ⟨J,o,b,ho⟩ := either (a.keep hu) hi
    exact ⟨J,o,(a.thenDo b).widen (by simp [Nat.add_assoc]) (by decide), ho⟩

private theorem weight_erase (p : List ℕ) {i : ℕ} (hi : i ∈ p) (x : List Bool) :
    weight p x = weight (p.erase i) x + (if x.getD i false then 1 else 0) := by
  have h := ((List.perm_cons_erase hi).map (fun i => x.getD i false)).count_eq true
  change weight p x = weight (i :: p.erase i) x at h
  exact h.trans (weight_cons _ _ _)

private def partCost (n m : ℕ) := 2*(m+1)*(n+1) + 2*(n+1) + 1

private theorem otherWire (n m i : ℕ) (G : Gates) (hm : n+1 ≤ m) (hi : i < n)
    (tab : Table n G m (lt (weight (List.range n)))) :
    ∃ H o, Flow G H (partCost n m) 0 ∧ Read n H o (fun x => !(x.getD i false)) := by
  let p := (List.range n).erase i
  have plen : p.length ≤ n := by simpa [p] using (List.length_erase_le (a := i) (l := List.range n))
  obtain ⟨H,f,other⟩ := thresholds n G m p (by
    intro j hj
    exact List.mem_range.mp (List.mem_of_mem_erase hj))
  let q : ℕ → Sem := fun j x => ge (weight p) j x && lt (weight (List.range n)) (j+1) x
  obtain ⟨J,g,hq⟩ := tables n H n 1 q (by
    intro K hk j hj
    obtain ⟨a,ha⟩ := other.up hk j (by omega)
    obtain ⟨b,hb⟩ := tab.up (f.initial.trans hk) (j+1) (by omega)
    exact both ha hb)
  obtain ⟨K,o,h,ho⟩ := anyWire n J (List.range (n+1)) q (by
    intro j hj
    exact hq j (by have := List.mem_range.mp hj; omega))
  refine ⟨K,o,((f.thenDo g).thenDo h).widen ?_ (by decide),ho.congr ?_⟩
  · simp only [partCost,List.length_range]
    have he := Nat.mul_le_mul_left (2*(m+1)) (Nat.add_le_add_right plen 1)
    omega
  · intro x hx
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_range,q,ge,lt,Bool.and_eq_true,decide_eq_true_eq,
      Bool.not_eq_true']
    have eq := weight_erase (List.range n) (List.mem_range.mpr hi) x
    change weight (List.range n) x = weight p x + _ at eq
    constructor
    · rintro ⟨j,hj,hle,hlt⟩
      cases hh : x.getD i false <;> simp [hh, -List.getD_eq_getElem?_getD] at eq ⊢ <;> omega
    · intro hh
      simp [hh, -List.getD_eq_getElem?_getD] at eq
      refine ⟨weight p x, ?_,le_rfl,by omega⟩
      have hle := weight_le p x
      omega

private theorem inputNots (n k : ℕ) (G : Gates) (hm : n+1 ≤ 2^k) :
    ∃ H, Flow G H (2*(2^k+1)*(n+1) + 16*2^k + partCost n (2^k)*n) k ∧
      ∀ i < n, ∃ o, Read n H o (fun x => !(x.getD i false)) := by
  obtain ⟨A,a,tab⟩ := thresholds n G (2^k) (List.range n) (fun i hi => List.mem_range.mp hi)
  obtain ⟨B,b,r⟩ := below n k A (weight (List.range n)) (by
    intro x _
    have h := weight_le (List.range n) x
    rw [List.length_range] at h
    omega) tab
  obtain ⟨J,c,h⟩ := collect n B (List.range n) (partCost n (2^k)) (fun i x => !(x.getD i false)) (by
    intro H h i hi
    exact otherWire n (2^k) i H hm (List.mem_range.mp hi) (r.up h))
  exact ⟨J, ((a.thenDo b).thenDo c).widen (by simp) (by simp), fun i hi => h i (List.mem_range.mpr hi)⟩

private abbrev Mem := List Bool → List Bool
private def Mirror (n : ℕ) (G : Gates) (v : Mem) : Prop :=
  ∀ i, ∃ a b, Read n G a (fun x => (v x).getD i false) ∧
    Read n G b (fun x => !((v x).getD i false))

private def Consts (n : ℕ) (G : Gates) : Prop :=
  ∃ a b, Read n G a (fun _ => false) ∧ Read n G b (fun _ => true)

private theorem Consts.up {n : ℕ} {G H : Gates} (c : Consts n G) (h : G <+: H) : Consts n H := by
  obtain ⟨a,b,ha,hb⟩ := c
  exact ⟨a,b,ha.up h,hb.up h⟩

private theorem columns (n : ℕ) (G : Gates) (v : Mem) (h : Mirror n G v) (is : List ℕ) :
    ∃ a b : List ℕ, a.length = is.length ∧ b.length = is.length ∧
      ∀ H, G <+: H → ∀ x, x.length=n →
        a.map (fun j => (run H x).getD j false) = is.map (fun j => (v x).getD j false) ∧
        b.map (fun j => (run H x).getD j false) = (is.map (fun j => (v x).getD j false)).map Bool.not := by
  induction is with
  | nil => exact ⟨[],[],rfl,rfl,by simp⟩
  | cons i is ih =>
    obtain ⟨a,b,hlen,hlen',tab⟩ := ih
    obtain ⟨r,s,hr,hs⟩ := h i
    refine ⟨r::a,s::b,by simp [hlen],by simp [hlen'],?_⟩
    intro H hH x hx
    obtain ⟨u,v⟩ := tab H hH x hx
    exact ⟨congrArg₂ List.cons ((hr.up hH).2 x hx) u,congrArg₂ List.cons ((hs.up hH).2 x hx) v⟩

private def monoOp (p : Bool) : GateOp := if p then .and else .or

private theorem conjugate (p : Bool) (l : List Bool) :
    (monoOp (!p)).eval (l.map Bool.not) = !((monoOp p).eval l) := by
  induction l with
  | nil => cases p <;> rfl
  | cons a l ih =>
    cases p <;> cases a <;> simp [monoOp,GateOp.eval] at ih ⊢ <;> exact ih

private theorem emitMono (n : ℕ) (G : Gates) (p : Bool) (is : List ℕ) (f : Sem) (hi : is.length ≤ 2)
    (h : ∀ x, x.length=n → (monoOp p).eval (is.map fun i => (run G x).getD i false) = f x) :
    ∃ H i, Flow G H 1 0 ∧ Read n H i f := by
  cases p
  · simpa using emit n G .or is f (Or.inr (Or.inl rfl)) hi (by simpa [monoOp] using h)
  · simpa using emit n G .and is f (Or.inl rfl) hi (by simpa [monoOp] using h)

private theorem monoRails (n : ℕ) (G : Gates) (v : Mem) (h : Mirror n G v)
    (p : Bool) (g : Gate) (hg : g.op = monoOp p) (len : g.inputs.length ≤ 2) :
    ∃ H a b, Flow G H 2 0 ∧ Read n H a (fun x => value (v x) g) ∧
      Read n H b (fun x => !(value (v x) g)) := by
  obtain ⟨pos,neg,hp,hn,tab⟩ := columns n G v h g.inputs
  obtain ⟨A,a,f,ha⟩ := emitMono n G p pos (fun x => value (v x) g) (by rwa [hp]) (by
    intro x hx
    rw [(tab G ⟨[],by simp⟩ x hx).1]
    simp only [value,hg])
  obtain ⟨B,b,r,hb⟩ := emitMono n A (!p) neg (fun x => !(value (v x) g)) (by rwa [hn]) (by
    intro x hx
    rw [(tab A f.initial x hx).2]
    simpa only [value,hg] using conjugate p (g.inputs.map fun j => (v x).getD j false))
  exact ⟨B,a,b,f.thenDo r,r.keep ha,hb⟩

private theorem rails (n : ℕ) (G : Gates) (v : Mem) (h : Mirror n G v) (c : Consts n G)
    (g : Gate) (hg : Good [g]) :
    ∃ H a b, Flow G H 2 0 ∧ Read n H a (fun x => value (v x) g) ∧
      Read n H b (fun x => !(value (v x) g)) := by
  obtain ⟨ops,len⟩ := hg g (by simp)
  rcases ops with e | e | e
  · exact monoRails n G v h true g e len
  · exact monoRails n G v h false g e len
  · cases hI : g.inputs with
    | nil =>
      obtain ⟨a,b,ha,hb⟩ := c
      exact ⟨G,b,a,Flow.refl _ _ _,hb.congr (by simp [value,e,hI,GateOp.eval]),
        ha.congr (by simp [value,e,hI,GateOp.eval])⟩
    | cons i l =>
      obtain ⟨a,b,ha,hb⟩ := h i
      exact ⟨G,b,a,Flow.refl _ _ _,hb.congr (by simp [value,e,hI,GateOp.eval]),
        ha.congr (by simp [value,e,hI,GateOp.eval])⟩

private theorem liftMirror {n m a b : ℕ} {G H : Gates} {v : Mem} {g : Gate}
    (h : Mirror n G v) (c : Consts n H) (p : G <+: H)
    (len : ∀ x, x.length=n → (v x).length=m)
    (ra : Read n H a (fun x => value (v x) g)) (rb : Read n H b (fun x => !(value (v x) g))) :
    Mirror n H (fun x => opStep (v x) g) := by
  intro i
  rcases lt_trichotomy i m with hi | rfl | hi
  · obtain ⟨a',b',ha,hb⟩ := h i
    have e (x) (hx : List.length x=n) : (opStep (v x) g).getD i false = (v x).getD i false :=
      read_prefix (List.prefix_append _ _) (by rwa [len x hx])
    exact ⟨a',b',(ha.up p).congr (by intro x hx; rw [e x hx]),
      (hb.up p).congr (by intro x hx; rw [e x hx])⟩
  · have e (x) (hx : List.length x=n) : (opStep (v x) g).getD i false = value (v x) g := by
      rw [← len x hx]
      simp [opStep,List.getD_eq_getElem?_getD]
    exact ⟨a,b,ra.congr (by intro x hx; rw [e x hx]),rb.congr (by intro x hx; rw [e x hx])⟩
  · obtain ⟨u,w,hu,hw⟩ := c
    have e (x) (hx : List.length x=n) : (opStep (v x) g).getD i false = false := by
      have hlen : (opStep (v x) g).length ≤ i := by simp [opStep,len x hx]; omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hlen]
    exact ⟨u,w,hu.congr (by intro x hx; rw [e x hx]),
      hw.congr (by intro x hx; simp only [e x hx,Bool.not_false])⟩

private theorem compile (n m : ℕ) (G : Gates) (v : Mem) (h : Mirror n G v) (c : Consts n G)
    (len : ∀ x, x.length=n → (v x).length=m) (A : Gates) (hA : Good A) :
    ∃ H, Flow G H (2*A.length) 0 ∧ Mirror n H (fun x => run A (v x)) := by
  induction A generalizing G v m with
  | nil => exact ⟨G,Flow.refl _ _ _,h⟩
  | cons g A ih =>
    obtain ⟨B,a,b,f,ra,rb⟩ := rails n G v h c g (by
      intro z hz
      have hz' : z = g := by simpa using hz
      exact hA z (hz' ▸ List.mem_cons_self))
    have cc := c.up f.initial
    have h' := liftMirror h cc f.initial len ra rb
    obtain ⟨H,q,tab⟩ := ih (m+1) B (fun x => opStep (v x) g) h' cc (by
        intro x hx; simp [opStep,len x hx])
      (fun z hz => hA z (List.mem_cons_of_mem _ hz))
    exact ⟨H,(f.thenDo q).widen (by simp [Nat.mul_succ,Nat.add_comm]) (by decide),tab⟩

private theorem mirrorInputs (n : ℕ) (G : Gates) (c : Consts n G)
    (hn : ∀ i < n, ∃ b, Read n G b (fun x => !(x.getD i false))) :
    Mirror n G id := by
  intro i
  by_cases hi : i < n
  · obtain ⟨b,hb⟩ := hn i hi
    exact ⟨i,b,rawRead n G hi,hb⟩
  · obtain ⟨a,b,ha,hb⟩ := c
    have e (x) (hx : List.length x=n) : x.getD i false = false := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : x.length ≤ i)]
    exact ⟨a,b,ha.congr (by intro x hx; rw [id_eq,e x hx]),
      hb.congr (by intro x hx; rw [id_eq,e x hx]; rfl)⟩

private theorem pow_bound (q : ℕ) (hq : 0 < q) : 2^Nat.clog 2 q ≤ 2*q := by
  by_cases big : 1 < q
  · have h := Nat.pow_pred_clog_lt_self 2 big
    cases e : Nat.clog 2 q with
    | zero => simp; omega
    | succ k =>
      rw [e] at h
      simp only [Nat.pred_succ] at h
      rw [Nat.pow_succ]; omega
  · have h0 := Nat.clog_le_of_le_pow (b:=2) (y:=0) (x:=q) (by simp; omega)
    have e : Nat.clog 2 q = 0 := by omega
    rw [e, pow_zero]; omega

private theorem totalSize (n m s : ℕ) (hm : m ≤ 2*(n+1)) :
    2*(m+1)*(n+1) + 16*m + partCost n m*n + 2 + 2*s ≤ 64*(s+n+1)^3 := by
  let B := s+n+1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hn : n+1 ≤ B := by dsimp [B]; omega
  have hn' : n ≤ B := by omega
  have h2 : m ≤ 2*B := by omega
  have h3 : m+1 ≤ 3*B := by omega
  have hA : 2*(m+1)*(n+1) ≤ 2*(3*B)*B := by gcongr
  have hs : B ≤ B*B := by simpa using Nat.mul_le_mul_left B hB
  have hc : B*B ≤ B*B*B := by simpa using Nat.mul_le_mul_left (B*B) hB
  have hpart : partCost n m ≤ 9*(B*B) := by
    unfold partCost
    nlinarith only [hA, hn, hB, hs]
  have hprod : partCost n m*n ≤ 9*(B*B)*B := Nat.mul_le_mul hpart hn'
  have he : 2+2*s ≤ 2*B := by dsimp [B]; omega
  change 2*(m+1)*(n+1) + 16*m + partCost n m*n + 2 + 2*s ≤ 64*B^3
  nlinarith only [h2,hA,hs,hc,hprod,he]

private theorem simulate (n : ℕ) (C : Circuit) (given : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧
      D.size ≤ 64*(C.size+n+1)^3 ∧
      PEqualNP.NotBracket.notCount D ≤ Nat.clog 2 (n+1) ∧
      ∀ x : List Bool, x.length=n → D.eval x = C.eval x := by
  let k := Nat.clog 2 (n+1)
  obtain ⟨A,f,u⟩ := inputNots n k [] (Nat.le_pow_clog (by decide) (n+1))
  obtain ⟨B,a,g,ha⟩ := bit n A false
  obtain ⟨J,b,h,hb⟩ := bit n B true
  have c : Consts n J := ⟨a,b,h.keep ha,hb⟩
  have hh : Mirror n J id := mirrorInputs n J c (by
    intro i hi
    obtain ⟨o,ho⟩ := u i hi
    exact ⟨o,(g.thenDo h).keep ho⟩)
  have good : Good C.gates := by
    simpa [Good,PEqualNP.MetaComplexity.FanInTwo] using given
  obtain ⟨H,j,tab⟩ := compile n n J id hh c (by simp) C.gates good
  obtain ⟨o,z,ho,hz⟩ := tab C.output
  obtain ⟨R,e,ok,sz,nt⟩ := ((f.thenDo (g.thenDo h)).thenDo j)
  have eq : H = R := by simpa using e
  refine ⟨⟨H,o⟩, ?_, ?_, ?_, fun x hx => ho.2 x hx⟩
  · rw [eq]
    simpa [Good, PEqualNP.MetaComplexity.FanInTwo] using ok
  · rw [eq]
    exact sz.trans (totalSize n (2^k) C.size (pow_bound (n+1) (by omega)))
  · rw [eq]
    simpa [negs,k,PEqualNP.NotBracket.notCount] using nt

end
end PEqualNP.Outside.L_meta_139307.Local

theorem PEqualNP.Outside.L_meta_139307 :
  ∃ a d : ℕ, ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
    PEqualNP.MetaComplexity.FanInTwo C →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo D ∧
      D.size ≤ a * (C.size + n + 1) ^ d ∧
      PEqualNP.NotBracket.notCount D ≤ Nat.clog 2 (n + 1) ∧
      ∀ x : List Bool, x.length = n → D.eval x = C.eval x :=
  ⟨64,3,PEqualNP.Outside.L_meta_139307.Local.simulate⟩
