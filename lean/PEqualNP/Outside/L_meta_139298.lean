import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139298_aux.L_meta_tmptriple_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators

abbrev Pin := Option ℕ × Bool
abbrev SignedGate := Pin × Pin

def literal (a : ℕ) : Pin := (some a, false)
def constant (b : Bool) : Pin := (none, b)
def negate (p : Pin) : Pin := (p.1, !p.2)
def pinVal (w : List Bool) (p : Pin) : Bool :=
  Bool.xor p.2 (p.1.elim false (fun a => w.getD a false))

def fitsPin (d : ℕ) (p : Pin) : Prop := ∀ a, p.1 = some a → a < d

def ordered (d : ℕ) : List SignedGate → Prop
  | [] => True
  | g :: gs => fitsPin d g.1 ∧ fitsPin d g.2 ∧ ordered (d+1) gs

def signedWires : List SignedGate → List Bool → List Bool
  | [], w => w
  | g :: gs, w => signedWires gs (w ++ [pinVal w g.1 && pinVal w g.2])

def pinAt (ps : List Pin) (a : ℕ) : Pin := ps.getD a (constant false)

theorem val_constant (w : List Bool) (b : Bool) : pinVal w (constant b) = b := by
  cases b <;> rfl

theorem val_negate (w : List Bool) (p : Pin) : pinVal w (negate p) = !pinVal w p := by
  rcases p with ⟨p,s⟩
  cases s <;> simp [pinVal, negate]

theorem fits_const (d : ℕ) (b : Bool) : fitsPin d (constant b) := by
  simp [fitsPin, constant]

theorem valid_at {d : ℕ} {ps : List Pin} (h : ∀ p ∈ ps, fitsPin d p) (a : ℕ) :
    fitsPin d (pinAt ps a) := by
  by_cases ha : a < ps.length
  · simpa [pinAt, ha] using h ps[a] (List.getElem_mem ha)
  · simpa [pinAt, ha] using fits_const d false

theorem val_at (w : List Bool) (ps : List Pin) (a : ℕ) :
    pinVal w (pinAt ps a) = (ps.map (pinVal w)).getD a false := by
  by_cases ha : a < ps.length <;> simp [pinAt, ha, val_constant]

theorem val_append (w : List Bool) (p : Pin) (hp : fitsPin w.length p) (b : Bool) :
    pinVal (w ++ [b]) p = pinVal w p := by
  rcases p with ⟨_|a,s⟩
  · rfl
  · have ha := hp a rfl
    simp [pinVal, List.getElem?_append, ha]

def sourceWires (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map (fun a => v.getD a false))]) w

def ordinaryGate (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

theorem compile_suffix (gs : List Gate)
    (fan : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (d : ℕ) (ps : List Pin) (valid : ∀ p ∈ ps, fitsPin d p) :
    ∃ (net : List SignedGate) (outs : List Pin),
      ordered d net ∧ (∀ p ∈ outs, fitsPin (d + net.length) p) ∧
      net.length = (gs.filter ordinaryGate).length ∧
      ∀ w : List Bool, w.length = d →
        outs.map (pinVal (signedWires net w)) = sourceWires gs (ps.map (pinVal w)) := by
  induction gs generalizing d ps with
  | nil => exact ⟨[], ps, trivial, by simpa using valid, rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨op, len⟩ := fan g (by simp)
    have rest := fun h (hh : h ∈ gs) => fan h (List.mem_cons_of_mem _ hh)
    let readPin (i : ℕ) (b : Bool) := (g.inputs[i]?).elim (constant b) (pinAt ps)
    have readValid (i : ℕ) (b : Bool) : fitsPin d (readPin i b) := by
      unfold readPin
      cases g.inputs[i]? with
      | none => exact fits_const _ _
      | some a => exact valid_at valid a
    have binary (s : Bool) (ho : g.op = if s then GateOp.or else GateOp.and) :
        ∃ (net : List SignedGate) (outs : List Pin),
          ordered d net ∧ (∀ p ∈ outs, fitsPin (d + net.length) p) ∧
          net.length = ((g :: gs).filter ordinaryGate).length ∧
          ∀ w : List Bool, w.length = d →
            outs.map (pinVal (signedWires net w)) = sourceWires (g :: gs) (ps.map (pinVal w)) := by
      let pin (i : ℕ) := if s then negate (readPin i (!s)) else readPin i (!s)
      let out : Pin := (some d, s)
      have ok (i : ℕ) : fitsPin d (pin i) := by
        cases s <;> exact readValid i _
      have okOut : ∀ p ∈ ps ++ [out], fitsPin (d+1) p := by
        intro p hp a eqn
        rcases List.mem_append.mp hp with h | h
        · exact Nat.lt_succ_of_lt (valid p h a eqn)
        · obtain rfl : p = out := by simpa using h
          have : d = a := Option.some.inj eqn
          omega
      obtain ⟨net, outs, ord, v, size, works⟩ := ih rest (d+1) (ps ++ [out]) okOut
      refine ⟨(pin 0, pin 1) :: net, outs, ⟨ok 0, ok 1, ord⟩, by simpa only [List.length_cons, Nat.add_right_comm d 1, Nat.add_assoc] using v, ?_, ?_⟩
      · cases s <;> simp [ordinaryGate, ho, size]
      · intro w hw
        let b := pinVal w (pin 0) && pinVal w (pin 1)
        change outs.map (pinVal (signedWires net (w ++ [b]))) = _
        rw [works _ (by simp [hw])]
        change sourceWires gs _ = sourceWires gs _
        congr 1
        rw [List.map_append]
        congr 1
        · apply List.map_congr_left
          intro p hp
          apply val_append
          simpa [hw] using valid p hp
        · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          have last : pinVal (w ++ [b]) out = Bool.xor s b := by
            simp [pinVal, out, ← hw]
          rw [last]
          have parts : ∀ (l : List ℕ), l.length ≤ 2 → l = [] ∨ (∃ a, l = [a]) ∨ ∃ a c, l = [a,c] := by
            intro l hl
            rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨e,t⟩⟩⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨_,rfl⟩)
            · exact Or.inr (Or.inr ⟨_,_,rfl⟩)
            · simp at hl
          rcases parts g.inputs len with h | ⟨a,h⟩ | ⟨a,c,h⟩ <;>
            cases s <;> simp [b, pin, readPin, h, ho, GateOp.eval, val_at, val_constant, val_negate]
    rcases op with h | h | h
    · exact binary false h
    · exact binary true h
    · let p := negate (readPin 0 false)
      have ok : ∀ a ∈ ps ++ [p], fitsPin d a := by
        intro a ha
        rcases List.mem_append.mp ha with mem | mem
        · exact valid a mem
        · obtain rfl : a = p := by simpa using mem
          exact readValid 0 false
      obtain ⟨net,outs,ord,v,size,works⟩ := ih rest d (ps ++ [p]) ok
      refine ⟨net,outs,ord,v,by simpa [List.filter_cons, ordinaryGate, h] using size, ?_⟩
      intro w hw
      rw [works w hw]
      change sourceWires gs _ = sourceWires gs _
      congr 1
      rw [List.map_append]
      congr 1
      cases eqn : g.inputs <;> simp [p, readPin, eqn, h, GateOp.eval, val_negate, val_constant, val_at]

theorem signed_bridge (d : ℕ) (C : Circuit) (fan : FanInTwo C) :
    ∃ (net : List SignedGate) (o : ℕ → Pin), ordered d net ∧
      net.length + PEqualNP.NotBracket.notCount C = C.size ∧
      (∀ a, fitsPin (d + net.length) (o a)) ∧
      ∀ (x : Fin d → Bool) (a : ℕ),
        pinVal (signedWires net (List.ofFn x)) (o a) = (C.wires (List.ofFn x)).getD a false := by
  let ps := (List.range d).map literal
  have valid : ∀ p ∈ ps, fitsPin d p := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    intro k eqn
    have : a = k := Option.some.inj eqn
    simpa [← this] using List.mem_range.mp ha
  obtain ⟨net, outs, ord, vo, size, works⟩ := compile_suffix C.gates (by
    intro g hg
    exact fan g hg) d ps valid
  refine ⟨net,pinAt outs,ord,?_,valid_at vo,?_⟩
  · rw [size]
    change (C.gates.filter ordinaryGate).length + (C.gates.filter _).length = C.gates.length
    induction C.gates with
    | nil => rfl
    | cons g gs ih =>
      cases h : g.op <;> simp [ordinaryGate, h] <;> omega
  · intro x a
    rw [val_at, works _ (by simp)]
    have start : ps.map (pinVal (List.ofFn x)) = List.ofFn x := by
      apply List.ext_getElem
      · simp [ps]
      · intro i hi hj
        have lt : i < d := by simpa using hj
        simp [ps, literal, pinVal, lt]
    rw [start]
    rfl

theorem signed_prefix (gs : List SignedGate) (w : List Bool) :
    ∃ t, signedWires gs w = w ++ t := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp [signedWires]⟩
  | cons g gs ih =>
    obtain ⟨t,ht⟩ := ih (w ++ [pinVal w g.1 && pinVal w g.2])
    exact ⟨_ :: t, by simpa [signedWires, List.append_assoc] using ht⟩


abbrev Ref (ι : Type) := Option (ι ⊕ ℕ)
abbrev Lit (ι : Type) := Ref ι × Bool
abbrev Term (ι : Type) := Bool × Lit ι × Lit ι
abbrev Signals (ι : Type) := ℕ → (ι → Bool) → Bool
def lit {ι} (x : ι → Bool) (v : ℕ → Bool) (p : Lit ι) : Bool :=
  Bool.xor p.2 (p.1.elim false (Sum.elim x v))

def termVal {ι} (x : ι → Bool) (v : ℕ → Bool) (t : Term ι) : Bool :=
  Bool.xor t.1 (lit x v t.2.1 && lit x v t.2.2)

def negBy {ι} (b : Bool) (p : Lit ι) : Lit ι := (p.1,Bool.xor b p.2)

def Prior {ι} (S : Finset ℕ) (t : ℕ) (p : Lit ι) : Prop :=
  ∀ j, p.1 = some (.inr j) → j ∈ S ∧ j < t

def Inside {ι} (S : Finset ℕ) (p : Lit ι) : Prop :=
  ∀ j, p.1 = some (.inr j) → j ∈ S

def TermOk {ι} (S : Finset ℕ) (k : ℕ) (t : Term ι) : Prop :=
  Prior S k t.2.1 ∧ Prior S k t.2.2

def Supports {ι κ : Type} (F : (ι → Bool) → κ → Bool) (S : Finset ℕ) : Prop :=
  ∃ (v : Signals ι) (g : ℕ → Term ι) (o : κ → Lit ι),
    (∀ k ∈ S, TermOk S k (g k)) ∧ (∀ j, Inside S (o j)) ∧
    (∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k)) ∧
    ∀ x j, F x j = lit x (fun t => v t x) (o j)

theorem pin_extends {p : Pin} {w : List Bool} (h : fitsPin w.length p) (tail : List Bool) :
    pinVal (w ++ tail) p = pinVal w p := by
  rcases p with ⟨_|a,s⟩
  · rfl
  · have ha := h a rfl
    simp [pinVal,List.getElem?_append,ha]

theorem signed_gate_eq (gs : List SignedGate) (w : List Bool) (ord : ordered w.length gs)
    (k : ℕ) (hk : k < gs.length) :
    fitsPin (w.length+k) gs[k].1 ∧ fitsPin (w.length+k) gs[k].2 ∧
    (signedWires gs w).getD (w.length+k) false =
      (pinVal (signedWires gs w) gs[k].1 && pinVal (signedWires gs w) gs[k].2) := by
  induction gs generalizing w k with
  | nil => simp at hk
  | cons g gs ih =>
    let b := pinVal w g.1 && pinVal w g.2
    have len : (w ++ [b]).length = w.length+1 := by simp
    have next : ordered (w ++ [b]).length gs := len ▸ ord.2.2
    cases k with
    | zero =>
      obtain ⟨tail,ht⟩ := signed_prefix gs (w ++ [b])
      have h : signedWires (g :: gs) w = w ++ (b :: tail) := by
        simpa only [signedWires,b,List.append_assoc,List.singleton_append] using ht
      refine ⟨ord.1,ord.2.1,?_⟩
      rw [h]
      simp only [Nat.add_zero,List.getElem_cons_zero,pin_extends ord.1,pin_extends ord.2.1]
      simp [List.getD_eq_getElem?_getD,b]
    | succ k =>
      have h := ih (w ++ [b]) next k (by simpa using hk)
      simpa only [len,Nat.add_right_comm w.length 1,Nat.add_assoc,List.getElem_cons_succ,signedWires,b] using h

def sparsePin (d : ℕ) (p : Pin) : Lit (Fin d) :=
  (p.1.map (fun a => if h : a < d then .inl ⟨a,h⟩ else .inr (a-d)),p.2)

theorem sparsePin_prior {d k m : ℕ} {p : Pin} (hk : k ≤ m) (h : fitsPin (d+k) p) :
    Prior (Finset.range m) k (sparsePin d p) := by
  rcases p with ⟨_|a,s⟩
  · simp [sparsePin,Prior]
  · have lt := h a rfl
    by_cases ha : a < d
    · simp [sparsePin,Prior,ha]
    · intro j e
      have : a-d = j := by simpa [sparsePin,ha] using e
      exact ⟨Finset.mem_range.mpr (by omega),by omega⟩

theorem sparsePin_value (d : ℕ) (gs : List SignedGate) (x : Fin d → Bool) (p : Pin) :
    let w := signedWires gs (List.ofFn x)
    pinVal w p = lit x (fun k => w.getD (d+k) false) (sparsePin d p) := by
  dsimp only
  rcases p with ⟨_|a,s⟩
  · rfl
  · by_cases h : a < d
    · obtain ⟨tail,ht⟩ := signed_prefix gs (List.ofFn x)
      have hl : a < (List.ofFn x).length := by simpa using h
      simp only [pinVal,Option.elim_some,ht,List.getD_append _ _ _ _ hl,lit,sparsePin,Option.map_some,
        dite_eq_left h,Sum.elim_inl]
      simp [h]
    · simp [pinVal,lit,sparsePin,h,show d+(a-d)=a by omega]

theorem signed_support {d : ℕ} {κ : Type} (gs : List SignedGate) (ord : ordered d gs)
    (out : κ → Pin) (vo : ∀ j, fitsPin (d+gs.length) (out j)) :
    Supports (fun (x : Fin d → Bool) j => pinVal (signedWires gs (List.ofFn x)) (out j)) (Finset.range gs.length) := by
  let v (k : ℕ) (x : Fin d → Bool) := (signedWires gs (List.ofFn x)).getD (d+k) false
  let gate (k : ℕ) : Term (Fin d) :=
    if h : k < gs.length then (false,sparsePin d gs[k].1,sparsePin d gs[k].2) else (false,(none,false),(none,false))
  refine ⟨v,gate,fun j => sparsePin d (out j),?_,?_,?_,?_⟩
  · intro k hk
    have lt := Finset.mem_range.mp hk
    let w := List.replicate d false
    have len : w.length = d := by simp [w]
    have h := signed_gate_eq gs w (len ▸ ord) k lt
    rw [len] at h
    simpa only [gate,dite_eq_left lt,TermOk] using And.intro (sparsePin_prior lt.le h.1) (sparsePin_prior lt.le h.2.1)
  · intro j k h
    exact (sparsePin_prior (Nat.le_refl _) (vo j) k h).1
  · intro k hk x
    have lt := Finset.mem_range.mp hk
    have h := (signed_gate_eq gs (List.ofFn x) (by simpa using ord) k lt).2.2
    simp only [List.length_ofFn] at h
    simpa only [v,gate,dite_eq_left lt,termVal,Bool.false_xor,← sparsePin_value] using h
  · exact fun x j => sparsePin_value d gs x (out j)

abbrev Input (n : ℕ) := Fin n → Bool
abbrev Test (n : ℕ) := Input n → Prop

def hit {n} (s : Finset (Fin n)) (x : Input n) := ∃ a ∈ s, x a = true
def point {n} (a : Fin n) : Input n := fun b => decide (b = a)
def off {n} (s : Finset (Fin n)) : Input n := fun a => decide (a ∉ s)

theorem hit_point {n} (s : Finset (Fin n)) (a : Fin n) : hit s (point a) ↔ a ∈ s := by
  simp [hit, point]

theorem hit_zero {n} (s : Finset (Fin n)) : ¬ hit s (fun _ => false) := by simp [hit]

theorem hit_one {n} {s : Finset (Fin n)} (hs : 2 ≤ s.card) : hit s (fun _ => true) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  exact ⟨a,ha,rfl⟩

theorem miss_self {n} (s : Finset (Fin n)) : ¬ hit s (off s) := by simp [hit,off]

theorem hit_except {n} {s : Finset (Fin n)} (hs : 2 ≤ s.card) (a : Fin n) :
    hit s (off {a}) := by
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hs
  by_cases h : p = a
  · exact ⟨q,hq,by simp [off,← h,Ne.symm hpq]⟩
  · exact ⟨p,hp,by simp [off,h]⟩

theorem hit_other {n} {I : Type} {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (h : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} (ne : i ≠ j) : hit (S i) (off (S j)) := by
  by_contra no
  have sub : S i ⊆ S j := by
    intro a ha
    by_contra na
    exact no ⟨a,ha,by simp [off,na]⟩
  have hi := h i j ne
  rw [Finset.inter_eq_left.mpr sub] at hi
  have := hs i
  omega

def sturdy {n} (P : Test n) : Prop :=
  (∃ x, P x) ∧ (∃ x, ¬ P x) ∧ (¬ P (fun _ => false) ∨ P (fun _ => true)) ∧
  ∀ a, ∃ x, P x ∧ x a = false

theorem sturdy_hit {n} {s : Finset (Fin n)} (hs : 2 ≤ s.card) : sturdy (hit s) :=
  ⟨⟨_,hit_one hs⟩,⟨_,hit_zero s⟩,Or.inl (hit_zero s),
    fun a => ⟨_,hit_except hs a,by simp [off]⟩⟩

def pinTrue {n} (v : Signals (Fin n)) (p : Lit (Fin n)) (x : Input n) : Prop :=
  lit x (fun t => v t x) p = true

theorem gate_source {n} {v : Signals (Fin n)} {p : Lit (Fin n)} {P : Test n}
    (spec : ∀ x, P x ↔ pinTrue v p x) (hp : sturdy P) : ∃ k, p.1 = some (.inr k) := by
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩,orient,away⟩ := hp
  rcases p with ⟨_|(a|k),s⟩
  · exact (hw ((spec w).mpr ((spec u).mp hu))).elim
  · cases s with
    | false =>
      obtain ⟨x,hx,ha⟩ := away a
      have val := (spec x).mp hx
      simp [pinTrue,lit,ha] at val
    | true =>
      rcases orient with hz | ho
      · exact (hz ((spec _).mpr (by simp [pinTrue,lit]))).elim
      · have val := (spec _).mp ho
        simp [pinTrue,lit] at val
  · exact ⟨k,rfl⟩

theorem same_source {n} (v : Signals (Fin n)) {p q : Lit (Fin n)}
    (e : p.1 = q.1) : (∀ x, pinTrue v p x ↔ pinTrue v q x) ∨ (∀ x, pinTrue v p x ↔ ¬ pinTrue v q x) := by
  rcases p with ⟨a,s⟩
  rcases q with ⟨b,t⟩
  change a = b at e
  subst b
  cases s <;> cases t <;> simp [pinTrue,lit]

def conjRole {n} (s : Finset (Fin n)) (P : Test n) : Prop :=
  (∀ x, hit s x → P x) ∧ ¬ P (off s)

def disjRole {n} {I : Type} (S : I → Finset (Fin n)) (D : I → Prop) (i : I)
    (P : Test n) : Prop :=
  (∀ x, P x → hit (S i) x) ∧
  (∀ l, D l → i ≠ l → ∃ x, P x ∧ ¬ hit (S l) x) ∧
  ∀ j, ¬ D j → ∃ x, P x ∧ hit (S j) x

theorem conj_choose {n} {s : Finset (Fin n)} (hs : 2 ≤ s.card)
    {U W : Test n} (eqn : ∀ x, hit s x ↔ U x ∧ W x) :
    ∃ P, (P = U ∨ P = W) ∧ sturdy P ∧ conjRole s P := by
  have usePin (P : Test n) (incl : ∀ x, hit s x → P x) (no : ¬ P (off s)) :
      sturdy P ∧ conjRole s P :=
    ⟨⟨⟨_,incl _ (hit_one hs)⟩,⟨_,no⟩,Or.inr (incl _ (hit_one hs)),
      fun a => ⟨_,incl _ (hit_except hs a),by simp [off]⟩⟩,incl,no⟩
  by_cases h : U (off s)
  · exact ⟨W,Or.inr rfl,usePin W (fun x hx => ((eqn x).mp hx).2)
      (fun hw => miss_self s ((eqn _).mpr ⟨h,hw⟩))⟩
  · exact ⟨U,Or.inl rfl,usePin U (fun x hx => ((eqn x).mp hx).1) h⟩

def twoSingles {n} (P : Test n) := ∃ a b, a ≠ b ∧ P (point a) ∧ P (point b)

theorem cover_three {n} {s : Finset (Fin n)} (hs : 3 ≤ s.card) {U W : Test n}
    (eqn : ∀ x, hit s x ↔ U x ∨ W x) : twoSingles U ∨ twoSingles W := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp hs
  have cover p (hp : p ∈ s) := (eqn (point p)).mp ((hit_point _ _).mpr hp)
  rcases cover a ha with ua | wa <;> rcases cover b hb with ub | wb <;> rcases cover c hc with uc | wc <;>
    first
    | exact Or.inl ⟨a,b,hab,ua,ub⟩
    | exact Or.inl ⟨a,c,hac,ua,uc⟩
    | exact Or.inl ⟨b,c,hbc,ub,uc⟩
    | exact Or.inr ⟨a,b,hab,wa,wb⟩
    | exact Or.inr ⟨a,c,hac,wa,wc⟩
    | exact Or.inr ⟨b,c,hbc,wb,wc⟩

theorem disj_select {n} {I : Type} {S : I → Finset (Fin n)} (D : I → Prop)
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i : I} {F W : Test n} (two : twoSingles F) (eqn : ∀ x, hit (S i) x ↔ F x ∨ W x) :
    ∃ P, (P = F ∨ P = W) ∧ sturdy P ∧ disjRole S D i P := by
  classical
  obtain ⟨a,b,ab,fa,fb⟩ := two
  have fi x (hx : F x) := (eqn x).mpr (Or.inl hx)
  have wi x (hx : W x) := (eqn x).mpr (Or.inr hx)
  have fz : ¬ F (fun _ => false) := fun h => hit_zero _ (fi _ h)
  have wz : ¬ W (fun _ => false) := fun h => hit_zero _ (wi _ h)
  by_cases meet : ∀ j, ¬ D j → ∃ x, F x ∧ hit (S j) x
  · refine ⟨F,Or.inl rfl,⟨⟨_,fa⟩,⟨_,fz⟩,Or.inl fz,?_⟩,fi,?_,meet⟩
    · intro c
      by_cases ca : c = a
      · exact ⟨_,fb,by simp [point,ca,ab]⟩
      · exact ⟨_,fa,by simp [point,ca]⟩
    · intro l _ ne
      by_cases ha : a ∈ S l
      · have hb : b ∉ S l := by
          intro hb
          have bound := pair i l ne
          have gt := Finset.one_lt_card.mpr ⟨a,Finset.mem_inter.mpr
            ⟨(hit_point _ _).mp (fi _ fa),ha⟩,b,Finset.mem_inter.mpr
            ⟨(hit_point _ _).mp (fi _ fb),hb⟩,ab⟩
          omega
        exact ⟨_,fb,fun h => hb ((hit_point _ _).mp h)⟩
      · exact ⟨_,fa,fun h => ha ((hit_point _ _).mp h)⟩
  · push Not at meet
    obtain ⟨j,hj,never⟩ := meet
    have both x (hi : hit (S i) x) (hh : hit (S j) x) : W x := by
      rcases (eqn x).mp hi with hf | hw
      · exact (never x hf hh).elim
      · exact hw
    have top := both _ (hit_one (hs i)) (hit_one (hs j))
    refine ⟨W,Or.inr rfl,⟨⟨_,top⟩,⟨_,wz⟩,Or.inl wz,?_⟩,wi,?_,?_⟩
    · exact fun c => ⟨_,both _ (hit_except (hs i) c) (hit_except (hs j) c),by simp [off]⟩
    · intro l hl ne
      have jl : j ≠ l := fun e => hj (e ▸ hl)
      exact ⟨_,both _ (hit_other hs pair ne) (hit_other hs pair jl),miss_self _⟩
    · exact fun l _ => ⟨_,top,hit_one (hs l)⟩

theorem disj_choose {n} {I : Type} {S : I → Finset (Fin n)} (D : I → Prop)
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i : I} (big : 3 ≤ (S i).card) {U W : Test n} (eqn : ∀ x, hit (S i) x ↔ U x ∨ W x) :
    ∃ P, (P = U ∨ P = W) ∧ sturdy P ∧ disjRole S D i P := by
  rcases cover_three big eqn with hu | hw
  · exact disj_select D hs pair hu eqn
  · obtain ⟨P,h,hp,hr⟩ := disj_select D hs pair hw (fun x => (eqn x).trans or_comm)
    exact ⟨P,h.symm,hp,hr⟩

def related {n} (P Q : Test n) : Prop :=
  (∀ x, P x ↔ Q x) ∨ (∀ x, P x ↔ ¬ Q x)

theorem related_swap {n} {P Q : Test n} (h : related P Q) : related Q P := by
  rcases h with e | e
  · exact Or.inl (fun x => (e x).symm)
  · exact Or.inr (fun x => by specialize e x; tauto)

theorem related_transfer {n} {P Q R T : Test n} (hp : ∀ x, P x ↔ R x)
    (hq : ∀ x, Q x ↔ T x) (h : related R T) : related P Q := by
  rcases h with e | e
  · exact Or.inl (fun x => (hp x).trans ((e x).trans (hq x).symm))
  · exact Or.inr (fun x => (hp x).trans ((e x).trans (not_congr (hq x).symm)))

theorem output_unique {n} {I : Type} {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} (h : related (hit (S i)) (hit (S j))) : i = j := by
  by_contra ne
  rcases h with e | e
  · exact miss_self _ ((e _).mp (hit_other hs pair ne))
  · exact (e _).mp (hit_one (hs i)) (hit_one (hs j))

def role {n} {I : Type} (S : I → Finset (Fin n)) (D : I → Prop) (i : I) (P : Test n) : Prop :=
  (D i ∧ disjRole S D i P) ∨ (¬ D i ∧ conjRole (S i) P)

theorem role_output {n} {I : Type} {S : I → Finset (Fin n)} {D : I → Prop}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} {P : Test n} (r : role S D i P) (h : related P (hit (S j))) : i = j := by
  by_contra ne
  rcases r with ⟨_,d⟩ | ⟨_,a⟩ <;> rcases h with e | e
  · exact miss_self _ (d.1 _ ((e _).mpr (hit_other hs pair (Ne.symm ne))))
  · exact hit_zero _ (d.1 _ ((e _).mpr (hit_zero _)))
  · exact miss_self _ ((e _).mp (a.1 _ (hit_other hs pair ne)))
  · exact (e _).mp (a.1 _ (hit_one (hs i))) (hit_one (hs j))

theorem mixed_unique {n} {I : Type} {S : I → Finset (Fin n)} {D : I → Prop}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} {P Q : Test n} (ne : i ≠ j) (nj : ¬ D j)
    (p : disjRole S D i P) (q : conjRole (S j) Q) (h : related P Q) : False := by
  rcases h with e | e
  · exact miss_self _ (p.1 _ ((e _).mpr (q.1 _ (hit_other hs pair (Ne.symm ne)))))
  · obtain ⟨x,hp,hj⟩ := p.2.2 j nj
    exact (e x).mp hp (q.1 x hj)

theorem role_unique {n} {I : Type} {S : I → Finset (Fin n)} {D : I → Prop}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} {P Q : Test n} (p : role S D i P) (q : role S D j Q)
    (h : related P Q) : i = j := by
  by_contra ne
  rcases p with ⟨di,p⟩ | ⟨ni,p⟩ <;> rcases q with ⟨dj,q⟩ | ⟨nj,q⟩
  · rcases h with e | e
    · obtain ⟨x,hx,no⟩ := p.2.1 j dj ne
      exact no (q.1 x ((e x).mp hx))
    · have nq : ¬ Q (fun _ => false) := fun hq => hit_zero _ (q.1 _ hq)
      exact hit_zero _ (p.1 _ ((e _).mpr nq))
  · exact mixed_unique hs pair ne nj p q h
  · exact mixed_unique hs pair (Ne.symm ne) ni q p (related_swap h)
  · rcases h with e | e
    · exact p.2 ((e _).mpr (q.1 _ (hit_other hs pair (Ne.symm ne))))
    · exact (e _).mp (p.1 _ (hit_one (hs i))) (q.1 _ (hit_one (hs j)))

def disjunction {n} (p : Lit (Fin n)) (t : Term (Fin n)) := Bool.xor p.2 t.1

theorem oriented_gate {n} {v : Signals (Fin n)} {p : Lit (Fin n)} {t : Term (Fin n)}
    {k : ℕ} (src : p.1 = some (.inr k)) (node : ∀ x, v k x = termVal x (fun j => v j x) t)
    (x : Input n) :
    let d := disjunction p t
    let U := pinTrue v (negBy d t.2.1) x
    let W := pinTrue v (negBy d t.2.2) x
    pinTrue v p x ↔ if d then U ∨ W else U ∧ W := by
  rcases p with ⟨r,s⟩
  change r = _ at src
  subst r
  rcases t with ⟨b,u,w⟩
  cases s <;> cases b <;> simp [pinTrue,disjunction,lit,negBy,node,termVal,Bool.not_and]

theorem parent_source {n} {I : Type} {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (o : I → Lit (Fin n))
    (idx : I → ℕ) (src : ∀ i, (o i).1 = some (.inr (idx i)))
    (valid : ∀ i, idx i ∈ K) (ok : ∀ k ∈ K, TermOk K k (g k))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (i : I) (large : 3 ≤ (S i).card) :
    ∃ k ∈ K, k < idx i ∧ ∃ p : Lit (Fin n), p.1 = some (.inr k) ∧
      role S (fun l => disjunction (o l) (g (idx l)) = true) i (pinTrue v p) := by
  let D (l : I) := disjunction (o l) (g (idx l)) = true
  let t := g (idx i)
  let d := disjunction (o i) t
  let u := negBy d t.2.1
  let w := negBy d t.2.2
  have form (x) : hit (S i) x ↔ if d then pinTrue v u x ∨ pinTrue v w x else pinTrue v u x ∧ pinTrue v w x :=
    (spec i x).trans (oriented_gate (src i) (node _ (valid i)) x)
  have choosePin : ∃ P, (P = pinTrue v u ∨ P = pinTrue v w) ∧ sturdy P ∧ role S D i P := by
    cases hd : d with
    | false =>
      obtain ⟨P,hp,st,r⟩ := conj_choose (hs i) (fun x => by simpa [hd] using form x)
      exact ⟨P,hp,st,Or.inr ⟨by change ¬ d = true; simp [hd],r⟩⟩
    | true =>
      obtain ⟨P,hp,st,r⟩ := disj_choose D hs pair large (fun x => by simpa [hd] using form x)
      exact ⟨P,hp,st,Or.inl ⟨hd,r⟩⟩
  obtain ⟨P,hp,st,r⟩ := choosePin
  have finish (p : Lit (Fin n)) (h : P = pinTrue v p) (prior : Prior K (idx i) p) :
      ∃ k ∈ K, k < idx i ∧ ∃ q : Lit (Fin n), q.1 = some (.inr k) ∧ role S D i (pinTrue v q) := by
    subst P
    obtain ⟨k,hk⟩ := gate_source (fun _ => Iff.rfl) st
    exact ⟨k,(prior k hk).1,(prior k hk).2,p,hk,r⟩
  rcases hp with h | h
  · exact finish u h (ok _ (valid i)).1
  · exact finish w h (ok _ (valid i)).2

theorem count_sources {n} {I : Type} [Fintype I] {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (o : I → Lit (Fin n))
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x) :
    Fintype.card I + Fintype.card {i : I // 3 ≤ (S i).card} ≤ K.card := by
  classical
  choose idx src using fun i => gate_source (spec i) (sturdy_hit (hs i))
  have valid i := ends i (idx i) (src i)
  let B := {i : I // 3 ≤ (S i).card}
  choose dest dv earlier p ps roles using fun b : B =>
    parent_source hs pair K v g o idx src valid ok node spec b.val b.property
  have oi : Function.Injective idx := by
    intro i j e
    apply output_unique hs pair
    exact related_transfer (spec i) (spec j) (same_source v (by rw [src i,src j,e]))
  have pi : Function.Injective dest := by
    intro b c e
    apply Subtype.ext
    apply role_unique hs pair (roles b) (roles c)
    exact same_source v (by rw [ps b,ps c,e])
  have distinct (b : B) (i : I) : dest b ≠ idx i := by
    intro e
    have rel := same_source v (show (p b).1 = (o i).1 by rw [ps b,src i,e])
    have same : b.val = i := role_output hs pair (roles b)
      (related_transfer (fun _ => Iff.rfl) (spec i) rel)
    have lt := earlier b
    rw [same,e] at lt
    exact (Nat.lt_irrefl _ lt)
  let charge : I ⊕ B → ↥K := Sum.elim (fun i => ⟨idx i,valid i⟩) (fun b => ⟨dest b,dv b⟩)
  have inj : Function.Injective charge := by
    intro a b e
    have val := congrArg Subtype.val e
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (oi val)
      | inr c => exact (distinct c i val.symm).elim
    | inr c =>
      cases b with
      | inl i => exact (distinct c i val).elim
      | inr d => exact congrArg Sum.inr (pi val)
  simpa [B] using Fintype.card_le_of_injective charge inj

theorem tier_count {n m} (S : Fin m → Finset (Fin n)) :
    let I := {i : Fin m // 2 ≤ (S i).card}
    (∑ i, min 2 ((S i).card - 1)) =
      Fintype.card I + Fintype.card {a : I // 3 ≤ (S a.val).card} := by
  classical
  let A := Finset.univ.filter (fun i : Fin m => 2 ≤ (S i).card)
  let B := Finset.univ.filter (fun i : Fin m => 3 ≤ (S i).card)
  let I := {i : Fin m // 2 ≤ (S i).card}
  let J := {a : I // 3 ≤ (S a.val).card}
  have ca : Fintype.card I = A.card := by simp [I,A,Fintype.card_subtype]
  let e : J ≃ ↥B := {
    toFun := fun b => ⟨b.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.property⟩⟩
    invFun := fun b => ⟨⟨b.val,by have := (Finset.mem_filter.mp b.property).2; omega⟩,
      (Finset.mem_filter.mp b.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have cb : Fintype.card J = B.card := (Fintype.card_congr e).trans (Fintype.card_coe B)
  change _ = Fintype.card I + Fintype.card J
  rw [ca,cb]
  change _ = (Finset.univ.filter _).card + (Finset.univ.filter _).card
  simp only [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem lower {n m} (S : Fin m → Finset (Fin n))
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (gates : List Gate) (out : Fin m → ℕ)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (spec : ∀ w (x : Fin n → Bool), Circuit.eval ⟨gates,out w⟩ (List.ofFn x) =
      decide (∃ a ∈ S w, x a = true)) :
    (∑ w, min 2 ((S w).card - 1)) + PEqualNP.NotBracket.notCount ⟨gates,0⟩ ≤ gates.length := by
  classical
  let C : Circuit := ⟨gates,0⟩
  have fan : FanInTwo C := by
    intro g mem
    obtain ⟨ho,len⟩ := hg g mem
    refine ⟨?_,len⟩
    rcases ho with h | h | h <;> rw [h] <;> simp
  obtain ⟨gs,pins,ord,sz,bounds,valeq⟩ := signed_bridge n C fan
  let I := {i : Fin m // 2 ≤ (S i).card}
  obtain ⟨v,g,o,ok,ends,node,output⟩ := signed_support gs ord
    (fun i : I => pins (out i.val)) (fun i => bounds (out i.val))
  have good (i : I) (x : Input n) : hit (S i.val) x ↔ pinTrue v (o i) x := by
    unfold pinTrue
    rw [← output]
    change _ ↔ pinVal (signedWires gs (List.ofFn x)) (pins (out i.val)) = true
    rw [valeq]
    change _ ↔ Circuit.eval ⟨gates,out i.val⟩ (List.ofFn x) = true
    simp [spec,hit]
  have bound := count_sources (S := fun i : I => S i.val) (fun i => i.property)
    (fun i j ne => pair i.val j.val (fun eqn => ne (Subtype.ext eqn)))
    (Finset.range gs.length) v g o ok ends node good
  rw [← tier_count S,Finset.card_range] at bound
  change gs.length + PEqualNP.NotBracket.notCount ⟨gates,0⟩ = gates.length at sz
  omega

end PEqualNP.Outside.L_meta_139298_aux.L_meta_tmptriple_aux


namespace PEqualNP.Outside.L_meta_139298_aux

theorem L_meta_tmptriple : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, min 2 ((S w).card - 1)) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  intro n m S pair gates out hg spec
  exact PEqualNP.Outside.L_meta_139298_aux.L_meta_tmptriple_aux.lower S pair gates out hg spec

end PEqualNP.Outside.L_meta_139298_aux

namespace PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpadjoin_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmptriple_aux
open scoped BigOperators

abbrev GatePin (n : ℕ) := Lit (Fin n)

def value {n} (v : Signals (Fin n)) (q : GatePin n) (x : Input n) :=
  lit x (fun k => v k x) q

def gpin {n : ℕ} (k : ℕ) : GatePin n := (some (.inr k), false)

def cpin {n : ℕ} (b : Bool) : GatePin n := (none, b)

theorem val_neg {n} (v : Signals (Fin n)) (q : GatePin n) (b : Bool) (x : Input n) :
    value v (negBy b q) x = Bool.xor b (value v q x) := by
  simp [value,lit,negBy]

theorem val_gate {n} (v : Signals (Fin n)) (k : ℕ) (x : Input n) :
    value v (gpin k) x = v k x := by simp [value,gpin,lit]

theorem val_const {n} (v : Signals (Fin n)) (b : Bool) (x : Input n) :
    value v (cpin b) x = b := by simp [value,cpin,lit]

def replacePin {n} (f : ℕ → GatePin n) (q : GatePin n) : GatePin n :=
  match q.1 with
  | some (.inr j) => negBy q.2 (f j)
  | _ => q

theorem replace_spec {n} {v : Signals (Fin n)} {f : ℕ → GatePin n} (q : GatePin n)
    (h : ∀ j, q.1 = some (.inr j) → ∀ x, value v (f j) x = v j x) :
    ∀ x, value v (replacePin f q) x = value v q x := by
  rcases q with ⟨_|(a|j),s⟩
  · exact fun _ => rfl
  · exact fun _ => rfl
  · intro x
    change value v (negBy s (f j)) x = Bool.xor s (v j x)
    rw [val_neg,h j rfl]

theorem replace_prior {n} {J : Finset ℕ} {d : ℕ} {f : ℕ → GatePin n} (q : GatePin n)
    (h : ∀ j, q.1 = some (.inr j) → Prior J d (f j)) :
    Prior J d (replacePin f q) := by
  rcases q with ⟨_|(a|j),s⟩
  · simp [Prior,replacePin]
  · simp [Prior,replacePin]
  · exact h j rfl

def Realizes {n m} (S : Fin m → Finset (Fin n)) (K : Finset ℕ) (v : Signals (Fin n)) :=
  ∃ (g : ℕ → Term (Fin n)) (o : Fin m → GatePin n),
    (∀ k ∈ K, TermOk K k (g k)) ∧ (∀ i, Inside K (o i)) ∧
    (∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k)) ∧
    ∀ i x, hit (S i) x ↔ pinTrue v (o i) x

theorem thin {n m} {S : Fin m → Finset (Fin n)} {K J : Finset ℕ} {v : Signals (Fin n)}
    (net : Realizes S K v) (sub : J ⊆ K)
    (skip : ∀ k ∈ K, k ∉ J → ∃ q : GatePin n, Prior K k q ∧ ∀ x, v k x = value v q x) :
    Realizes S J v ∧ ∀ k ∈ K, ∃ q : GatePin n, Inside J q ∧ ∀ x, value v q x = v k x := by
  classical
  have reps (k : ℕ) (mem : k ∈ K) :
      ∃ q : GatePin n, Prior J (k+1) q ∧ ∀ x, value v q x = v k x := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases keep : k ∈ J
      · exact ⟨gpin k,by simpa [Prior,gpin] using keep,val_gate v k⟩
      obtain ⟨q,pq,eq⟩ := skip k mem keep
      rcases q with ⟨_|(a|j),s⟩
      · exact ⟨_,by simp [Prior],fun x => (eq x).symm⟩
      · exact ⟨_,by simp [Prior],fun x => (eq x).symm⟩
      · obtain ⟨mj,lt⟩ := pq j rfl
        obtain ⟨r,pr,er⟩ := ih j lt mj
        refine ⟨negBy s r,fun l hl => ⟨(pr l hl).1,by have := (pr l hl).2; omega⟩,?_⟩
        intro x
        rw [val_neg,er,eq]
        rfl
  choose r pr er using reps
  let f (j : ℕ) := if h : j ∈ K then r j h else cpin false
  have pv {j} (h : j ∈ K) : Prior J (j+1) (f j) := by simpa [f,h] using pr j h
  have ev {j} (h : j ∈ K) (x) : value v (f j) x = v j x := by simpa [f,h] using er j h x
  obtain ⟨g,o,ok,ends,node,spec⟩ := net
  let rp := replacePin f
  have evalq (q : GatePin n) (inq : Inside K q) := replace_spec (f := f) q (fun j hj => ev (inq j hj))
  have priorq {k} (q : GatePin n) (pq : Prior K k q) : Prior J k (rp q) := by
    apply replace_prior
    intro j hj l hl
    obtain ⟨mj,lt⟩ := pq j hj
    obtain ⟨ml,le⟩ := pv mj l hl
    exact ⟨ml,by omega⟩
  refine ⟨⟨fun k => ((g k).1,rp (g k).2.1,rp (g k).2.2),fun i => rp (o i),?_,?_,?_,?_⟩,?_⟩
  · intro k hk
    exact ⟨priorq _ (ok k (sub hk)).1,priorq _ (ok k (sub hk)).2⟩
  · intro i j hj
    rcases ho : o i with ⟨_|(a|l),s⟩
    · simp [rp,replacePin,ho] at hj
    · simp [rp,replacePin,ho] at hj
    · exact (pv (ends i l (by simp [ho])) j (by simpa [rp,replacePin,ho,negBy] using hj)).1
  · intro k hk x
    obtain ⟨l,r'⟩ := ok k (sub hk)
    rw [node k (sub hk)]
    change _ = Bool.xor _ (value v (rp _) x && value v (rp _) x)
    rw [evalq _ (fun j hj => (l j hj).1),evalq _ (fun j hj => (r' j hj).1)]
    rfl
  · intro i x
    exact (spec i x).trans (by change _ ↔ value v (rp _) x = true; rw [evalq _ (ends i)]; rfl)
  · exact fun k hk => ⟨f k,fun j hj => (pv hk j hj).1,ev hk⟩

def price {n m} (S : Fin m → Finset (Fin n)) := ∑ w, ((S w).card - 1)

def tier {n m} (S : Fin m → Finset (Fin n)) := ∑ w, min 2 ((S w).card - 1)

theorem net_lower {n m} {S : Fin m → Finset (Fin n)} {K v} (net : Realizes S K v)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) : tier S ≤ K.card := by
  let I := {i : Fin m // 2 ≤ (S i).card}
  obtain ⟨g,o,ok,ends,node,spec⟩ := net
  have h := count_sources (S := fun i : I => S i.val) (fun i => i.property)
    (fun i j ne => pair i.val j.val (fun eqn => ne (Subtype.ext eqn)))
    K v g (fun i => o i.val) ok (fun i => ends i.val) node (fun i => spec i.val)
  rwa [← tier_count S] at h

def setBit {n} (p : Fin n) (b : Bool) (x : Input n) : Input n :=
  fun a => if a = p then b else x a

def fixPin {n} (p : Fin n) (q : GatePin n) : GatePin n :=
  if q.1 = some (.inl p) then cpin q.2 else q

theorem fix_val {n} (p : Fin n) (v : Signals (Fin n)) (q : GatePin n) (x : Input n) :
    value (fun k y => v k (setBit p false y)) (fixPin p q) x = value v q (setBit p false x) := by
  rcases q with ⟨_|(a|k),s⟩
  · simp [fixPin,value,lit]
  · by_cases e : a = p <;> simp [fixPin,value,lit,setBit,e,cpin]
  · simp [fixPin,value,lit]

def reader {n} (p : Fin n) (t : Term (Fin n)) :=
  t.2.1.1 = some (.inl p) ∨ t.2.2.1 = some (.inl p)

theorem fix_src {n} {p : Fin n} {q : GatePin n} {k : ℕ}
    (h : (fixPin p q).1 = some (.inr k)) : q.1 = some (.inr k) := by
  unfold fixPin at h
  split at h
  · contradiction
  · exact h

theorem fix_hit {n} (s : Finset (Fin n)) (p : Fin n) (x : Input n) :
    hit (s.erase p) x ↔ hit s (setBit p false x) := by
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
    exact ⟨a,mem,by simp [setBit,ne,e]⟩
  · rintro ⟨a,ha,e⟩
    by_cases ne : a = p
    · simp [setBit,ne] at e
    · exact ⟨a,Finset.mem_erase.mpr ⟨ne,ha⟩,by simpa [setBit,ne] using e⟩

theorem fold_const {n} {v : Signals (Fin n)} {K : Finset ℕ} {k : ℕ} {l r : GatePin n}
    (s : Bool) (pl : Prior K k l) (pr : Prior K k r) (c : l.1 = none ∨ r.1 = none) :
    ∃ q : GatePin n, Prior K k q ∧ ∀ x, termVal x (fun j => v j x) (s,l,r) = value v q x := by
  have leftc (a b : GatePin n) (pb : Prior K k b) (h : a.1 = none) :
      ∃ q : GatePin n, Prior K k q ∧ ∀ x,
        Bool.xor s (value v a x && value v b x) = value v q x := by
    rcases a with ⟨_,t⟩
    cases h
    cases t with
    | false => exact ⟨cpin s,by simp [Prior,cpin],fun x => by simp [value,lit,cpin]⟩
    | true => exact ⟨negBy s b,pb,fun x => by rw [val_neg]; simp [value,lit]⟩
  rcases c with h | h
  · exact leftc l r pr h
  · obtain ⟨q,pq,eq⟩ := leftc r l pl h
    exact ⟨q,pq,fun x => by simpa only [termVal,value,Bool.and_comm] using eq x⟩

section

open scoped Classical

theorem restrict_net {n m} {S : Fin m → Finset (Fin n)} {K : Finset ℕ} {v : Signals (Fin n)}
    (g : ℕ → Term (Fin n)) (o : Fin m → GatePin n)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x) (p : Fin n) :
    let J := K.filter (fun k => ¬ reader p (g k))
    let v' := fun k x => v k (setBit p false x)
    Realizes (fun i => (S i).erase p) J v' ∧
      ∀ k ∈ K, ∃ q : GatePin n, Inside J q ∧ ∀ x, value v' q x = v' k x := by
  intro J v'
  let g' (k : ℕ) : Term (Fin n) := ((g k).1,fixPin p (g k).2.1,fixPin p (g k).2.2)
  have ok' (k) (hk : k ∈ K) : TermOk K k (g' k) :=
    ⟨fun j hj => (ok k hk).1 j (fix_src hj),fun j hj => (ok k hk).2 j (fix_src hj)⟩
  have nd (k) (hk : k ∈ K) (x) : v' k x = termVal x (fun j => v' j x) (g' k) := by
    rw [show v' k x = _ from node k hk (setBit p false x)]
    change _ = Bool.xor _ (value (fun j y => v j (setBit p false y)) (fixPin p _) x &&
      value (fun j y => v j (setBit p false y)) (fixPin p _) x)
    rw [fix_val,fix_val]
    rfl
  apply thin (K := K) (J := J) (v := v')
  · refine ⟨g',fun i => fixPin p (o i),ok',fun i j hj => ends i j (fix_src hj),nd,?_⟩
    intro i x
    apply (fix_hit _ _ _).trans
    apply (spec i _).trans
    change _ ↔ value (fun j y => v j (setBit p false y)) (fixPin p _) x = true
    rw [fix_val]
    rfl
  · exact Finset.filter_subset _ _
  · intro k hk no
    have rd : reader p (g k) := by simpa [J,hk] using no
    have c : (g' k).2.1.1 = none ∨ (g' k).2.2.1 = none := by
      rcases rd with h | h
      · exact Or.inl (by simp [g',fixPin,h,cpin])
      · exact Or.inr (by simp [g',fixPin,h,cpin])
    obtain ⟨q,hq,e⟩ := fold_const (v := v') (g' k).1 (ok' k hk).1 (ok' k hk).2 c
    exact ⟨q,hq,fun x => (nd k hk x).trans (e x)⟩

def liveRows {n m} (S : Fin m → Finset (Fin n)) (p : Fin n) :=
  Finset.univ.filter (fun w => p ∈ S w ∧ 2 ≤ (S w).card)

theorem price_erase {n m} (S : Fin m → Finset (Fin n)) (p : Fin n) :
    price (fun w => (S w).erase p) + (liveRows S p).card = price S := by
  unfold price liveRows
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : p ∈ S w
  · rw [Finset.card_erase_of_mem h]
    simp only [h,true_and]
    split <;> omega
  · simp [h]

end

def pattern {n} (s : Finset (Fin n)) (P : Test n) :=
  ((∀ x, P x → hit s x) ∧ twoSingles P) ∨
  (¬ P (off s) ∧ ∀ a ∈ s, P (setBit a true (off s)))

theorem bit_hit {n} {s : Finset (Fin n)} {a : Fin n} (ha : a ∈ s) (x : Input n) :
    hit s (setBit a true x) := ⟨a,ha,by simp [setBit]⟩

theorem hit_more {n} {s : Finset (Fin n)} {x : Input n} (h : hit s x) (a : Fin n) :
    hit s (setBit a true x) := by
  obtain ⟨b,hb,e⟩ := h
  exact ⟨b,hb,by simp [setBit,e]⟩

theorem pick_disj {n} {I : Type} {S : I → Finset (Fin n)} (D : I → Prop)
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i : I} (di : D i) {F W : Test n} (two : twoSingles F) (eqn : ∀ x, hit (S i) x ↔ F x ∨ W x) :
    ∃ P, (P = F ∨ P = W) ∧ sturdy P ∧ disjRole S D i P ∧ pattern (S i) P := by
  classical
  obtain ⟨a,b,ab,fa,fb⟩ := two
  have fi x (hx : F x) := (eqn x).mpr (Or.inl hx)
  have wi x (hx : W x) := (eqn x).mpr (Or.inr hx)
  have fz : ¬ F (fun _ => false) := fun h => hit_zero _ (fi _ h)
  have wz : ¬ W (fun _ => false) := fun h => hit_zero _ (wi _ h)
  by_cases meet : ∀ j, ¬ D j → ∃ x, F x ∧ hit (S j) x
  · refine ⟨F,Or.inl rfl,⟨⟨_,fa⟩,⟨_,fz⟩,Or.inl fz,?_⟩,⟨fi,?_,meet⟩,Or.inl ⟨fi,a,b,ab,fa,fb⟩⟩
    · intro c
      by_cases ca : c = a
      · exact ⟨_,fb,by simp [point,ca,ab]⟩
      · exact ⟨_,fa,by simp [point,ca]⟩
    · intro l _ ne
      by_cases ha : a ∈ S l
      · have hb : b ∉ S l := by
          intro hb
          have bound := pair i l ne
          have gt := Finset.one_lt_card.mpr ⟨a,Finset.mem_inter.mpr
            ⟨(hit_point _ _).mp (fi _ fa),ha⟩,b,Finset.mem_inter.mpr
            ⟨(hit_point _ _).mp (fi _ fb),hb⟩,ab⟩
          omega
        exact ⟨_,fb,fun h => hb ((hit_point _ _).mp h)⟩
      · exact ⟨_,fa,fun h => ha ((hit_point _ _).mp h)⟩
  · push Not at meet
    obtain ⟨j,hj,never⟩ := meet
    have both x (hi : hit (S i) x) (hh : hit (S j) x) : W x := by
      rcases (eqn x).mp hi with hf | hw
      · exact (never x hf hh).elim
      · exact hw
    have top := both _ (hit_one (hs i)) (hit_one (hs j))
    refine ⟨W,Or.inr rfl,⟨⟨_,top⟩,⟨_,wz⟩,Or.inl wz,?_⟩,⟨wi,?_,?_⟩,Or.inr ⟨fun hw => miss_self _ (wi _ hw),?_⟩⟩
    · exact fun c => ⟨_,both _ (hit_except (hs i) c) (hit_except (hs j) c),by simp [off]⟩
    · intro l hl ne
      have jl : j ≠ l := fun e => hj (e ▸ hl)
      exact ⟨_,both _ (hit_other hs pair ne) (hit_other hs pair jl),miss_self _⟩
    · exact fun l _ => ⟨_,top,hit_one (hs l)⟩
    · intro a ha
      have ne : j ≠ i := fun e => hj (e ▸ di)
      exact both _ (bit_hit ha _) (hit_more (hit_other hs pair ne) a)

theorem pick_large {n} {I : Type} {S : I → Finset (Fin n)} (D : I → Prop)
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i : I} (di : D i) (big : 3 ≤ (S i).card) {U W : Test n} (eqn : ∀ x, hit (S i) x ↔ U x ∨ W x) :
    ∃ P, (P = U ∨ P = W) ∧ sturdy P ∧ disjRole S D i P ∧ pattern (S i) P := by
  rcases cover_three big eqn with hu | hw
  · exact pick_disj D hs pair di hu eqn
  · obtain ⟨P,h,hp,hr⟩ := pick_disj D hs pair di hw (fun x => (eqn x).trans or_comm)
    exact ⟨P,h.symm,hp,hr⟩

theorem pick_parent {n} {I : Type} {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (o : I → Lit (Fin n))
    (idx : I → ℕ) (src : ∀ i, (o i).1 = some (.inr (idx i)))
    (valid : ∀ i, idx i ∈ K) (ok : ∀ k ∈ K, TermOk K k (g k))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (i : I) (large : 3 ≤ (S i).card) :
    ∃ k ∈ K, k < idx i ∧ ∃ p : Lit (Fin n), p.1 = some (.inr k) ∧
      role S (fun l => disjunction (o l) (g (idx l)) = true) i (pinTrue v p) ∧ pattern (S i) (pinTrue v p) := by
  let D (l : I) := disjunction (o l) (g (idx l)) = true
  let t := g (idx i)
  let d := disjunction (o i) t
  let u := negBy d t.2.1
  let w := negBy d t.2.2
  have form (x) : hit (S i) x ↔ if d then pinTrue v u x ∨ pinTrue v w x else pinTrue v u x ∧ pinTrue v w x :=
    (spec i x).trans (oriented_gate (src i) (node _ (valid i)) x)
  have choosePin : ∃ P, (P = pinTrue v u ∨ P = pinTrue v w) ∧ sturdy P ∧ role S D i P ∧ pattern (S i) P := by
    cases hd : d with
    | false =>
      obtain ⟨P,hp,st,r⟩ := conj_choose (hs i) (fun x => by simpa [hd] using form x)
      exact ⟨P,hp,st,Or.inr ⟨by change ¬ d = true; simp [hd],r⟩,Or.inr ⟨r.2,fun _ ha => r.1 _ (bit_hit ha _)⟩⟩
    | true =>
      obtain ⟨P,hp,st,r,pat⟩ := pick_large D hs pair hd large (fun x => by simpa [hd] using form x)
      exact ⟨P,hp,st,Or.inl ⟨hd,r⟩,pat⟩
  obtain ⟨P,hp,st,r,pat⟩ := choosePin
  have finish (p : Lit (Fin n)) (h : P = pinTrue v p) (prior : Prior K (idx i) p) :
      ∃ k ∈ K, k < idx i ∧ ∃ q : Lit (Fin n), q.1 = some (.inr k) ∧ role S D i (pinTrue v q) ∧ pattern (S i) (pinTrue v q) := by
    subst P
    obtain ⟨k,hk⟩ := gate_source (fun _ => Iff.rfl) st
    exact ⟨k,(prior k hk).1,(prior k hk).2,p,hk,r,pat⟩
  rcases hp with h | h
  · exact finish u h (ok _ (valid i)).1
  · exact finish w h (ok _ (valid i)).2

theorem rel_trans {n} {P Q R : Test n} (a : related P Q) (b : related Q R) : related P R := by
  rcases a with a | a <;> rcases b with b | b
  · exact Or.inl (fun x => (a x).trans (b x))
  · exact Or.inr (fun x => (a x).trans (b x))
  · exact Or.inr (fun x => (a x).trans (not_congr (b x)))
  · exact Or.inl (fun x => by have := a x; have := b x; tauto)

theorem identify {n} {I : Type} {S : I → Finset (Fin n)}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) {i j : I} {T : Finset (Fin n)}
    (large : 2 ≤ T.card) (a : T ⊆ S i) (b : T ⊆ S j) : i = j := by
  by_contra ne
  have le := Finset.card_le_card (Finset.subset_inter a b)
  have := pair i j ne
  omega

theorem owner {n} {I : Type} {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} {P : Test n} {T : Finset (Fin n)} (big : 2 ≤ T.card) (sub : T ⊆ S i)
    (dir : (∀ x, P x → hit (S j) x) ∨ (∀ x, hit (S j) x → P x))
    (rel : related P (hit T)) : i = j := by
  rcases dir with h | h <;> rcases rel with r | r
  · apply identify pair big sub
    intro a ha
    exact (hit_point _ _).mp (h _ ((r _).mpr ((hit_point _ _).mpr ha)))
  · exact (hit_zero _ (h _ ((r _).mpr (hit_zero _)))).elim
  · apply identify pair (hs j) _ (Finset.Subset.refl _)
    intro a ha
    exact sub ((hit_point _ _).mp ((r _).mp (h _ ((hit_point _ _).mpr ha))))
  · exact ((r _).mp (h _ (hit_one (hs j))) (hit_one big)).elim

def separated {n} (v : Signals (Fin n)) (K : Finset ℕ) (k : ℕ) (s : Finset (Fin n)) :=
  ∀ j ∈ K, j < k → ∀ (q : GatePin n), q.1 = some (.inr j) →
    ∀ T : Finset (Fin n), 2 ≤ T.card → T ⊆ s → ¬ related (pinTrue v q) (hit T)

theorem all_charged {n} {I : Type} [Fintype I] {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (o : I → Lit (Fin n))
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (tight : Fintype.card I + Fintype.card {i : I // 3 ≤ (S i).card} = K.card)
    (k : ℕ) (hk : k ∈ K) :
    (∃ i, (o i).1 = some (.inr k)) ∨
    ∃ (i : I) (q : GatePin n), q.1 = some (.inr k) ∧ 3 ≤ (S i).card ∧
      pattern (S i) (pinTrue v q) ∧ separated v K k (S i) := by
  classical
  choose idx src using fun i => gate_source (spec i) (sturdy_hit (hs i))
  have valid i := ends i (idx i) (src i)
  let B := {i : I // 3 ≤ (S i).card}
  choose dest dv earlier p ps roles pats using fun b : B =>
    pick_parent hs pair K v g o idx src valid ok node spec b.val b.property
  have oi : Function.Injective idx := by
    intro i j e
    apply output_unique hs pair
    exact related_transfer (spec i) (spec j) (same_source v (by rw [src i,src j,e]))
  have pi : Function.Injective dest := by
    intro b c e
    apply Subtype.ext
    apply role_unique hs pair (roles b) (roles c)
    exact same_source v (by rw [ps b,ps c,e])
  have distinct (b : B) (i : I) : dest b ≠ idx i := by
    intro e
    have rel := same_source v (show (p b).1 = (o i).1 by rw [ps b,src i,e])
    have same : b.val = i := role_output hs pair (roles b)
      (related_transfer (fun _ => Iff.rfl) (spec i) rel)
    have lt := earlier b
    rw [same,e] at lt
    exact (Nat.lt_irrefl _ lt)
  let charge : I ⊕ B → ↥K := Sum.elim (fun i => ⟨idx i,valid i⟩) (fun b => ⟨dest b,dv b⟩)
  have inj : Function.Injective charge := by
    intro a b e
    have val := congrArg Subtype.val e
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (oi val)
      | inr c => exact (distinct c i val.symm).elim
    | inr c =>
      cases b with
      | inl i => exact (distinct c i val).elim
      | inr d => exact congrArg Sum.inr (pi val)
  have sur := ((Fintype.bijective_iff_injective_and_card charge).mpr
    ⟨inj,by simpa [B] using tight⟩).2
  have cover (j) (hj : j ∈ K) : (∃ i, idx i = j) ∨ ∃ b, dest b = j := by
    obtain ⟨a,e⟩ := sur ⟨j,hj⟩
    have he := congrArg Subtype.val e
    rcases a with i | b
    · exact Or.inl ⟨i,he⟩
    · exact Or.inr ⟨b,he⟩
  rcases cover k hk with ⟨i,rfl⟩ | ⟨b,rfl⟩
  · exact Or.inl ⟨i,src i⟩
  · right
    refine ⟨b.val,p b,ps b,b.property,pats b,?_⟩
    intro j hj lt q sq T big sub rel
    rcases cover j hj with ⟨i,rfl⟩ | ⟨c,rfl⟩
    · have r := rel_trans (same_source v ((src i).trans sq.symm)) rel
      have eq := owner hs pair big sub (Or.inl fun x => (spec i x).mpr) r
      have := earlier b
      rw [eq] at this
      omega
    · have r := rel_trans (same_source v ((ps c).trans sq.symm)) rel
      have dir : (∀ x, pinTrue v (p c) x → hit (S c.val) x) ∨
          (∀ x, hit (S c.val) x → pinTrue v (p c) x) := by
        rcases roles c with ⟨_,d⟩ | ⟨_,a⟩
        · exact Or.inl d.1
        · exact Or.inr a.1
      have eq : b = c := Subtype.ext (owner hs pair big sub dir r)
      subst c
      omega

theorem same_off {n} {a : Fin n} {T : Finset (Fin n)} (ha : a ∉ T) (x : Input n) :
    hit T (setBit a true x) ↔ hit T x := by
  constructor
  · rintro ⟨b,hb,e⟩
    have ne : b ≠ a := fun h => ha (h ▸ hb)
    exact ⟨b,hb,by simpa [setBit,ne] using e⟩
  · exact fun h => hit_more h _

theorem rel_agree {n} {P Q : Test n} (r : related P Q) {x y : Input n}
    (e : Q x ↔ Q y) : P x ↔ P y := by
  rcases r with h | h
  · exact (h x).trans (e.trans (h y).symm)
  · exact (h x).trans ((not_congr e).trans (h y).symm)

theorem positive {n} {P : Test n} {T : Finset (Fin n)} (r : related P (hit T))
    (zero : ¬ P (fun _ => false)) : ∀ x, P x ↔ hit T x :=
  r.resolve_right (fun h => zero ((h _).mpr (hit_zero T)))

theorem pattern_gate {n} {s L R : Finset (Fin n)} {P U W : Test n} (d : Bool)
    (form : ∀ x, P x ↔ if d then U x ∨ W x else U x ∧ W x)
    (big : 3 ≤ s.card) (pat : pattern s P)
    (l : related U (hit L)) (r : related W (hit R))
    (ls : (L ∩ s).card ≤ 1) (rs : (R ∩ s).card ≤ 1) :
    ∃ T : Finset (Fin n), 2 ≤ T.card ∧ T ⊆ s ∧ ∀ x, P x ↔ hit T x := by
  classical
  rcases pat with ⟨incl,a,b,ne,ha,hb⟩ | ⟨no,yes⟩
  · have az := (hit_point _ _).mp (incl _ ha)
    have bz := (hit_point _ _).mp (incl _ hb)
    have zero : ¬ P (fun _ => false) := fun e => hit_zero _ (incl _ e)
    cases d with
    | false =>
      have f (x) : P x ↔ U x ∧ W x := form x
      have bad {A : Test n} {T : Finset (Fin n)} (h : related A (hit T)) (cap : (T ∩ s).card ≤ 1)
          (imp : ∀ x, P x → A x) (z : ¬ A (fun _ => false)) : False := by
        have pos := positive h z
        have am := (hit_point _ _).mp ((pos _).mp (imp _ ha))
        have bm := (hit_point _ _).mp ((pos _).mp (imp _ hb))
        exact ne (Finset.card_le_one.mp cap a (Finset.mem_inter.mpr ⟨am,az⟩)
          b (Finset.mem_inter.mpr ⟨bm,bz⟩))
      exfalso
      by_cases h : U (fun _ => false)
      · exact bad r rs (fun x e => ((f x).mp e).2) (fun e => zero ((f _).mpr ⟨h,e⟩))
      · exact bad l ls (fun x e => ((f x).mp e).1) h
    | true =>
      have f (x) : P x ↔ U x ∨ W x := form x
      have up := positive l (fun e => zero ((f _).mpr (Or.inl e)))
      have wp := positive r (fun e => zero ((f _).mpr (Or.inr e)))
      have eq (x) : P x ↔ hit (L ∪ R) x := by
        rw [f,up,wp]
        simp [hit,or_and_right,exists_or]
      have mem a : a ∈ L ∪ R ↔ P (point a) := (hit_point _ _).symm.trans (eq _).symm
      exact ⟨_,Finset.one_lt_card.mpr ⟨a,(mem a).mpr ha,b,(mem b).mpr hb,ne⟩,
        fun a h => (hit_point _ _).mp (incl _ ((mem a).mp h)),eq⟩
  · have exists_a : ∃ a ∈ s, a ∉ L ∪ R := by
      by_contra! h
      have sub : s ⊆ (L ∩ s) ∪ (R ∩ s) := by
        intro a ha
        simpa [ha] using h a ha
      have le := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
      omega
    obtain ⟨a,ha,miss⟩ := exists_a
    have ul := rel_agree l (same_off (fun h => miss (Finset.mem_union_left _ h)) (off s))
    have wr := rel_agree r (same_off (fun h => miss (Finset.mem_union_right _ h)) (off s))
    exfalso
    apply no
    apply (form _).mpr
    have h := (form _).mp (yes a ha)
    cases d <;> simpa only [Bool.false_eq_true,ite_false,ite_true,ul,wr] using h

def goodGate {n} {I : Type} (S : I → Finset (Fin n)) (v : Signals (Fin n)) (k : ℕ) :=
  ∀ q : GatePin n, q.1 = some (.inr k) →
    ∃ (T : Finset (Fin n)) (i : I), 2 ≤ T.card ∧ T ⊆ S i ∧ related (pinTrue v q) (hit T)

theorem raw_shape {n} (v : Signals (Fin n)) (q : GatePin n)
    (raw : ∀ j, q.1 ≠ some (.inr j)) :
    ∃ T : Finset (Fin n), T.card ≤ 1 ∧ related (pinTrue v q) (hit T) := by
  rcases q with ⟨_|(a|j),s⟩
  · refine ⟨∅,by simp,?_⟩
    cases s
    · exact Or.inl (by simp [pinTrue,lit,hit])
    · exact Or.inr (by simp [pinTrue,lit,hit])
  · refine ⟨{a},by simp,?_⟩
    cases s
    · exact Or.inl (by simp [pinTrue,lit,hit])
    · exact Or.inr (by simp [pinTrue,lit,hit])
  · exact (raw j rfl).elim

theorem parent_shape {n} {I : Type} {S : I → Finset (Fin n)}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) {i K v k}
    (sep : separated v K k (S i)) (ih : ∀ j ∈ K, j < k → goodGate S v j)
    (q : GatePin n) (pq : Prior K k q) :
    ∃ T : Finset (Fin n), (T ∩ S i).card ≤ 1 ∧ related (pinTrue v q) (hit T) := by
  by_cases gate : ∃ j, q.1 = some (.inr j)
  · obtain ⟨j,e⟩ := gate
    obtain ⟨hj,lt⟩ := pq j e
    obtain ⟨T,l,big,sub,r⟩ := ih j hj lt q e
    by_cases eq : l = i
    · subst l
      exact (sep j hj lt q e T big sub r).elim
    · exact ⟨T,(Finset.card_le_card (Finset.inter_subset_inter_right sub)).trans (pair l i eq),r⟩
  · obtain ⟨T,small,r⟩ := raw_shape v q (by simpa using gate)
    exact ⟨T,(Finset.card_le_card Finset.inter_subset_left).trans small,r⟩

theorem tight_gates {n} {I : Type} [Fintype I] {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (o : I → GatePin n)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (tight : Fintype.card I + Fintype.card {i : I // 3 ≤ (S i).card} = K.card)
    (k : ℕ) (hk : k ∈ K) : goodGate S v k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q sq
    rcases all_charged hs pair K v g o ok ends node spec tight k hk with ⟨i,e⟩ | ⟨i,a,e,big,pat,sep⟩
    · exact ⟨S i,i,hs i,Finset.Subset.refl _,rel_trans (same_source v (sq.trans e.symm))
        (Or.inl (fun x => (spec i x).symm))⟩
    · let d := disjunction a (g k)
      obtain ⟨L,smallL,relL⟩ := parent_shape pair sep (fun j hj lt => ih j lt hj)
        (negBy d (g k).2.1) (ok k hk).1
      obtain ⟨R,smallR,relR⟩ := parent_shape pair sep (fun j hj lt => ih j lt hj)
        (negBy d (g k).2.2) (ok k hk).2
      obtain ⟨T,large,sub,shape⟩ := pattern_gate d (oriented_gate e (node k hk))
        big pat relL relR smallL smallR
      exact ⟨T,i,large,sub,rel_trans (same_source v (sq.trans e.symm)) (Or.inl shape)⟩

theorem tight_pin {n m} {S : Fin m → Finset (Fin n)} {K v} (net : Realizes S K v)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (eq : tier S = K.card)
    (q : GatePin n) (valid : Inside K q) : ∃ T, related (pinTrue v q) (hit T) := by
  classical
  let I := {i : Fin m // 2 ≤ (S i).card}
  obtain ⟨g,o,ok,ends,node,spec⟩ := net
  by_cases gate : ∃ k, q.1 = some (.inr k)
  · obtain ⟨k,hk⟩ := gate
    have tight := (tier_count S).symm.trans eq
    obtain ⟨T,_,_,_,r⟩ := tight_gates (S := fun i : I => S i.val) (fun i => i.property)
      (fun i j ne => pair i.val j.val (fun e => ne (Subtype.ext e)))
      K v g (fun i => o i.val) ok (fun i => ends i.val) node (fun i => spec i.val) tight k (valid k hk) q hk
    exact ⟨T,r⟩
  · obtain ⟨T,_,r⟩ := raw_shape v q (by simpa using gate)
    exact ⟨T,r⟩

def agreeAway {n} (p : Fin n) (x y : Input n) := ∀ a, a ≠ p → x a = y a

theorem val_agree {n} {v : Signals (Fin n)} {p : Fin n} {x y : Input n}
    (away : agreeAway p x y) (q : GatePin n) (raw : q.1 ≠ some (.inl p))
    (prev : ∀ j, q.1 = some (.inr j) → v j x = v j y) : value v q x = value v q y := by
  rcases q with ⟨_|(a|j),s⟩
  · rfl
  · have ne : a ≠ p := fun e => raw (by simp [e])
    simp [value,lit,away a ne]
  · simp [value,lit,prev j rfl]

theorem propagate {n} {v : Signals (Fin n)} {K : Finset ℕ} {g : ℕ → Term (Fin n)}
    (ok : ∀ k ∈ K, TermOk K k (g k))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    {p : Fin n} {x y : Input n} (away : agreeAway p x y) {d : ℕ}
    (fixed : ∀ k ∈ K, k < d → reader p (g k) → v k x = v k y)
    (k : ℕ) (mem : k ∈ K) (lt : k < d) : v k x = v k y := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases rd : reader p (g k)
    · exact fixed k mem lt rd
    have same (q : GatePin n) (pq : Prior K k q) (no : q.1 ≠ some (.inl p)) :
        value v q x = value v q y := by
      apply val_agree away q no
      intro j hj
      obtain ⟨mj,le⟩ := pq j hj
      exact ih j le mj (le.trans lt)
    rw [node k mem x,node k mem y]
    change Bool.xor _ (value v _ x && value v _ x) = Bool.xor _ (value v _ y && value v _ y)
    rw [same _ (ok k mem).1 (fun h => rd (Or.inl h)),same _ (ok k mem).2 (fun h => rd (Or.inr h))]

theorem detect {n m} {v : Signals (Fin n)} {K : Finset ℕ} {g : ℕ → Term (Fin n)}
    {S : Fin m → Finset (Fin n)} {o : Fin m → GatePin n}
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    {p : Fin n} {w : Fin m} (live : w ∈ liveRows S p) (x : Input n)
    (miss : ¬ hit ((S w).erase p) x) :
    ∃ k ∈ K, reader p (g k) ∧ v k (setBit p false x) ≠ v k (setBit p true x) := by
  classical
  obtain ⟨mem,large⟩ := (Finset.mem_filter.mp live).2
  obtain ⟨j,src⟩ := gate_source (spec w) (sturdy_hit large)
  have on := (spec w _).mp (bit_hit mem x)
  have off := fun e => miss ((fix_hit _ _ _).mpr ((spec w _).mpr e))
  by_contra! fixed
  have eq := propagate ok node (p := p) (x := setBit p false x) (y := setBit p true x)
    (fun a ha => by simp [setBit,ha]) (d := j+1) (fun k hk _ => fixed k hk) j (ends w j src) (by omega)
  apply off
  simpa only [pinTrue,lit,src,Option.elim_some,Sum.elim_inr,eq] using on

def irredundant {n} (K : Finset ℕ) (v : Signals (Fin n)) :=
  ∀ k ∈ K, ∀ q : GatePin n, Prior K k q → ¬ ∀ x, v k x = value v q x

theorem minimize {n m} {S : Fin m → Finset (Fin n)} (K : Finset ℕ) (v : Signals (Fin n))
    (net : Realizes S K v) :
    ∃ J : Finset ℕ, J.card ≤ K.card ∧ Realizes S J v ∧ irredundant J v := by
  classical
  induction K using Finset.strongInduction with
  | H K ih =>
    by_cases clean : irredundant K v
    · exact ⟨K,le_rfl,net,clean⟩
    unfold irredundant at clean
    push Not at clean
    obtain ⟨k,hk,q,pq,eq⟩ := clean
    have sub := Finset.erase_ssubset hk
    have small := (thin net (Finset.erase_subset k K) (by
      intro j hj no
      obtain rfl : j = k := by simpa [hj] using no
      exact ⟨q,pq,eq⟩)).1
    obtain ⟨J,le,hnet,ir⟩ := ih (K.erase k) sub small
    exact ⟨J,le.trans (Finset.card_le_card sub.subset),hnet,ir⟩

theorem double_raw {n} {v : Signals (Fin n)} {K : Finset ℕ} {k : ℕ}
    (clean : irredundant K v) (hk : k ∈ K) (p : Fin n) (s a b : Bool)
    (nd : ∀ x, v k x = Bool.xor s (Bool.xor a (x p) && Bool.xor b (x p))) : False := by
  have raw (t : Bool) := clean k hk (some (.inl p),t) (by simp [Prior])
  have cst (t : Bool) := clean k hk (cpin t) (by simp [Prior,cpin])
  by_cases e : a = b
  · subst b
    apply raw (Bool.xor s a)
    intro x
    rw [nd]
    simp [value,lit]
  · apply cst s
    intro x
    rw [nd,val_const]
    cases a <;> cases b <;> simp_all

theorem other_pin {n} {v : Signals (Fin n)} {K : Finset ℕ} {k : ℕ} {p : Fin n}
    (clean : irredundant K v) (hk : k ∈ K) (t : Term (Fin n)) (ok : TermOk K k t)
    (nd : ∀ x, v k x = termVal x (fun j => v j x) t) (read : reader p t) :
    ∃ b : GatePin n, Prior K k b ∧ b.1 ≠ some (.inl p) ∧ (∃ x, value v b x = false) ∧
      ∀ x, value v b x = false → v k x = t.1 := by
  have pick (a b : GatePin n) (pa : Prior K k a) (pb : Prior K k b) (ra : a.1 = some (.inl p))
      (rule : ∀ x, v k x = Bool.xor t.1 (value v a x && value v b x)) :
      b.1 ≠ some (.inl p) ∧ (∃ x, value v b x = false) ∧
        ∀ x, value v b x = false → v k x = t.1 := by
    refine ⟨?_,?_,fun x h => by simp [rule,h]⟩
    · intro rb
      apply double_raw clean hk p t.1 a.2 b.2
      simpa only [value,lit,ra,rb,Option.elim_some,Sum.elim_inl] using rule
    · by_contra! always
      apply clean k hk (negBy t.1 a) pa
      intro x
      simp [rule,always,val_neg]
  rcases read with ra | rb
  · exact ⟨t.2.2,ok.2,pick _ _ ok.1 ok.2 ra nd⟩
  · exact ⟨t.2.1,ok.1,pick _ _ ok.2 ok.1 rb (fun x =>
      by simpa only [value,termVal,Bool.and_comm] using nd x)⟩

theorem restricted_pin {n} {K J : Finset ℕ} {v : Signals (Fin n)} {p : Fin n}
    (rep : ∀ k ∈ K, ∃ r : GatePin n, Inside J r ∧
      ∀ x, value (fun j y => v j (setBit p false y)) r x = v k (setBit p false x))
    (q : GatePin n) (inK : Inside K q) :
    ∃ r : GatePin n, Inside J r ∧ ∀ x,
      value (fun j y => v j (setBit p false y)) r x = value v q (setBit p false x) := by
  by_cases gate : ∃ j, q.1 = some (.inr j)
  · obtain ⟨k,hk⟩ := gate
    obtain ⟨r,inside,eq⟩ := rep k (inK k hk)
    refine ⟨negBy q.2 r,inside,fun x => ?_⟩
    rw [val_neg,eq]
    simp [value,lit,hk]
  · exact ⟨fixPin p q,fun j hj => (gate ⟨j,fix_src hj⟩).elim,fix_val p v q⟩

theorem small_false {n} {P : Test n} {T : Finset (Fin n)} (r : related P (hit T))
    (e : ∃ x, ¬ P x) : ∃ z, ¬ P z ∧ (z = (fun _ => false) ∨ ∃ a, z = point a) := by
  classical
  rcases r with pos | neg
  · exact ⟨_,fun h => hit_zero _ ((pos _).mp h),Or.inl rfl⟩
  · obtain ⟨x,no⟩ := e
    have h : hit T x := by by_contra miss; exact no ((neg x).mpr miss)
    obtain ⟨a,mem,_⟩ := h
    exact ⟨_,fun hp => (neg _).mp hp ((hit_point _ _).mpr mem),Or.inr ⟨a,rfl⟩⟩

theorem erased_pair {n m} {S : Fin m → Finset (Fin n)}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (p : Fin n) (i j : Fin m) (ne : i ≠ j) :
    ((S i).erase p ∩ (S j).erase p).card ≤ 1 :=
  (Finset.card_le_card (Finset.inter_subset_inter (Finset.erase_subset ..) (Finset.erase_subset ..))).trans
    (pair i j ne)

theorem small_misses {n m} {S : Fin m → Finset (Fin n)} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (many : 1 < (liveRows S p).card)
    (z : Input n) (small : z = (fun _ => false) ∨ ∃ a, z = point a) :
    ∃ w ∈ liveRows S p, ¬ hit ((S w).erase p) z := by
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp many
  rcases small with rfl | ⟨a,rfl⟩
  · exact ⟨i,hi,hit_zero _⟩
  · by_contra! allHit
    obtain ⟨ap,ai⟩ := Finset.mem_erase.mp ((hit_point _ _).mp (allHit i hi))
    obtain ⟨_,aj⟩ := Finset.mem_erase.mp ((hit_point _ _).mp (allHit j hj))
    exact ap (Finset.card_le_one.mp (pair i j ne) a (Finset.mem_inter.mpr ⟨ai,aj⟩) p
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2.1,(Finset.mem_filter.mp hj).2.1⟩))

theorem only_reader {n m} {v : Signals (Fin n)} {K : Finset ℕ} {g : ℕ → Term (Fin n)}
    {S : Fin m → Finset (Fin n)} {o : Fin m → GatePin n} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (clean : irredundant K v)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (many : 1 < (liveRows S p).card) {k : ℕ} (hk : k ∈ K) (rd : reader p (g k))
    (unique : ∀ j ∈ K, reader p (g j) → j = k)
    (shape : ∀ q : GatePin n, Inside K q →
      ∃ T, related (fun x => value v q (setBit p false x) = true) (hit T)) : False := by
  obtain ⟨b,pb,raw,⟨x,off⟩,force⟩ := other_pin clean hk (g k) (ok k hk) (node k hk) rd
  have quiet {u t} (away : agreeAway p u t) : value v b u = value v b t := by
    apply val_agree away b raw
    intro j e
    obtain ⟨mj,lt⟩ := pb j e
    exact propagate ok node away (fun l ml hl read => False.elim
      ((unique l ml read).not_lt hl)) j mj lt
  obtain ⟨T,rel⟩ := shape b (fun j hj => (pb j hj).1)
  have false0 : value v b (setBit p false x) = false :=
    (quiet (fun a ne => by simp [setBit,ne])).trans off
  obtain ⟨z,no,small⟩ := small_false rel ⟨x,by simp [false0]⟩
  have bz : value v b (setBit p false z) = false := Bool.eq_false_iff.mpr no
  have both : value v b (setBit p true z) = false :=
    (quiet (fun a ne => by simp [setBit,ne])).trans bz
  obtain ⟨w,hw,miss⟩ := small_misses pair many z small
  obtain ⟨j,mj,read,change⟩ := detect ok ends node spec hw z miss
  obtain rfl := unique j mj read
  exact change ((force _ bz).trans (force _ both).symm)

theorem small_tier {n m} (S : Fin m → Finset (Fin n)) (small : ∀ w, (S w).card ≤ 3) :
    tier S = price S := by
  apply Finset.sum_congr rfl
  intro w _
  have := small w
  omega

theorem net_adjoin {n m} {S : Fin m → Finset (Fin n)} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (small : ∀ i, ((S i).erase p).card ≤ 3)
    (degree : (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card ≤ 2)
    {K v} (net : Realizes S K v) : price S ≤ K.card := by
  classical
  obtain ⟨K',le,run,clean⟩ := minimize K v net
  apply le_trans _ le
  obtain ⟨g,o,ok,ends,node,spec⟩ := run
  let A := K'.filter (fun k => reader p (g k))
  let J := K'.filter (fun k => ¬ reader p (g k))
  let R (w : Fin m) := (S w).erase p
  let v' (k : ℕ) (x : Input n) := v k (setBit p false x)
  obtain ⟨cut,rep⟩ := restrict_net g o ok ends node spec p
  have cut' : Realizes R J v' := cut
  have partition : A.card + J.card = K'.card := Finset.card_filter_add_card_filter_not _
  have cost := price_erase S p
  change price R + (liveRows S p).card = price S at cost
  have low := net_lower cut' (erased_pair pair p)
  have eq : tier R = price R := small_tier R small
  have liveCap : (liveRows S p).card ≤ 2 := by
    apply le_trans (Finset.card_le_card _) degree
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  by_contra! short
  have pos : 0 < (liveRows S p).card := by omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp pos
  obtain ⟨k,hk,rd,_⟩ := detect ok ends node spec hw _ (hit_zero _)
  have ka : k ∈ A := Finset.mem_filter.mpr ⟨hk,rd⟩
  have apos := Finset.card_pos.mpr ⟨k,ka⟩
  have one : A.card ≤ 1 := by omega
  have tight : tier R = J.card := by omega
  apply only_reader pair clean ok ends node spec (by omega) hk rd
  · intro j hj read
    exact Finset.card_le_one.mp one j (Finset.mem_filter.mpr ⟨hj,read⟩) k ka
  · intro q inK
    obtain ⟨r,ir,er⟩ := restricted_pin rep q inK
    obtain ⟨T,rel⟩ := tight_pin cut' (erased_pair pair p) tight r ir
    refine ⟨T,rel_trans (Or.inl fun x => ?_) rel⟩
    change _ ↔ value v' r x = true
    rw [show value v' r x = _ from er x]

theorem circuit_adjoin {n m} (S : Fin m → Finset (Fin n)) (p : Fin n)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (small : ∀ i, ((S i).erase p).card ≤ 3)
    (degree : (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card ≤ 2)
    (gates : List Gate) (out : Fin m → ℕ)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (spec : ∀ w (x : Fin n → Bool), Circuit.eval ⟨gates,out w⟩ (List.ofFn x) =
      decide (∃ a ∈ S w, x a = true)) :
    price S + PEqualNP.NotBracket.notCount ⟨gates,0⟩ ≤ gates.length := by
  classical
  let C : Circuit := ⟨gates,0⟩
  have fan : FanInTwo C := by
    intro g mem
    obtain ⟨ho,len⟩ := hg g mem
    refine ⟨?_,len⟩
    rcases ho with h | h | h <;> rw [h] <;> simp
  obtain ⟨gs,pins,ord,sz,bounds,valeq⟩ := signed_bridge n C fan
  obtain ⟨v,g,o,ok,ends,node,output⟩ := signed_support gs ord
    (fun i => pins (out i)) (fun i => bounds (out i))
  have good (i : Fin m) (x : Input n) : hit (S i) x ↔ pinTrue v (o i) x := by
    unfold pinTrue
    rw [← output]
    change _ ↔ pinVal (signedWires gs (List.ofFn x)) (pins (out i)) = true
    rw [valeq]
    change _ ↔ Circuit.eval ⟨gates,out i⟩ (List.ofFn x) = true
    simp [spec,hit]
  have run : Realizes S (Finset.range gs.length) v := ⟨g,o,ok,ends,node,good⟩
  have bound := net_adjoin pair small degree run
  rw [Finset.card_range] at bound
  change gs.length + PEqualNP.NotBracket.notCount ⟨gates,0⟩ = gates.length at sz
  omega

end PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpadjoin_aux


namespace PEqualNP.Outside.L_meta_139298_aux

theorem L_meta_tmpadjoin : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)) (p : Fin n), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → (∀ i : Fin m, ((S i).erase p).card ≤ 3) → (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card ≤ 2 → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, ((S w).card - 1)) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  intro n m S p pair small degree gates out fan spec
  exact PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpadjoin_aux.circuit_adjoin S p pair small degree gates out fan spec

end PEqualNP.Outside.L_meta_139298_aux

namespace PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpquad_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmptriple_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpadjoin_aux
open scoped BigOperators Classical

theorem hit_mono {n} {L R : Finset (Fin n)} (sub : L ⊆ R) {x : Input n}
    (h : hit L x) : hit R x := by
  obtain ⟨a,ha,on⟩ := h
  exact ⟨a,sub ha,on⟩


theorem rel_copy {n} {K : Finset ℕ} {v : Signals (Fin n)} {k : ℕ} (q : GatePin n)
    (pq : Prior K k q) (rel : related (pinTrue v (gpin k)) (pinTrue v q)) :
    ∃ r : GatePin n, Prior K k r ∧ ∀ x, v k x = value v r x := by
  rcases rel with pos | neg
  · refine ⟨q,pq,fun x => ?_⟩
    have h := pos x
    change value v (gpin k) x = true ↔ value v q x = true at h
    rw [val_gate] at h
    cases e : v k x <;> cases f : value v q x <;> simp_all
  · refine ⟨negBy true q,pq,fun x => ?_⟩
    have h := neg x
    change value v (gpin k) x = true ↔ ¬ value v q x = true at h
    rw [val_gate] at h
    rw [val_neg]
    cases e : v k x <;> cases f : value v q x <;> simp_all


theorem role_direction {n} {I : Type} {S : I → Finset (Fin n)} {D : I → Prop}
    {i : I} {P : Test n} (h : role S D i P) :
    (∀ x, P x → hit (S i) x) ∨ (∀ x, hit (S i) x → P x) := by
  rcases h with ⟨_,d⟩ | ⟨_,c⟩
  · exact Or.inl d.1
  · exact Or.inr c.1

theorem no_copy {n} {v : Signals (Fin n)} {K : Finset ℕ} (clean : irredundant K v)
    {k} (hk : k ∈ K) {q r : GatePin n} (eq : q.1 = some (.inr k)) (pr : Prior K k r) :
    ¬ related (pinTrue v q) (pinTrue v r) := by
  intro h
  obtain ⟨u,pu,e⟩ := rel_copy r pr (rel_trans (same_source v (show (gpin k).1 = q.1 from eq.symm)) h)
  exact clean k hk u pu e

abbrev largeRows {n} {I : Type} (S : I → Finset (Fin n)) := {i : I // 3 ≤ (S i).card}

def orientedOr {n} {I : Type} (o : I → GatePin n) (g : ℕ → Term (Fin n)) (idx : I → ℕ) (i : I) :=
  disjunction (o i) (g (idx i)) = true

section

variable {n : ℕ} {I : Type} {S : I → Finset (Fin n)}
variable {K : Finset ℕ} {v : Signals (Fin n)} {g : ℕ → Term (Fin n)} {o : I → GatePin n}
variable {idx : I → ℕ} {dest : largeRows S → ℕ} {pin : largeRows S → GatePin n}
variable (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
variable (src : ∀ i, (o i).1 = some (.inr (idx i))) (valid : ∀ i, idx i ∈ K)
variable (ok : ∀ k ∈ K, TermOk K k (g k))
variable (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
variable (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
variable (dv : ∀ b, dest b ∈ K) (early : ∀ b, dest b < idx b.val)
variable (ps : ∀ b, (pin b).1 = some (.inr (dest b)))
variable (roles : ∀ b, role S (orientedOr o g idx) b.val (pinTrue v (pin b)))
variable (pats : ∀ b, pattern (S b.val) (pinTrue v (pin b)))

def chargedAt {I B : Type} (idx : I → ℕ) (dest : B → ℕ) (k : ℕ) :=
  (∃ i, idx i = k) ∨ ∃ b, dest b = k

include hs pair src valid spec dv early ps roles in
theorem charge_count [Fintype I] :
    (K.filter (fun k => ¬ chargedAt idx dest k)).card + Fintype.card I +
      Fintype.card (largeRows S) = K.card := by
  classical
  have oi : Function.Injective idx := by
    intro i j e
    apply output_unique hs pair
    exact related_transfer (spec i) (spec j) (same_source v (by rw [src i,src j,e]))
  have pi : Function.Injective dest := by
    intro b c e
    apply Subtype.ext
    apply role_unique hs pair (roles b) (roles c)
    exact same_source v (by rw [ps b,ps c,e])
  have distinct (b : largeRows S) (i : I) : dest b ≠ idx i := by
    intro e
    have rel := same_source v (show (pin b).1 = (o i).1 by rw [ps b,src i,e])
    have same : b.val = i := (owner hs pair (hs i) (Finset.Subset.refl (S i)) (role_direction (roles b))
      (related_transfer (fun _ => Iff.rfl) (spec i) rel)).symm
    have lt := early b
    rw [same,e] at lt
    exact Nat.lt_irrefl _ lt
  let f : I ⊕ largeRows S → ℕ := Sum.elim idx dest
  have inj : Function.Injective f := by
    intro a b e
    rcases a with i | i <;> rcases b with j | j
    · exact congrArg Sum.inl (oi e)
    · exact (distinct j i e.symm).elim
    · exact (distinct i j e).elim
    · exact congrArg Sum.inr (pi e)
  have eq : K.filter (chargedAt idx dest) = Finset.univ.image f := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,rfl⟩ | ⟨b,rfl⟩⟩
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr b,rfl⟩
    · rintro ⟨i | b,rfl⟩
      · exact ⟨valid i,Or.inl ⟨i,rfl⟩⟩
      · exact ⟨dv b,Or.inr ⟨b,rfl⟩⟩
  have h := Finset.card_filter_add_card_filter_not (s := K) (chargedAt idx dest)
  rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_sum] at h
  omega

include hs pair src ps spec early roles in
theorem earlier_separated (b : largeRows S)
    (cov : ∀ j ∈ K, j < dest b → chargedAt idx dest j) :
    separated v K (dest b) (S b.val) := by
  intro j hj lt q sq T big sub rel
  rcases cov j hj lt with ⟨i,rfl⟩ | ⟨c,rfl⟩
  · have r := rel_trans (same_source v ((src i).trans sq.symm)) rel
    have eq := owner hs pair big sub (Or.inl fun x => (spec i x).mpr) r
    have := early b
    rw [eq] at this
    omega
  · have r := rel_trans (same_source v ((ps c).trans sq.symm)) rel
    have eq : b = c := Subtype.ext (owner hs pair big sub (role_direction (roles c)) r)
    subst c
    omega

include hs pair src ps spec early roles pats ok node in
theorem charged_prefix {t : ℕ} (cov : ∀ j ∈ K, j < t → chargedAt idx dest j)
    (k : ℕ) (hk : k ∈ K) (kt : k < t) : goodGate S v k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q sq
    rcases cov k hk kt with ⟨i,rfl⟩ | ⟨b,rfl⟩
    · exact ⟨S i,i,hs i,Finset.Subset.refl _,rel_trans (same_source v (sq.trans (src i).symm))
        (Or.inl (fun x => (spec i x).symm))⟩
    · let d := disjunction (pin b) (g (dest b))
      have sep := earlier_separated hs pair src spec early ps roles b
        (fun j hj lt => cov j hj (lt.trans kt))
      obtain ⟨L,smallL,relL⟩ := parent_shape pair sep (fun j hj lt => ih j lt hj (lt.trans kt))
        (negBy d (g (dest b)).2.1) (ok _ hk).1
      obtain ⟨R,smallR,relR⟩ := parent_shape pair sep (fun j hj lt => ih j lt hj (lt.trans kt))
        (negBy d (g (dest b)).2.2) (ok _ hk).2
      obtain ⟨T,large,sub,shape⟩ := pattern_gate d (oriented_gate (ps b) (node _ hk))
        b.property (pats b) relL relR smallL smallR
      exact ⟨T,b.val,large,sub,rel_trans (same_source v (sq.trans (ps b).symm)) (Or.inl shape)⟩

include hs pair in
theorem charge_dominator {i j : I} (ni : ¬ orientedOr o g idx i) {P Q : Test n}
    (dom : ∀ x, hit (S i) x → P x) (rq : role S (orientedOr o g idx) j Q)
    (rel : related P Q) : i = j := by
  by_contra ne
  rcases rq with ⟨_,d⟩ | ⟨_,c⟩
  · rcases rel with pos | neg
    · exact miss_self _ (d.1 _ ((pos _).mp (dom _ (hit_other hs pair ne))))
    · obtain ⟨x,hq,hi⟩ := d.2.2 i ni
      exact (neg x).mp (dom x hi) hq
  · rcases rel with pos | neg
    · exact c.2 ((pos _).mp (dom _ (hit_other hs pair ne)))
    · exact (neg _).mp (dom _ (hit_one (hs i))) (c.1 _ (hit_one (hs j)))

include hs pair in
theorem output_dominator {i j : I} {P : Test n}
    (dom : ∀ x, hit (S i) x → P x) (rel : related P (hit (S j))) : i = j := by
  by_contra ne
  rcases rel with pos | neg
  · exact miss_self _ ((pos _).mp (dom _ (hit_other hs pair ne)))
  · exact (neg _).mp (dom _ (hit_one (hs i))) (hit_one (hs j))

variable (clean : irredundant K v)

include hs pair src valid spec ps roles clean in
theorem conj_separation {t} {i : I} (before : t ≤ idx i) (ni : ¬ orientedOr o g idx i)
    (cov : ∀ j ∈ K, j < t → chargedAt idx dest j) : separated v K t (S i) := by
  intro j hj lt q sq T big sub rel
  rcases cov j hj lt with ⟨l,rfl⟩ | ⟨b,rfl⟩
  · have r := rel_trans (same_source v ((src l).trans sq.symm)) rel
    have eq := owner hs pair big sub (Or.inl fun x => (spec l x).mpr) r
    subst l
    omega
  · have r := rel_trans (same_source v ((ps b).trans sq.symm)) rel
    have eq := owner hs pair big sub (role_direction (roles b)) r
    have dom : ∀ x, hit (S i) x → pinTrue v (pin b) x := by
      rcases roles b with ⟨dis,_⟩ | ⟨_,c⟩
      · exact (ni (eq ▸ dis)).elim
      · exact eq ▸ c.1
    have pos : ∀ x, pinTrue v (pin b) x ↔ hit T x := by
      rcases r with pos | neg
      · exact pos
      · exact ((neg _).mp (dom _ (hit_one (hs i))) (hit_one big)).elim
    have back : ∀ x, pinTrue v (pin b) x → hit (S i) x := fun x h => hit_mono sub ((pos x).mp h)
    exact no_copy clean (valid i) (src i) (r := pin b)
      (fun k e => by have eqk : k = dest b := by simpa [ps] using e.symm
                     exact eqk ▸ ⟨hj,lt.trans_le before⟩)
      (Or.inl fun x => (spec i x).symm.trans ⟨dom x,back x⟩)

include clean in
theorem no_constant_gate {k} (hk : k ∈ K) {q : GatePin n} (eq : q.1 = some (.inr k))
    (allTrue : ∀ x, pinTrue v q x) : False := by
  apply no_copy clean hk eq (r := cpin true) (by simp [Prior,cpin])
  exact Or.inl fun x => ⟨fun _ => by simp [pinTrue,cpin,lit],fun _ => allTrue x⟩

include hs pair src valid ok node spec early ps roles pats clean in
theorem no_prefix_dominator {i e} (he : e ∈ K) (pre : e < idx i) (big : 3 ≤ (S i).card)
    (ni : ¬ orientedOr o g idx i) (cov : ∀ j ∈ K, j < e → chargedAt idx dest j)
    {q : GatePin n} (eq : q.1 = some (.inr e)) (dom : ∀ x, hit (S i) x → pinTrue v q x) :
    False := by
  let d := disjunction q (g e)
  have sep := conj_separation hs pair src valid spec ps roles clean pre.le ni cov
  have shapes := charged_prefix hs pair src ok node spec early ps roles pats cov
  obtain ⟨L,lc,rl⟩ := parent_shape pair sep shapes (negBy d (g e).2.1) (ok e he).1
  obtain ⟨R,rc,rr⟩ := parent_shape pair sep shapes (negBy d (g e).2.2) (ok e he).2
  have missing : ∃ a ∈ S i, a ∉ L ∪ R := by
    by_contra! h
    have sub : S i ⊆ (L ∩ S i) ∪ (R ∩ S i) := by
      intro a ha
      simpa [ha] using h a ha
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    omega
  obtain ⟨a,ha,na⟩ := missing
  apply no_constant_gate clean he eq
  intro x
  have f := oriented_gate eq (node e he)
  have val := (f _).mp (dom _ (bit_hit ha x))
  have el := rel_agree rl (same_off (fun h => na (Finset.mem_union_left _ h)) x)
  have er := rel_agree rr (same_off (fun h => na (Finset.mem_union_right _ h)) x)
  apply (f x).mpr
  change (if d then _ else _) at val ⊢
  dsimp only [d] at el er
  simpa only [el,er] using val

include src valid node spec in
theorem conjunctive_operands {i : I} (ni : ¬ orientedOr o g idx i) :
    ∀ x, hit (S i) x ↔ pinTrue v (g (idx i)).2.1 x ∧ pinTrue v (g (idx i)).2.2 x := by
  have hd : disjunction (o i) (g (idx i)) = false := Bool.eq_false_iff.mpr ni
  intro x
  simpa only [hd,Bool.false_eq_true,ite_false,negBy,Bool.false_xor,Prod.eta] using
    (spec i x).trans (oriented_gate (src i) (node _ (valid i)) x)

include hs src valid spec clean in
theorem dominator_source {i : I} {q w : GatePin n}
    (form : ∀ x, hit (S i) x ↔ pinTrue v q x ∧ pinTrue v w x)
    (prior : Prior K (idx i) w) : ∃ k, q.1 = some (.inr k) := by
  have dom (x) (h : hit (S i) x) := ((form x).mp h).1
  have nc : ∃ x, ¬ pinTrue v q x := by
    by_contra! h
    apply no_copy clean (valid i) (src i) prior
    exact Or.inl fun x => (spec i x).symm.trans (by simpa only [h,true_and] using form x)
  exact gate_source (fun _ => Iff.rfl) ⟨⟨_,dom _ (hit_one (hs i))⟩,nc,
    Or.inr (dom _ (hit_one (hs i))),fun a => ⟨_,dom _ (hit_except (hs i) a),by simp [off]⟩⟩

include hs src valid spec clean in
theorem different_parents {i : I} {q w : GatePin n}
    (form : ∀ x, hit (S i) x ↔ pinTrue v q x ∧ pinTrue v w x)
    (prior : Prior K (idx i) q) : q.1 ≠ w.1 := by
  intro eq
  rcases same_source v eq with pos | neg
  · apply no_copy clean (valid i) (src i) prior
    exact Or.inl fun x => (spec i x).symm.trans ⟨fun h => ((form x).mp h).1,
      fun h => (form x).mpr ⟨h,(pos x).mp h⟩⟩
  · obtain ⟨l,r⟩ := (form _).mp (hit_one (hs i))
    exact (neg _).mp l r

include hs pair src spec ps roles in
theorem charged_operand {i k} (ni : ¬ orientedOr o g idx i)
    {q : GatePin n} (eq : q.1 = some (.inr k)) (lt : k < idx i)
    (dom : ∀ x, hit (S i) x → pinTrue v q x) (charged : chargedAt idx dest k) :
    ∃ b : largeRows S, b.val = i ∧ dest b = k := by
  rcases charged with ⟨l,rfl⟩ | ⟨b,rfl⟩
  · have rel := rel_trans (same_source v (eq.trans (src l).symm)) (Or.inl fun x => (spec l x).symm)
    have e := output_dominator hs pair dom rel
    subst l
    omega
  · exact ⟨b,(charge_dominator hs pair ni dom (roles b) (same_source v (eq.trans (ps b).symm))).symm,rfl⟩

include hs pair src valid ok node spec early ps roles pats clean in
theorem conj_needs_mask {e : ℕ} {mask : ℕ → Prop}
    (cover : ∀ k ∈ K, chargedAt idx dest k ∨ k = e ∨ mask k)
    (preCov : ∀ k ∈ K, k < e → chargedAt idx dest k) {i : I} (ni : ¬ orientedOr o g idx i) :
    ∃ k, mask k ∧ ((g (idx i)).2.1.1 = some (.inr k) ∨ (g (idx i)).2.2.1 = some (.inr k)) := by
  have f := conjunctive_operands src valid node spec ni
  have f' (x) := (f x).trans and_comm
  have ok' := ok _ (valid i)
  obtain ⟨k,sk⟩ := dominator_source hs src valid spec clean f ok'.2
  obtain ⟨l,sl⟩ := dominator_source hs src valid spec clean f' ok'.1
  have ne : k ≠ l := fun h => different_parents hs src valid spec clean f ok'.1 (sk.trans (h ▸ sl.symm))
  obtain ⟨hk,kt⟩ := ok'.1 k sk
  obtain ⟨hl,lt⟩ := ok'.2 l sl
  have step {j h} {q w : GatePin n} (sj : q.1 = some (.inr j)) (sh : w.1 = some (.inr h))
      (hh : h ∈ K) (jt : j < idx i) (ht : h < idx i) (diff : j ≠ h)
      (dj : ∀ x, hit (S i) x → pinTrue v q x) (dh : ∀ x, hit (S i) x → pinTrue v w x)
      (jc : chargedAt idx dest j) (hc : chargedAt idx dest h ∨ h = e) : False := by
    obtain ⟨b,bi,db⟩ := charged_operand hs pair src spec ps roles ni sj jt dj jc
    rcases hc with hc | rfl
    · obtain ⟨c,ci,dc⟩ := charged_operand hs pair src spec ps roles ni sh ht dh hc
      exact diff (db.symm.trans ((congrArg dest (Subtype.ext (bi.trans ci.symm))).trans dc))
    · exact no_prefix_dominator hs pair src valid ok node spec early ps roles pats clean
        hh ht (bi ▸ b.property) ni preCov sh dh
  have dk x (hx : hit (S i) x) := ((f x).mp hx).1
  have dl x (hx : hit (S i) x) := ((f x).mp hx).2
  rcases cover k hk with ck | ke | mk
  · rcases cover l hl with cl | le | ml
    · exact (step sk sl hl kt lt ne dk dl ck (Or.inl cl)).elim
    · exact (step sk sl hl kt lt ne dk dl ck (Or.inr le)).elim
    · exact ⟨l,ml,Or.inr sl⟩
  · rcases cover l hl with cl | le | ml
    · exact (step sl sk hk lt kt ne.symm dl dk cl (Or.inr ke)).elim
    · exact (ne (ke.trans le.symm)).elim
    · exact ⟨l,ml,Or.inr sl⟩
  · exact ⟨k,mk,Or.inl sk⟩

theorem one_hole {K : Finset ℕ} {C : ℕ → Prop} (h : (K.filter fun j => ¬ C j).card ≤ 1) :
    ∃ e, ∀ k ∈ K, C k ∨ k = e := by
  classical
  by_cases ex : ∃ k ∈ K, ¬ C k
  · obtain ⟨e,he,ne⟩ := ex
    exact ⟨e,fun k hk => or_iff_not_imp_left.mpr (fun nk => Finset.card_le_one.mp h
      k (Finset.mem_filter.mpr ⟨hk,nk⟩) e (Finset.mem_filter.mpr ⟨he,ne⟩))⟩
  · exact ⟨0,fun k hk => Or.inl (by_contra fun h => ex ⟨k,hk,h⟩)⟩

include hs pair src valid ok node spec clean in
theorem one_spare_disj [Fintype I]
    (bound : K.card ≤ Fintype.card I + Fintype.card (largeRows S) + 1) :
    ∀ i, orientedOr o g idx i := by
  classical
  choose dest dv earlier pin ps roles pats using fun b : largeRows S =>
    pick_parent hs pair K v g o idx src valid ok node spec b.val b.property
  have cnt := charge_count hs pair src valid spec dv earlier ps roles
  obtain ⟨e,cover⟩ := one_hole (C := chargedAt idx dest) (K := K) (by omega)
  intro i
  by_contra ni
  obtain ⟨_,bad,_⟩ := conj_needs_mask hs pair src valid ok node spec earlier ps roles pats clean
    (e := e) (mask := fun _ => False) (fun k hk => (cover k hk).imp_right Or.inl)
    (fun k hk lt => (cover k hk).resolve_right (Nat.ne_of_lt lt)) ni
  exact bad

end

def profile {n} (s : Finset (Fin n)) (P : Test n) :=
  ¬ P (fun _ => false) ∧ twoSingles P ∧ ∀ a, P (point a) → a ∈ s

theorem row_profile {n} {s : Finset (Fin n)} (big : 2 ≤ s.card)
    {P : Test n} (eq : ∀ x, hit s x ↔ P x) : profile s P := by
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp big
  exact ⟨fun h => hit_zero _ ((eq _).mpr h),
    ⟨a,b,ne,(eq _).mp ((hit_point _ _).mpr ha),(eq _).mp ((hit_point _ _).mpr hb)⟩,
    fun c h => (hit_point _ _).mp ((eq _).mpr h)⟩

theorem profile_owner {n} {I : Type} {S : I → Finset (Fin n)} {i j : I} {P Q : Test n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (p : profile (S i) P) (q : profile (S j) Q)
    (rel : related P Q) : i = j := by
  rcases rel with eq | neg
  · obtain ⟨a,b,ne,ha,hb⟩ := p.2.1
    by_contra diff
    exact ne (Finset.card_le_one.mp (pair i j diff) a
      (Finset.mem_inter.mpr ⟨p.2.2 _ ha,q.2.2 _ ((eq _).mp ha)⟩) b
      (Finset.mem_inter.mpr ⟨p.2.2 _ hb,q.2.2 _ ((eq _).mp hb)⟩))
  · exact (p.1 ((neg _).mpr q.1)).elim

def operand {n} (t : Term (Fin n)) (q : GatePin n) :=
  q.1 = t.2.1.1 ∨ q.1 = t.2.2.1

theorem prof_source {n} {s : Finset (Fin n)} {q : GatePin n} {v : Signals (Fin n)}
    (p : profile s (pinTrue v q)) : ∃ k, q.1 = some (.inr k) := by
  obtain ⟨a,b,ne,ha,hb⟩ := p.2.1
  apply gate_source (fun _ => Iff.rfl)
  refine ⟨⟨_,ha⟩,⟨_,p.1⟩,Or.inl p.1,fun c => ?_⟩
  by_cases eq : c = a
  · exact ⟨_,hb,by simp [point,eq,ne]⟩
  · exact ⟨_,ha,by simp [point,eq]⟩


theorem select_second {n} {s : Finset (Fin n)} {v : Signals (Fin n)} {q : GatePin n}
    {t : Term (Fin n)} {k : ℕ} (src : q.1 = some (.inr k))
    (node : ∀ x, v k x = termVal x (fun j => v j x) t)
    (spec : ∀ x, hit s x ↔ pinTrue v q x) (big : 3 ≤ s.card) (dis : disjunction q t = true) :
    ∃ a : GatePin n, operand t a ∧ profile s (pinTrue v a) ∧ ∀ x, pinTrue v a x → hit s x := by
  let l := negBy true t.2.1
  let r := negBy true t.2.2
  have f x : hit s x ↔ pinTrue v l x ∨ pinTrue v r x := by
    simpa only [dis,ite_true] using (spec x).trans (oriented_gate src node x)
  have mk (a : GatePin n) (op : operand t a) (two : twoSingles (pinTrue v a))
      (inc : ∀ x, pinTrue v a x → hit s x) :
      ∃ a : GatePin n, operand t a ∧ profile s (pinTrue v a) ∧ ∀ x, pinTrue v a x → hit s x :=
    ⟨a,op,⟨fun h => hit_zero _ (inc _ h),two,fun b h => (hit_point _ _).mp (inc _ h)⟩,inc⟩
  rcases cover_three big f with h | h
  · exact mk l (Or.inl rfl) h (fun x h => (f x).mpr (Or.inl h))
  · exact mk r (Or.inr rfl) h (fun x h => (f x).mpr (Or.inr h))

theorem counted_profiles {n} {I : Type} [Fintype I] {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {v : Signals (Fin n)} {K : Finset ℕ} {o : I → GatePin n} {idx : I → ℕ}
    {a : largeRows S → GatePin n} {j : largeRows S → ℕ}
    (os : ∀ i, (o i).1 = some (.inr (idx i))) (om : ∀ i, idx i ∈ K)
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (ps : ∀ b, (a b).1 = some (.inr (j b))) (pm : ∀ b, j b ∈ K)
    (lt : ∀ b, j b < idx b.val) (prof : ∀ b, profile (S b.val) (pinTrue v (a b))) :
    (K.filter (fun k => ¬ chargedAt idx j k)).card + Fintype.card I + Fintype.card (largeRows S) = K.card := by
  classical
  let f : I ⊕ largeRows S → ℕ := Sum.elim idx j
  have op i := row_profile (hs i) (spec i)
  have dis (b : largeRows S) (i : I) (e : j b = idx i) : False := by
    have same := profile_owner pair (prof b) (op i) (same_source v (by rw [ps,os,e]))
    have h := lt b
    rw [same,e] at h
    omega
  have inj : Function.Injective f := by
    intro u w e
    rcases u with i | i <;> rcases w with l | l <;> dsimp [f] at e
    · exact congrArg Sum.inl (profile_owner pair (op i) (op l) (same_source v (by rw [os,os,e])))
    · exact (dis l i e.symm).elim
    · exact (dis i l e).elim
    · exact congrArg Sum.inr (Subtype.ext (profile_owner pair (prof i) (prof l)
        (same_source v (by rw [ps,ps,e]))))
  have eq : K.filter (chargedAt idx j) = Finset.univ.image f := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,rfl⟩ | ⟨b,rfl⟩⟩
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr b,rfl⟩
    · rintro ⟨i | b,rfl⟩
      · exact ⟨om i,Or.inl ⟨i,rfl⟩⟩
      · exact ⟨pm b,Or.inr ⟨b,rfl⟩⟩
  have h := Finset.card_filter_add_card_filter_not (s := K) (chargedAt idx j)
  rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_sum] at h
  omega

theorem zero_match {n} {P Q : Test n} (r : related P Q)
    (zp : ¬ P (fun _ => false)) (zq : ¬ Q (fun _ => false)) : ∀ x, P x ↔ Q x := by
  rcases r with eq | neg
  · exact eq
  · exact (zp ((neg _).mpr zq)).elim

def zeroSign {n} (P : Test n) (x : Input n) := ¬ (P x ↔ P (fun _ => false))

theorem zero_rel {n} (P : Test n) : related P (zeroSign P) := by
  by_cases z : P (fun _ => false)
  · exact Or.inr (by simp [zeroSign,z])
  · exact Or.inl (by simp [zeroSign,z])

theorem zero_zero {n} (P : Test n) : ¬ zeroSign P (fun _ => false) := by simp [zeroSign]

theorem zero_transfer {n} {P Q : Test n} (rel : related P Q) (x : Input n) :
    zeroSign P x ↔ zeroSign Q x := by
  rcases rel with p | p <;> simp [zeroSign,p,not_iff_not]

def atoms {n} (P : Test n) [DecidablePred (fun a => P (point a))] :=
  Finset.univ.filter (fun a => P (point a))

theorem atoms_eq {n} {P Q : Test n} (eq : ∀ x, P x ↔ Q x) : atoms P = atoms Q := by
  ext a
  simpa [atoms] using eq (point a)

theorem atoms_or {n} {P U W : Test n} (f : ∀ x, P x ↔ U x ∨ W x) : atoms P = atoms U ∪ atoms W := by
  ext a
  simpa [atoms] using f (point a)

theorem raw_small {n} {v : Signals (Fin n)} {q : GatePin n} (raw : ∀ k, q.1 ≠ some (.inr k))
    (z : ¬ pinTrue v q (fun _ => false)) : (atoms (pinTrue v q)).card ≤ 1 := by
  obtain ⟨T,sz,rel⟩ := raw_shape v q raw
  have eq : atoms (pinTrue v q) = T := by
    ext a
    simpa [atoms,hit_point] using positive rel z (point a)
  exact eq ▸ sz

def rawPin {n} (q : GatePin n) := ∀ k, q.1 ≠ some (.inr k)

section

variable {n : ℕ} {I : Type} {S : I → Finset (Fin n)}
variable {K : Finset ℕ} {v : Signals (Fin n)} {g : ℕ → Term (Fin n)} {o : I → GatePin n}
variable {idx : I → ℕ} {j : largeRows S → ℕ} {pin : largeRows S → GatePin n}
variable (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i l, i ≠ l → (S i ∩ S l).card ≤ 1)
variable (src : ∀ i, (o i).1 = some (.inr (idx i))) (valid : ∀ i, idx i ∈ K)
variable (ok : ∀ k ∈ K, TermOk K k (g k))
variable (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun l => v l x) (g k))
variable (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
variable (early : ∀ b, j b < idx b.val) (jm : ∀ b, j b ∈ K)
variable (ps : ∀ b, (pin b).1 = some (.inr (j b)))
variable (prof : ∀ b, profile (S b.val) (pinTrue v (pin b)))
variable (down : ∀ b x, pinTrue v (pin b) x → hit (S b.val) x)
variable {e : ℕ} (cov : ∀ k ∈ K, chargedAt idx j k ∨ k = e)

include hs src spec early ps prof in
theorem earlier_profile (b : largeRows S) {q : GatePin n} (pq : Prior K (j b) q)
    {k} (sk : q.1 = some (.inr k)) (h : chargedAt idx j k) :
    ∃ i, i ≠ b.val ∧ profile (S i) (zeroSign (pinTrue v q)) := by
  have transfer {i} (r : GatePin n) (eq : r.1 = q.1) (p : profile (S i) (pinTrue v r)) :
      profile (S i) (zeroSign (pinTrue v q)) := by
    have e := zero_match (rel_trans (related_swap (zero_rel _)) (same_source v eq.symm)) (zero_zero _) p.1
    obtain ⟨a,c,ne,ha,hc⟩ := p.2.1
    exact ⟨zero_zero _,⟨a,c,ne,(e _).mpr ha,(e _).mpr hc⟩,fun a h => p.2.2 a ((e _).mp h)⟩
  rcases h with ⟨i,rfl⟩ | ⟨c,rfl⟩
  · refine ⟨i,?_,transfer (o i) ((src i).trans sk.symm) (row_profile (hs i) (spec i))⟩
    intro eq
    have h := (pq _ sk).2
    have := early b
    rw [eq] at h
    omega
  · refine ⟨c.val,?_,transfer (pin c) ((ps c).trans sk.symm) (prof c)⟩
    intro eq
    have h := (pq _ sk).2
    rw [show c = b from Subtype.ext eq] at h
    omega


include hs pair src spec ps prof cov in
theorem owned_input {i} {q : GatePin n} (iq : Inside K q) (z : ¬ pinTrue v q (fun _ => false))
    (inc : ∀ x, pinTrue v q x → hit (S i) x) :
    rawPin q ∨ q.1 = some (.inr e) ∨ q.1 = some (.inr (idx i)) ∨
      ∃ b : largeRows S, b.val = i ∧ q.1 = some (.inr (j b)) := by
  by_cases raw : rawPin q
  · exact Or.inl raw
  unfold rawPin at raw
  push Not at raw
  obtain ⟨k,sk⟩ := raw
  have own {l} {a : GatePin n} (eq : a.1 = q.1) (p : profile (S l) (pinTrue v a)) : l = i := by
    have same := zero_match (same_source v eq) p.1 z
    obtain ⟨a,b,ne,pa,pb⟩ := p.2.1
    by_contra diff
    exact ne (Finset.card_le_one.mp (pair l i diff) a
      (Finset.mem_inter.mpr ⟨p.2.2 _ pa,(hit_point _ _).mp (inc _ ((same _).mp pa))⟩) b
      (Finset.mem_inter.mpr ⟨p.2.2 _ pb,(hit_point _ _).mp (inc _ ((same _).mp pb))⟩))
  rcases cov k (iq _ sk) with (⟨l,rfl⟩ | ⟨b,rfl⟩) | rfl
  · have eq := own ((src l).trans sk.symm) (row_profile (hs l) (spec l))
    exact Or.inr (Or.inr (Or.inl (eq ▸ sk)))
  · exact Or.inr (Or.inr (Or.inr ⟨b,own ((ps b).trans sk.symm) (prof b),sk⟩))
  · exact Or.inr (Or.inl sk)

include hs pair src spec early ps prof cov in
theorem own_second_input {b : largeRows S} {q : GatePin n} (pq : Prior K (j b) q)
    (z : ¬ pinTrue v q (fun _ => false)) (inc : ∀ x, pinTrue v q x → hit (S b.val) x) :
    rawPin q ∨ q.1 = some (.inr e) := by
  rcases owned_input hs pair src spec ps prof cov (fun k sk => (pq k sk).1) z inc with h | h | h | ⟨c,eq,sc⟩
  · exact Or.inl h
  · exact Or.inr h
  · have := (pq _ h).2
    have := early b
    omega
  · have := (pq _ sc).2
    rw [show c = b from Subtype.ext eq] at this
    omega

include hs pair src spec ps prof cov in
theorem own_out_input {i : I} {q : GatePin n} (pq : Prior K (idx i) q)
    (z : ¬ pinTrue v q (fun _ => false)) (inc : ∀ x, pinTrue v q x → hit (S i) x) :
    rawPin q ∨ q.1 = some (.inr e) ∨ ∃ b : largeRows S, b.val = i ∧ q.1 = some (.inr (j b)) := by
  rcases owned_input hs pair src spec ps prof cov (fun k sk => (pq k sk).1) z inc with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (Nat.lt_irrefl _ (pq _ h).2).elim
  · exact Or.inr (Or.inr h)

def orLeft {n} (t : Term (Fin n)) := negBy true t.2.1
def orRight {n} (t : Term (Fin n)) := negBy true t.2.2

include hs pair src ok node spec early jm ps prof down cov in
theorem second_disj_data (b : largeRows S) (dis : disjunction (pin b) (g (j b)) = true) :
    let l := orLeft (g (j b))
    let r := orRight (g (j b))
    (∀ x, pinTrue v (pin b) x ↔ pinTrue v l x ∨ pinTrue v r x) ∧
    (rawPin l ∨ l.1 = some (.inr e)) ∧ (rawPin r ∨ r.1 = some (.inr e)) := by
  have f x : pinTrue v (pin b) x ↔ pinTrue v (orLeft (g (j b))) x ∨ pinTrue v (orRight (g (j b))) x := by
    simpa only [orLeft,orRight,dis,ite_true] using oriented_gate (ps b) (node _ (jm b)) x
  refine ⟨f,?_,?_⟩
  · exact own_second_input hs pair src spec early ps prof cov (ok _ (jm b)).1
      (fun h => (prof b).1 ((f _).mpr (Or.inl h))) (fun x h => down b x ((f x).mpr (Or.inl h)))
  · exact own_second_input hs pair src spec early ps prof cov (ok _ (jm b)).2
      (fun h => (prof b).1 ((f _).mpr (Or.inr h))) (fun x h => down b x ((f x).mpr (Or.inr h)))

variable (disj : ∀ i, orientedOr o g idx i)
include hs pair src valid ok node spec ps prof cov disj in
theorem output_disj_data (i : I) :
    let l := orLeft (g (idx i))
    let r := orRight (g (idx i))
    let allowed (q : GatePin n) := rawPin q ∨ q.1 = some (.inr e) ∨
      ∃ b : largeRows S, b.val = i ∧ q.1 = some (.inr (j b))
    (∀ x, hit (S i) x ↔ pinTrue v l x ∨ pinTrue v r x) ∧ allowed l ∧ allowed r := by
  have h := disj i
  unfold orientedOr at h
  have f x : hit (S i) x ↔ pinTrue v (orLeft (g (idx i))) x ∨ pinTrue v (orRight (g (idx i))) x := by
    simpa only [orLeft,orRight,h,ite_true] using (spec i x).trans (oriented_gate (src i) (node _ (valid i)) x)
  refine ⟨f,?_,?_⟩
  · exact own_out_input hs pair src spec ps prof cov (ok _ (valid i)).1
      (fun hh => hit_zero _ ((f _).mpr (Or.inl hh))) (fun x hh => (f x).mpr (Or.inl hh))
  · exact own_out_input hs pair src spec ps prof cov (ok _ (valid i)).2
      (fun hh => hit_zero _ ((f _).mpr (Or.inr hh))) (fun x hh => (f x).mpr (Or.inr hh))

def holeTest {n} (v : Signals (Fin n)) (e : ℕ) := zeroSign (pinTrue v (gpin e))

theorem hole_eq {a : GatePin n} (eq : a.1 = some (.inr e)) (z : ¬ pinTrue v a (fun _ => false)) :
    ∀ x, pinTrue v a x ↔ holeTest v e x :=
  zero_match (rel_trans (same_source v (show a.1 = (gpin e).1 from eq)) (zero_rel _)) z (zero_zero _)

theorem atoms_hit (s : Finset (Fin n)) : atoms (hit s) = s := by
  ext a
  simp [atoms,hit_point]

theorem changed_parent {P U W : Test n} (d : Bool)
    (f : ∀ x, P x ↔ if d then U x ∨ W x else U x ∧ W x) :
    atoms (zeroSign P) ⊆ atoms (zeroSign U) ∪ atoms (zeroSign W) := by
  intro a ha
  by_contra miss
  have hh : ¬ zeroSign U (point a) ∧ ¬ zeroSign W (point a) := by
    simpa [atoms] using miss
  have hu : U (point a) ↔ U (fun _ => false) := Classical.not_not.mp hh.1
  have hw : W (point a) ↔ W (fun _ => false) := Classical.not_not.mp hh.2
  have hp : zeroSign P (point a) := by simpa [atoms] using ha
  exact hp (by simp only [f,hu,hw])

include hs pair src spec early ps prof cov in
theorem prior_changes (b : largeRows S) {q : GatePin n} (pq : Prior K (j b) q)
    (ne : q.1 ≠ some (.inr e)) : ((atoms (zeroSign (pinTrue v q))) ∩ S b.val).card ≤ 1 := by
  by_cases ex : ∃ k, q.1 = some (.inr k)
  · obtain ⟨k,sk⟩ := ex
    have ch := (cov k (pq _ sk).1).resolve_right (fun eq => ne (eq ▸ sk))
    obtain ⟨i,ni,h⟩ := earlier_profile hs src spec early ps prof b pq sk ch
    apply le_trans (Finset.card_le_card _) (pair i b.val ni)
    intro a ha
    obtain ⟨act,mem⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_inter.mpr ⟨h.2.2 _ (by simpa [atoms] using act),mem⟩
  · obtain ⟨T,sz,rel⟩ := raw_shape v q (by simpa using ex)
    have eq x : zeroSign (pinTrue v q) x ↔ hit T x := by
      simpa [zeroSign,hit_zero] using zero_transfer rel x
    rw [atoms_eq eq,atoms_hit]
    exact (Finset.card_le_card Finset.inter_subset_left).trans sz

include hs pair src ok node spec early ps prof cov in
theorem hole_changes (b : largeRows S) (he : e ∈ K) (lt : e < j b) :
    ((atoms (holeTest v e)) ∩ S b.val).card ≤ 2 := by
  let d := disjunction (gpin (n := n) e) (g e)
  let l := negBy d (g e).2.1
  let r := negBy d (g e).2.2
  have f x : pinTrue v (gpin e) x ↔ if d then pinTrue v l x ∨ pinTrue v r x
      else pinTrue v l x ∧ pinTrue v r x := oriented_gate (p := gpin e) rfl (node e he) x
  have small (q : GatePin n) (pq : Prior K e q) : ((atoms (zeroSign (pinTrue v q))) ∩ S b.val).card ≤ 1 :=
    prior_changes hs pair src spec early ps prof cov b (fun k sk => ⟨(pq _ sk).1,(pq _ sk).2.trans lt⟩)
      (fun sk => (Nat.lt_irrefl e) (pq _ sk).2)
  have sub : atoms (holeTest v e) ∩ S b.val ⊆
      (atoms (zeroSign (pinTrue v l)) ∩ S b.val) ∪ (atoms (zeroSign (pinTrue v r)) ∩ S b.val) := by
    intro a ha
    obtain ⟨act,mem⟩ := Finset.mem_inter.mp ha
    rcases Finset.mem_union.mp (changed_parent d f act) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,mem⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h,mem⟩)
  have cap := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have hl := small l (ok _ he).1
  have hr := small r (ok _ he).2
  omega

include hs pair src ok node spec early jm ps prof cov in
theorem and_second_small (b : largeRows S) (hd : disjunction (pin b) (g (j b)) = false) :
    (atoms (pinTrue v (pin b))).card ≤ 2 := by
  let t := g (j b)
  have f x : pinTrue v (pin b) x ↔ pinTrue v t.2.1 x ∧ pinTrue v t.2.2 x := by
    simpa only [hd,Bool.false_eq_true,ite_false,negBy,Bool.false_xor,Prod.eta] using
      oriented_gate (ps b) (node _ (jm b)) x
  have small (q : GatePin n) (pq : Prior K (j b) q) (z : ¬ pinTrue v q (fun _ => false))
      (inc : ∀ x, pinTrue v (pin b) x → pinTrue v q x) : (atoms (pinTrue v (pin b))).card ≤ 2 := by
    have sub : atoms (pinTrue v (pin b)) ⊆ atoms (zeroSign (pinTrue v q)) ∩ S b.val := by
      intro a ha
      have h : pinTrue v (pin b) (point a) := by simpa [atoms] using ha
      exact Finset.mem_inter.mpr ⟨by simpa [atoms,zeroSign,z] using inc _ h,(prof b).2.2 _ h⟩
    apply (Finset.card_le_card sub).trans
    by_cases eq : q.1 = some (.inr e)
    · have same := zero_transfer (same_source v (show q.1 = (gpin e).1 from eq))
      rw [atoms_eq same]
      exact hole_changes hs pair src ok node spec early ps prof cov b (pq _ eq).1 (pq _ eq).2
    · exact (prior_changes hs pair src spec early ps prof cov b pq eq).trans (by decide)
  by_cases h : pinTrue v t.2.1 (fun _ => false)
  · exact small _ (ok _ (jm b)).2 (fun w => (prof b).1 ((f _).mpr ⟨h,w⟩))
      (fun x w => ((f x).mp w).2)
  · exact small _ (ok _ (jm b)).1 h (fun x w => ((f x).mp w).1)

def supplies {n} (K : Finset ℕ) (v : Signals (Fin n)) (e : ℕ) (s : Finset (Fin n)) :=
  e ∈ K ∧ 2 ≤ (atoms (holeTest v e)).card ∧ atoms (holeTest v e) ⊆ s

theorem raw_or_spare_small {s : Finset (Fin n)} {q : GatePin n} (iq : Inside K q)
    (inc : ∀ x, pinTrue v q x → hit s x) (al : rawPin q ∨ q.1 = some (.inr e))
    (no : ¬ supplies K v e s) : (atoms (pinTrue v q)).card ≤ 1 := by
  have z := fun h => hit_zero _ (inc _ h)
  rcases al with raw | eq
  · exact raw_small raw z
  · have same := hole_eq eq z
    rw [atoms_eq same]
    by_contra! big
    apply no
    refine ⟨iq _ eq,big,?_⟩
    intro a ha
    exact (hit_point _ _).mp (inc _ ((same _).mpr (by simpa [atoms] using ha)))

include hs pair src ok node spec early jm ps prof down cov in
theorem second_small (b : largeRows S) (no : ¬ supplies K v e (S b.val)) :
    (atoms (pinTrue v (pin b))).card ≤ 2 := by
  cases hd : disjunction (pin b) (g (j b)) with
  | false => exact and_second_small hs pair src ok node spec early jm ps prof cov b hd
  | true =>
    obtain ⟨f,al,ar⟩ := second_disj_data hs pair src ok node spec early jm ps prof down cov b hd
    have inside {q : GatePin n} (pq : Prior K (j b) q) : Inside K q := fun k sk => (pq k sk).1
    have left := raw_or_spare_small (q := orLeft (g (j b))) (inside (ok _ (jm b)).1)
      (fun x h => down b x ((f x).mpr (Or.inl h))) al no
    have right := raw_or_spare_small (q := orRight (g (j b))) (inside (ok _ (jm b)).2)
      (fun x h => down b x ((f x).mpr (Or.inr h))) ar no
    rw [atoms_or f]
    exact (Finset.card_union_le ..).trans (by omega)

theorem union_bound {L R A : Finset (Fin n)} (ca : A.card ≤ 2)
    (cl : L.card ≤ 1 ∨ L = A) (cr : R.card ≤ 1 ∨ R = A) : (L ∪ R).card ≤ 3 := by
  have le := Finset.card_union_le L R
  rcases cl with h | rfl <;> rcases cr with h' | rfl
  all_goals first | omega | simpa using ca.trans (by decide : 2 ≤ 3)

include hs pair src valid ok node spec early jm ps prof down cov disj in
theorem large_row_spare (b : largeRows S) (big : 4 ≤ (S b.val).card) : supplies K v e (S b.val) := by
  by_contra no
  obtain ⟨f,al,ar⟩ := output_disj_data hs pair src valid ok node spec ps prof cov disj b.val
  have ca := second_small hs pair src ok node spec early jm ps prof down cov b no
  have bound {q : GatePin n} (pq : Prior K (idx b.val) q)
      (allowed : rawPin q ∨ q.1 = some (.inr e) ∨
        ∃ c : largeRows S, c.val = b.val ∧ q.1 = some (.inr (j c)))
      (inc : ∀ x, pinTrue v q x → hit (S b.val) x) :
      (atoms (pinTrue v q)).card ≤ 1 ∨ atoms (pinTrue v q) = atoms (pinTrue v (pin b)) := by
    have small := raw_or_spare_small (fun k sk => (pq k sk).1) inc (e := e)
    rcases allowed with raw | eq | ⟨c,bc,sc⟩
    · exact Or.inl (small (Or.inl raw) no)
    · exact Or.inl (small (Or.inr eq) no)
    · obtain rfl : c = b := Subtype.ext bc
      exact Or.inr (atoms_eq (zero_match (same_source v (sc.trans (ps c).symm))
        (fun h => hit_zero _ (inc _ h)) (prof c).1))
  have h := union_bound ca
    (bound (q := orLeft _) (ok _ (valid b.val)).1 al (fun x h => (f x).mpr (Or.inl h)))
    (bound (q := orRight _) (ok _ (valid b.val)).2 ar (fun x h => (f x).mpr (Or.inr h)))
  rw [← atoms_or f, atoms_hit] at h
  omega

end

theorem spare_index {K : Finset ℕ} {C : ℕ → Prop} (h : (K.filter fun k => ¬ C k).card ≤ 1) :
    ∃ e, (∀ k ∈ K, C k ∨ k = e) ∧ (e ∈ K → 0 < (K.filter fun k => ¬ C k).card) := by
  classical
  by_cases pos : 0 < (K.filter fun k => ¬ C k).card
  · obtain ⟨e,cov⟩ := one_hole h
    exact ⟨e,cov,fun _ => pos⟩
  · refine ⟨K.sup id + 1,fun k hk => Or.inl ?_,?_⟩
    · by_contra nc
      exact pos (Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,nc⟩⟩)
    · intro hk
      have bad : K.sup id + 1 ≤ K.sup id := Finset.le_sup (f := id) hk
      omega

def quadRows {n m} (S : Fin m → Finset (Fin n)) := Finset.univ.filter (fun i => 4 ≤ (S i).card)

theorem reduced_bound {n m} {S : Fin m → Finset (Fin n)} {K v} (net : Realizes S K v)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (clean : irredundant K v) :
    tier S + min 2 (quadRows S).card ≤ K.card := by
  classical
  by_contra! short
  obtain ⟨g,o,ok,ends,node,spec⟩ := net
  let I := {i : Fin m // 2 ≤ (S i).card}
  let R (i : I) := S i.val
  let O (i : I) := o i.val
  have hs (i : I) : 2 ≤ (R i).card := i.property
  have pr (i j : I) (ne : i ≠ j) := pair i.val j.val (fun h => ne (Subtype.ext h))
  have sp (i : I) : ∀ x, hit (R i) x ↔ pinTrue v (O i) x := spec i.val
  choose idx src using fun i => gate_source (sp i) (sturdy_hit (hs i))
  have val i := ends i.val (idx i) (src i)
  have base : tier S = Fintype.card I + Fintype.card (largeRows R) := tier_count S
  have sz : K.card ≤ Fintype.card I + Fintype.card (largeRows R) + 1 := by omega
  have dis := one_spare_disj hs pr src val ok node sp clean sz
  choose pin op prof down using fun b : largeRows R =>
    select_second (src b.val) (node _ (val b.val)) (sp b.val) b.property (dis b.val)
  choose j ps using fun b => prof_source (prof b)
  have prior (b : largeRows R) : Prior K (idx b.val) (pin b) := by
    rcases op b with l | r
    · exact fun k sk => (ok _ (val b.val)).1 _ (l.symm.trans sk)
    · exact fun k sk => (ok _ (val b.val)).2 _ (r.symm.trans sk)
  have jm b := (prior b _ (ps b)).1
  have early b := (prior b _ (ps b)).2
  have count := counted_profiles hs pr src val sp ps jm early prof
  obtain ⟨e,cov,actual⟩ := spare_index (K := K) (C := chargedAt idx j) (by omega)
  have row (i : Fin m) (hi : i ∈ quadRows S) : supplies K v e (S i) := by
    have big := (Finset.mem_filter.mp hi).2
    let u : I := ⟨i,by omega⟩
    let b : largeRows R := ⟨u,by change 3 ≤ (S i).card; omega⟩
    exact large_row_spare hs pr src val ok node sp early jm ps prof down cov dis b big
  have one : (quadRows S).card ≤ 1 := Finset.card_le_one.mpr fun i hi l hl =>
    identify pair (row i hi).2.1 (row i hi).2.2 (row l hl).2.2
  by_cases ex : (quadRows S).Nonempty
  · obtain ⟨i,hi⟩ := ex
    have pos := actual (row i hi).1
    omega
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ex
    rw [empty,Finset.card_empty] at short
    omega

theorem net_quad {n m} {S : Fin m → Finset (Fin n)} {K v} (net : Realizes S K v)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) :
    tier S + min 2 (quadRows S).card ≤ K.card := by
  obtain ⟨J,le,reduced,clean⟩ := minimize K v net
  exact (reduced_bound reduced pair clean).trans le

theorem circuit_quad {n m} (S : Fin m → Finset (Fin n))
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (gates : List Gate) (out : Fin m → ℕ)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (spec : ∀ w (x : Fin n → Bool), Circuit.eval ⟨gates,out w⟩ (List.ofFn x) =
      decide (∃ a ∈ S w, x a = true)) :
    tier S + min 2 (quadRows S).card + PEqualNP.NotBracket.notCount ⟨gates,0⟩ ≤ gates.length := by
  classical
  let C : Circuit := ⟨gates,0⟩
  have fan : FanInTwo C := by
    intro g mem
    obtain ⟨ho,len⟩ := hg g mem
    refine ⟨?_,len⟩
    rcases ho with h | h | h <;> rw [h] <;> simp
  obtain ⟨gs,pins,ord,sz,bounds,valeq⟩ := signed_bridge n C fan
  obtain ⟨v,g,o,ok,ends,node,output⟩ := signed_support gs ord
    (fun i => pins (out i)) (fun i => bounds (out i))
  have good (i : Fin m) (x : Input n) : hit (S i) x ↔ pinTrue v (o i) x := by
    unfold pinTrue
    rw [← output]
    change _ ↔ pinVal (signedWires gs (List.ofFn x)) (pins (out i)) = true
    rw [valeq]
    change _ ↔ Circuit.eval ⟨gates,out i⟩ (List.ofFn x) = true
    simp [spec,hit]
  have run : Realizes S (Finset.range gs.length) v := ⟨g,o,ok,ends,node,good⟩
  have bound := net_quad run pair
  rw [Finset.card_range] at bound
  change gs.length + PEqualNP.NotBracket.notCount ⟨gates,0⟩ = gates.length at sz
  omega

end PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpquad_aux


namespace PEqualNP.Outside.L_meta_139298_aux

theorem L_meta_tmpquad : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, min 2 ((S w).card - 1)) + min 2 (Finset.univ.filter (fun i : Fin m => 4 ≤ (S i).card)).card + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  exact fun n m S => PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpquad_aux.circuit_quad (n := n) (m := m) S

end PEqualNP.Outside.L_meta_139298_aux

namespace PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfree_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmptriple_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpadjoin_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpquad_aux
open scoped BigOperators Classical

def drop {n m} (S : Fin m → Finset (Fin n)) (p : Fin n) (i : Fin m) := (S i).erase p

def floorBound {n m} (S : Fin m → Finset (Fin n)) (d : ℕ) :=
  ∀ {K v}, Realizes S K v → d ≤ K.card

def pairTerm {n} (p q : Fin n) (sign : Bool) : Term (Fin n) :=
  (!sign,(some (.inl p),true),(some (.inl q),true))

theorem pairTerm_val {n} {p q : Fin n} {v : Signals (Fin n)} {k : ℕ}
    {o : GatePin n} (src : o.1 = some (.inr k))
    (spec : ∀ x, hit {p,q} x ↔ pinTrue v o x) (x : Input n) :
    v k x = termVal x (fun l => v l x) (pairTerm p q o.2) := by
  have hi := spec x
  simp only [hit,Finset.mem_insert,Finset.mem_singleton,pinTrue,lit,src,
    Option.elim_some,Sum.elim_inr] at hi
  have equiv : (x p = true ∨ x q = true) ↔ Bool.xor o.2 (v k x) = true := by
    simpa [exists_or] using hi
  have calcval (c e l r : Bool) (h : (l = true ∨ r = true) ↔ Bool.xor c e = true) :
      e = Bool.xor (!c) (Bool.xor true l && Bool.xor true r) := by
    revert h
    cases c <;> cases e <;> cases l <;> cases r <;> decide
  exact calcval _ _ _ _ equiv

theorem deletion {n m} {S : Fin m → Finset (Fin n)} {p : Fin n} {w : Fin m}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (pw : p ∈ S w) (big : 3 ≤ (S w).card)
    (unique : ∀ i, p ∈ S i → 3 ≤ (S i).card → i = w)
    {d : ℕ} (next : floorBound (drop S p) d) :
    floorBound S (d + (liveRows S p).card) := by
  classical
  intro K v net
  obtain ⟨g,o,ok,ends,node,spec⟩ := net
  have hw : w ∈ liveRows S p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pw,by omega⟩
  let D := (liveRows S p).erase w
  have rows (i : D) : p ∈ S i.val ∧ (S i.val).card = 2 ∧ i.val ≠ w := by
    obtain ⟨ne,hi⟩ := Finset.mem_erase.mp i.property
    obtain ⟨hp,sz⟩ := (Finset.mem_filter.mp hi).2
    have small : ¬ 3 ≤ (S i.val).card := fun h => ne (unique _ hp h)
    exact ⟨hp,by omega,ne⟩
  have partner (i : D) : ∃ q, q ≠ p ∧ S i.val = {p,q} := by
    have sz : ((S i.val).erase p).card = 1 := by
      rw [Finset.card_erase_of_mem (rows i).1,(rows i).2.1]
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp sz
    have mem : q ∈ (S i.val).erase p := by simp [hq]
    exact ⟨q,(Finset.mem_erase.mp mem).1,by
      rw [← Finset.insert_erase (rows i).1,hq]⟩
  choose q qp row using partner
  have hs (i : D) : 2 ≤ (S i.val).card := (rows i).2.1.ge
  have pr (i j : D) (ne : i ≠ j) := pair i.val j.val (fun h => ne (Subtype.ext h))
  choose idx src using fun i : D => gate_source (spec i.val) (sturdy_hit (hs i))
  have inj : Function.Injective idx := by
    intro i j eq
    apply output_unique hs pr
    exact related_transfer (spec i.val) (spec j.val) (same_source v (by rw [src i,src j,eq]))
  let t (i : D) := pairTerm p (q i) (o i.val).2
  let g' k := if h : ∃ i, idx i = k then t h.choose else g k
  have norm (i : D) : g' (idx i) = t i := by
    have ex : ∃ j, idx j = idx i := ⟨i,rfl⟩
    simp only [g',dite_eq_left ex,inj ex.choose_spec]
  have ok' k (hk : k ∈ K) : TermOk K k (g' k) := by
    by_cases h : ∃ i, idx i = k
    · obtain ⟨i,rfl⟩ := h
      rw [norm]
      simp [t,pairTerm,TermOk,Prior]
    · simpa only [g',dite_eq_right h] using ok k hk
  have node' k (hk : k ∈ K) (x) : v k x = termVal x (fun j => v j x) (g' k) := by
    by_cases h : ∃ i, idx i = k
    · obtain ⟨i,rfl⟩ := h
      rw [norm]
      exact pairTerm_val (src i) (row i ▸ spec i.val) x
    · simpa only [g',dite_eq_right h] using node k hk x
  let x : Input n := fun a => decide (a ∉ S w)
  have miss : ¬ hit ((S w).erase p) x := by
    rintro ⟨a,ha,on⟩
    simp [x,Finset.mem_of_mem_erase ha] at on
  obtain ⟨j,hj,rj,change⟩ := detect ok' ends node' spec hw x miss
  have outq (i : D) : q i ∉ S w := by
    intro h
    have hi : q i ∈ S i.val := by simp [row i]
    exact qp i (Finset.card_le_one.mp (pair i.val w (rows i).2.2) _ (Finset.mem_inter.mpr ⟨hi,h⟩)
      _ (Finset.mem_inter.mpr ⟨(rows i).1,pw⟩))
  have diff (i : D) : idx i ≠ j := by
    rintro rfl
    apply change
    rw [node' _ hj,node' _ hj,norm]
    simp [t,pairTerm,termVal,lit,setBit,x,qp i,outq i]
  let readers := K.filter (fun k => reader p (g' k))
  let used := (Finset.univ : Finset D).image idx
  have sub : insert j used ⊆ readers := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact Finset.mem_filter.mpr ⟨hj,rj⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨ends _ _ (src i),Or.inl (by rw [norm]; rfl)⟩
  have fresh : j ∉ used := by
    rintro h
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    exact diff i eq
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem fresh,show used.card = D.card by
    simp [used,Finset.card_image_of_injective _ inj]] at count
  have removed : D.card = (liveRows S p).card - 1 := Finset.card_erase_of_mem hw
  have bound := next (restrict_net g' o ok' ends node' spec p).1
  have part := Finset.card_filter_add_card_filter_not (s := K) (p := fun k => reader p (g' k))
  dsimp only [readers] at count
  omega

def eligible {n m} (S : Fin m → Finset (Fin n)) (A : Finset (Fin n)) :=
  ∀ p ∈ A, ∀ i j, p ∈ S i → 3 ≤ (S i).card → p ∈ S j → 3 ≤ (S j).card → i = j

def rowCost {n} (s A : Finset (Fin n)) := min (s.card - 1) (2 + (s ∩ A).card)

def bound {n m} (S : Fin m → Finset (Fin n)) (A : Finset (Fin n)) :=
  (∑ i, rowCost (S i) A) + min 2 (Finset.univ.filter (fun i => 4 ≤ (S i \ A).card)).card

theorem eligible_drop {n m} {S : Fin m → Finset (Fin n)} {A : Finset (Fin n)}
    (h : eligible S A) (p : Fin n) : eligible (drop S p) A := by
  intro a ha i j ai bi aj bj
  exact h a ha i j (Finset.mem_of_mem_erase ai)
    (bi.trans (Finset.card_le_card (Finset.erase_subset ..))) (Finset.mem_of_mem_erase aj)
    (bj.trans (Finset.card_le_card (Finset.erase_subset ..)))

theorem bound_drop {n m} (S : Fin m → Finset (Fin n)) {A : Finset (Fin n)}
    {p : Fin n} (hp : p ∈ A) :
    bound S A ≤ bound (drop S p) A + (liveRows S p).card := by
  classical
  have dif (i : Fin m) : drop S p i \ A = S i \ A := by
    ext a
    simp only [drop,Finset.mem_sdiff,Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => h.2 (e ▸ hp),h.1⟩,h.2⟩⟩
  have sumle : (∑ i, rowCost (S i) A) ≤ (∑ i, rowCost (drop S p i) A) + (liveRows S p).card := by
    unfold liveRows
    rw [Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : p ∈ S i
    · have inter : (S i).erase p ∩ A = (S i ∩ A).erase p := by
        ext a
        simp
      have e := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi,hp⟩)
      simp only [rowCost,inter,drop,Finset.card_erase_of_mem hi,e,hi,true_and]
      split <;> omega
    · simp [drop,hi]
  unfold bound
  simp only [dif]
  omega

theorem base_bound {n m} (S : Fin m → Finset (Fin n)) (A : Finset (Fin n))
    (stop : ¬ ∃ i, 4 ≤ (S i).card ∧ ∃ p ∈ A, p ∈ S i) :
    bound S A ≤ tier S + min 2 (quadRows S).card := by
  classical
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro i _
    by_cases large : 4 ≤ (S i).card
    · have empty : S i ∩ A = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hi,ha⟩ := Finset.mem_inter.mp hp
        exact stop ⟨i,large,p,ha,hi⟩
      simp [rowCost,empty,min_comm]
    · unfold rowCost
      omega
  · apply min_le_min_left
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans
      (Finset.card_le_card Finset.sdiff_subset)⟩

theorem net_bound {n m} (S : Fin m → Finset (Fin n)) (A : Finset (Fin n))
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (good : eligible S A) :
    ∀ {K v}, Realizes S K v → bound S A ≤ K.card := by
  classical
  by_cases active : ∃ i, 4 ≤ (S i).card ∧ ∃ p ∈ A, p ∈ S i
  · obtain ⟨w,big,p,hp,pw⟩ := active
    have hw : w ∈ liveRows S p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pw,by omega⟩
    have decrease : price (drop S p) < price S := by
      have eq := price_erase S p
      change price (drop S p) + _ = _ at eq
      have pos := Finset.card_pos.mpr ⟨w,hw⟩
      omega
    have next : floorBound (drop S p) (bound (drop S p) A) :=
      fun {_ _} run => net_bound (drop S p) A (erased_pair pair p) (eligible_drop good p) run
    intro run
    exact (bound_drop S hp).trans (deletion pair pw (by omega : 3 ≤ (S w).card)
      (fun i hi bi => good p hp i w hi bi pw (by omega)) next run)
  · intro run
    exact (base_bound S A active).trans (net_quad run pair)
termination_by price S

theorem circuit_bound {n m} (S : Fin m → Finset (Fin n)) {d : ℕ} (h : floorBound S d)
 (gates : List Gate) (out : Fin m → ℕ)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (spec : ∀ w (x : Fin n → Bool), Circuit.eval ⟨gates,out w⟩ (List.ofFn x) =
      decide (∃ a ∈ S w, x a = true)) :
    d + PEqualNP.NotBracket.notCount ⟨gates,0⟩ ≤ gates.length := by
  classical
  let C : Circuit := ⟨gates,0⟩
  have fan : FanInTwo C := by
    intro g mem
    obtain ⟨ho,len⟩ := hg g mem
    refine ⟨?_,len⟩
    rcases ho with h | h | h <;> rw [h] <;> simp
  obtain ⟨gs,pins,ord,sz,bounds,valeq⟩ := signed_bridge n C fan
  obtain ⟨v,g,o,ok,ends,node,output⟩ := signed_support gs ord
    (fun i => pins (out i)) (fun i => bounds (out i))
  have good (i : Fin m) (x : Input n) : hit (S i) x ↔ pinTrue v (o i) x := by
    unfold pinTrue
    rw [← output]
    change _ ↔ pinVal (signedWires gs (List.ofFn x)) (pins (out i)) = true
    rw [valeq]
    change _ ↔ Circuit.eval ⟨gates,out i⟩ (List.ofFn x) = true
    simp [spec,hit]
  have run : Realizes S (Finset.range gs.length) v := ⟨g,o,ok,ends,node,good⟩
  have bound := h run
  rw [Finset.card_range] at bound
  change gs.length + PEqualNP.NotBracket.notCount ⟨gates,0⟩ = gates.length at sz
  omega

theorem eligible_full {n m} (S : Fin m → Finset (Fin n)) :
    eligible S (Finset.univ.filter (fun p : Fin n =>
      (Finset.univ.filter (fun i : Fin m => p ∈ S i ∧ 3 ≤ (S i).card)).card ≤ 1)) := by
  intro p hp i j hi bi hj bj
  apply Finset.card_le_one.mp (Finset.mem_filter.mp hp).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,bi⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,bj⟩

end PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfree_aux


namespace PEqualNP.Outside.L_meta_139298_aux

theorem L_meta_tmpfree : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, min ((S w).card - 1) (2 + (S w ∩ (Finset.univ.filter (fun p : Fin n => (Finset.univ.filter (fun i : Fin m => p ∈ S i ∧ 3 ≤ (S i).card)).card ≤ 1))).card)) + min 2 (Finset.univ.filter (fun w : Fin m => 4 ≤ (S w \ (Finset.univ.filter (fun p : Fin n => (Finset.univ.filter (fun i : Fin m => p ∈ S i ∧ 3 ≤ (S i).card)).card ≤ 1))).card)).card + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  intro n m S pair
  exact PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfree_aux.circuit_bound S
    (fun {_ _} run => PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfree_aux.net_bound S _ pair
      (PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfree_aux.eligible_full S) run)

end PEqualNP.Outside.L_meta_139298_aux

namespace PEqualNP.Outside.L_meta_139298_aux.L_meta_tmphalf_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmptriple_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpadjoin_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpquad_aux
open scoped BigOperators Classical

abbrev RowSet (n : ℕ) := Finset (Fin n)

def above {n} (s : RowSet n) (P : Test n) := ∀ x, hit s x → P x

def below {n} (s : RowSet n) (P : Test n) := ∀ x, P x → hit s x

def denotes {n} (v : Signals (Fin n)) (k : ℕ) (P : Test n) :=
  related (pinTrue v (gpin k)) P

theorem denotes_pin {n} {v : Signals (Fin n)} {q : GatePin n} {k : ℕ}
    (e : q.1 = some (.inr k)) : denotes v k (pinTrue v q) :=
  same_source v e.symm

theorem denotes_rel {n} {v : Signals (Fin n)} {k} {P Q : Test n}
    (p : denotes v k P) (q : denotes v k Q) : related P Q :=
  rel_trans (related_swap p) q

theorem common_sign {n} {P Q : Test n} (r : related P Q) {x : Input n}
    (p : P x) (q : Q x) : ∀ y, P y ↔ Q y := by
  rcases r with e | e
  · exact e
  · exact ((e x).mp p q).elim

theorem small_inter {n} (s : RowSet n) {t : RowSet n} (h : t.card ≤ 1) :
    (s ∩ t).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans h

theorem hit_off_iff {n} {s t : RowSet n} : hit s (off t) ↔ ¬ s ⊆ t := by
  simp [hit,off,Finset.subset_iff]

theorem hit_off_two {n} {s a b : RowSet n} (sz : 3 ≤ s.card)
    (ha : (s ∩ a).card ≤ 1) (hb : (s ∩ b).card ≤ 1) : hit s (off (a ∪ b)) := by
  rw [hit_off_iff]
  intro h
  have sub : s ⊆ (s ∩ a) ∪ (s ∩ b) := fun x mem => by simpa [mem] using h mem
  have := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  omega

theorem hit_off_three {n} {s a b c : RowSet n} (sz : 4 ≤ s.card)
    (ha : (s ∩ a).card ≤ 1) (hb : (s ∩ b).card ≤ 1) (hc : (s ∩ c).card ≤ 1) :
    hit s (off (a ∪ b ∪ c)) := by
  rw [hit_off_iff]
  intro h
  have sub : s ⊆ (s ∩ a) ∪ (s ∩ b) ∪ (s ∩ c) := fun x mem => by simpa [mem] using h mem
  have := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have := Finset.card_union_le (s ∩ a) (s ∩ b)
  omega

theorem miss_off {n} {s t : RowSet n} (h : s ⊆ t) : ¬ hit s (off t) := by
  simpa only [hit_off_iff,not_not] using h

def allocated {I : Type} (can : I → ℕ → Prop) (i : I) (k : ℕ) :=
  ∃ h : ∃ j, can j k, h.choose = i

theorem allocate {I : Type} {can : I → ℕ → Prop} {i k} (h : can i k) :
    ∃ j, allocated can j k := ⟨_,⟨⟨i,h⟩,rfl⟩⟩

theorem allocated_can {I : Type} {can : I → ℕ → Prop} {i k} (h : allocated can i k) :
    can i k := by
  obtain ⟨a,rfl⟩ := h
  exact a.choose_spec

theorem allocated_unique {I : Type} {can : I → ℕ → Prop} {i j k}
    (a : allocated can i k) (b : allocated can j k) : i = j := by
  obtain ⟨h,rfl⟩ := a
  obtain ⟨h',rfl⟩ := b
  rfl

theorem allocate_only {I : Type} {can : I → ℕ → Prop} {i k}
    (h : can i k) (uniq : ∀ j, can j k → j = i) : allocated can i k := by
  obtain ⟨j,hj⟩ := allocate h
  exact uniq j (allocated_can hj) ▸ hj

theorem count_bins {I : Type} [Fintype I] {K : Finset ℕ} (bin : I → Finset ℕ)
    (sub : ∀ i, bin i ⊆ K) (unique : ∀ i j k, k ∈ bin i → k ∈ bin j → i = j) :
    (∑ i, (bin i).card) ≤ K.card := by
  classical
  have h : (Finset.univ : Finset I).biUnion bin ⊆ K := by
    intro k hk
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hk
    exact sub i hi
  rw [← Finset.card_biUnion (fun i _ j _ ne => Finset.disjoint_left.mpr
    (fun {k} hi hj => ne (unique i j k hi hj)))]
  exact Finset.card_le_card h

theorem overlap_witness {n} {I : Type} {S : I → RowSet n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) {i j : I} {P Q : Test n}
    (two : twoSingles P) (di : below (S i) P) (dj : below (S j) Q)
    (imp : ∀ x, P x → Q x) : i = j := by
  obtain ⟨a,b,ne,ha,hb⟩ := two
  by_contra diff
  have both (c) (hc : P (point c)) : c ∈ S i ∩ S j :=
    Finset.mem_inter.mpr ⟨(hit_point ..).mp (di _ hc),(hit_point ..).mp (dj _ (imp _ hc))⟩
  exact ne (Finset.card_le_one.mp (pair i j diff) a (both _ ha) b (both _ hb))

theorem oriented_pair {n} {v : Signals (Fin n)} {k} {p : GatePin n} {g : Term (Fin n)}
    (ps : p.1 = some (.inr k)) (node : ∀ x, v k x = termVal x (fun j => v j x) g)
    {K : Finset ℕ} (ok : TermOk K k g) :
    ∃ u w : GatePin n, Prior K k u ∧ Prior K k w ∧
      (∀ x, pinTrue v p x ↔ if disjunction p g then pinTrue v u x ∨ pinTrue v w x
        else pinTrue v u x ∧ pinTrue v w x) :=
  ⟨negBy (disjunction p g) g.2.1,negBy (disjunction p g) g.2.2,ok.1,ok.2,oriented_gate ps node⟩

def highCan {n} {I : Type} (S : I → RowSet n) (C : I → Prop) (v : Signals (Fin n))
    (spare : Finset ℕ) (i : I) (k : ℕ) :=
  C i ∧ k ∈ spare ∧ ∃ P, denotes v k P ∧ above (S i) P

def paid {I : Type} (can : I → ℕ → Prop) (i : I) := ∃ k, allocated can i k

section

variable {n : ℕ} {I : Type} {S : I → RowSet n} {C : I → Prop}
variable {v : Signals (Fin n)} {spare : Finset ℕ}
variable {A E : I → Test n}
variable (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
variable (big : ∀ i, C i → 3 ≤ (S i).card)
variable (outAnd : ∀ i, C i → ∀ x, hit (S i) x ↔ A i x ∧ E i x)
variable (aoff : ∀ i, C i → ¬ A i (off (S i)))
variable (mask : ∀ i, C i → ∃ k ∈ spare, denotes v k (E i))

abbrev pending {n} {I : Type} (S : I → RowSet n) (C : I → Prop)
    (v : Signals (Fin n)) (spare : Finset ℕ) (i : I) :=
  C i ∧ ¬ paid (highCan S C v spare) i

include big outAnd mask in
theorem companion {i} (hi : pending S C v spare i) :
    ∃ j, C j ∧ paid (highCan S C v spare) j ∧
      ∀ x, hit (S j) x → E i x := by
  obtain ⟨k,hk,ek⟩ := mask i hi.1
  have dom : above (S i) (E i) := fun x h => ((outAnd i hi.1 x).mp h).2
  obtain ⟨j,hj⟩ := allocate (can := highCan S C v spare) ⟨hi.1,hk,E i,ek,dom⟩
  obtain ⟨cj,_,P,pk,pdom⟩ := allocated_can hj
  have align := common_sign (denotes_rel pk ek) (pdom _ (hit_one (by have := big j cj; omega)))
    (dom _ (hit_one (by have := big i hi.1; omega)))
  exact ⟨j,cj,⟨k,hj⟩,fun x h => (align x).mp (pdom x h)⟩

def admissible {n} {I : Type} (S : I → RowSet n) (C : I → Prop)
    (can : I → ℕ → Prop) (i : I) (T : RowSet n) :=
  T.card ≤ 1 ∨ ∃ j, j ≠ i ∧ (¬ C j ∨ ¬ paid can j) ∧ T = S j

include pair in
theorem admissible_inter {i j} {T : RowSet n}
    (h : admissible S C (highCan S C v spare) i T)
    (ok : j = i ∨ (C j ∧ paid (highCan S C v spare) j)) :
    (S j ∩ T).card ≤ 1 := by
  rcases h with sm | ⟨l,ne,exc,rfl⟩
  · exact small_inter _ sm
  · apply pair
    rintro rfl
    rcases ok with e | ⟨cj,pj⟩
    · exact ne e
    · exact exc.elim (fun f => f cj) (fun f => f pj)

def blocked {n} {I : Type} (S : I → RowSet n) (C : I → Prop)
    (can : I → ℕ → Prop) (i : I) (P : Test n) :=
  ∃ T, admissible S C can i T ∧ ∀ R, admissible S C can i R → ¬ P (off (T ∪ R))

include pair big outAnd mask in
theorem pending_off {i j} (hi : pending S C v spare i)
    {R} (hr : admissible S C (highCan S C v spare) j R) :
    ¬ A i (off (S i ∪ R)) := by
  obtain ⟨l,cl,pl,el⟩ := companion big outAnd mask hi
  have diff : l ≠ i := fun e => hi.2 (e ▸ pl)
  have h := hit_off_two (big l cl) (pair l i diff) (admissible_inter pair hr (Or.inr ⟨cl,pl⟩))
  exact fun a => miss_off Finset.subset_union_left ((outAnd i hi.1 _).mpr ⟨a,el _ h⟩)

include pair big outAnd mask in
theorem both_pending_off {i j} (hi : pending S C v spare i) (hj : pending S C v spare j)
    : ¬ A i (off (S i ∪ S j)) ∧ ¬ A j (off (S i ∪ S j)) := by
  have one {u w} (hu : pending S C v spare u) (hw : pending S C v spare w) :
      ¬ A u (off (S u ∪ S w)) := by
    obtain ⟨l,cl,pl,el⟩ := companion big outAnd mask hu
    have dl : l ≠ u := fun e => hu.2 (e ▸ pl)
    have dw : l ≠ w := fun e => hw.2 (e ▸ pl)
    have h := hit_off_two (big l cl) (pair l u dl) (pair l w dw)
    exact fun a => miss_off Finset.subset_union_left ((outAnd u hu.1 _).mpr ⟨a,el _ h⟩)
  exact ⟨one hi hj,by simpa only [Finset.union_comm] using one hj hi⟩

include pair big outAnd in
theorem two_blockers {i} (ci : C i) {U W : Test n}
    (f : ∀ x, A i x ↔ U x ∨ W x)
    (bu : blocked S C (highCan S C v spare) i U)
    (bw : blocked S C (highCan S C v spare) i W) : False := by
  obtain ⟨T,ht,ut⟩ := bu
  obtain ⟨R,hr,wr⟩ := bw
  have hi := hit_off_two (big i ci) (admissible_inter pair ht (Or.inl rfl))
    (admissible_inter pair hr (Or.inl rfl))
  rcases (f _).mp (((outAnd i ci _).mp hi).1) with u | w
  · exact ut R hr u
  · exact wr T ht (by simpa only [Finset.union_comm] using w)

include pair big outAnd mask in
theorem block_low {i} (hi : pending S C v spare i) {P Q : Test n} {T : RowSet n}
    (low : below T Q) (shape : T.card ≤ 1 ∨ ∃ j, ¬ C j ∧ T = S j)
    (r : related P Q) (up : ∀ x, P x → A i x) : blocked S C (highCan S C v spare) i P := by
  have adm : admissible S C (highCan S C v spare) i T := by
    rcases shape with sm | ⟨j,dc,h⟩
    · exact Or.inl sm
    · exact Or.inr ⟨j,fun e => dc (e ▸ hi.1),Or.inl dc,h⟩
  rcases r with pos | neg
  · exact ⟨T,adm,fun _ _ hp => miss_off Finset.subset_union_left (low _ ((pos _).mp hp))⟩
  · obtain ⟨l,cl,pl,el⟩ := companion big outAnd mask hi
    have dl : l ≠ i := fun e => hi.2 (e ▸ pl)
    have get := hit_off_two (big l cl) (pair l i dl) (admissible_inter pair adm (Or.inr ⟨cl,pl⟩))
    let x := off (S i ∪ T)
    have nq : ¬ Q x := fun h => miss_off Finset.subset_union_right (low _ h)
    exact (miss_off Finset.subset_union_left ((outAnd i hi.1 x).mpr
      ⟨up x ((neg x).mpr nq),el x get⟩)).elim

include pair big outAnd aoff mask in
theorem block_high {i j} (hi : pending S C v spare i) (cj : C j) (ne : j ≠ i)
    {P Q : Test n} (r : related P Q) (dom : above (S j) Q)
    (kind : paid (highCan S C v spare) j ∨ Q = A j ∨ Q = hit (S j))
    (up : ∀ x, P x → A i x) : blocked S C (highCan S C v spare) i P := by
  rcases r with pos | neg
  · have get : hit (S j) (off (S i)) := hit_off_iff.mpr (by
      intro sub
      have le := pair j i ne
      rw [Finset.inter_eq_left.mpr sub] at le
      have := big j cj
      omega)
    exact (aoff i hi.1 (up _ ((pos _).mpr (dom _ get)))).elim
  · by_cases pj : paid (highCan S C v spare) j
    · refine ⟨∅,Or.inl (by simp),fun R hr hp => (neg _).mp hp (dom _ ?_)⟩
      exact hit_off_two (big j cj) (by simp) (admissible_inter pair hr (Or.inr ⟨cj,pj⟩))
    · have hj : pending S C v spare j := ⟨cj,pj⟩
      have no := (both_pending_off pair big outAnd mask hi hj)
      let x := off (S i ∪ S j)
      have nq : ¬ Q x := by
        rcases kind with bad | rfl | rfl
        · exact (pj bad).elim
        · exact no.2
        · exact miss_off Finset.subset_union_right
      exact (no.1 (up x ((neg x).mpr nq))).elim

variable {K : Finset ℕ} {ak : I → ℕ}
variable (gateA : ∀ i, C i → ∃ (u w : GatePin n) (d : Bool),
  Prior K (ak i) u ∧ Prior K (ak i) w ∧
  ∀ x, A i x ↔ if d then pinTrue v u x ∨ pinTrue v w x else pinTrue v u x ∧ pinTrue v w x)
variable (priorDom : ∀ i, C i → ∀ q : GatePin n, Prior K (ak i) q →
  above (S i) (pinTrue v q) → ∀ k, q.1 = some (.inr k) → k ∈ spare)
variable (priorType : ∀ i, C i → ∀ q : GatePin n, Prior K (ak i) q →
  ∀ k, q.1 = some (.inr k) → k ∈ spare ∨
    (∃ j, ¬ C j ∧ ∃ Q, denotes v k Q ∧ below (S j) Q) ∨
    ∃ j, C j ∧ j ≠ i ∧ (denotes v k (A j) ∨ denotes v k (hit (S j))))

include pair big outAnd aoff gateA priorDom in
theorem pending_or {i} (hi : pending S C v spare i) :
    ∃ u w : GatePin n, Prior K (ak i) u ∧ Prior K (ak i) w ∧
      ∀ x, A i x ↔ pinTrue v u x ∨ pinTrue v w x := by
  obtain ⟨u,w,d,pu,pw,f⟩ := gateA i hi.1
  cases d
  · simp only [Bool.false_eq_true,ite_false] at f
    have pick (q : GatePin n) (pq : Prior K (ak i) q) (dom : above (S i) (pinTrue v q))
        (no : ¬ pinTrue v q (off (S i))) : False := by
      have sz := big i hi.1
      obtain ⟨k,sk⟩ := gate_source (fun _ => Iff.rfl) (show sturdy (pinTrue v q) from
        ⟨⟨_,dom _ (hit_one (by omega))⟩,⟨_,no⟩,Or.inr (dom _ (hit_one (by omega))),
          fun a => ⟨_,dom _ (hit_except (by omega) a),by simp [off]⟩⟩)
      have can : highCan S C v spare i k :=
        ⟨hi.1,priorDom i hi.1 q pq dom k sk,_,denotes_pin sk,dom⟩
      apply hi.2
      refine ⟨k,allocate_only can (fun j hj => ?_)⟩
      by_contra ne
      obtain ⟨cj,_,Q,qk,dj⟩ := hj
      have bj := big j cj
      have eq := common_sign (denotes_rel qk (denotes_pin sk)) (dj _ (hit_one (by omega)))
        (dom _ (hit_one (by omega)))
      have get : hit (S j) (off (S i)) := hit_off_iff.mpr (by
        intro sub
        have le := pair j i ne
        rw [Finset.inter_eq_left.mpr sub] at le
        omega)
      exact no ((eq _).mp (dj _ get))
    have cover x (h : hit (S i) x) := (f x).mp (((outAnd i hi.1 x).mp h).1)
    by_cases l : pinTrue v u (off (S i))
    · exact (pick w pw (fun x h => (cover x h).2) (fun r => aoff i hi.1 ((f _).mpr ⟨l,r⟩))).elim
    · exact (pick u pu (fun x h => (cover x h).1) l).elim
  · exact ⟨u,w,pu,pw,by simpa using f⟩

include pair big outAnd aoff mask gateA priorDom priorType in
theorem high_count [Fintype I] :
    (Finset.univ.filter C).card ≤ spare.card := by
  classical
  let can := highCan S C v spare
  let J := {i : I // pending S C v spare i}
  choose u w pu pw f using fun i : J =>
    pending_or pair big outAnd aoff gateA priorDom i.property
  let uses (i : J) (q : GatePin n) := q = u i ∨ q = w i
  have sub (i : J) (q : GatePin n) (hq : uses i q) (x) (h : pinTrue v q x) : A i.val x := by
    rcases hq with rfl | rfl
    · exact (f i x).mpr (Or.inl h)
    · exact (f i x).mpr (Or.inr h)
  let priv (i : J) (k : ℕ) := k ∈ spare ∧ (¬ ∃ j, can j k) ∧
    ∀ j : J, ∀ q : GatePin n, uses j q → q.1 = some (.inr k) → j = i
  have classify (i : J) (q : GatePin n) (hq : uses i q) (pq : Prior K (ak i.val) q) :
      (∃ k, q.1 = some (.inr k) ∧ priv i k) ∨ blocked S C can i.val (pinTrue v q) := by
    have up := sub i q hq
    by_cases raw : rawPin q
    · obtain ⟨T,sz,rel⟩ := raw_shape v q raw
      exact Or.inr (block_low pair big outAnd mask i.property (fun _ h => h) (Or.inl sz) rel up)
    obtain ⟨k,sk⟩ : ∃ k, q.1 = some (.inr k) := by simpa [rawPin] using raw
    have rk := denotes_pin (v := v) sk
    rcases priorType _ i.property.1 q pq k sk with spareK | ⟨j,dj,Q,qk,dn⟩ | ⟨j,cj,ne,shape⟩
    · by_cases has : ∃ j, can j k
      · obtain ⟨j,hj⟩ := has
        obtain ⟨l,al⟩ := allocate hj
        obtain ⟨cl,_,Q,qk,dom⟩ := allocated_can al
        have pl : paid can l := ⟨k,al⟩
        have ne : l ≠ i.val := fun e => i.property.2 (e ▸ pl)
        exact Or.inr (block_high pair big outAnd aoff mask i.property cl ne
          (denotes_rel rk qk) dom (Or.inl pl) up)
      · by_cases unique : ∀ j : J, ∀ r, uses j r → (r : GatePin n).1 = some (.inr k) → j = i
        · exact Or.inl ⟨k,sk,spareK,has,unique⟩
        push Not at unique
        obtain ⟨j,r,hr,sr,ne⟩ := unique
        have different : j.val ≠ i.val := fun e => ne (Subtype.ext e)
        have rel := same_source v (sk.trans sr.symm)
        rcases rel with pos | neg
        · refine Or.inr ⟨S j.val,Or.inr ⟨j.val,different,Or.inr j.property.2,rfl⟩,?_⟩
          exact fun R hr' h => pending_off pair big outAnd mask j.property hr'
            (sub j r hr _ ((pos _).mp h))
        · have no := both_pending_off pair big outAnd mask i.property j.property
          exact (no.1 (up _ ((neg _).mpr (fun h => no.2 (sub j r hr _ h))))).elim
    · exact Or.inr (block_low pair big outAnd mask i.property dn (Or.inr ⟨j,dj,rfl⟩) (denotes_rel rk qk) up)
    · rcases shape with s | s
      · exact Or.inr (block_high pair big outAnd aoff mask i.property cj ne (denotes_rel rk s)
          (fun x h => ((outAnd j cj x).mp h).1) (Or.inr (Or.inl rfl)) up)
      · exact Or.inr (block_high pair big outAnd aoff mask i.property cj ne (denotes_rel rk s)
          (fun _ h => h) (Or.inr (Or.inr rfl)) up)
  have select (i : J) : ∃ k, priv i k ∧ ∃ q, uses i q ∧ q.1 = some (.inr k) := by
    rcases classify i (u i) (Or.inl rfl) (pu i) with ⟨k,sk,hk⟩ | bu
    · exact ⟨k,hk,u i,Or.inl rfl,sk⟩
    rcases classify i (w i) (Or.inr rfl) (pw i) with ⟨k,sk,hk⟩ | bw
    · exact ⟨k,hk,w i,Or.inr rfl,sk⟩
    exact (two_blockers pair big outAnd i.property.1 (f i) bu bw).elim
  let rows := Finset.univ.filter C
  have pick (i : ↥rows) : ∃ k ∈ spare, allocated can i.val k ∨
      ∃ h : pending S C v spare i.val, priv ⟨i.val,h⟩ k ∧ ∃ q, uses ⟨i.val,h⟩ q ∧ q.1 = some (.inr k) := by
    by_cases h : paid can i.val
    · obtain ⟨k,hk⟩ := h
      exact ⟨k,(allocated_can hk).2.1,Or.inl hk⟩
    · have p : pending S C v spare i.val := ⟨(Finset.mem_filter.mp i.property).2,h⟩
      obtain ⟨k,hk,ex⟩ := select ⟨i.val,p⟩
      exact ⟨k,hk.1,Or.inr ⟨p,hk,ex⟩⟩
  choose k km kh using pick
  have inj : Function.Injective k := by
    intro i j eq
    apply Subtype.ext
    have a := kh i
    rw [eq] at a
    rcases a with a | ⟨hi,pi,q,uq,sq⟩ <;> rcases kh j with b | ⟨hj,pj,r,ur,sr⟩
    · exact allocated_unique a b
    · exact (pj.2.1 ⟨i.val,allocated_can a⟩).elim
    · exact (pi.2.1 ⟨j.val,allocated_can b⟩).elim
    · exact congrArg (fun t : J => t.val) (pj.2.2 ⟨i.val,hi⟩ q uq sq)
  have le := Finset.card_le_card (s := Finset.univ.image k) (t := spare)
    (fun z hz => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz; exact km i)
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] using le

end

def conjunct {n} {I : Type} (S : I → RowSet n) (o : I → GatePin n)
    (g : ℕ → Term (Fin n)) (idx : I → ℕ) (i : I) :=
  3 ≤ (S i).card ∧ ¬ orientedOr o g idx i

section

variable {n : ℕ} {I : Type} {S : I → RowSet n} {K : Finset ℕ} {v : Signals (Fin n)}
variable {g : ℕ → Term (Fin n)} {o : I → GatePin n} {idx : I → ℕ}
variable (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
variable (src : ∀ i, (o i).1 = some (.inr (idx i))) (valid : ∀ i, idx i ∈ K)
variable (ok : ∀ k ∈ K, TermOk K k (g k))
variable (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
variable (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
variable (clean : irredundant K v)

include hs pair src valid ok node spec in
theorem high_parents (b : largeRows S) :
    let C := conjunct S o g idx
    ∃ (p w : GatePin n) (k : ℕ), p.1 = some (.inr k) ∧ Prior K (idx b.val) p ∧
      Prior K (idx b.val) w ∧ role S (fun i => ¬ C i) b.val (pinTrue v p) ∧
      (C b.val → ∀ x, hit (S b.val) x ↔ pinTrue v p x ∧ pinTrue v w x) := by
  let C := conjunct S o g idx
  obtain ⟨u,w,pu,pw,f⟩ := oriented_pair (src b.val) (node _ (valid b.val)) (ok _ (valid b.val))
  by_cases ci : C b.val
  · have hd := Bool.eq_false_iff.mpr ci.2
    have eq x : hit (S b.val) x ↔ pinTrue v u x ∧ pinTrue v w x := by
      simpa only [hd,Bool.false_eq_true,ite_false] using (spec b.val x).trans (f x)
    obtain ⟨P,which,st,cr⟩ := conj_choose (hs b.val) eq
    have finish (p r : GatePin n) (pp : Prior K (idx b.val) p) (pr : Prior K (idx b.val) r)
        (useP : P = pinTrue v p)
        (form : ∀ x, hit (S b.val) x ↔ pinTrue v p x ∧ pinTrue v r x) :
        ∃ (q w : GatePin n) (k : ℕ), q.1 = some (.inr k) ∧ Prior K (idx b.val) q ∧
          Prior K (idx b.val) w ∧ role S (fun i => ¬ C i) b.val (pinTrue v q) ∧
          (C b.val → ∀ x, hit (S b.val) x ↔ pinTrue v q x ∧ pinTrue v w x) := by
      subst P
      obtain ⟨k,sk⟩ := gate_source (fun _ => Iff.rfl) st
      exact ⟨p,r,k,sk,pp,pr,Or.inr ⟨not_not.mpr ci,cr⟩,fun _ => form⟩
    rcases which with e | e
    · exact finish u w pu pw e eq
    · exact finish w u pw pu e (fun x => (eq x).trans and_comm)
  · have hd : disjunction (o b.val) (g (idx b.val)) = true := by
      by_contra nh
      exact ci ⟨b.property,nh⟩
    have eq x : hit (S b.val) x ↔ pinTrue v u x ∨ pinTrue v w x := by
      simpa only [hd,ite_true] using (spec b.val x).trans (f x)
    obtain ⟨P,which,st,dr,_⟩ := pick_large (fun i => ¬ C i) hs pair ci b.property eq
    have finish (p : GatePin n) (pp : Prior K (idx b.val) p) (e : P = pinTrue v p) :
        ∃ (q w : GatePin n) (k : ℕ), q.1 = some (.inr k) ∧ Prior K (idx b.val) q ∧
          Prior K (idx b.val) w ∧ role S (fun i => ¬ C i) b.val (pinTrue v q) ∧
          (C b.val → ∀ x, hit (S b.val) x ↔ pinTrue v q x ∧ pinTrue v w x) := by
      subst P
      obtain ⟨k,sk⟩ := gate_source (fun _ => Iff.rfl) st
      exact ⟨p,w,k,sk,pp,pw,Or.inl ⟨ci,dr⟩,fun h => (ci h).elim⟩
    rcases which with e | e
    · exact finish u pu e
    · exact finish w pw e

include hs pair src valid spec in
theorem marked_count [Fintype I] {D : I → Prop} {dest : largeRows S → ℕ}
    {pin : largeRows S → GatePin n}
    (dv : ∀ b, dest b ∈ K) (early : ∀ b, dest b < idx b.val)
    (ps : ∀ b, (pin b).1 = some (.inr (dest b)))
    (roles : ∀ b, role S D b.val (pinTrue v (pin b))) :
    (K.filter (fun k => ¬ chargedAt idx dest k)).card + Fintype.card I +
      Fintype.card (largeRows S) = K.card := by
  classical
  have oi : Function.Injective idx := by
    intro i j e
    apply output_unique hs pair
    exact related_transfer (spec i) (spec j) (same_source v (by rw [src i,src j,e]))
  have pi : Function.Injective dest := by
    intro b c e
    apply Subtype.ext
    apply role_unique hs pair (roles b) (roles c)
    exact same_source v (by rw [ps b,ps c,e])
  have distinct (b : largeRows S) (i : I) : dest b ≠ idx i := by
    intro e
    have rel := same_source v (show (pin b).1 = (o i).1 by rw [ps b,src i,e])
    have same : b.val = i := (owner hs pair (hs i) (Finset.Subset.refl (S i)) (role_direction (roles b))
      (related_transfer (fun _ => Iff.rfl) (spec i) rel)).symm
    have lt := early b
    rw [same,e] at lt
    exact Nat.lt_irrefl _ lt
  let f : I ⊕ largeRows S → ℕ := Sum.elim idx dest
  have inj : Function.Injective f := by
    intro a b e
    rcases a with i | i <;> rcases b with j | j
    · exact congrArg Sum.inl (oi e)
    · exact (distinct j i e.symm).elim
    · exact (distinct i j e).elim
    · exact congrArg Sum.inr (pi e)
  have eq : K.filter (chargedAt idx dest) = Finset.univ.image f := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,rfl⟩ | ⟨b,rfl⟩⟩
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr b,rfl⟩
    · rintro ⟨i | b,rfl⟩
      · exact ⟨valid i,Or.inl ⟨i,rfl⟩⟩
      · exact ⟨dv b,Or.inr ⟨b,rfl⟩⟩
  have h := Finset.card_filter_add_card_filter_not (s := K) (chargedAt idx dest)
  rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_sum] at h
  omega

theorem role_dom_owner {n} {I : Type} {S : I → RowSet n} {D : I → Prop}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} (ni : ¬ D i) {P Q : Test n}
    (dom : above (S i) P) (rq : role S D j Q)
    (rel : related P Q) : i = j := by
  by_contra ne
  rcases rq with ⟨_,d⟩ | ⟨_,c⟩
  · rcases rel with pos | neg
    · exact miss_self _ (d.1 _ ((pos _).mp (dom _ (hit_other hs pair ne))))
    · obtain ⟨x,hq,hi⟩ := d.2.2 i ni
      exact (neg x).mp (dom x hi) hq
  · rcases rel with pos | neg
    · exact c.2 ((pos _).mp (dom _ (hit_other hs pair ne)))
    · exact (neg _).mp (dom _ (hit_one (hs i))) (c.1 _ (hit_one (hs j)))

include hs pair src valid ok node spec clean in
theorem high_net [Fintype I] :
    Fintype.card I + Fintype.card (largeRows S) +
      (Finset.univ.filter (conjunct S o g idx)).card ≤ K.card := by
  classical
  let C := conjunct S o g idx
  choose p w dest ps pp pw roleP ff using high_parents hs pair src valid ok node spec
  have dv b := (pp b _ (ps b)).1
  have early b := (pp b _ (ps b)).2
  let spare := K.filter (fun k => ¬ chargedAt idx dest k)
  have count := marked_count hs pair src valid spec dv early ps roleP
  let b (i : I) (ci : C i) : largeRows S := ⟨i,ci.1⟩
  let A (i : I) := if h : C i then pinTrue v (p (b i h)) else hit (S i)
  let E (i : I) := if h : C i then pinTrue v (w (b i h)) else hit (S i)
  let ak (i : I) := if h : C i then dest (b i h) else idx i
  have ae i (ci : C i) : A i = pinTrue v (p (b i ci)) := dite_eq_left ci
  have ee i (ci : C i) : E i = pinTrue v (w (b i ci)) := dite_eq_left ci
  have ke i (ci : C i) : ak i = dest (b i ci) := dite_eq_left ci
  have form i (ci : C i) (x) : hit (S i) x ↔ A i x ∧ E i x := by
    rw [ae i ci,ee i ci]
    exact ff (b i ci) ci x
  have arole i (ci : C i) : conjRole (S i) (A i) := by
    rcases roleP (b i ci) with ⟨bad,_⟩ | ⟨_,r⟩
    · exact (bad ci).elim
    · exact ae i ci ▸ r
  have rule i (ci : C i) (q : GatePin n) (dom : above (S i) (pinTrue v q)) k
      (sk : q.1 = some (.inr k)) (hk : k ∈ K) (lt : k < idx i) (notA : k ≠ dest (b i ci)) :
      k ∈ spare := by
    refine Finset.mem_filter.mpr ⟨hk,?_⟩
    rintro (⟨j,rfl⟩ | ⟨z,rfl⟩)
    · have eq := output_dominator hs pair dom (rel_trans (same_source v (sk.trans (src j).symm))
        (Or.inl fun x => (spec j x).symm))
      exact (Nat.ne_of_lt lt) (congrArg idx eq.symm)
    · have eq := role_dom_owner hs pair (not_not.mpr ci) dom (roleP z)
        (same_source v (sk.trans (ps z).symm))
      exact notA (congrArg dest (Subtype.ext eq.symm))
  have masks i (ci : C i) : ∃ k ∈ spare, denotes v k (E i) := by
    let z := b i ci
    have h := ff z ci
    obtain ⟨k,sk⟩ := dominator_source hs src valid spec clean (fun x => (h x).trans and_comm) (pp z)
    obtain ⟨hk,lt⟩ := pw z k sk
    have ne := different_parents hs src valid spec clean h (pp z)
    have diff : k ≠ dest z := fun e => ne ((ps z).trans (e ▸ sk.symm))
    exact ⟨k,rule i ci (w z) (fun x hh => ((h x).mp hh).2) k sk hk lt diff,
      ee i ci ▸ denotes_pin sk⟩
  have gate i (ci : C i) : ∃ (u r : GatePin n) (d : Bool), Prior K (ak i) u ∧
      Prior K (ak i) r ∧ ∀ x, A i x ↔ if d then pinTrue v u x ∨ pinTrue v r x
        else pinTrue v u x ∧ pinTrue v r x := by
    rw [ke i ci,ae i ci]
    obtain ⟨u,r,pu,pr,f⟩ := oriented_pair (ps (b i ci)) (node _ (dv _)) (ok _ (dv _))
    exact ⟨u,r,_,pu,pr,f⟩
  have dom i (ci : C i) (q : GatePin n) (pq : Prior K (ak i) q)
      (up : above (S i) (pinTrue v q)) k (sk : q.1 = some (.inr k)) : k ∈ spare := by
    obtain ⟨hk,lt⟩ := pq k sk
    rw [ke i ci] at lt
    exact rule i ci q up k sk hk (lt.trans (early _)) lt.ne
  have types i (ci : C i) (q : GatePin n) (pq : Prior K (ak i) q) k (sk : q.1 = some (.inr k)) :
      k ∈ spare ∨ (∃ j, ¬ C j ∧ ∃ Q, denotes v k Q ∧ below (S j) Q) ∨
      ∃ j, C j ∧ j ≠ i ∧ (denotes v k (A j) ∨ denotes v k (hit (S j))) := by
    obtain ⟨hk,lt⟩ := pq k sk
    rw [ke i ci] at lt
    by_cases ch : chargedAt idx dest k
    · rcases ch with ⟨j,rfl⟩ | ⟨z,rfl⟩
      · have dr : denotes v (idx j) (hit (S j)) :=
          rel_trans (denotes_pin (src j)) (Or.inl fun x => (spec j x).symm)
        by_cases cj : C j
        · refine Or.inr (Or.inr ⟨j,cj,?_,Or.inr dr⟩)
          intro eq
          subst j
          have := early (b i ci)
          change dest _ < idx i at this
          omega
        · exact Or.inr (Or.inl ⟨j,cj,_,dr,fun _ h => h⟩)
      · by_cases cj : C z.val
        · have same : z = b z.val cj := Subtype.ext rfl
          refine Or.inr (Or.inr ⟨z.val,cj,?_,Or.inl ?_⟩)
          · intro e
            exact lt.ne (congrArg dest (Subtype.ext e))
          · rw [ae z.val cj,← same]
            exact denotes_pin (ps z)
        · rcases roleP z with ⟨_,dr⟩ | ⟨bad,_⟩
          · exact Or.inr (Or.inl ⟨z.val,cj,_,denotes_pin (ps z),dr.1⟩)
          · exact (bad cj).elim
    · exact Or.inl (Finset.mem_filter.mpr ⟨hk,ch⟩)
  have cnt := high_count pair (fun i (h : C i) => h.1) form (fun i ci => (arole i ci).2)
    masks gate dom types
  change spare.card + _ + _ = _ at count
  change _ + _ + (Finset.univ.filter C).card ≤ _
  omega

end

def lowCan {n} {I : Type} (S : I → RowSet n) (v : Signals (Fin n))
    (K : Finset ℕ) (i : I) (k : ℕ) :=
  k ∈ K ∧ ∃ P, denotes v k P ∧ below (S i) P

def lowBin {n} {I : Type} (S : I → RowSet n) (v : Signals (Fin n))
    (K : Finset ℕ) (i : I) [DecidablePred (allocated (lowCan S v K) i)] :=
  K.filter (allocated (lowCan S v K) i)

theorem low_mark {n} {I : Type} {S : I → RowSet n} {v : Signals (Fin n)} {K : Finset ℕ}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) {i : I} {P : Test n} {k}
    (hk : k ∈ K) (pk : denotes v k P) (di : below (S i) P) (two : twoSingles P) :
    k ∈ lowBin S v K i := by
  refine Finset.mem_filter.mpr ⟨hk,allocate_only (can := lowCan S v K) ⟨hk,P,pk,di⟩ ?_⟩
  rintro j ⟨_,Q,qk,dj⟩
  have eq := zero_match (denotes_rel pk qk) (fun p => hit_zero _ (di _ p)) (fun q => hit_zero _ (dj _ q))
  exact (overlap_witness pair two di dj (fun x => (eq x).mp)).symm

def marks (out second : ℕ) := ({out,second} : Finset ℕ)

def wanted {n} (s : RowSet n) (out second : ℕ) :=
  (marks out second).card + if 4 ≤ s.card then 1 else 0

theorem atoms_two {n} {P : Test n} : 2 ≤ (atoms P).card ↔ twoSingles P := by
  unfold twoSingles
  change 1 < (atoms P).card ↔ _
  rw [Finset.one_lt_card]
  simp only [atoms,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,b,hb,ne⟩
    exact ⟨a,b,ne,ha,hb⟩
  · rintro ⟨a,b,ne,ha,hb⟩
    exact ⟨a,ha,b,hb,ne⟩

theorem cover_four {n} {s : RowSet n} {U V W : Test n} (big : 4 ≤ s.card)
    (eq : ∀ x, hit s x ↔ (U x ∨ V x) ∨ W x) : twoSingles U ∨ twoSingles V ∨ twoSingles W := by
  by_contra! bad
  have small {P : Test n} (no : ¬ twoSingles P) : (atoms P).card ≤ 1 := by
    have := mt atoms_two.mp no
    omega
  have le := small bad.1
  have le' := small bad.2.1
  have le'' := small bad.2.2
  have sub : s ⊆ atoms U ∪ atoms V ∪ atoms W := by
    intro a ha
    simpa [atoms,or_assoc] using (eq (point a)).mp ((hit_point ..).mpr ha)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have := Finset.card_union_le (atoms U) (atoms V)
  omega

theorem distinct_or_inputs {n} {K : Finset ℕ} {v : Signals (Fin n)} {k : ℕ} {u w : GatePin n}
    {s : RowSet n} (hs : 2 ≤ s.card) (pu : Prior K k u) (pw : Prior K k w)
    (form : ∀ x, hit s x ↔ pinTrue v u x ∨ pinTrue v w x) :
    ∃ l r : GatePin n, Prior K k l ∧ Prior K k r ∧ l.1 ≠ r.1 ∧
      ∀ x, hit s x ↔ pinTrue v l x ∨ pinTrue v r x := by
  by_cases e : u.1 = w.1
  · have pos := zero_match (same_source v e)
      (fun h => hit_zero s ((form _).mpr (Or.inl h))) (fun h => hit_zero s ((form _).mpr (Or.inr h)))
    have onlyU x : hit s x ↔ pinTrue v u x := by simpa only [← pos x,or_self] using form x
    obtain ⟨t,st⟩ := gate_source onlyU (sturdy_hit hs)
    exact ⟨u,cpin false,pu,by simp [Prior,cpin],by simp [st,cpin],
      fun x => by simpa [pinTrue,cpin,lit] using onlyU x⟩
  · exact ⟨u,w,pu,pw,e,form⟩

section

variable {n : ℕ} {I : Type} {S : I → RowSet n} {K : Finset ℕ} {v : Signals (Fin n)}
variable {g : ℕ → Term (Fin n)} {o : I → GatePin n} {idx : I → ℕ}
variable (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
variable (src : ∀ i, (o i).1 = some (.inr (idx i))) (valid : ∀ i, idx i ∈ K)
variable (ok : ∀ k ∈ K, TermOk K k (g k))
variable (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
variable (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)

include hs src valid ok node spec in
theorem low_parents (i : I) :
    ∃ (p w : GatePin n) (k : ℕ), p.1 = some (.inr k) ∧ k ∈ K ∧ k ≤ idx i ∧
      ((3 ≤ (S i).card ∧ ¬ conjunct S o g idx i) ↔ k ≠ idx i) ∧
      twoSingles (pinTrue v p) ∧ below (S i) (pinTrue v p) ∧
      (∀ x, hit (S i) x ↔ pinTrue v p x ∨ pinTrue v w x) ∧ Inside K w ∧
      (∀ t, w.1 = some (.inr t) → t ∉ marks (idx i) k) := by
  by_cases separate : 3 ≤ (S i).card ∧ ¬ conjunct S o g idx i
  · have dis : disjunction (o i) (g (idx i)) = true := by
      by_contra nd
      exact separate.2 ⟨separate.1,nd⟩
    obtain ⟨u₀,w₀,pu₀,pw₀,f⟩ := oriented_pair (src i) (node _ (valid i)) (ok _ (valid i))
    have rawForm x : hit (S i) x ↔ pinTrue v u₀ x ∨ pinTrue v w₀ x := by
      simpa only [dis,ite_true] using (spec i x).trans (f x)
    obtain ⟨u,w,pu,pw,diff,ff⟩ := distinct_or_inputs (hs i) pu₀ pw₀ rawForm
    have use (p r : GatePin n) (pp : Prior K (idx i) p) (pr : Prior K (idx i) r)
        (ne : p.1 ≠ r.1) (row : ∀ x, hit (S i) x ↔ pinTrue v p x ∨ pinTrue v r x)
        (two : twoSingles (pinTrue v p)) :
        ∃ k, p.1 = some (.inr k) ∧ k ∈ K ∧ k ≤ idx i ∧
        ((3 ≤ (S i).card ∧ ¬ conjunct S o g idx i) ↔ k ≠ idx i) ∧
        twoSingles (pinTrue v p) ∧ below (S i) (pinTrue v p) ∧
        (∀ x, hit (S i) x ↔ pinTrue v p x ∨ pinTrue v r x) ∧ Inside K r ∧
        (∀ t, r.1 = some (.inr t) → t ∉ marks (idx i) k) := by
      have dn : below (S i) (pinTrue v p) := fun x h => (row x).mpr (Or.inl h)
      obtain ⟨k,sk⟩ := prof_source (show profile (S i) (pinTrue v p) from
        ⟨fun h => hit_zero _ (dn _ h),two,fun a h => (hit_point ..).mp (dn _ h)⟩)
      obtain ⟨hk,lt⟩ := pp k sk
      refine ⟨k,sk,hk,lt.le,⟨fun _ => lt.ne,fun _ => separate⟩,two,dn,row,fun j sj => (pr j sj).1,?_⟩
      intro t st
      simp only [marks,Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨(pr t st).2.ne,fun e => ne (sk.trans (e ▸ st.symm))⟩
    rcases cover_three separate.1 ff with two | two
    · exact ⟨u,w,use u w pu pw diff ff two⟩
    · exact ⟨w,u,use w u pw pu diff.symm (fun x => (ff x).trans or_comm) two⟩
  · refine ⟨o i,cpin false,idx i,src i,valid i,le_rfl,by simp [separate],
      (row_profile (hs i) (spec i)).2.1,fun x => (spec i x).mpr,?_,?_,?_⟩
    · simpa [pinTrue,cpin,lit] using spec i
    · simp [Inside,cpin]
    · simp [cpin]

end

section

variable {n : ℕ} {I : Type} {S : I → RowSet n} {K : Finset ℕ} {v : Signals (Fin n)}
variable {idx dk : I → ℕ} {p w : I → GatePin n}
variable (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
variable (root : ∀ i, denotes v (idx i) (hit (S i)))
variable (src : ∀ i, (p i).1 = some (.inr (dk i))) (ord : ∀ i, dk i ≤ idx i)
variable (two : ∀ i, twoSingles (pinTrue v (p i))) (down : ∀ i, below (S i) (pinTrue v (p i)))
variable (marksIn : ∀ i, marks (idx i) (dk i) ⊆ lowBin S v K i)
variable (form : ∀ i x, hit (S i) x ↔ pinTrue v (p i) x ∨ pinTrue v (w i) x)
variable (inside : ∀ i, Inside K (w i))
variable (other : ∀ i k, (w i).1 = some (.inr k) → k ∉ marks (idx i) (dk i))

def deficient {n} {I : Type} (S : I → RowSet n) (v : Signals (Fin n)) (K : Finset ℕ)
    (idx dk : I → ℕ) (i : I) := (lowBin S v K i).card < wanted (S i) (idx i) (dk i)

include marksIn in
theorem deficient_eq {i} (hi : deficient S v K idx dk i) :
    4 ≤ (S i).card ∧ lowBin S v K i = marks (idx i) (dk i) := by
  have le := Finset.card_le_card (marksIn i)
  unfold deficient wanted at hi
  split at hi
  · exact ⟨by assumption,(Finset.eq_of_subset_of_card_le (marksIn i) (by omega)).symm⟩
  · omega

include pair marksIn in
theorem earlier_few {i} (hi : deficient S v K idx dk i) {q : GatePin n} (pq : Prior K (dk i) q)
    (ord : dk i ≤ idx i) (dn : below (S i) (pinTrue v q)) : ¬ twoSingles (pinTrue v q) := by
  intro twoQ
  obtain ⟨k,sk⟩ := prof_source (show profile (S i) (pinTrue v q) from
    ⟨fun h => hit_zero _ (dn _ h),twoQ,fun a h => (hit_point ..).mp (dn _ h)⟩)
  obtain ⟨hk,lt⟩ := pq k sk
  have mem := low_mark pair hk (denotes_pin sk) dn twoQ
  rw [(deficient_eq marksIn hi).2] at mem
  simp only [marks,Finset.mem_insert,Finset.mem_singleton] at mem
  omega

include pair marksIn form inside other in
theorem other_few {i} (hi : deficient S v K idx dk i) : ¬ twoSingles (pinTrue v (w i)) := by
  intro twoQ
  have dn : below (S i) (pinTrue v (w i)) := fun x h => (form i x).mpr (Or.inr h)
  obtain ⟨k,sk⟩ := prof_source (show profile (S i) (pinTrue v (w i)) from
    ⟨fun h => hit_zero _ (dn _ h),twoQ,fun a h => (hit_point ..).mp (dn _ h)⟩)
  have mem := low_mark pair (inside i k sk) (denotes_pin sk) dn twoQ
  exact other i k sk ((deficient_eq marksIn hi).2 ▸ mem)

include pair ord down marksIn form inside other in
theorem deficient_and {i} (hi : deficient S v K idx dk i)
    {u r : GatePin n} {d : Bool} (pu : Prior K (dk i) u) (pr : Prior K (dk i) r)
    (f : ∀ x, pinTrue v (p i) x ↔ if d then pinTrue v u x ∨ pinTrue v r x
      else pinTrue v u x ∧ pinTrue v r x) :
    ∀ x, pinTrue v (p i) x ↔ pinTrue v u x ∧ pinTrue v r x := by
  cases d
  · simpa using f
  · simp only [ite_true] at f
    have cover x := (form i x).trans (or_congr_left (f x))
    rcases cover_four (deficient_eq marksIn hi).1 cover with h | h | h
    · exact (earlier_few pair marksIn hi pu (ord i) (fun x a => down i x ((f x).mpr (Or.inl a))) h).elim
    · exact (earlier_few pair marksIn hi pr (ord i) (fun x a => down i x ((f x).mpr (Or.inr a))) h).elim
    · exact (other_few pair marksIn form inside other hi h).elim

include root src down marksIn in
theorem bin_imp {j} (hj : deficient S v K idx dk j) {k} (hk : k ∈ lowBin S v K j)
    {P : Test n} (pk : denotes v k P) (z : ¬ P (fun _ => false)) :
    ∀ x, pinTrue v (p j) x → P x := by
  rw [(deficient_eq marksIn hj).2] at hk
  rcases Finset.mem_insert.mp hk with rfl | h
  · have eq := zero_match (denotes_rel (root j) pk) (hit_zero _) z
    exact fun x hx => (eq x).mp (down j x hx)
  · obtain rfl := Finset.mem_singleton.mp h
    exact fun x => (zero_match (denotes_rel (denotes_pin (src j)) pk)
      (fun h => hit_zero _ (down j _ h)) z x).mp

theorem two_mono {n} {P Q : Test n} (two : twoSingles P) (imp : ∀ x, P x → Q x) : twoSingles Q := by
  obtain ⟨a,b,ne,ha,hb⟩ := two
  exact ⟨a,b,ne,imp _ ha,imp _ hb⟩

include pair root src two down marksIn form inside other in
theorem guard_exists {i} (hi : deficient S v K idx dk i) :
    ∃ T : RowSet n, (∀ j, deficient S v K idx dk j → (S j ∩ T).card ≤ 1) ∧
      ∀ x, hit (S i) x → ¬ hit T x → pinTrue v (p i) x := by
  have dw : below (S i) (pinTrue v (w i)) := fun x h => (form i x).mpr (Or.inr h)
  have zw : ¬ pinTrue v (w i) (fun _ => false) := fun h => hit_zero _ (dw _ h)
  have finish {T : RowSet n} (h : ∀ j, deficient S v K idx dk j → (S j ∩ T).card ≤ 1)
      (bound : below T (pinTrue v (w i))) :
      ∃ T : RowSet n, (∀ j, deficient S v K idx dk j → (S j ∩ T).card ≤ 1) ∧
        ∀ x, hit (S i) x → ¬ hit T x → pinTrue v (p i) x :=
    ⟨T,h,fun x hh nh => ((form i x).mp hh).resolve_right (fun a => nh (bound x a))⟩
  by_cases raw : rawPin (w i)
  · obtain ⟨T,sm,rel⟩ := raw_shape v (w i) raw
    exact finish (fun _ _ => small_inter _ sm) (fun x => (positive rel zw x).mp)
  obtain ⟨k,sk⟩ : ∃ k, (w i).1 = some (.inr k) := by simpa [rawPin] using raw
  have hk := inside i k sk
  have can : lowCan S v K i k := ⟨hk,_,denotes_pin sk,dw⟩
  obtain ⟨j,al⟩ := allocate can
  have mem : k ∈ lowBin S v K j := Finset.mem_filter.mpr ⟨hk,al⟩
  obtain ⟨_,Q,qk,dj⟩ := allocated_can al
  have eq := zero_match (denotes_rel (denotes_pin sk) qk) zw (fun h => hit_zero _ (dj _ h))
  apply finish (T := S j) _ (fun x h => dj x ((eq x).mp h))
  intro l hl
  apply pair
  rintro rfl
  exact other_few pair marksIn form inside other hi
    (two_mono (two l) (bin_imp root src down marksIn hl mem (denotes_pin sk) zw))

end

section

variable {n : ℕ} {I : Type} {S : I → RowSet n} {K : Finset ℕ} {v : Signals (Fin n)}
variable {idx dk : I → ℕ} {p : I → GatePin n}
variable (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
variable (root : ∀ i, denotes v (idx i) (hit (S i)))
variable (src : ∀ i, (p i).1 = some (.inr (dk i))) (ord : ∀ i, dk i ≤ idx i)
variable (two : ∀ i, twoSingles (pinTrue v (p i))) (down : ∀ i, below (S i) (pinTrue v (p i)))
variable (marksIn : ∀ i, marks (idx i) (dk i) ⊆ lowBin S v K i)

abbrev shortRows {n} {I : Type} (S : I → RowSet n) (v : Signals (Fin n)) (K : Finset ℕ)
    (idx dk : I → ℕ) := {i : I // deficient S v K idx dk i}

variable {guard : shortRows S v K idx dk → RowSet n}
variable (thinG : ∀ i j : shortRows S v K idx dk, (S i.val ∩ guard j).card ≤ 1)
variable (forceG : ∀ (i : shortRows S v K idx dk) x, hit (S i.val) x →
    ¬ hit (guard i) x → pinTrue v (p i.val) x)

include marksIn thinG forceG in
theorem force_two (j l : shortRows S v K idx dk) {T : RowSet n}
    (sj : (S j.val ∩ T).card ≤ 1) (sl : (S l.val ∩ T).card ≤ 1) :
    ∃ x, pinTrue v (p j.val) x ∧ pinTrue v (p l.val) x ∧ ¬ hit T x := by
  let M := guard j ∪ guard l ∪ T
  have h (i : shortRows S v K idx dk) (si : (S i.val ∩ T).card ≤ 1) : hit (S i.val) (off M) :=
    hit_off_three (deficient_eq marksIn i.property).1 (thinG i j) (thinG i l) si
  exact ⟨off M,forceG j _ (h j sj) (miss_off (Finset.subset_union_left.trans Finset.subset_union_left)),
    forceG l _ (h l sl) (miss_off (Finset.subset_union_right.trans Finset.subset_union_left)),
    miss_off Finset.subset_union_right⟩

variable {u r : shortRows S v K idx dk → GatePin n}
variable (pu : ∀ i, Prior K (dk i.val) (u i)) (pr : ∀ i, Prior K (dk i.val) (r i))
variable (f : ∀ (i : shortRows S v K idx dk) x, pinTrue v (p i.val) x ↔
    pinTrue v (u i) x ∧ pinTrue v (r i) x)

include pair root src ord two down marksIn thinG forceG pu pr f in
theorem low_extra :
    ∃ k : shortRows S v K idx dk → ℕ, Function.Injective k ∧
      ∀ i, k i ∈ K ∧ ¬ ∃ l, lowCan S v K l (k i) := by
  classical
  let J := shortRows S v K idx dk
  let uses (i : J) (q : GatePin n) := q = u i ∨ q = r i
  have get (i : J) (q : GatePin n) (useQ : uses i q) (x) (h : pinTrue v (p i.val) x) :
      pinTrue v q x := by
    rcases useQ with e | e
    · exact e ▸ ((f i x).mp h).1
    · exact e ▸ ((f i x).mp h).2
  let priv (i : J) (k : ℕ) := k ∈ K ∧ (¬ ∃ l, lowCan S v K l k) ∧
    ∀ j : J, ∀ q : GatePin n, uses j q → q.1 = some (.inr k) → j = i
  let reused (i : J) (q : GatePin n) := ∃ j : J, j ≠ i ∧
    ∀ x, pinTrue v (p j.val) x → pinTrue v q x
  let avoid (q : GatePin n) := ∃ T : RowSet n, (∀ j : J, (S j.val ∩ T).card ≤ 1) ∧
    ∀ x, ¬ hit T x → pinTrue v q x
  have classify (i : J) (q : GatePin n) (useQ : uses i q) (pq : Prior K (dk i.val) q) :
      (∃ k, q.1 = some (.inr k) ∧ priv i k) ∨ reused i q ∨ avoid q := by
    have imp := get i q useQ
    by_cases raw : rawPin q
    · obtain ⟨T,sm,pos | neg⟩ := raw_shape v q raw
      · obtain ⟨a,b,ne,ha,hb⟩ := two i.val
        have mem a (h : pinTrue v (p i.val) (point a)) : a ∈ T :=
          (hit_point ..).mp ((pos _).mp (imp _ h))
        exact (ne (Finset.card_le_one.mp sm a (mem a ha) b (mem b hb))).elim
      · exact Or.inr (Or.inr ⟨T,fun _ => small_inter _ sm,fun x => (neg x).mpr⟩)
    obtain ⟨k,sk⟩ : ∃ k, q.1 = some (.inr k) := by simpa [rawPin] using raw
    obtain ⟨hk,lt⟩ := pq k sk
    by_cases has : ∃ l, lowCan S v K l k
    · obtain ⟨l,hl⟩ := has
      obtain ⟨j,al⟩ := allocate hl
      have mem : k ∈ lowBin S v K j := Finset.mem_filter.mpr ⟨hk,al⟩
      obtain ⟨_,Q,qk,dj⟩ := allocated_can al
      rcases denotes_rel (denotes_pin sk) qk with pos | neg
      · have eq := overlap_witness pair (two i.val) (down i.val) dj (fun x h => (pos x).mp (imp x h))
        rw [← eq,(deficient_eq marksIn i.property).2] at mem
        simp only [marks,Finset.mem_insert,Finset.mem_singleton] at mem
        have := ord i.val
        omega
      · have nj : ¬ deficient S v K idx dk j := by
          intro hj
          let l : J := ⟨j,hj⟩
          obtain ⟨x,hi,hl,_⟩ := force_two marksIn thinG forceG i l (T := ∅) (by simp) (by simp)
          exact (neg x).mp (imp x hi)
            (bin_imp root src down marksIn hj mem qk (fun h => hit_zero _ (dj _ h)) x hl)
        refine Or.inr (Or.inr ⟨S j,fun l => pair _ _ (fun e => nj (e ▸ l.property)),?_⟩)
        exact fun x no => (neg x).mpr (fun h => no (dj x h))
    · by_cases unique : ∀ j : J, ∀ a : GatePin n, uses j a → a.1 = some (.inr k) → j = i
      · exact Or.inl ⟨k,sk,hk,has,unique⟩
      push Not at unique
      obtain ⟨j,a,ha,sa,ne⟩ := unique
      obtain ⟨x,hi,hj,_⟩ := force_two marksIn thinG forceG i j (T := ∅) (by simp) (by simp)
      have eq := common_sign (same_source v (sa.trans sk.symm)) (get j a ha x hj) (imp x hi)
      exact Or.inr (Or.inl ⟨j,ne,fun y h => (eq y).mp (get j a ha y h)⟩)
  have impossible (i : J) (badU : reused i (u i) ∨ avoid (u i))
      (badR : reused i (r i) ∨ avoid (r i)) : False := by
    have wrong x (miss : ¬ hit (S i.val) x) (l : pinTrue v (u i) x) (rr : pinTrue v (r i) x) :
        False := miss (down i.val x ((f i x).mpr ⟨l,rr⟩))
    have one {q a : GatePin n} (rep : reused i q) (avo : avoid a) :
        ∃ x, ¬ hit (S i.val) x ∧ pinTrue v q x ∧ pinTrue v a x := by
      obtain ⟨j,ne,rr⟩ := rep
      obtain ⟨T,sm,yes⟩ := avo
      let M := guard j ∪ T ∪ S i.val
      have hj : hit (S j.val) (off M) := hit_off_three (deficient_eq marksIn j.property).1
        (thinG j j) (sm j) (pair _ _ (fun e => ne (Subtype.ext e)))
      exact ⟨off M,miss_off Finset.subset_union_right,
        rr _ (forceG j _ hj (miss_off (Finset.subset_union_left.trans Finset.subset_union_left))),
        yes _ (miss_off (Finset.subset_union_right.trans Finset.subset_union_left))⟩
    rcases badU with ⟨j,nj,uj⟩ | au <;> rcases badR with ⟨l,nl,rl⟩ | ar
    · obtain ⟨x,hj,hl,no⟩ := force_two marksIn thinG forceG j l
        (pair _ i.val (fun e => nj (Subtype.ext e))) (pair _ i.val (fun e => nl (Subtype.ext e)))
      exact wrong _ no (uj x hj) (rl x hl)
    · obtain ⟨x,no,hq,ha⟩ := one ⟨j,nj,uj⟩ ar
      exact wrong x no hq ha
    · obtain ⟨x,no,hq,ha⟩ := one ⟨l,nl,rl⟩ au
      exact wrong x no ha hq
    · obtain ⟨T,_,ut⟩ := au
      obtain ⟨R,_,rt⟩ := ar
      exact wrong _ (hit_zero _) (ut _ (hit_zero _)) (rt _ (hit_zero _))
  have select (i : J) : ∃ k, priv i k ∧ ∃ q, uses i q ∧ q.1 = some (.inr k) := by
    rcases classify i (u i) (Or.inl rfl) (pu i) with ⟨k,sk,hk⟩ | a
    · exact ⟨k,hk,u i,Or.inl rfl,sk⟩
    rcases classify i (r i) (Or.inr rfl) (pr i) with ⟨k,sk,hk⟩ | b
    · exact ⟨k,hk,r i,Or.inr rfl,sk⟩
    exact (impossible i a b).elim
  choose k pk q hq sq using select
  refine ⟨k,fun {i j} e => (pk j).2.2 i (q i) (hq i) ((sq i).trans (by rw [e])),?_⟩
  exact fun i => ⟨(pk i).1,(pk i).2.1⟩

end

theorem budget_sum {n} {I : Type} [Fintype I] {S : I → RowSet n} {idx dk : I → ℕ}
    {v : Signals (Fin n)} {K : Finset ℕ}
    (marksIn : ∀ i, marks (idx i) (dk i) ⊆ lowBin S v K i)
    (k : shortRows S v K idx dk → ℕ) (inj : Function.Injective k)
    (fresh : ∀ i, k i ∈ K ∧ ¬ ∃ j, lowCan S v K j (k i)) :
    (∑ i, wanted (S i) (idx i) (dk i)) ≤ K.card := by
  classical
  let bin (i : I) := if h : deficient S v K idx dk i then
    insert (k ⟨i,h⟩) (lowBin S v K i) else lowBin S v K i
  have mem {x i} (hx : x ∈ bin i) :
      (x ∈ lowBin S v K i) ∨ ∃ h : deficient S v K idx dk i, x = k ⟨i,h⟩ := by
    by_cases h : deficient S v K idx dk i
    · have a : x = k ⟨i,h⟩ ∨ x ∈ lowBin S v K i := by simpa [bin,h] using hx
      exact a.elim (fun e => Or.inr ⟨h,e⟩) Or.inl
    · exact Or.inl (by simpa [bin,h] using hx)
  have sub i : bin i ⊆ K := by
    intro x hx
    rcases mem hx with hm | ⟨hi,rfl⟩
    · exact (Finset.mem_filter.mp hm).1
    · exact (fresh ⟨i,hi⟩).1
  have unique i j x (hi : x ∈ bin i) (hj : x ∈ bin j) : i = j := by
    rcases mem hi with a | ⟨di,rfl⟩ <;> rcases mem hj with b | ⟨dj,e⟩
    · exact allocated_unique (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2
    · subst x
      exact ((fresh _).2 ⟨i,allocated_can (Finset.mem_filter.mp a).2⟩).elim
    · exact ((fresh _).2 ⟨j,allocated_can (Finset.mem_filter.mp b).2⟩).elim
    · exact congrArg (fun t : shortRows S v K idx dk => t.val) (inj e)
  apply le_trans _ (count_bins bin sub unique)
  apply Finset.sum_le_sum
  intro i _
  by_cases h : deficient S v K idx dk i
  · have nf : k ⟨i,h⟩ ∉ lowBin S v K i := fun hm =>
      (fresh _).2 ⟨i,allocated_can (Finset.mem_filter.mp hm).2⟩
    rw [show bin i = insert (k ⟨i,h⟩) (lowBin S v K i) from dite_eq_left h,
      Finset.card_insert_of_notMem nf,(deficient_eq marksIn h).2]
    simp only [wanted,ite_eq_left (deficient_eq marksIn h).1,le_refl]
  · simpa only [bin,dite_eq_right h] using Nat.le_of_not_gt h

theorem low_net {n} {I : Type} [Fintype I] {S : I → RowSet n} {K : Finset ℕ} {v : Signals (Fin n)}
    {g : ℕ → Term (Fin n)} {o : I → GatePin n} {idx : I → ℕ}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (src : ∀ i, (o i).1 = some (.inr (idx i))) (valid : ∀ i, idx i ∈ K)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x) :
    Fintype.card I + Fintype.card (largeRows S) +
      (Finset.univ.filter (fun i => 4 ≤ (S i).card)).card ≤
      K.card + (Finset.univ.filter (conjunct S o g idx)).card := by
  classical
  choose p w dk ps dv ord different two down form inside other using
    low_parents hs src valid ok node spec
  have root (i : I) : denotes v (idx i) (hit (S i)) :=
    rel_trans (denotes_pin (src i)) (Or.inl fun x => (spec i x).symm)
  have marksIn (i) : marks (idx i) (dk i) ⊆ lowBin S v K i := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact low_mark pair (valid i) (root i) (fun _ hh => hh) ((row_profile (hs i) (fun _ => Iff.rfl)).2.1)
    · obtain rfl := Finset.mem_singleton.mp h
      exact low_mark pair (dv i) (denotes_pin (ps i)) (down i) (two i)
  let J := shortRows S v K idx dk
  choose guard thinG forceG using fun i : J => guard_exists pair root ps two down marksIn form inside other i.property
  have ands (i : J) : ∃ u r : GatePin n, Prior K (dk i.val) u ∧ Prior K (dk i.val) r ∧
      ∀ x, pinTrue v (p i.val) x ↔ pinTrue v u x ∧ pinTrue v r x := by
    obtain ⟨u,r,pu,pr,f⟩ := oriented_pair (ps i.val) (node _ (dv _)) (ok _ (dv _))
    exact ⟨u,r,pu,pr,deficient_and pair ord down marksIn form inside other i.property pu pr f⟩
  choose u r pu pr f using ands
  obtain ⟨k,inj,fresh⟩ := low_extra pair root ps ord two down marksIn
    (fun i j : J => thinG j i.val i.property) forceG pu pr f
  have budget := budget_sum marksIn k inj fresh
  let C := conjunct S o g idx
  have cost (i : I) : wanted (S i) (idx i) (dk i) + (if C i then 1 else 0) =
      1 + (if 3 ≤ (S i).card then 1 else 0) + (if 4 ≤ (S i).card then 1 else 0) := by
    by_cases e : dk i = idx i
    · have h := mt (different i).mp (not_not.mpr e)
      have sz : C i ↔ 3 ≤ (S i).card := ⟨fun hh => hh.1,fun hh => by
        by_contra nc
        exact h ⟨hh,nc⟩⟩
      simp only [wanted,marks,e,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.card_singleton,sz]
      split_ifs <;> omega
    · obtain ⟨sz,nc⟩ := (different i).mpr e
      have ni : idx i ∉ ({dk i} : Finset ℕ) := fun hh => e (Finset.mem_singleton.mp hh).symm
      simp [C,wanted,marks,Finset.card_insert_of_notMem ni,sz,nc]
  have eq : (∑ i, wanted (S i) (idx i) (dk i)) + (Finset.univ.filter C).card =
      Fintype.card I + Fintype.card (largeRows S) + (Finset.univ.filter (fun i => 4 ≤ (S i).card)).card := by
    change _ = _ + Fintype.card {i : I // 3 ≤ (S i).card} + _
    rw [Fintype.card_subtype]
    simp only [Finset.card_filter,← Finset.sum_add_distrib]
    have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => cost i)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using sum
  change _ ≤ K.card + (Finset.univ.filter C).card
  omega

theorem disjunctive_bound {n} {I : Type} [Fintype I] {S : I → RowSet n} {K : Finset ℕ} {v : Signals (Fin n)}
    {g : ℕ → Term (Fin n)} {o : I → GatePin n} {idx : I → ℕ}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (src : ∀ i, (o i).1 = some (.inr (idx i))) (valid : ∀ i, idx i ∈ K)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (dis : ∀ i, 3 ≤ (S i).card → orientedOr o g idx i) :
    Fintype.card I + Fintype.card (largeRows S) +
      (Finset.univ.filter (fun i => 4 ≤ (S i).card)).card ≤ K.card := by
  have none (i : I) : ¬ conjunct S o g idx i := fun h => h.2 (dis i h.1)
  simpa only [Finset.filter_false_of_mem (fun i _ => none i),Finset.card_empty,Nat.add_zero] using
    low_net hs pair src valid ok node spec

theorem reduced_half {n m} {S : Fin m → RowSet n} {K v} (net : Realizes S K v)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (clean : irredundant K v) :
    tier S + ((quadRows S).card + 1) / 2 ≤ K.card := by
  classical
  obtain ⟨g,o,ok,ends,node,spec⟩ := net
  let I := {i : Fin m // 2 ≤ (S i).card}
  let R (i : I) := S i.val
  let O (i : I) := o i.val
  have hs (i : I) : 2 ≤ (R i).card := i.property
  have pr (i j : I) (ne : i ≠ j) := pair i.val j.val (fun h => ne (Subtype.ext h))
  have sp (i : I) : ∀ x, hit (R i) x ↔ pinTrue v (O i) x := spec i.val
  choose idx src using fun i => gate_source (sp i) (sturdy_hit (hs i))
  have val i := ends i.val (idx i) (src i)
  have base : tier S = Fintype.card I + Fintype.card (largeRows R) := tier_count S
  have e : {i : I // 4 ≤ (R i).card} ≃ ↥(quadRows S) := {
    toFun := fun i => ⟨i.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩⟩
    invFun := fun i => ⟨⟨i.val,by have := (Finset.mem_filter.mp i.property).2; omega⟩,
      (Finset.mem_filter.mp i.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have q := (Fintype.card_congr e).trans (Fintype.card_coe (quadRows S))
  rw [Fintype.card_subtype] at q
  have high := high_net hs pr src val ok node sp clean
  have low := low_net hs pr src val ok node sp
  omega

theorem net_half {n m} {S : Fin m → RowSet n} {K v} (net : Realizes S K v)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) :
    tier S + ((quadRows S).card + 1) / 2 ≤ K.card := by
  obtain ⟨J,le,reduced,clean⟩ := minimize K v net
  exact (reduced_half reduced pair clean).trans le

theorem circuit_half {n m} (S : Fin m → Finset (Fin n))
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (gates : List Gate) (out : Fin m → ℕ)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (spec : ∀ w (x : Fin n → Bool), Circuit.eval ⟨gates,out w⟩ (List.ofFn x) =
      decide (∃ a ∈ S w, x a = true)) :
    tier S + ((quadRows S).card + 1) / 2 + PEqualNP.NotBracket.notCount ⟨gates,0⟩ ≤ gates.length := by
  classical
  let C : Circuit := ⟨gates,0⟩
  have fan : FanInTwo C := by
    intro g mem
    obtain ⟨ho,len⟩ := hg g mem
    refine ⟨?_,len⟩
    rcases ho with h | h | h <;> rw [h] <;> simp
  obtain ⟨gs,pins,ord,sz,bounds,valeq⟩ := signed_bridge n C fan
  obtain ⟨v,g,o,ok,ends,node,output⟩ := signed_support gs ord
    (fun i => pins (out i)) (fun i => bounds (out i))
  have good (i : Fin m) (x : Input n) : hit (S i) x ↔ pinTrue v (o i) x := by
    unfold pinTrue
    rw [← output]
    change _ ↔ pinVal (signedWires gs (List.ofFn x)) (pins (out i)) = true
    rw [valeq]
    change _ ↔ Circuit.eval ⟨gates,out i⟩ (List.ofFn x) = true
    simp [spec,hit]
  have run : Realizes S (Finset.range gs.length) v := ⟨g,o,ok,ends,node,good⟩
  have bound := net_half run pair
  rw [Finset.card_range] at bound
  change gs.length + PEqualNP.NotBracket.notCount ⟨gates,0⟩ = gates.length at sz
  omega

end PEqualNP.Outside.L_meta_139298_aux.L_meta_tmphalf_aux


namespace PEqualNP.Outside.L_meta_139298_aux

theorem L_meta_tmphalf : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, min 2 ((S w).card - 1)) + ((Finset.univ.filter (fun i : Fin m => 4 ≤ (S i).card)).card + 1) / 2 + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  exact fun n m S => PEqualNP.Outside.L_meta_139298_aux.L_meta_tmphalf_aux.circuit_half (n := n) (m := m) S

end PEqualNP.Outside.L_meta_139298_aux

namespace PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpthird_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmptriple_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpadjoin_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpquad_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmphalf_aux
open scoped BigOperators Classical

def safeMask {n} {I : Type} (S : I → RowSet n) (C : I → Prop) (M : RowSet n) :=
  ∀ i, C i → (S i ∩ M).card ≤ 1

def ticket {n} {I : Type} (S : I → RowSet n) (C : I → Prop) (P : Test n) :=
  ∃ M, safeMask S C M ∧ ∀ A B, safeMask S C A → safeMask S C B → P (off (M ∪ A ∪ B))

section

variable {n : ℕ} {I : Type} {S : I → RowSet n} {C : I → Prop} {P Q R : Test n}

theorem ticket_map (h : ticket S C P) (f : ∀ x, P x → Q x) : ticket S C Q := by
  obtain ⟨M,hm,hp⟩ := h
  exact ⟨M,hm,fun A B ha hb => f _ (hp A B ha hb)⟩

theorem ticket_three (p : ticket S C P) (q : ticket S C Q) (r : ticket S C R) :
    ∃ x, P x ∧ Q x ∧ R x := by
  obtain ⟨A,ha,pa⟩ := p
  obtain ⟨B,hb,pb⟩ := q
  obtain ⟨D,hd,pd⟩ := r
  exact ⟨_,pa B D hb hd,by simpa only [Finset.union_comm B A] using pb A D ha hd,
    by simpa only [Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using pd A B ha hb⟩

theorem ticket_two (p : ticket S C P) (q : ticket S C Q) : ∃ x, P x ∧ Q x := by
  obtain ⟨x,h,j,_⟩ := ticket_three p q q
  exact ⟨x,h,j⟩

theorem empty_safe : safeMask S C ∅ := fun _ _ => by simp

theorem ticket_trivial : ticket S C (fun _ => True) :=
  ⟨∅,empty_safe,fun _ _ _ _ => trivial⟩

theorem ticket_miss {M : RowSet n} (hm : safeMask S C M) : ticket S C (fun x => ¬ hit M x) :=
  ⟨M,hm,fun _ _ _ _ => miss_off ((Finset.subset_union_left).trans Finset.subset_union_left)⟩

theorem ticket_hit {i : I} (hi : C i) (sz : 3 ≤ (S i).card) : ticket S C (hit (S i)) :=
  ⟨∅,empty_safe,fun A B ha hb => by simpa using hit_off_two sz (ha i hi) (hb i hi)⟩

theorem ticket_add_hit {i : I} (hi : C i) (sz : 4 ≤ (S i).card) (p : ticket S C P) :
    ticket S C (fun x => P x ∧ hit (S i) x) := by
  obtain ⟨M,hm,f⟩ := p
  exact ⟨M,hm,fun A B ha hb => ⟨f A B ha hb,hit_off_three sz (hm i hi) (ha i hi) (hb i hi)⟩⟩

theorem safe_row (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) {i} (no : ¬ C i) :
    safeMask S C (S i) := fun j hj => pair j i (fun e => no (e ▸ hj))

def rowCond {n} (s : RowSet n) (positive : Prop) (x : Input n) := hit s x ↔ positive

theorem ticket_row (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (i : I)
    (sz : C i → 3 ≤ (S i).card) : ticket S C (rowCond (S i) (C i)) := by
  by_cases h : C i
  · exact ticket_map (ticket_hit h (sz h)) (fun _ hx => ⟨fun _ => h,fun _ => hx⟩)
  · exact ticket_map (ticket_miss (safe_row pair h)) (fun _ hx => ⟨fun z => (hx z).elim,fun z => (h z).elim⟩)

theorem ticket_sign {U V : Test n} (r : related U V) (p : ticket S C U) (q : ticket S C V) :
    ∀ x, U x ↔ V x := by
  obtain ⟨x,h,j⟩ := ticket_two p q
  exact common_sign r h j

end

def sidePin {n} (t : Term (Fin n)) (b : Bool) : GatePin n := if b then t.2.2 else t.2.1

theorem side_prior {n} {K : Finset ℕ} {k} {t : Term (Fin n)} (ok : TermOk K k t) (b : Bool) :
    Prior K k (sidePin t b) := by cases b <;> first | exact ok.1 | exact ok.2

def positivePin {n} (p : GatePin n) (t : Term (Fin n)) := p.2 = t.1

theorem pin_split {n} {v : Signals (Fin n)} {k} {q : GatePin n} {t : Term (Fin n)}
    (src : q.1 = some (.inr k)) (nd : ∀ x, v k x = termVal x (fun j => v j x) t) (x : Input n) :
    (pinTrue v q x ↔ positivePin q t) ↔ ∀ b, pinTrue v (sidePin t b) x := by
  rcases q with ⟨r,s⟩
  change r = _ at src
  subst r
  rcases t with ⟨d,l,w⟩
  cases s <;> cases d <;> simp [pinTrue,lit,positivePin,sidePin,nd,termVal,Bool.forall_bool]

theorem pin_raw_ticket {n} {I : Type} {S : I → RowSet n}
    (v : Signals (Fin n)) (q : GatePin n) (no : ∀ k, q.1 ≠ some (.inr k)) :
    ∃ w : GatePin n, w.1 = q.1 ∧ ∀ C, ticket S C (pinTrue v w) := by
  rcases q with ⟨_|(p|k),s⟩
  · exact ⟨cpin true,rfl,fun _ => ticket_map ticket_trivial (fun _ _ => by simp [pinTrue,cpin,lit])⟩
  · refine ⟨(some (.inl p),true),rfl,fun _ => ticket_map (ticket_miss (M := {p}) ?_) ?_⟩
    · exact fun i _ => small_inter _ (by simp)
    · intro x h
      simpa [hit,pinTrue,lit] using h
  · exact (no k rfl).elim

theorem row_independent {n} {s r : RowSet n} (hs : 2 ≤ s.card) (hr : 2 ≤ r.card)
    (inter : (s ∩ r).card ≤ 1) (a b : Prop) :
    ∃ x, rowCond s a x ∧ rowCond r b x := by
  have apart {u w : RowSet n} (hu : 2 ≤ u.card) (hw : (u ∩ w).card ≤ 1) : hit u (off w) := by
    rw [hit_off_iff]
    intro sub
    rw [Finset.inter_eq_left.mpr sub] at hw
    omega
  by_cases ha : a <;> by_cases hb : b
  · exact ⟨fun _ => true,by simp [rowCond,ha,hit_one hs],by simp [rowCond,hb,hit_one hr]⟩
  · exact ⟨off r,by simp [rowCond,ha,apart hs inter],by simp [rowCond,hb,miss_self]⟩
  · exact ⟨off s,by simp [rowCond,ha,miss_self],by simp [rowCond,hb,apart hr (by simpa [Finset.inter_comm] using inter : (r ∩ s).card ≤ 1)]⟩
  · exact ⟨fun _ => false,by simp [rowCond,ha,hit_zero],by simp [rowCond,hb,hit_zero]⟩

def privateSide {n} {I : Type} (p : I → Bool → GatePin n) (i : I) (b : Bool) :=
  (∃ k, (p i b).1 = some (.inr k)) ∧ ∀ j c, (p j c).1 = (p i b).1 → j = i

section

variable {n : ℕ} {I : Type} {S : I → RowSet n} {pos : I → Prop}
variable {v : Signals (Fin n)} {p : I → Bool → GatePin n}
variable (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (sz : ∀ i, 3 ≤ (S i).card)
variable (form : ∀ i x, rowCond (S i) (pos i) x ↔ ∀ b, pinTrue v (p i b) x)

include pair sz form in
theorem row_parent_ticket {C : I → Prop} (i : I) (b : Bool) (e : C i ↔ pos i) :
    ticket S C (pinTrue v (p i b)) :=
  ticket_map (ticket_row pair i (fun _ => sz i)) (fun x h => (form i x).mp (h.trans e) b)

include pair sz form in
theorem private_exists (i : I) : ∃ b, privateSide p i b := by
  classical
  by_contra! none
  let C (j : I) := if j = i then ¬ pos j else pos j
  have neg : ticket S C (fun x => ¬ rowCond (S i) (pos i) x) := by
    apply ticket_map (ticket_row pair i (fun _ => sz i))
    intro x h
    change hit (S i) x ↔ C i at h
    simp [C] at h
    unfold rowCond
    tauto
  have force (b : Bool) : ticket S C (pinTrue v (p i b)) := by
    have own := row_parent_ticket pair sz form i b (C := pos) Iff.rfl
    by_cases gate : ∃ k, (p i b).1 = some (.inr k)
    · have other : ¬ ∀ j c, (p j c).1 = (p i b).1 → j = i := fun h => none b ⟨gate,h⟩
      push Not at other
      obtain ⟨j,c,eq,ne⟩ := other
      have both := row_parent_ticket pair sz form j c (C := pos) Iff.rfl
      have sign := ticket_sign (same_source v eq) both own
      exact ticket_map (row_parent_ticket pair sz form j c (C := C) (by simp [C,ne]))
        (fun x h => (sign x).mp h)
    · obtain ⟨w,eq,tw⟩ := pin_raw_ticket (S := S) v (p i b) (by simpa using gate)
      have sign := ticket_sign (same_source v eq) (tw pos) own
      exact ticket_map (tw C) (fun x h => (sign x).mp h)
  obtain ⟨x,no,l,r⟩ := ticket_three neg (force false) (force true)
  exact no ((form i x).mpr (fun b => by cases b <;> assumption))

end

theorem sides_distinct {n} {v : Signals (Fin n)} {K : Finset ℕ} {k} {q : GatePin n}
    {t : Term (Fin n)} (clean : irredundant K v) (hk : k ∈ K) (src : q.1 = some (.inr k))
    (nd : ∀ x, v k x = termVal x (fun j => v j x) t) (ok : TermOk K k t)
    (witness : ∃ x, pinTrue v q x ↔ positivePin q t) :
    (sidePin t false).1 ≠ (sidePin t true).1 := by
  intro eq
  obtain ⟨x,h⟩ := witness
  have both := (pin_split src nd x).mp h
  have sign := common_sign (same_source v eq) (both false) (both true)
  have iff (y) : (pinTrue v q y ↔ positivePin q t) ↔ pinTrue v (sidePin t false) y :=
    (pin_split src nd y).trans ⟨fun z => z false,fun z b => by cases b <;> first | exact z | exact (sign y).mp z⟩
  apply no_copy clean hk src (side_prior ok false)
  by_cases hp : positivePin q t
  · exact Or.inl (fun y => by simpa only [hp,iff_true] using iff y)
  · exact Or.inr (fun y => by have := iff y; tauto)

theorem related_flips {n} {P Q : Test n} (rel : related P Q) {x y : Input n}
    (px : P x) (py : P y) (qx : Q x) (qy : ¬ Q y) : False := by
  rcases rel with h | h
  · exact qy ((h y).mp py)
  · exact (h x).mp px qx

theorem parent_avoids_out {n} {I : Type} {S : I → RowSet n}
    (sz : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {v : Signals (Fin n)} {p : GatePin n} {i j : I} {a : Prop} {o : GatePin n}
    (ne : i ≠ j) (force : ∀ x, rowCond (S i) a x → pinTrue v p x)
    (spec : ∀ x, hit (S j) x ↔ pinTrue v o x) : p.1 ≠ o.1 := by
  intro eq
  obtain ⟨x,hx,jx⟩ := row_independent (sz i) (sz j) (pair i j ne) a True
  obtain ⟨y,hy,jy⟩ := row_independent (sz i) (sz j) (pair i j ne) a False
  exact related_flips (same_source v eq) (force _ hx) (force _ hy)
    ((spec x).mp (jx.mpr trivial)) (fun z => jy.mp ((spec y).mpr z))

def contender {I : Type} (uses : I → ℕ → Prop) (pos : I → Prop) (i : I) (k : ℕ) :=
  uses i k ∧ ((∃ j, uses j k ∧ pos j) → pos i)

theorem priority_rep {I : Type} {uses : I → ℕ → Prop} {pos : I → Prop} {i k} (h : uses i k) :
    ∃ j, allocated (contender uses pos) j k ∧ uses j k ∧ (pos i → pos j) := by
  have can : ∃ j, contender uses pos j k := by
    by_cases yes : ∃ j, uses j k ∧ pos j
    · obtain ⟨j,hj,pj⟩ := yes
      exact ⟨j,hj,fun _ => pj⟩
    · exact ⟨i,h,fun z => (yes z).elim⟩
  obtain ⟨j,hj⟩ := allocate can.choose_spec
  obtain ⟨use,prefer⟩ := allocated_can hj
  exact ⟨j,hj,use,fun pi => prefer ⟨i,h,pi⟩⟩

def extraCan {n} {I : Type} (S : I → RowSet n) (pos : I → Prop) (e : I → GatePin n) :=
  contender (fun i k => 4 ≤ (S i).card ∧ (e i).1 = some (.inr k)) pos

def waiting {n} {I : Type} (S : I → RowSet n) (pos : I → Prop) (e : I → GatePin n) (i : I) :=
  4 ≤ (S i).card ∧ ¬ paid (extraCan S pos e) i

def coloring {I : Type} (pos d : I → Prop) (i : I) := pos i ↔ d i

theorem raw_above {n} {s : RowSet n} (hs : 2 ≤ s.card) {v : Signals (Fin n)} {q : GatePin n}
    (no : ∀ k, q.1 ≠ some (.inr k)) (dom : ∀ x, hit s x → pinTrue v q x) :
    ∀ x, pinTrue v q x := by
  rcases q with ⟨_|(p|k),b⟩
  · exact fun _ => dom (fun _ => true) (hit_one hs)
  · cases b
    · have h := dom _ (hit_except hs p)
      simp [pinTrue,lit,off] at h
    · have h := dom _ (hit_one hs)
      simp [pinTrue,lit] at h
  · exact (no k rfl).elim

section

variable {n : ℕ} {I : Type} {S : I → RowSet n} {pos : I → Prop} {v : Signals (Fin n)}
variable {a e : I → GatePin n}
variable (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (sz : ∀ i, 3 ≤ (S i).card)
variable (form : ∀ i x, rowCond (S i) (pos i) x ↔ pinTrue v (a i) x ∧ pinTrue v (e i) x)

include pair sz in
theorem color_row (d : I → Prop) (i : I) : ticket S (coloring pos d)
    (fun x => rowCond (S i) (pos i) x ↔ d i) := by
  apply ticket_map (ticket_row pair i (fun _ => sz i))
  intro x h
  unfold rowCond coloring at *
  tauto

include pair sz form in
theorem extra_sign {i j : I} (eq : (e i).1 = (e j).1) :
    ∀ x, pinTrue v (e i) x ↔ pinTrue v (e j) x := by
  have t (l : I) : ticket S pos (pinTrue v (e l)) :=
    ticket_map (ticket_row pair l (fun _ => sz l)) (fun x h => ((form l x).mp h).2)
  exact ticket_sign (same_source v eq) (t i) (t j)

include pair sz form in
theorem false_guard (d : I → Prop) (settled : ∀ j, ¬ waiting S pos e j → d j)
    (i : I) (hi : waiting S pos e i) (no : ¬ d i) :
    ticket S (coloring pos d) (fun x => ¬ rowCond (S i) (pos i) x ∧ pinTrue v (e i) x) := by
  let C := coloring pos d
  have negPos (neg : ¬ pos i) (guard : ticket S C (pinTrue v (e i))) :
      ticket S C (fun x => ¬ rowCond (S i) (pos i) x ∧ pinTrue v (e i) x) := by
    have col : C i := by change pos i ↔ d i; tauto
    apply ticket_map (ticket_add_hit col hi.1 guard)
    intro x h
    exact ⟨fun cond => neg (cond.mp h.2),h.1⟩
  have posMiss (pi : pos i) : ticket S C (fun x => ¬ hit (S i) x) :=
    ticket_miss (safe_row pair (fun c => no (c.mp pi)))
  by_cases gate : ∃ k, (e i).1 = some (.inr k)
  · obtain ⟨k,hk⟩ := gate
    let uses (j : I) (l : ℕ) := 4 ≤ (S j).card ∧ (e j).1 = some (.inr l)
    obtain ⟨j,win,use,pref⟩ := priority_rep (uses := uses) (pos := pos) (i := i) (k := k) ⟨hi.1,hk⟩
    have dj : d j := settled j (fun w => w.2 ⟨k,win⟩)
    have sign := extra_sign pair sz form (hk.trans use.2.symm)
    have imp (x) (jpos : rowCond (S j) (pos j) x) : pinTrue v (e i) x :=
      (sign x).mpr ((form j x).mp jpos).2
    by_cases pi : pos i
    · have pj := pref pi
      have cj : C j := ⟨fun _ => dj,fun _ => pj⟩
      apply ticket_map (ticket_add_hit cj use.1 (posMiss pi))
      intro x h
      exact ⟨fun cond => h.1 (cond.mpr pi),imp x ⟨fun _ => pj,fun _ => h.2⟩⟩
    · exact negPos pi (ticket_map (color_row (pos := pos) pair sz d j)
        (fun x h => imp x (h.mpr dj)))
  · have raw : ∀ k, (e i).1 ≠ some (.inr k) := by simpa using gate
    by_cases pi : pos i
    · have all := raw_above (show 2 ≤ (S i).card by have := sz i; omega) raw
          (fun x hx => ((form i x).mp ⟨fun _ => pi,fun _ => hx⟩).2)
      exact ticket_map (posMiss pi) (fun x h => ⟨fun cond => h (cond.mpr pi),all x⟩)
    · obtain ⟨w,eq,tw⟩ := pin_raw_ticket (S := S) v (e i) raw
      have own : ticket S pos (pinTrue v (e i)) := ticket_map
        (ticket_row pair i (fun _ => sz i)) (fun x h => ((form i x).mp h).2)
      have sign := ticket_sign (same_source v eq) (tw pos) own
      exact negPos pi (ticket_map (tw C) (fun x h => (sign x).mp h))

include pair sz form in
theorem base_ticket (d : I → Prop) (settled : ∀ j, ¬ waiting S pos e j → d j)
    (i : I) (hi : waiting S pos e i) :
    ticket S (coloring pos d) (fun x => pinTrue v (a i) x ↔ d i) := by
  by_cases yes : d i
  · exact ticket_map (color_row (pos := pos) pair sz d i)
      (fun x h => ⟨fun _ => yes,fun _ => ((form i x).mp (h.mpr yes)).1⟩)
  · apply ticket_map (false_guard pair sz form d settled i hi yes)
    intro x h
    exact ⟨fun ha => (h.1 ((form i x).mpr ⟨ha,h.2⟩)).elim,fun hd => (yes hd).elim⟩

end

def steady {n} {I J : Type} (S : J → RowSet n) (col : (I → Prop) → J → Prop) (P : Test n) :=
  ∃ Q, related P Q ∧ ∀ f, ticket S (col f) Q

def tracks {n} {I J : Type} (S : J → RowSet n) (col : (I → Prop) → J → Prop) (i : I) (P : Test n) :=
  ∃ z : Prop, ∀ f, ticket S (col f) (fun x => P x ↔ (f i ↔ z))

theorem steady_rel {n} {I J : Type} {S : J → RowSet n} {col : (I → Prop) → J → Prop}
    {P Q : Test n} (rel : related P Q) (h : steady S col Q) : steady S col P := by
  obtain ⟨R,r,t⟩ := h
  exact ⟨R,rel_trans rel r,t⟩

theorem tracks_rel {n} {I J : Type} {S : J → RowSet n} {col : (I → Prop) → J → Prop}
    {P Q : Test n} {i : I} (rel : related P Q) (h : tracks S col i Q) : tracks S col i P := by
  obtain ⟨z,t⟩ := h
  rcases rel with r | r
  · exact ⟨z,fun f => ticket_map (t f) (fun x hx => (r x).trans hx)⟩
  · refine ⟨¬ z,fun f => ticket_map (t f) (fun x hx => ?_)⟩
    have := r x
    tauto

theorem find_deep {n} {I J : Type} {S : J → RowSet n} {col : (I → Prop) → J → Prop}
    {v : Signals (Fin n)} (need : I → Prop) (p : I → Bool → GatePin n) (old : Ref (Fin n) → Prop)
    (onPin : ∀ i, need i → ∀ (f : I → Prop), f i → ∀ b, ticket S (col f) (pinTrue v (p i b)))
    (offGate : ∀ i, need i → ∀ (f : I → Prop), ¬ f i →
      ticket S (col f) (fun x => ¬ ∀ b, pinTrue v (p i b) x))
    (classify : ∀ i, need i → ∀ b, old (p i b).1 →
      steady S col (pinTrue v (p i b)) ∨ ∃ j, j ≠ i ∧ tracks S col j (pinTrue v (p i b))) :
    ∀ i, need i → ∃ b, ¬ old (p i b).1 ∧
      ∀ j, need j → ∀ c, (p j c).1 = (p i b).1 → j = i := by
  classical
  intro i hi
  by_contra! none
  let f₀ (_ : I) := True
  let f₁ (j : I) := j ≠ i
  have force (b : Bool) : ticket S (col f₁) (pinTrue v (p i b)) := by
    by_cases ho : old (p i b).1
    · rcases classify i hi b ho with ⟨Q,r,t⟩ | ⟨j,ne,z,t⟩
      · have sign := ticket_sign r (onPin i hi f₀ trivial b) (t f₀)
        exact ticket_map (t f₁) (fun x h => (sign x).mpr h)
      · let f (l : I) := if l = j then ¬ z else True
        have fi : f i := by simp [f,Ne.symm ne]
        obtain ⟨x,hx,tx⟩ := ticket_two (onPin i hi f fi b) (t f)
        have contra := tx.mp hx
        change (if j = j then ¬ z else True) ↔ z at contra
        simp at contra
    · obtain ⟨j,hj,c,eq,ne⟩ := none b ho
      have sign := ticket_sign (same_source v eq) (onPin j hj f₀ trivial c) (onPin i hi f₀ trivial b)
      exact ticket_map (onPin j hj f₁ ne c) (fun x h => (sign x).mp h)
  obtain ⟨x,hn,hl,hr⟩ := ticket_three (offGate i hi f₁ (fun h => h rfl)) (force false) (force true)
  exact hn (fun b => by cases b <;> assumption)

def rowState {I : Type} (need pol f : I → Prop) (i : I) := ¬ need i ∨ (f i ↔ pol i)

section

variable {n : ℕ} {I : Type} {S : I → RowSet n} {pos pol : I → Prop} {v : Signals (Fin n)}
variable {a e : I → GatePin n}
variable (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (sz : ∀ i, 3 ≤ (S i).card)
variable (form : ∀ i x, rowCond (S i) (pos i) x ↔ pinTrue v (a i) x ∧ pinTrue v (e i) x)

abbrev chart {n} {I : Type} (S : I → RowSet n) (pos : I → Prop) (e : I → GatePin n) (pol f : I → Prop) :=
  coloring pos (rowState (waiting S pos e) pol f)

include pair sz in
theorem settled_row (i : I) (hi : ¬ waiting S pos e i) (f : I → Prop) :
    ticket S (chart S pos e pol f) (rowCond (S i) (pos i)) :=
  ticket_map (color_row pair sz _ i) (fun _ h => h.mpr (Or.inl hi))

include pair sz in
theorem moving_row (i : I) (hi : waiting S pos e i) :
    tracks S (chart S pos e pol) i (rowCond (S i) (pos i)) :=
  ⟨pol i,fun f => ticket_map (color_row pair sz (rowState (waiting S pos e) pol f) i)
    (fun _ h => h.trans ⟨fun z => z.resolve_left (fun hn => hn hi),Or.inr⟩)⟩

include pair sz form in
theorem moving_base (i : I) (hi : waiting S pos e i) (f : I → Prop) :
    ticket S (chart S pos e pol f) (fun x => pinTrue v (a i) x ↔ (f i ↔ pol i)) :=
  ticket_map (base_ticket pair sz form (rowState (waiting S pos e) pol f) (fun _ h => Or.inl h) i hi)
    (fun _ h => h.trans ⟨fun z => z.resolve_left (fun hn => hn hi),Or.inr⟩)

include pair sz form in
theorem steady_extra (i : I) : steady S (chart S pos e pol) (pinTrue v (e i)) := by
  have doneRow (j : I) (hj : ¬ waiting S pos e j) : steady S (chart S pos e pol) (pinTrue v (e j)) :=
    ⟨_,Or.inl (fun _ => Iff.rfl),fun f => ticket_map (settled_row pair sz j hj f)
      (fun x h => ((form j x).mp h).2)⟩
  by_cases hi : waiting S pos e i
  · by_cases gate : ∃ k, (e i).1 = some (.inr k)
    · obtain ⟨k,eq⟩ := gate
      let uses (j : I) (l : ℕ) := 4 ≤ (S j).card ∧ (e j).1 = some (.inr l)
      obtain ⟨j,win,use,_⟩ := priority_rep (uses := uses) (pos := pos) (i := i) (k := k) ⟨hi.1,eq⟩
      exact steady_rel (same_source v (eq.trans use.2.symm)) (doneRow j (fun w => w.2 ⟨k,win⟩))
    · obtain ⟨q,eq,t⟩ := pin_raw_ticket (S := S) v (e i) (by simpa using gate)
      exact ⟨_,same_source v eq.symm,fun f => t _⟩
  · exact doneRow i hi

end

def oldRef {n} {I O : Type} (idx : O → ℕ) (a e : I → GatePin n) (r : Ref (Fin n)) :=
  (¬ ∃ k, r = some (.inr k)) ∨ (∃ o, r = some (.inr (idx o))) ∨
  (∃ j, r = (a j).1) ∨ (∃ j, r = (e j).1)

section

variable {n : ℕ} {I O : Type} {S : I → RowSet n} {pos pol : I → Prop} {v : Signals (Fin n)}
variable {a e : I → GatePin n} {base : I → ℕ} {idx : O → ℕ} {out : O → GatePin n}
variable {K : Finset ℕ} {p : I → Bool → GatePin n}
variable (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (sz : ∀ i, 3 ≤ (S i).card)
variable (form : ∀ i x, rowCond (S i) (pos i) x ↔ pinTrue v (a i) x ∧ pinTrue v (e i) x)
variable (asrc : ∀ i, (a i).1 = some (.inr (base i))) (osrc : ∀ o, (out o).1 = some (.inr (idx o)))
variable (prior : ∀ i b, Prior K (base i) (p i b))
variable (splitGate : ∀ i x, (pinTrue v (a i) x ↔ pol i) ↔ ∀ b, pinTrue v (p i b) x)
variable (outClass : ∀ o, steady S (chart S pos e pol) (pinTrue v (out o)) ∨
  ∃ j, base j < idx o ∧ tracks S (chart S pos e pol) j (pinTrue v (out o)))

include pair sz form asrc osrc prior splitGate outClass in
theorem deep_sides : ∀ i, waiting S pos e i → ∃ b, ¬ oldRef idx a e (p i b).1 ∧
    ∀ j, waiting S pos e j → ∀ c, (p j c).1 = (p i b).1 → j = i := by
  let col := chart S pos e pol
  have switch (i : I) (hi : waiting S pos e i) (f : I → Prop) :
      ticket S (col f) (fun x => (∀ b, pinTrue v (p i b) x) ↔ f i) := by
    apply ticket_map (moving_base (pol := pol) pair sz form i hi f)
    intro x h
    have eqn := splitGate i x
    tauto
  apply find_deep (col := col) (waiting S pos e) p (oldRef idx a e)
  · exact fun i hi f hf b => ticket_map (switch i hi f) (fun _ h => h.mpr hf b)
  · exact fun i hi f hf => ticket_map (switch i hi f) (fun _ h z => hf (h.mp z))
  intro i _ b old
  rcases old with raw | ⟨o,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩
  · obtain ⟨q,ref,t⟩ := pin_raw_ticket (S := S) v (p i b) (by simpa using raw)
    exact Or.inl ⟨_,same_source v ref.symm,fun f => t (col f)⟩
  · have rel := same_source v (eq.trans (osrc o).symm)
    rcases outClass o with st | ⟨j,lt,tr⟩
    · exact Or.inl (steady_rel rel st)
    · have before := (prior i b _ eq).2
      exact Or.inr ⟨j,fun h => by subst j; omega,tracks_rel rel tr⟩
  · have rel := same_source v eq
    by_cases hj : waiting S pos e j
    · have before := (prior i b _ (eq.trans (asrc j))).2
      exact Or.inr ⟨j,fun h => by subst j; omega,
        tracks_rel rel ⟨pol j,moving_base pair sz form j hj⟩⟩
    · exact Or.inl ⟨_,rel,fun f => ticket_map (settled_row (pol := pol) pair sz j hj f)
        (fun x h => ((form j x).mp h).1)⟩
  · exact Or.inl (steady_rel (same_source v eq) (steady_extra (pol := pol) pair sz form j))

end

def isThird {n} {I O : Type} (S : I → RowSet n) (pos : I → Prop) (idx : O → ℕ)
    (a e : I → GatePin n) (p : I → Bool → GatePin n) (i : I) (k : ℕ) :=
  allocated (extraCan S pos e) i k ∨
    (waiting S pos e i ∧ ∃ b, (p i b).1 = some (.inr k) ∧ ¬ oldRef idx a e (p i b).1 ∧
      ∀ j, waiting S pos e j → ∀ c, (p j c).1 = (p i b).1 → j = i)

section

variable {n : ℕ} {I O : Type} {S : I → RowSet n} {pos : I → Prop}
variable {a e : I → GatePin n} {idx : O → ℕ} {base : I → ℕ} {p : I → Bool → GatePin n}

theorem third_exists (deep : ∀ i, waiting S pos e i → ∃ b, ¬ oldRef idx a e (p i b).1 ∧
    ∀ j, waiting S pos e j → ∀ c, (p j c).1 = (p i b).1 → j = i)
    (i : I) (hi : 4 ≤ (S i).card) : ∃ k, isThird S pos idx a e p i k := by
  classical
  by_cases win : paid (extraCan S pos e) i
  · obtain ⟨k,h⟩ := win
    exact ⟨k,Or.inl h⟩
  · have wait := And.intro hi win
    obtain ⟨b,new,only⟩ := deep i wait
    have bin : ∃ k, (p i b).1 = some (.inr k) := by
      by_contra no
      exact new (Or.inl no)
    obtain ⟨k,eq⟩ := bin
    exact ⟨k,Or.inr ⟨wait,b,eq,new,only⟩⟩

theorem third_unique {i j k} (h : isThird S pos idx a e p i k) (t : isThird S pos idx a e p j k) :
    i = j := by
  rcases h with h | ⟨wi,b,eb,nb,ub⟩ <;> rcases t with t | ⟨wj,c,ec,nc,uc⟩
  · exact allocated_unique h t
  · have eq := (allocated_can h).1.2
    exact (nc (Or.inr (Or.inr (Or.inr ⟨i,ec.trans eq.symm⟩)))).elim
  · have eq := (allocated_can t).1.2
    exact (nb (Or.inr (Or.inr (Or.inr ⟨j,eb.trans eq.symm⟩)))).elim
  · exact uc i wi b (eb.trans ec.symm)

theorem third_valid {K : Finset ℕ} (eValid : ∀ i, Inside K (e i)) (pValid : ∀ i b, Inside K (p i b))
    (asrc : ∀ i, (a i).1 = some (.inr (base i)))
    (eOut : ∀ i o, (e i).1 ≠ some (.inr (idx o))) (eBase : ∀ i j, (e i).1 ≠ (a j).1)
    {i k} (h : isThird S pos idx a e p i k) : k ∈ K ∧ (∀ o, k ≠ idx o) ∧ ∀ j, k ≠ base j := by
  rcases h with win | ⟨_,b,eq,new,_⟩
  · have eq := (allocated_can win).1.2
    exact ⟨eValid i k eq,fun o h => eOut i o (h ▸ eq),
      fun j h => eBase i j ((h ▸ eq).trans (asrc j).symm)⟩
  · exact ⟨pValid i b k eq,fun o h => new (Or.inr (Or.inl ⟨o,h ▸ eq⟩)),
      fun j h => new (Or.inr (Or.inr (Or.inl ⟨j,(h ▸ eq).trans (asrc j).symm⟩)))⟩

end

theorem count_three {O B L : Type} [Fintype O] [Fintype B] [Fintype L] {K : Finset ℕ}
    (out : O → ℕ) (base : B → ℕ) (third : L → ℕ)
    (om : ∀ o, out o ∈ K) (bm : ∀ b, base b ∈ K) (tm : ∀ l, third l ∈ K)
    (oi : Function.Injective out) (bi : Function.Injective base) (ti : Function.Injective third)
    (bo : ∀ b o, base b ≠ out o) (to_ : ∀ l o, third l ≠ out o) (tb : ∀ l b, third l ≠ base b) :
    Fintype.card O + Fintype.card B + Fintype.card L ≤ K.card := by
  let f : O ⊕ (B ⊕ L) → ↥K := Sum.elim (fun o => ⟨out o,om o⟩)
    (Sum.elim (fun b => ⟨base b,bm b⟩) (fun l => ⟨third l,tm l⟩))
  have inj : Function.Injective f := by
    intro x y eq
    have h := congrArg Subtype.val eq
    rcases x with x | x | x <;> rcases y with y | y | y
    · exact congrArg Sum.inl (oi h)
    · exact (bo y x h.symm).elim
    · exact (to_ y x h.symm).elim
    · exact (bo x y h).elim
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) (bi h)
    · exact (tb y x h.symm).elim
    · exact (to_ x y h).elim
    · exact (tb x y h).elim
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (ti h)
  simpa [Nat.add_assoc] using Fintype.card_le_of_injective f inj

abbrev bigSets {n} {O : Type} (S : O → RowSet n) (b : largeRows S) := S b.val

theorem output_class {n} {O : Type} {S : O → RowSet n} {v : Signals (Fin n)} {out : O → GatePin n}
    {pos pol : largeRows S → Prop} {e : largeRows S → GatePin n} {base : largeRows S → ℕ}
    {idx : O → ℕ} (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (spec : ∀ o x, hit (S o) x ↔ pinTrue v (out o) x) (early : ∀ b, base b < idx b.val) (o : O) :
    steady (bigSets S) (chart (bigSets S) pos e pol) (pinTrue v (out o)) ∨
    ∃ j, base j < idx o ∧ tracks (bigSets S) (chart (bigSets S) pos e pol) j (pinTrue v (out o)) := by
  let R := bigSets S
  have pr (i j : largeRows S) (ne : i ≠ j) := pair i.val j.val (fun h => ne (Subtype.ext h))
  have sz (b : largeRows S) : 3 ≤ (R b).card := b.property
  by_cases big : 3 ≤ (S o).card
  · let b : largeRows S := ⟨o,big⟩
    have rel : related (pinTrue v (out o)) (rowCond (R b) (pos b)) := by
      by_cases h : pos b
      · exact Or.inl (fun x => by simpa [rowCond,h,R,b] using (spec o x).symm)
      · exact Or.inr (fun x => by simpa [rowCond,h,R,b] using (spec o x).symm)
    by_cases w : waiting R pos e b
    · exact Or.inr ⟨b,early b,tracks_rel rel (moving_row pr sz b w)⟩
    · exact Or.inl ⟨_,rel,settled_row pr sz b w⟩
  · refine Or.inl ⟨fun x => ¬ hit (S o) x,Or.inr (fun x => by simpa using (spec o x).symm),?_⟩
    intro f
    apply ticket_miss
    intro b _
    exact pair b.val o (fun h => big (h ▸ b.property))

theorem active_count {n} {O : Type} [Fintype O] {S : O → RowSet n} {K : Finset ℕ} {v : Signals (Fin n)}
    {g : ℕ → Term (Fin n)} {out : O → GatePin n} {idx : O → ℕ}
    (hs : ∀ o, 2 ≤ (S o).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (src : ∀ o, (out o).1 = some (.inr (idx o))) (valid : ∀ o, idx o ∈ K)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ o x, hit (S o) x ↔ pinTrue v (out o) x) (clean : irredundant K v) :
    Fintype.card O + Fintype.card (largeRows S) +
      Fintype.card {b : largeRows S // 4 ≤ (S b.val).card} ≤ K.card := by
  classical
  let B := largeRows S
  let R := bigSets S
  let pos (b : B) := positivePin (out b.val) (g (idx b.val))
  let p (b : B) := sidePin (g (idx b.val))
  have sz (b : B) : 3 ≤ (R b).card := b.property
  have pr (i j : B) (ne : i ≠ j) := pair i.val j.val (fun h => ne (Subtype.ext h))
  have pf (b : B) (x : Input n) : rowCond (R b) (pos b) x ↔ ∀ c, pinTrue v (p b c) x := by
    unfold rowCond
    rw [show hit (R b) x ↔ pinTrue v (out b.val) x from spec b.val x]
    exact pin_split (src b.val) (node _ (valid b.val)) x
  have pp (b : B) (c : Bool) : Prior K (idx b.val) (p b c) := side_prior (ok _ (valid b.val)) c
  have dist (b : B) : (p b false).1 ≠ (p b true).1 := by
    apply sides_distinct clean (valid b.val) (src b.val) (node _ (valid b.val)) (ok _ (valid b.val))
    by_cases h : pos b
    · exact ⟨_,fun _ => h,fun _ => (spec b.val _).mp (hit_one (hs b.val))⟩
    · exact ⟨fun _ => false,fun q => ((hit_zero _ ((spec b.val _).mpr q))).elim,fun z => (h z).elim⟩
  have pOut (b : B) (c : Bool) (o : O) : (p b c).1 ≠ some (.inr (idx o)) := by
    intro eq
    by_cases same : b.val = o
    · have h := (pp b c _ eq).2
      rw [same] at h
      omega
    · exact parent_avoids_out hs pair same (fun x hx => (pf b x).mp hx c) (spec o)
        (eq.trans (src o).symm)
  choose pick own using private_exists pr sz pf
  let a (i : B) := p i (pick i)
  let e (i : B) := p i (!(pick i))
  choose base asrc using fun i : B => (own i).1
  have asource (i : B) : (a i).1 = some (.inr (base i)) := asrc i
  have aInfo (i : B) := pp i (pick i) _ (asource i)
  have early (i : B) : base i < idx i.val := (aInfo i).2
  have eBase (i j : B) : (e i).1 ≠ (a j).1 := by
    intro eq
    have same := (own j).2 i (!(pick i)) eq
    subst j
    change (p i (!(pick i))).1 = (p i (pick i)).1 at eq
    cases h : pick i <;> simp only [h,Bool.not_false,Bool.not_true] at eq
    · exact dist i eq.symm
    · exact dist i eq
  have baseInj : Function.Injective base := by
    intro i j eq
    apply (own j).2 i (pick i)
    exact (asource i).trans ((congrArg (fun k => some (Sum.inr k)) eq).trans (asource j).symm)
  have form (i : B) (x : Input n) : rowCond (R i) (pos i) x ↔ pinTrue v (a i) x ∧ pinTrue v (e i) x := by
    rw [pf]
    constructor
    · exact fun z => ⟨z _,z _⟩
    · rintro ⟨ha,he⟩ c
      change pinTrue v (p i (pick i)) x at ha
      change pinTrue v (p i (!(pick i))) x at he
      cases h : pick i <;> cases c <;> simp only [h,Bool.not_false,Bool.not_true] at ha he <;> assumption
  let pol (i : B) := positivePin (a i) (g (base i))
  let kids (i : B) := sidePin (g (base i))
  have prior (i : B) (c : Bool) : Prior K (base i) (kids i c) := side_prior (ok _ (aInfo i).1) c
  have splitGate (i : B) (x : Input n) : (pinTrue v (a i) x ↔ pol i) ↔ ∀ b, pinTrue v (kids i b) x :=
    pin_split (asource i) (node _ (aInfo i).1) x
  have deep := deep_sides pr sz form asource src prior splitGate
    (output_class (pos := pos) (pol := pol) (e := e) pair spec early)
  let L := {i : B // 4 ≤ (R i).card}
  choose third ht using fun l : L => third_exists deep l.val l.property
  have info (l : L) := third_valid (fun i k eq => (pp i (!(pick i)) k eq).1)
    (fun i c k eq => (prior i c k eq).1) asource (fun i => pOut i (!(pick i))) eBase (ht l)
  apply count_three idx base third valid (fun i => (aInfo i).1) (fun l => (info l).1)
  · intro i j eq
    apply output_unique hs pair
    apply related_transfer (spec i) (spec j)
    exact same_source v ((src i).trans ((congrArg (fun k => some (Sum.inr k)) eq).trans (src j).symm))
  · exact baseInj
  · intro i j eq
    exact Subtype.ext (third_unique (eq ▸ ht i) (ht j))
  · exact fun b o eq => pOut b (pick b) o (eq ▸ asource b)
  · exact fun l => (info l).2.1
  · exact fun l => (info l).2.2

theorem reduced_third {n m} {S : Fin m → RowSet n} {K v} (net : Realizes S K v)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (clean : irredundant K v) :
    (∑ i, min 3 ((S i).card - 1)) ≤ K.card := by
  classical
  obtain ⟨g,o,ok,ends,node,spec⟩ := net
  let I := {i : Fin m // 2 ≤ (S i).card}
  let R (i : I) := S i.val
  let O (i : I) := o i.val
  have hs (i : I) : 2 ≤ (R i).card := i.property
  have pr (i j : I) (ne : i ≠ j) := pair i.val j.val (fun h => ne (Subtype.ext h))
  have sp (i : I) : ∀ x, hit (R i) x ↔ pinTrue v (O i) x := spec i.val
  choose idx src using fun i => gate_source (sp i) (sturdy_hit (hs i))
  have valid i := ends i.val (idx i) (src i)
  have charge := active_count hs pr src valid ok node sp clean
  have base : (∑ i, min 2 ((S i).card - 1)) = Fintype.card I + Fintype.card (largeRows R) :=
    tier_count S
  let Q := {b : largeRows R // 4 ≤ (R b.val).card}
  have eqv : Q ≃ ↥(quadRows S) := {
    toFun := fun q => ⟨q.val.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q.property⟩⟩
    invFun := fun j => by
      have h := (Finset.mem_filter.mp j.property).2
      exact ⟨⟨⟨j.val,by omega⟩,by change 3 ≤ (S j.val).card; omega⟩,h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have cq : Fintype.card Q = (quadRows S).card := (Fintype.card_congr eqv).trans (Fintype.card_coe _)
  have decomp : (∑ i, min 3 ((S i).card - 1)) = (∑ i, min 2 ((S i).card - 1)) + (quadRows S).card := by
    unfold quadRows
    rw [Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega
  rw [decomp,base,← cq]
  exact charge

theorem net_third {n m} {S : Fin m → RowSet n} {K v} (net : Realizes S K v)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) :
    (∑ i, min 3 ((S i).card - 1)) ≤ K.card := by
  obtain ⟨J,le,reduced,clean⟩ := minimize K v net
  exact (reduced_third reduced pair clean).trans le

theorem circuit_third {n m} (S : Fin m → Finset (Fin n))
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (gates : List Gate) (out : Fin m → ℕ)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (spec : ∀ w (x : Fin n → Bool), Circuit.eval ⟨gates,out w⟩ (List.ofFn x) =
      decide (∃ a ∈ S w, x a = true)) :
    (∑ i, min 3 ((S i).card - 1)) + PEqualNP.NotBracket.notCount ⟨gates,0⟩ ≤ gates.length := by
  classical
  let C : Circuit := ⟨gates,0⟩
  have fan : FanInTwo C := by
    intro g mem
    obtain ⟨ho,len⟩ := hg g mem
    refine ⟨?_,len⟩
    rcases ho with h | h | h <;> rw [h] <;> simp
  obtain ⟨gs,pins,ord,sz,bounds,valeq⟩ := signed_bridge n C fan
  obtain ⟨v,g,o,ok,ends,node,output⟩ := signed_support gs ord
    (fun i => pins (out i)) (fun i => bounds (out i))
  have good (i : Fin m) (x : Input n) : hit (S i) x ↔ pinTrue v (o i) x := by
    unfold pinTrue
    rw [← output]
    change _ ↔ pinVal (signedWires gs (List.ofFn x)) (pins (out i)) = true
    rw [valeq]
    change _ ↔ Circuit.eval ⟨gates,out i⟩ (List.ofFn x) = true
    simp [spec,hit]
  have run : Realizes S (Finset.range gs.length) v := ⟨g,o,ok,ends,node,good⟩
  have bound := net_third run pair
  rw [Finset.card_range] at bound
  change gs.length + PEqualNP.NotBracket.notCount ⟨gates,0⟩ = gates.length at sz
  omega

end PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpthird_aux


namespace PEqualNP.Outside.L_meta_139298_aux

theorem L_meta_tmpthird : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, min 3 ((S w).card - 1)) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  exact fun n m S => PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpthird_aux.circuit_third (n := n) (m := m) S

end PEqualNP.Outside.L_meta_139298_aux

namespace PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfreethird_aux

open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmptriple_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpadjoin_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpquad_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfree_aux
open PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpthird_aux
open scoped BigOperators Classical

def thirdCost {n} (s A : Finset (Fin n)) := min (s.card - 1) (3 + (s ∩ A).card)

def thirdBound {n m} (S : Fin m → Finset (Fin n)) (A : Finset (Fin n)) :=
  ∑ i, thirdCost (S i) A

theorem third_drop {n m} (S : Fin m → Finset (Fin n)) {A : Finset (Fin n)}
    {p : Fin n} (hp : p ∈ A) :
    thirdBound S A ≤ thirdBound (drop S p) A + (liveRows S p).card := by
  classical
  unfold thirdBound liveRows
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : p ∈ S i
  · have inter : (S i).erase p ∩ A = (S i ∩ A).erase p := by
      ext a
      simp
    have e := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi,hp⟩)
    simp only [thirdCost,inter,drop,Finset.card_erase_of_mem hi,e,hi,true_and]
    split <;> omega
  · simp [drop,hi]

theorem third_base {n m} (S : Fin m → Finset (Fin n)) (A : Finset (Fin n))
    (stop : ¬ ∃ i, 5 ≤ (S i).card ∧ ∃ p ∈ A, p ∈ S i) :
    thirdBound S A ≤ ∑ i, min 3 ((S i).card - 1) := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases large : 5 ≤ (S i).card
  · have empty : S i ∩ A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hi,ha⟩ := Finset.mem_inter.mp hp
      exact stop ⟨i,large,p,ha,hi⟩
    simp [thirdCost,empty,min_comm]
  · unfold thirdCost
    omega

theorem net_freethird {n m} (S : Fin m → Finset (Fin n)) (A : Finset (Fin n))
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (good : eligible S A) :
    ∀ {K v}, Realizes S K v → thirdBound S A ≤ K.card := by
  classical
  by_cases active : ∃ i, 5 ≤ (S i).card ∧ ∃ p ∈ A, p ∈ S i
  · obtain ⟨w,big,p,hp,pw⟩ := active
    have hw : w ∈ liveRows S p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pw,by omega⟩
    have decrease : price (drop S p) < price S := by
      have eq := price_erase S p
      change price (drop S p) + _ = _ at eq
      have pos := Finset.card_pos.mpr ⟨w,hw⟩
      omega
    have next : floorBound (drop S p) (thirdBound (drop S p) A) :=
      fun {_ _} run => net_freethird (drop S p) A (erased_pair pair p) (eligible_drop good p) run
    intro run
    exact (third_drop S hp).trans (deletion pair pw (by omega : 3 ≤ (S w).card)
      (fun i hi bi => good p hp i w hi bi pw (by omega)) next run)
  · intro run
    exact (third_base S A active).trans (net_third run pair)
termination_by price S

end PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfreethird_aux


namespace PEqualNP.Outside.L_meta_139298_aux

theorem L_meta_tmpfreethird : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, min ((S w).card - 1) (3 + (S w ∩ (Finset.univ.filter (fun p : Fin n => (Finset.univ.filter (fun i : Fin m => p ∈ S i ∧ 3 ≤ (S i).card)).card ≤ 1))).card)) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  intro n m S pair
  exact PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfree_aux.circuit_bound S
    (fun {_ _} run => PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfreethird_aux.net_freethird S _ pair
      (PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfree_aux.eligible_full S) run)

end PEqualNP.Outside.L_meta_139298_aux

theorem PEqualNP.Outside.L_meta_139298 : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)),
  (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) →
  ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ),
    (∀ g ∈ gs,
      (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
       g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
       g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧
      g.inputs.length ≤ 2) →
    (∀ (i : Fin m) (x : Fin n → Bool),
      PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs, out i⟩ (List.ofFn x) =
        decide (∃ v ∈ S i, x v = true)) →
    (∑ i : Fin m, min ((S i).card - 1) (3 + ((S i) ∩ (Finset.univ.filter fun p => ((Finset.univ : Finset (Fin m)).filter fun j => p ∈ S j ∧ 3 ≤ (S j).card).card ≤ 1)).card)) + PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ gs.length := by
  intro n m S lin gs out fan spec
  exact PEqualNP.Outside.L_meta_139298_aux.L_meta_tmpfreethird n m S lin gs out fan spec
