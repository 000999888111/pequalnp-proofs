import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139294_aux.L_meta_tmptriple_aux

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

end PEqualNP.Outside.L_meta_139294_aux.L_meta_tmptriple_aux


namespace PEqualNP.Outside.L_meta_139294_aux

theorem L_meta_tmptriple : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, min 2 ((S w).card - 1)) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  intro n m S pair gates out hg spec
  exact PEqualNP.Outside.L_meta_139294_aux.L_meta_tmptriple_aux.lower S pair gates out hg spec

end PEqualNP.Outside.L_meta_139294_aux

namespace PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpadjoin_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_139294_aux.L_meta_tmptriple_aux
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

end PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpadjoin_aux


namespace PEqualNP.Outside.L_meta_139294_aux

theorem L_meta_tmpadjoin : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)) (p : Fin n), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → (∀ i : Fin m, ((S i).erase p).card ≤ 3) → (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card ≤ 2 → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, ((S w).card - 1)) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  intro n m S p pair small degree gates out fan spec
  exact PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpadjoin_aux.circuit_adjoin S p pair small degree gates out fan spec

end PEqualNP.Outside.L_meta_139294_aux

namespace PEqualNP.Outside.L_meta_139294_aux.L_meta_tmppoint_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_139294_aux.L_meta_tmptriple_aux
open PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpadjoin_aux
open scoped BigOperators Classical

def sparse {n} (x : Input n) :=
  ∃ s : Finset (Fin n), s.card ≤ 2 ∧ ∀ a, x a = true → a ∈ s

theorem sparse_zero {n} : sparse (n := n) (fun _ => false) :=
  ⟨∅,by simp,by simp⟩

theorem sparse_point {n} (a : Fin n) : sparse (point a) :=
  ⟨{a},by simp,by simp [point]⟩

def rare {n} (M : Test n) := (∃ x, M x) ∧ ∀ x, sparse x → ¬ M x

theorem shrink {n} (L R : Finset (Fin n)) (x : Input n) :
    ∃ y, sparse y ∧ (hit L x ↔ hit L y) ∧ (hit R x ↔ hit R y) := by
  have pick (T : Finset (Fin n)) :
      ∃ A : Finset (Fin n), A.card ≤ 1 ∧ (∀ a ∈ A, x a = true) ∧
        (hit T x → ∃ a ∈ A, a ∈ T) := by
    by_cases h : hit T x
    · obtain ⟨a,ha,on⟩ := h
      exact ⟨{a},by simp,by simpa using on,fun _ => ⟨a,by simp,ha⟩⟩
    · exact ⟨∅,by simp,by simp,fun e => (h e).elim⟩
  obtain ⟨A,ca,sa,ha⟩ := pick L
  obtain ⟨B,cb,sb,hb⟩ := pick R
  let y : Input n := fun a => decide (a ∈ A ∪ B)
  have back (T) : hit T y → hit T x := by
    rintro ⟨a,atT,hy⟩
    rcases Finset.mem_union.mp (of_decide_eq_true hy) with h | h
    · exact ⟨a,atT,sa a h⟩
    · exact ⟨a,atT,sb a h⟩
  refine ⟨y,⟨A ∪ B,by have := Finset.card_union_le A B; omega,fun _ => of_decide_eq_true⟩,
    ⟨?_,back L⟩,⟨?_,back R⟩⟩
  · intro e
    obtain ⟨a,ha,ht⟩ := ha e
    exact ⟨a,ht,decide_eq_true (Finset.mem_union_left _ ha)⟩
  · intro e
    obtain ⟨a,hb,ht⟩ := hb e
    exact ⟨a,ht,decide_eq_true (Finset.mem_union_right _ hb)⟩

theorem rare_shape {n} {M : Test n} (rm : rare M) {T : Finset (Fin n)} :
    ¬ related M (hit T) := by
  intro r
  obtain ⟨x,hx⟩ := rm.1
  obtain ⟨y,sy,eq,_⟩ := shrink T ∅ x
  exact rm.2 y sy ((rel_agree r eq).mp hx)

theorem avoids {n} {M P : Test n} (rm : rare M) (zero : ¬ P (fun _ => false))
    (seen : ∃ x, sparse x ∧ P x) : ¬ related P M := by
  rintro (e | e)
  · obtain ⟨x,small,hx⟩ := seen
    exact rm.2 x small ((e x).mp hx)
  · exact zero ((e _).mpr (rm.2 _ sparse_zero))

def extraRole {n} {I : Type} (S : I → Finset (Fin n)) (D : I → Prop) (i : I) (P : Test n) :=
  role S D i P ∨ (¬ D i ∧ (∀ x, hit (S i) x → P x) ∧ ∀ x, sparse x → (P x ↔ hit (S i) x))

theorem extra_dir {n} {I : Type} {S : I → Finset (Fin n)} {D : I → Prop} {i : I} {P : Test n}
    (h : extraRole S D i P) :
    (∀ x, P x → hit (S i) x) ∨ (∀ x, hit (S i) x → P x) := by
  rcases h with (⟨_,u⟩ | ⟨_,u⟩) | ⟨_,u,_⟩
  · exact Or.inl u.1
  · exact Or.inr u.1
  · exact Or.inr u

theorem outside_point {n} {I : Type} {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} (ne : i ≠ j) : ∃ a ∈ S i, a ∉ S j := by
  obtain ⟨a,ha,offa⟩ := hit_other hs pair ne
  exact ⟨a,ha,by simpa [off] using offa⟩

theorem replacement_unique {n} {I : Type} {S : I → Finset (Fin n)} {D : I → Prop}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} {P Q : Test n} (ni : ¬ D i) (inc : ∀ x, hit (S i) x → P x)
    (sm : ∀ x, sparse x → (P x ↔ hit (S i) x))
    (rq : extraRole S D j Q) (rel : related P Q) : i = j := by
  by_contra ne
  have conjCase (inc' : ∀ x, hit (S j) x → Q x) : False := by
    rcases rel with pos | neg
    · obtain ⟨a,ha,hb⟩ := outside_point hs pair (Ne.symm ne)
      exact hb ((hit_point _ _).mp ((sm _ (sparse_point a)).mp
        ((pos _).mpr (inc' _ ((hit_point _ _).mpr ha)))))
    · exact (neg _).mp (inc _ (hit_one (hs i))) (inc' _ (hit_one (hs j)))
  rcases rq with (⟨_,d⟩ | ⟨_,c⟩) | ⟨_,u,_⟩
  · rcases rel with pos | neg
    · exact miss_self _ (d.1 _ ((pos _).mp (inc _ (hit_other hs pair ne))))
    · obtain ⟨x,qx,hx⟩ := d.2.2 i ni
      exact (neg x).mp (inc x hx) qx
  · exact conjCase c.1
  · exact conjCase u

theorem extra_unique {n} {I : Type} {S : I → Finset (Fin n)} {D : I → Prop}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} {P Q : Test n} (p : extraRole S D i P) (q : extraRole S D j Q)
    (rel : related P Q) : i = j := by
  rcases p with p | ⟨ni,inc,sm⟩
  · rcases q with q | ⟨nj,inc,sm⟩
    · exact role_unique hs pair p q rel
    · exact (replacement_unique hs pair nj inc sm (Or.inl p) (related_swap rel)).symm
  · exact replacement_unique hs pair ni inc sm q rel

def extraPattern {n} (s : Finset (Fin n)) (P : Test n) :=
  pattern s P ∨ (¬ P (fun _ => false) ∧ ∀ a ∈ s, P (point a))

theorem sparse_disj {n} {I : Type} {S : I → Finset (Fin n)} (D : I → Prop)
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i : I} (di : D i) {F W : Test n} (two : twoSingles F) (eqn : ∀ x, hit (S i) x ↔ F x ∨ W x) :
    ∃ P, (P = F ∨ P = W) ∧ sturdy P ∧ disjRole S D i P ∧ pattern (S i) P ∧ ∃ x, sparse x ∧ P x := by
  classical
  obtain ⟨a,b,ab,fa,fb⟩ := two
  have fi x (hx : F x) := (eqn x).mpr (Or.inl hx)
  have wi x (hx : W x) := (eqn x).mpr (Or.inr hx)
  have fz : ¬ F (fun _ => false) := fun h => hit_zero _ (fi _ h)
  have wz : ¬ W (fun _ => false) := fun h => hit_zero _ (wi _ h)
  by_cases meet : ∀ j, ¬ D j → ∃ x, F x ∧ hit (S j) x
  · refine ⟨F,Or.inl rfl,⟨⟨_,fa⟩,⟨_,fz⟩,Or.inl fz,?_⟩,⟨fi,?_,meet⟩,Or.inl ⟨fi,a,b,ab,fa,fb⟩,_,sparse_point a,fa⟩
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
    obtain ⟨y,sy,yi,yj⟩ := shrink (S i) (S j) (fun _ => true)
    refine ⟨W,Or.inr rfl,⟨⟨_,top⟩,⟨_,wz⟩,Or.inl wz,?_⟩,⟨wi,?_,?_⟩,Or.inr ⟨fun hw => miss_self _ (wi _ hw),?_⟩,y,sy,
      both y (yi.mp (hit_one (hs i))) (yj.mp (hit_one (hs j)))⟩
    · exact fun c => ⟨_,both _ (hit_except (hs i) c) (hit_except (hs j) c),by simp [off]⟩
    · intro l hl ne
      have jl : j ≠ l := fun e => hj (e ▸ hl)
      exact ⟨_,both _ (hit_other hs pair ne) (hit_other hs pair jl),miss_self _⟩
    · exact fun l _ => ⟨_,top,hit_one (hs l)⟩
    · intro a ha
      have ne : j ≠ i := fun e => hj (e ▸ di)
      exact both _ (bit_hit ha _) (hit_more (hit_other hs pair ne) a)

theorem sparse_large {n} {I : Type} {S : I → Finset (Fin n)} (D : I → Prop)
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i : I} (di : D i) (big : 3 ≤ (S i).card) {U W : Test n} (eqn : ∀ x, hit (S i) x ↔ U x ∨ W x) :
    ∃ P, (P = U ∨ P = W) ∧ sturdy P ∧ disjRole S D i P ∧ pattern (S i) P ∧ ∃ x, sparse x ∧ P x := by
  rcases cover_three big eqn with hu | hw
  · exact sparse_disj D hs pair di hu eqn
  · obtain ⟨P,h,hp,hr⟩ := sparse_disj D hs pair di hw (fun x => (eqn x).trans or_comm)
    exact ⟨P,h.symm,hp,hr⟩

theorem sparse_conj {n} {I : Type} {S : I → Finset (Fin n)} {D : I → Prop} {i : I}
    (hs : 2 ≤ (S i).card) (ni : ¬ D i) {M U W : Test n} (rm : rare M)
    (form : ∀ x, hit (S i) x ↔ U x ∧ W x) :
    ∃ P, (P = U ∨ P = W) ∧ sturdy P ∧ extraRole S D i P ∧ extraPattern (S i) P ∧ ¬ related P M := by
  obtain ⟨P,choice,st,con⟩ := conj_choose hs form
  by_cases no : ¬ related P M
  · exact ⟨P,choice,st,Or.inl (Or.inr ⟨ni,con⟩),
      Or.inl (Or.inr ⟨con.2,fun _ ha => con.1 _ (bit_hit ha _)⟩),no⟩
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp hs
  have pa := con.1 _ ((hit_point _ _).mpr ha)
  have rel := Classical.byContradiction no
  have ones (x) (sx : sparse x) : P x := by
    rcases rel with pos | neg
    · exact (rm.2 _ (sparse_point a) ((pos _).mp pa)).elim
    · exact (neg _).mpr (rm.2 _ sx)
  have other (Q : Test n) (pick : Q = U ∨ Q = W) (f : ∀ x, hit (S i) x ↔ P x ∧ Q x) :
      ∃ T, (T = U ∨ T = W) ∧ sturdy T ∧ extraRole S D i T ∧ extraPattern (S i) T ∧ ¬ related T M := by
    have inc (x) (h : hit (S i) x) := ((f x).mp h).2
    have small (x) (sx : sparse x) : Q x ↔ hit (S i) x :=
      ⟨fun h => (f x).mpr ⟨ones x sx,h⟩,inc x⟩
    have zero := fun h => hit_zero _ ((small _ sparse_zero).mp h)
    have qa := inc _ ((hit_point _ _).mpr ha)
    exact ⟨Q,pick,⟨⟨_,qa⟩,⟨_,zero⟩,Or.inl zero,
      fun c => ⟨_,inc _ (hit_except hs c),by simp [off]⟩⟩,Or.inr ⟨ni,inc,small⟩,
      Or.inr ⟨zero,fun c hc => inc _ ((hit_point _ _).mpr hc)⟩,
      avoids rm zero ⟨_,sparse_point a,qa⟩⟩
  rcases choice with rfl | rfl
  · exact other W (Or.inr rfl) form
  · exact other U (Or.inl rfl) (fun x => (form x).trans and_comm)

theorem rare_parent {n} {I : Type} {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (o : I → Lit (Fin n))
    (idx : I → ℕ) (src : ∀ i, (o i).1 = some (.inr (idx i)))
    (valid : ∀ i, idx i ∈ K) (ok : ∀ k ∈ K, TermOk K k (g k))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    {M : Test n} (rm : rare M) (i : I) (large : 3 ≤ (S i).card) :
    ∃ k ∈ K, k < idx i ∧ ∃ p : Lit (Fin n), p.1 = some (.inr k) ∧
      extraRole S (fun l => disjunction (o l) (g (idx l)) = true) i (pinTrue v p) ∧ extraPattern (S i) (pinTrue v p) ∧ ¬ related (pinTrue v p) M := by
  let D (l : I) := disjunction (o l) (g (idx l)) = true
  let t := g (idx i)
  let d := disjunction (o i) t
  let u := negBy d t.2.1
  let w := negBy d t.2.2
  have form (x) : hit (S i) x ↔ if d then pinTrue v u x ∨ pinTrue v w x else pinTrue v u x ∧ pinTrue v w x :=
    (spec i x).trans (oriented_gate (src i) (node _ (valid i)) x)
  have choosePin : ∃ P, (P = pinTrue v u ∨ P = pinTrue v w) ∧ sturdy P ∧ extraRole S D i P ∧ extraPattern (S i) P ∧ ¬ related P M := by
    cases hd : d with
    | false =>
      exact sparse_conj (hs i) (by change ¬ d = true; simp [hd]) rm
        (fun x => by simpa [hd] using form x)
    | true =>
      obtain ⟨P,hp,st,r,pat,seen⟩ := sparse_large D hs pair hd large (fun x => by simpa [hd] using form x)
      exact ⟨P,hp,st,Or.inl (Or.inl ⟨hd,r⟩),Or.inl pat,avoids rm (fun h => hit_zero _ (r.1 _ h)) seen⟩
  obtain ⟨P,hp,st,r,pat⟩ := choosePin
  have finish (p : Lit (Fin n)) (h : P = pinTrue v p) (prior : Prior K (idx i) p) :
      ∃ k ∈ K, k < idx i ∧ ∃ q : Lit (Fin n), q.1 = some (.inr k) ∧ extraRole S D i (pinTrue v q) ∧ extraPattern (S i) (pinTrue v q) ∧ ¬ related (pinTrue v q) M := by
    subst P
    obtain ⟨k,hk⟩ := gate_source (fun _ => Iff.rfl) st
    exact ⟨k,(prior k hk).1,(prior k hk).2,p,hk,r,pat⟩
  rcases hp with h | h
  · exact finish u h (ok _ (valid i)).1
  · exact finish w h (ok _ (valid i)).2

theorem rare_charged {n} {I : Type} [Fintype I] {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (o : I → Lit (Fin n))
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    {t : ℕ} (mp : GatePin n) (srcM : mp.1 = some (.inr t)) (ht : t ∈ K)
    (rm : rare (pinTrue v mp))
    (bound : K.card ≤ Fintype.card I + Fintype.card {i : I // 3 ≤ (S i).card} + 1)
    (k : ℕ) (hk : k ∈ K) (kt : k < t) :
    (∃ i, (o i).1 = some (.inr k)) ∨
    ∃ (i : I) (q : GatePin n), q.1 = some (.inr k) ∧ 3 ≤ (S i).card ∧
      extraPattern (S i) (pinTrue v q) ∧ separated v K k (S i) := by
  classical
  choose idx src using fun i => gate_source (spec i) (sturdy_hit (hs i))
  have valid i := ends i (idx i) (src i)
  let B := {i : I // 3 ≤ (S i).card}
  choose dest dv earlier p ps roles pats avoid using fun b : B =>
    rare_parent hs pair K v g o idx src valid ok node spec rm b.val b.property
  have oi : Function.Injective idx := by
    intro i j e
    apply output_unique hs pair
    exact related_transfer (spec i) (spec j) (same_source v (by rw [src i,src j,e]))
  have pi : Function.Injective dest := by
    intro b c e
    apply Subtype.ext
    apply extra_unique hs pair (roles b) (roles c)
    exact same_source v (by rw [ps b,ps c,e])
  have distinct (b : B) (i : I) : dest b ≠ idx i := by
    intro e
    have rel := same_source v (show (p b).1 = (o i).1 by rw [ps b,src i,e])
    have same : b.val = i := (owner hs pair (hs i) (Finset.Subset.refl (S i)) (extra_dir (roles b))
      (related_transfer (fun _ => Iff.rfl) (spec i) rel)).symm
    have lt := earlier b
    rw [same,e] at lt
    exact (Nat.lt_irrefl _ lt)
  have oiMem (i : I) : idx i ∈ K.erase t := by
    refine Finset.mem_erase.mpr ⟨?_,valid i⟩
    intro e
    apply rare_shape rm (T := S i)
    exact rel_trans (same_source v (by rw [srcM,src i,e])) (Or.inl fun x => (spec i x).symm)
  have piMem (b : B) : dest b ∈ K.erase t := by
    refine Finset.mem_erase.mpr ⟨?_,dv b⟩
    intro e
    exact avoid b (same_source v (by rw [ps b,srcM,e]))
  let charge : I ⊕ B → ↥(K.erase t) :=
    Sum.elim (fun i => ⟨idx i,oiMem i⟩) (fun b => ⟨dest b,piMem b⟩)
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
  have tight : Fintype.card (I ⊕ B) = Fintype.card ↥(K.erase t) := by
    apply Nat.le_antisymm (Fintype.card_le_of_injective charge inj)
    simp only [Fintype.card_coe,Finset.card_erase_of_mem ht,Fintype.card_sum]
    change K.card - 1 ≤ Fintype.card I + Fintype.card {i : I // 3 ≤ (S i).card}
    omega
  have sur := ((Fintype.bijective_iff_injective_and_card charge).mpr
    ⟨inj,tight⟩).2
  have cover (j) (hj : j ∈ K) (jt : j < t) : (∃ i, idx i = j) ∨ ∃ b, dest b = j := by
    obtain ⟨a,e⟩ := sur ⟨j,Finset.mem_erase.mpr ⟨Nat.ne_of_lt jt,hj⟩⟩
    have he := congrArg Subtype.val e
    rcases a with i | b
    · exact Or.inl ⟨i,he⟩
    · exact Or.inr ⟨b,he⟩
  rcases cover k hk kt with ⟨i,rfl⟩ | ⟨b,rfl⟩
  · exact Or.inl ⟨i,src i⟩
  · right
    refine ⟨b.val,p b,ps b,b.property,pats b,?_⟩
    intro j hj lt q sq T big sub rel
    rcases cover j hj (lt.trans kt) with ⟨i,rfl⟩ | ⟨c,rfl⟩
    · have r := rel_trans (same_source v ((src i).trans sq.symm)) rel
      have eq := owner hs pair big sub (Or.inl fun x => (spec i x).mpr) r
      have := earlier b
      rw [eq] at this
      omega
    · have r := rel_trans (same_source v ((ps c).trans sq.symm)) rel
      have eq : b = c := Subtype.ext (owner hs pair big sub (extra_dir (roles c)) r)
      subst c
      omega

theorem extra_gate {n} {s L R : Finset (Fin n)} {P U W : Test n} (d : Bool)
    (form : ∀ x, P x ↔ if d then U x ∨ W x else U x ∧ W x)
    (big : 3 ≤ s.card) (pat : extraPattern s P) (l : related U (hit L)) (r : related W (hit R))
    (ls : (L ∩ s).card ≤ 1) (rs : (R ∩ s).card ≤ 1) :
    ∃ T : Finset (Fin n), 2 ≤ T.card ∧ T ⊆ s ∧ ∀ x, P x ↔ hit T x := by
  rcases pat with pat | ⟨zero,yes⟩
  · exact pattern_gate d form big pat l r ls rs
  · exfalso
    have missing : ∃ a ∈ s, a ∉ L ∪ R := by
      by_contra! h
      have sub : s ⊆ (L ∩ s) ∪ (R ∩ s) := by
        intro a ha
        simpa [ha] using h a ha
      have le := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
      omega
    obtain ⟨a,ha,miss⟩ := missing
    have eqh (T : Finset (Fin n)) (na : a ∉ T) : hit T (point a) ↔ hit T (fun _ => false) := by
      simp [hit_point,na,hit_zero]
    have eu := rel_agree l (eqh L (fun h => miss (Finset.mem_union_left _ h)))
    have ew := rel_agree r (eqh R (fun h => miss (Finset.mem_union_right _ h)))
    apply zero ((form _).mpr ?_)
    have h := (form _).mp (yes a ha)
    cases d <;> simpa only [Bool.false_eq_true,ite_false,ite_true,eu,ew] using h

theorem rare_prefix {n} {I : Type} [Fintype I] {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (o : I → GatePin n)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    {t : ℕ} (mp : GatePin n) (srcM : mp.1 = some (.inr t)) (ht : t ∈ K)
    (rm : rare (pinTrue v mp))
    (bound : K.card ≤ Fintype.card I + Fintype.card {i : I // 3 ≤ (S i).card} + 1)
    (k : ℕ) (hk : k ∈ K) (kt : k < t) : goodGate S v k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q sq
    rcases rare_charged hs pair K v g o ok ends node spec mp srcM ht rm bound k hk kt with ⟨i,e⟩ | ⟨i,a,e,big,pat,sep⟩
    · exact ⟨S i,i,hs i,Finset.Subset.refl _,rel_trans (same_source v (sq.trans e.symm))
        (Or.inl (fun x => (spec i x).symm))⟩
    · let d := disjunction a (g k)
      obtain ⟨L,smallL,relL⟩ := parent_shape pair sep (fun j hj lt => ih j lt hj (lt.trans kt))
        (negBy d (g k).2.1) (ok k hk).1
      obtain ⟨R,smallR,relR⟩ := parent_shape pair sep (fun j hj lt => ih j lt hj (lt.trans kt))
        (negBy d (g k).2.2) (ok k hk).2
      obtain ⟨T,large,sub,shape⟩ := extra_gate d (oriented_gate e (node k hk))
        big pat relL relR smallL smallR
      exact ⟨T,i,large,sub,rel_trans (same_source v (sq.trans e.symm)) (Or.inl shape)⟩

theorem rare_lower {n m} {S : Fin m → Finset (Fin n)} {K v} (net : Realizes S K v)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (mp : GatePin n) (inside : Inside K mp) (rm : rare (pinTrue v mp)) :
    tier S + 2 ≤ K.card := by
  classical
  by_contra! short
  let I := {i : Fin m // 2 ≤ (S i).card}
  obtain ⟨g,o,ok,ends,node,spec⟩ := net
  by_cases isGate : ∃ t, mp.1 = some (.inr t)
  · obtain ⟨t,et⟩ := isGate
    have ht := inside t et
    have bound : K.card ≤ Fintype.card I + Fintype.card {i : I // 3 ≤ (S i.val).card} + 1 := by
      have count := tier_count S
      change tier S = Fintype.card I + Fintype.card {i : I // 3 ≤ (S i.val).card} at count
      omega
    have before := rare_prefix (S := fun i : I => S i.val) (fun i => i.property)
      (fun i j ne => pair i.val j.val (fun e => ne (Subtype.ext e)))
      K v g (fun i => o i.val) ok (fun i => ends i.val) node (fun i => spec i.val)
      mp et ht rm bound
    have shape (q : GatePin n) (prior : Prior K t q) : ∃ T, related (pinTrue v q) (hit T) := by
      by_cases gate : ∃ j, q.1 = some (.inr j)
      · obtain ⟨j,ej⟩ := gate
        obtain ⟨hj,lt⟩ := prior j ej
        obtain ⟨T,_,_,_,r⟩ := before j hj lt q ej
        exact ⟨T,r⟩
      · obtain ⟨T,_,r⟩ := raw_shape v q (by simpa using gate)
        exact ⟨T,r⟩
    let d := disjunction mp (g t)
    obtain ⟨L,rl⟩ := shape (negBy d (g t).2.1) (ok t ht).1
    obtain ⟨R,rr⟩ := shape (negBy d (g t).2.2) (ok t ht).2
    obtain ⟨x,hx⟩ := rm.1
    obtain ⟨y,sy,el,er⟩ := shrink L R x
    have form := oriented_gate et (node t ht)
    have h := (form x).mp hx
    apply rm.2 y sy ((form y).mpr ?_)
    change (if d then _ else _) at h ⊢
    rw [← rel_agree rl el,← rel_agree rr er]
    exact h
  · obtain ⟨T,_,r⟩ := raw_shape v mp (by simpa using isGate)
    exact rare_shape rm r

theorem residue_owner {n m} {S : Fin m → Finset (Fin n)} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : Fin m} (hi : i ∈ liveRows S p) (hj : j ∈ liveRows S p) {a : Fin n}
    (ai : a ∈ (S i).erase p) (aj : a ∈ (S j).erase p) : i = j := by
  by_contra ne
  obtain ⟨ap,mi⟩ := Finset.mem_erase.mp ai
  exact ap (Finset.card_le_one.mp (pair i j ne) a
    (Finset.mem_inter.mpr ⟨mi,(Finset.mem_erase.mp aj).2⟩) p
    (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2.1,(Finset.mem_filter.mp hj).2.1⟩))

theorem sparse_misses {n m} {S : Fin m → Finset (Fin n)} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (many : 3 ≤ (liveRows S p).card)
    (x : Input n) (sx : sparse x) : ∃ i ∈ liveRows S p, ¬ hit ((S i).erase p) x := by
  classical
  by_contra! allHit
  obtain ⟨s,small,sub⟩ := sx
  choose a mem on using fun i : ↥(liveRows S p) => allHit i.val i.property
  let f (i : ↥(liveRows S p)) : ↥s := ⟨a i,sub _ (on i)⟩
  have inj : Function.Injective f := by
    intro i j h
    have e : a i = a j := congrArg Subtype.val h
    exact Subtype.ext (residue_owner pair i.property j.property (mem i) (e ▸ mem j))
  have le := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at le
  omega

theorem rare_reader {n m} {v : Signals (Fin n)} {K : Finset ℕ} {g : ℕ → Term (Fin n)}
    {S : Fin m → Finset (Fin n)} {o : Fin m → GatePin n} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (clean : irredundant K v)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (many : 3 ≤ (liveRows S p).card) {k : ℕ} (hk : k ∈ K) (rd : reader p (g k))
    (unique : ∀ j ∈ K, reader p (g j) → j = k) :
    tier (fun i => (S i).erase p) + 2 ≤ (K.filter (fun j => ¬ reader p (g j))).card := by
  obtain ⟨cut,rep⟩ := restrict_net g o ok ends node spec p
  obtain ⟨b,pb,raw,⟨x,off⟩,force⟩ := other_pin clean hk (g k) (ok k hk) (node k hk) rd
  have quiet {u t} (away : agreeAway p u t) : value v b u = value v b t := by
    apply val_agree away b raw
    intro j e
    obtain ⟨mj,lt⟩ := pb j e
    exact propagate ok node away (fun l ml hl read => False.elim
      ((unique l ml read).not_lt hl)) j mj lt
  obtain ⟨r,ir,er⟩ := restricted_pin rep b (fun j hj => (pb j hj).1)
  let v' (j : ℕ) (y : Input n) := v j (setBit p false y)
  have sign (y) : pinTrue v' (negBy true r) y ↔ value v b (setBit p false y) = false := by
    change value v' (negBy true r) y = true ↔ _
    rw [val_neg,show value v' r y = _ from er y]
    simp
  apply rare_lower cut (erased_pair pair p) (negBy true r) ir
  constructor
  · exact ⟨x,(sign x).mpr ((quiet (fun a ne => by simp [setBit,ne])).trans off)⟩
  · intro y sy h
    have bz := (sign y).mp h
    have both : value v b (setBit p true y) = false :=
      (quiet (fun a ne => by simp [setBit,ne])).trans bz
    obtain ⟨w,hw,miss⟩ := sparse_misses pair many y sy
    obtain ⟨j,mj,read,change⟩ := detect ok ends node spec hw y miss
    obtain rfl := unique j mj read
    exact change ((force _ bz).trans (force _ both).symm)

theorem hit_mono {n} {L R : Finset (Fin n)} (sub : L ⊆ R) {x : Input n}
    (h : hit L x) : hit R x := by
  obtain ⟨a,ha,on⟩ := h
  exact ⟨a,sub ha,on⟩

theorem true_at_top {n} {T : Finset (Fin n)} (ne : T.Nonempty) : hit T (fun _ => true) := by
  obtain ⟨a,ha⟩ := ne
  exact ⟨a,ha,rfl⟩

theorem forest_parents {n} {T L R : Finset (Fin n)} {U W : Test n} (d : Bool)
    (ht : T.Nonempty) (form : ∀ x, hit T x ↔ if d then U x ∨ W x else U x ∧ W x)
    (l : related U (hit L)) (r : related W (hit R))
    (left : ¬ related (hit T) U) (right : ¬ related (hit T) W) :
    L.Nonempty ∧ L ⊆ T ∧ R.Nonempty ∧ R ⊆ T := by
  cases d with
  | true =>
    have f (x) : hit T x ↔ U x ∨ W x := form x
    have ul := positive l (fun h => hit_zero _ ((f _).mpr (Or.inl h)))
    have wr := positive r (fun h => hit_zero _ ((f _).mpr (Or.inr h)))
    have ls : L ⊆ T := fun a ha => (hit_point _ _).mp
      ((f _).mpr (Or.inl ((ul _).mpr ((hit_point _ _).mpr ha))))
    have rs : R ⊆ T := fun a ha => (hit_point _ _).mp
      ((f _).mpr (Or.inr ((wr _).mpr ((hit_point _ _).mpr ha))))
    refine ⟨?_,ls,?_,rs⟩
    · by_contra empty
      apply right (Or.inl fun x => ?_)
      have no : ¬ U x := fun u => let ⟨a,ha,_⟩ := (ul _).mp u; empty ⟨a,ha⟩
      simpa [no] using f x
    · by_contra empty
      apply left (Or.inl fun x => ?_)
      have no : ¬ W x := fun w => let ⟨a,ha,_⟩ := (wr _).mp w; empty ⟨a,ha⟩
      simpa [no] using f x
  | false =>
    exfalso
    have f (x) : hit T x ↔ U x ∧ W x := form x
    have top := (f _).mp (true_at_top ht)
    have const {P : Test n} {A : Finset (Fin n)} (neg : ∀ x, P x ↔ ¬ hit A x)
        (yes : P (fun _ => true)) (x) : P x := by
      apply (neg _).mpr
      rintro ⟨a,ha,_⟩
      exact (neg _).mp yes ⟨a,ha,rfl⟩
    rcases l with ul | ul
    · rcases r with wr | wr
      · by_cases ls : L ⊆ T
        · exact left (Or.inl fun x => ⟨fun h => ((f x).mp h).1,fun h => hit_mono ls ((ul x).mp h)⟩)
        by_cases rs : R ⊆ T
        · exact right (Or.inl fun x => ⟨fun h => ((f x).mp h).2,fun h => hit_mono rs ((wr x).mp h)⟩)
        obtain ⟨a,ha,na⟩ := Finset.not_subset.mp ls
        obtain ⟨b,hb,nb⟩ := Finset.not_subset.mp rs
        exact miss_self T ((f _).mpr ⟨(ul _).mpr ⟨a,ha,by simp [off,na]⟩,
          (wr _).mpr ⟨b,hb,by simp [off,nb]⟩⟩)
      · exact left (Or.inl fun x => by simpa [const wr top.2 x] using f x)
    · exact right (Or.inl fun x => by simpa [const ul top.1 x] using f x)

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

theorem tight_survivor {n m} {S : Fin m → Finset (Fin n)} {K J : Finset ℕ} {v : Signals (Fin n)}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (net : Realizes S K v)
    (sub : J ⊆ K) (skip : ∀ k ∈ K, k ∉ J →
      ∃ q : GatePin n, Prior K k q ∧ ∀ x, v k x = value v q x)
    (tight : tier S = J.card) (k : ℕ) (hk : k ∈ J)
    (q : GatePin n) (pq : Prior K k q) : ¬ related (pinTrue v (gpin k)) (pinTrue v q) := by
  intro r
  obtain ⟨cut,_⟩ := thin net ((Finset.erase_subset k J).trans sub) (by
    intro j hj no
    by_cases eq : j = k
    · subst j
      exact rel_copy q pq r
    · exact skip j hj (fun h => no (Finset.mem_erase.mpr ⟨eq,h⟩)))
  have le := net_lower cut pair
  have lt := Finset.card_lt_card (Finset.erase_ssubset hk)
  omega

def fixTerm {n} (p : Fin n) (t : Term (Fin n)) : Term (Fin n) :=
  (t.1,fixPin p t.2.1,fixPin p t.2.2)

def fixed {n} (p : Fin n) (v : Signals (Fin n)) (k : ℕ) (x : Input n) := v k (setBit p false x)

theorem fixed_node {n} {v : Signals (Fin n)} {k : ℕ} (p : Fin n) (t : Term (Fin n))
    (node : ∀ x, v k x = termVal x (fun j => v j x) t) (x) :
    fixed p v k x = termVal x (fun j => fixed p v j x) (fixTerm p t) := by
  rw [show fixed p v k x = _ from node (setBit p false x)]
  change _ = Bool.xor _ (value (fun j y => v j (setBit p false y)) (fixPin p _) x &&
    value (fun j y => v j (setBit p false y)) (fixPin p _) x)
  rw [fix_val,fix_val]
  rfl

theorem fixed_full {n m} {S : Fin m → Finset (Fin n)} {K : Finset ℕ} {v : Signals (Fin n)}
    (g : ℕ → Term (Fin n)) (o : Fin m → GatePin n)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x) (p : Fin n) :
    Realizes (fun i => (S i).erase p) K (fixed p v) ∧
    ∀ k ∈ K, reader p (g k) → ∃ q : GatePin n, Prior K k q ∧ ∀ x, fixed p v k x = value (fixed p v) q x := by
  have ok' (k) (hk : k ∈ K) : TermOk K k (fixTerm p (g k)) :=
    ⟨fun j hj => (ok k hk).1 j (fix_src hj),fun j hj => (ok k hk).2 j (fix_src hj)⟩
  constructor
  · refine ⟨fun k => fixTerm p (g k),fun i => fixPin p (o i),ok',
      fun i j hj => ends i j (fix_src hj),fun k hk => fixed_node p _ (node k hk),?_⟩
    intro i x
    apply (fix_hit _ _ _).trans
    apply (spec i _).trans
    change _ ↔ value (fun j y => v j (setBit p false y)) (fixPin p _) x = true
    rw [fix_val]
    rfl
  · intro k hk rd
    have c : (fixTerm p (g k)).2.1.1 = none ∨ (fixTerm p (g k)).2.2.1 = none := by
      rcases rd with h | h
      · exact Or.inl (by simp [fixTerm,fixPin,h,cpin])
      · exact Or.inr (by simp [fixTerm,fixPin,h,cpin])
    obtain ⟨q,hq,e⟩ := fold_const (v := fixed p v) (g k).1 (ok' k hk).1 (ok' k hk).2 c
    exact ⟨q,hq,fun x => (fixed_node p _ (node k hk) x).trans (e x)⟩

theorem orient_hit {n} {v : Signals (Fin n)} (q : GatePin n) {T : Finset (Fin n)}
    (shape : related (pinTrue v q) (hit T)) :
    ∃ a : GatePin n, a.1 = q.1 ∧ ∀ x, hit T x ↔ pinTrue v a x := by
  rcases shape with pos | neg
  · exact ⟨q,rfl,fun x => (pos x).symm⟩
  · refine ⟨negBy true q,rfl,fun x => ?_⟩
    have h := neg x
    change value v q x = true ↔ ¬ hit T x at h
    change hit T x ↔ value v (negBy true q) x = true
    simp only [val_neg,Bool.true_xor,Bool.not_eq_true']
    cases e : value v q x <;> simp_all

theorem parent_subsets {n} {K : Finset ℕ} {v : Signals (Fin n)} {k : ℕ} {T : Finset (Fin n)}
    (t : Term (Fin n)) (ok : TermOk K k t)
    (node : ∀ x, v k x = termVal x (fun j => v j x) t)
    (essential : ∀ q : GatePin n, Prior K k q → ¬ related (pinTrue v (gpin k)) (pinTrue v q))
    (ht : T.Nonempty) (shape : related (pinTrue v (gpin k)) (hit T))
    (shapes : ∀ q : GatePin n, Prior K k q → ∃ A, related (pinTrue v q) (hit A))
    (q : GatePin n) (operand : q = t.2.1 ∨ q = t.2.2) :
    ∃ A, A.Nonempty ∧ A ⊆ T ∧ related (pinTrue v q) (hit A) := by
  obtain ⟨a,src,eq⟩ := orient_hit (gpin k) shape
  let d := disjunction a t
  let u := negBy d t.2.1
  let w := negBy d t.2.2
  have form (x) : hit T x ↔ if d then pinTrue v u x ∨ pinTrue v w x else pinTrue v u x ∧ pinTrue v w x :=
    (eq x).trans (oriented_gate src node x)
  obtain ⟨L,rl⟩ := shapes u ok.1
  obtain ⟨R,rr⟩ := shapes w ok.2
  obtain ⟨ln,ls,rn,rs⟩ := forest_parents d ht form rl rr
    (fun r => essential u ok.1 (rel_trans shape r)) (fun r => essential w ok.2 (rel_trans shape r))
  rcases operand with rfl | rfl
  · exact ⟨L,ln,ls,rel_trans (same_source v (show t.2.1.1 = u.1 from rfl)) rl⟩
  · exact ⟨R,rn,rs,rel_trans (same_source v (show t.2.2.1 = w.1 from rfl)) rr⟩

theorem trace_reader {n} {K : Finset ℕ} {v : Signals (Fin n)} {p : Fin n} {g : ℕ → Term (Fin n)}
    (ok : ∀ k ∈ K, TermOk K k (g k))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (essential : ∀ k ∈ K, ¬ reader p (g k) → ∀ q : GatePin n, Prior K k q →
      ¬ related (pinTrue (fixed p v) (gpin k)) (pinTrue (fixed p v) q))
    (shapes : ∀ q : GatePin n, Inside K q → ∃ A, related (pinTrue (fixed p v) q) (hit A))
    {x y : Input n} (away : agreeAway p x y) (k : ℕ) (hk : k ∈ K) (diff : v k x ≠ v k y)
    {T : Finset (Fin n)} (ht : T.Nonempty) (shape : related (pinTrue (fixed p v) (gpin k)) (hit T)) :
    ∃ j ∈ K, reader p (g j) ∧ ∃ A, A.Nonempty ∧ A ⊆ T ∧ related (pinTrue (fixed p v) (gpin j)) (hit A) := by
  induction k using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    by_cases rd : reader p (g k)
    · exact ⟨k,hk,rd,T,ht,Finset.Subset.refl _,shape⟩
    have left : (g k).2.1.1 ≠ some (.inl p) := fun e => rd (Or.inl e)
    have right : (g k).2.2.1 ≠ some (.inl p) := fun e => rd (Or.inr e)
    have unchanged : fixTerm p (g k) = g k := by simp [fixTerm,fixPin,left,right]
    have nd (z) := fixed_node p _ (node k hk) z
    simp only [unchanged] at nd
    have follow (q : GatePin n) (operand : q = (g k).2.1 ∨ q = (g k).2.2)
        (prior : Prior K k q) (raw : q.1 ≠ some (.inl p)) (change : value v q x ≠ value v q y) :
        ∃ j ∈ K, reader p (g j) ∧ ∃ A, A.Nonempty ∧ A ⊆ T ∧ related (pinTrue (fixed p v) (gpin j)) (hit A) := by
      obtain ⟨L,hl,sub,rel⟩ := parent_subsets (g k) (ok k hk) nd (essential k hk rd) ht shape
        (fun a pa => shapes a (fun j hj => (pa j hj).1)) q operand
      have ex : ∃ j, q.1 = some (.inr j) ∧ v j x ≠ v j y := by
        by_contra! no
        exact change (val_agree away q raw no)
      obtain ⟨j,ej,dj⟩ := ex
      obtain ⟨mj,lt⟩ := prior j ej
      obtain ⟨l,ml,read,A,ne,small,r⟩ := ih j lt mj dj hl
        (rel_trans (same_source (fixed p v) (show (gpin j).1 = q.1 from ej.symm)) rel)
      exact ⟨l,ml,read,A,ne,small.trans sub,r⟩
    by_cases ldiff : value v (g k).2.1 x = value v (g k).2.1 y
    · apply follow _ (Or.inr rfl) (ok k hk).2 right
      intro eq
      apply diff
      rw [node k hk x,node k hk y]
      change Bool.xor _ (value v _ x && value v _ x) = Bool.xor _ (value v _ y && value v _ y)
      rw [ldiff,eq]
    · exact follow _ (Or.inl rfl) (ok k hk).1 left ldiff

theorem fixed_shapes {n m} {S : Fin m → Finset (Fin n)} {K J : Finset ℕ} {v : Signals (Fin n)}
    {p : Fin n} (cut : Realizes S J (fixed p v))
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (tight : tier S = J.card)
    (rep : ∀ k ∈ K, ∃ q : GatePin n, Inside J q ∧ ∀ x, value (fixed p v) q x = fixed p v k x)
    (q : GatePin n) (inside : Inside K q) : ∃ A, related (pinTrue (fixed p v) q) (hit A) := by
  by_cases gate : ∃ k, q.1 = some (.inr k)
  · obtain ⟨k,eq⟩ := gate
    obtain ⟨r,hr,er⟩ := rep k (inside k eq)
    obtain ⟨T,rt⟩ := tight_pin cut pair tight r hr
    refine ⟨T,rel_trans (same_source (fixed p v) (show q.1 = (gpin k).1 from eq))
      (rel_trans (Or.inl fun x => ?_) rt)⟩
    change value (fixed p v) (gpin k) x = true ↔ value (fixed p v) r x = true
    rw [er,val_gate]
  · obtain ⟨T,_,r⟩ := raw_shape (fixed p v) q (by simpa using gate)
    exact ⟨T,r⟩

theorem support_unique {n} {A B : Finset (Fin n)} (rel : related (hit A) (hit B)) : A = B := by
  have eq := positive rel (hit_zero _)
  ext a
  exact (hit_point A a).symm.trans ((eq _).trans (hit_point B a))

theorem forest_witness {n m} {S : Fin m → Finset (Fin n)} {K : Finset ℕ} {v : Signals (Fin n)}
    {g : ℕ → Term (Fin n)} {o : Fin m → GatePin n} {p : Fin n}
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (essential : ∀ k ∈ K, ¬ reader p (g k) → ∀ q : GatePin n, Prior K k q →
      ¬ related (pinTrue (fixed p v) (gpin k)) (pinTrue (fixed p v) q))
    (shapes : ∀ q : GatePin n, Inside K q → ∃ A, related (pinTrue (fixed p v) q) (hit A))
    (i : Fin m) (hi : i ∈ liveRows S p) :
    ∃ j ∈ K, reader p (g j) ∧ ∃ A, A.Nonempty ∧ A ⊆ (S i).erase p ∧
      related (pinTrue (fixed p v) (gpin j)) (hit A) := by
  obtain ⟨hp,big⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨k,src⟩ := gate_source (spec i) (sturdy_hit big)
  let z : Input n := fun _ => false
  have yes := (spec i _).mp (bit_hit hp z)
  have no : ¬ pinTrue v (o i) (setBit p false z) := fun h =>
    hit_zero _ ((fix_hit _ _ _).mpr ((spec i _).mpr h))
  have diff : v k (setBit p false z) ≠ v k (setBit p true z) := by
    intro e
    apply no
    simpa only [pinTrue,lit,src,Option.elim_some,Sum.elim_inr,e] using yes
  have ht : ((S i).erase p).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp]; omega)
  apply trace_reader ok node essential shapes (fun a ne => by simp [setBit,ne]) k (ends i k src) diff ht
  apply rel_trans (same_source (fixed p v) (show (gpin k).1 = (o i).1 from src.symm))
  left
  intro x
  apply Iff.trans _ (fix_hit _ _ _).symm
  apply Iff.trans _ (spec i _).symm
  simp [pinTrue,lit,src,fixed]

theorem forest_count {n m} {S : Fin m → Finset (Fin n)} {K : Finset ℕ} {v : Signals (Fin n)}
    {g : ℕ → Term (Fin n)} {o : Fin m → GatePin n} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (tight : tier (fun i => (S i).erase p) = (K.filter (fun k => ¬ reader p (g k))).card) :
    (liveRows S p).card ≤ (K.filter (fun k => reader p (g k))).card := by
  let J := K.filter (fun k => ¬ reader p (g k))
  let A := K.filter (fun k => reader p (g k))
  obtain ⟨cut,rep⟩ := restrict_net g o ok ends node spec p
  obtain ⟨full,skip⟩ := fixed_full g o ok ends node spec p
  have essential (k) (hk : k ∈ K) (nr : ¬ reader p (g k)) :=
    tight_survivor (erased_pair pair p) full (J := J) (Finset.filter_subset _ _)
      (fun j hj h => skip j hj (by simpa [J,hj] using h)) tight k (Finset.mem_filter.mpr ⟨hk,nr⟩)
  have shapes := fixed_shapes (p := p) (v := v) cut (erased_pair pair p) tight rep
  choose source mem rd supp ne sub rel using fun i : ↥(liveRows S p) =>
    forest_witness ok ends node spec essential shapes i.val i.property
  let f (i : ↥(liveRows S p)) : ↥A := ⟨source i,Finset.mem_filter.mpr ⟨mem i,rd i⟩⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : source i = source j := congrArg Subtype.val h
    have same : supp i = supp j := support_unique
      (rel_trans (related_swap (rel i)) (by simpa only [eq] using rel j))
    obtain ⟨a,ha⟩ := ne i
    exact Subtype.ext (residue_owner pair i.property j.property (sub i ha) (sub j (same ▸ ha)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem net_three {n m} {S : Fin m → Finset (Fin n)} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {K v} (net : Realizes S K v) : tier (fun i => (S i).erase p) + min 3 (liveRows S p).card ≤ K.card := by
  classical
  obtain ⟨K',le,run,clean⟩ := minimize K v net
  apply le_trans _ le
  obtain ⟨g,o,ok,ends,node,spec⟩ := run
  let A := K'.filter (fun k => reader p (g k))
  let J := K'.filter (fun k => ¬ reader p (g k))
  let R (w : Fin m) := (S w).erase p
  obtain ⟨cut,_⟩ := restrict_net g o ok ends node spec p
  have partition : A.card + J.card = K'.card := Finset.card_filter_add_card_filter_not _
  have low : tier R ≤ J.card := net_lower cut (erased_pair pair p)
  change tier R + min 3 (liveRows S p).card ≤ K'.card
  by_cases tight : tier R = J.card
  · have enough : (liveRows S p).card ≤ A.card := forest_count pair ok ends node spec tight
    omega
  by_contra! short
  have pos : 0 < (liveRows S p).card := by omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp pos
  obtain ⟨k,hk,rd,_⟩ := detect ok ends node spec hw _ (hit_zero _)
  have ka : k ∈ A := Finset.mem_filter.mpr ⟨hk,rd⟩
  have apos := Finset.card_pos.mpr ⟨k,ka⟩
  have one : A.card ≤ 1 := by omega
  have extra : tier R + 2 ≤ J.card := rare_reader pair clean ok ends node spec (by omega) hk rd
    (fun j hj read => Finset.card_le_one.mp one j (Finset.mem_filter.mpr ⟨hj,read⟩) k ka)
  omega

theorem circuit_three {n m} (S : Fin m → Finset (Fin n)) (p : Fin n)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (gates : List Gate) (out : Fin m → ℕ)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (spec : ∀ w (x : Fin n → Bool), Circuit.eval ⟨gates,out w⟩ (List.ofFn x) =
      decide (∃ a ∈ S w, x a = true)) :
    tier (fun i => (S i).erase p) + min 3 (liveRows S p).card + PEqualNP.NotBracket.notCount ⟨gates,0⟩ ≤ gates.length := by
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
  have bound := net_three (p := p) pair run
  rw [Finset.card_range] at bound
  change gs.length + PEqualNP.NotBracket.notCount ⟨gates,0⟩ = gates.length at sz
  omega

end PEqualNP.Outside.L_meta_139294_aux.L_meta_tmppoint_aux


namespace PEqualNP.Outside.L_meta_139294_aux

theorem L_meta_tmppoint : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)) (p : Fin n), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, min 2 (((S w).erase p).card - 1)) + min 3 (Finset.univ.filter (fun i : Fin m => p ∈ S i ∧ 2 ≤ (S i).card)).card + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  intro n m S p pair gates out fan spec
  exact PEqualNP.Outside.L_meta_139294_aux.L_meta_tmppoint_aux.circuit_three S p pair gates out fan spec

end PEqualNP.Outside.L_meta_139294_aux

namespace PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpfour_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_139294_aux.L_meta_tmptriple_aux
open PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpadjoin_aux
open PEqualNP.Outside.L_meta_139294_aux.L_meta_tmppoint_aux
open scoped BigOperators Classical

def smallInput {n} (d : ℕ) (x : Input n) :=
  ∃ s : Finset (Fin n), s.card ≤ d ∧ ∀ a, x a = true → a ∈ s

def scarce {n} (d : ℕ) (M : Test n) := (∃ x, M x) ∧ ∀ x, smallInput d x → ¬ M x

theorem misses_residue {n m d} {S : Fin m → Finset (Fin n)} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (many : d < (liveRows S p).card)
    (x : Input n) (sx : smallInput d x) : ∃ i ∈ liveRows S p, ¬ hit ((S i).erase p) x := by
  classical
  by_contra! allHit
  obtain ⟨s,small,sub⟩ := sx
  choose a mem on using fun i : ↥(liveRows S p) => allHit i.val i.property
  let f (i : ↥(liveRows S p)) : ↥s := ⟨a i,sub _ (on i)⟩
  have inj : Function.Injective f := by
    intro i j h
    have e : a i = a j := congrArg Subtype.val h
    exact Subtype.ext (residue_owner pair i.property j.property (mem i) (e ▸ mem j))
  have le := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at le
  omega

theorem unique_reader_mask {n m d} {v : Signals (Fin n)} {K : Finset ℕ} {g : ℕ → Term (Fin n)}
    {S : Fin m → Finset (Fin n)} {o : Fin m → GatePin n} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (clean : irredundant K v)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (many : d < (liveRows S p).card) {k : ℕ} (hk : k ∈ K) (rd : reader p (g k))
    (unique : ∀ j ∈ K, reader p (g j) → j = k) :
    ∃ mp : GatePin n, Inside (K.filter (fun j => ¬ reader p (g j))) mp ∧
      scarce d (pinTrue (fixed p v) mp) := by
  obtain ⟨_,rep⟩ := restrict_net g o ok ends node spec p
  obtain ⟨b,pb,raw,⟨x,off⟩,force⟩ := other_pin clean hk (g k) (ok k hk) (node k hk) rd
  have quiet {u t} (away : agreeAway p u t) : value v b u = value v b t := by
    apply val_agree away b raw
    intro j e
    obtain ⟨mj,lt⟩ := pb j e
    exact propagate ok node away (fun l ml hl read => False.elim
      ((unique l ml read).not_lt hl)) j mj lt
  obtain ⟨r,ir,er⟩ := restricted_pin rep b (fun j hj => (pb j hj).1)
  let v' (j : ℕ) (y : Input n) := v j (setBit p false y)
  have sign (y) : pinTrue v' (negBy true r) y ↔ value v b (setBit p false y) = false := by
    change value v' (negBy true r) y = true ↔ _
    rw [val_neg,show value v' r y = _ from er y]
    simp
  refine ⟨negBy true r,ir,?_⟩
  constructor
  · exact ⟨x,(sign x).mpr ((quiet (fun a ne => by simp [setBit,ne])).trans off)⟩
  · intro y sy h
    have bz := (sign y).mp h
    have both : value v b (setBit p true y) = false :=
      (quiet (fun a ne => by simp [setBit,ne])).trans bz
    obtain ⟨w,hw,miss⟩ := misses_residue pair many y sy
    obtain ⟨j,mj,read,change⟩ := detect ok ends node spec hw y miss
    obtain rfl := unique j mj read
    exact change ((force _ bz).trans (force _ both).symm)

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
variable (roles : ∀ b, extraRole S (orientedOr o g idx) b.val (pinTrue v (pin b)))
variable (pats : ∀ b, extraPattern (S b.val) (pinTrue v (pin b)))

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
    apply extra_unique hs pair (roles b) (roles c)
    exact same_source v (by rw [ps b,ps c,e])
  have distinct (b : largeRows S) (i : I) : dest b ≠ idx i := by
    intro e
    have rel := same_source v (show (pin b).1 = (o i).1 by rw [ps b,src i,e])
    have same : b.val = i := (owner hs pair (hs i) (Finset.Subset.refl (S i)) (extra_dir (roles b))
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
    have eq : b = c := Subtype.ext (owner hs pair big sub (extra_dir (roles c)) r)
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
      obtain ⟨T,large,sub,shape⟩ := extra_gate d (oriented_gate (ps b) (node _ hk))
        b.property (pats b) relL relR smallL smallR
      exact ⟨T,b.val,large,sub,rel_trans (same_source v (sq.trans (ps b).symm)) (Or.inl shape)⟩

include hs pair in
theorem charge_dominator {i j : I} (ni : ¬ orientedOr o g idx i) {P Q : Test n}
    (dom : ∀ x, hit (S i) x → P x) (rq : extraRole S (orientedOr o g idx) j Q)
    (rel : related P Q) : i = j := by
  by_contra ne
  rcases rq with (⟨_,d⟩ | ⟨_,c⟩) | ⟨_,inc,sm⟩
  · rcases rel with pos | neg
    · exact miss_self _ (d.1 _ ((pos _).mp (dom _ (hit_other hs pair ne))))
    · obtain ⟨x,hq,hi⟩ := d.2.2 i ni
      exact (neg x).mp (dom x hi) hq
  · rcases rel with pos | neg
    · exact c.2 ((pos _).mp (dom _ (hit_other hs pair ne)))
    · exact (neg _).mp (dom _ (hit_one (hs i))) (c.1 _ (hit_one (hs j)))
  · rcases rel with pos | neg
    · obtain ⟨a,ha,na⟩ := outside_point hs pair ne
      exact na ((hit_point _ _).mp ((sm _ (sparse_point a)).mp
        ((pos _).mp (dom _ ((hit_point _ _).mpr ha)))))
    · exact (neg _).mp (dom _ (hit_one (hs i))) (inc _ (hit_one (hs j)))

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
    have eq := owner hs pair big sub (extra_dir (roles b)) r
    have dom : ∀ x, hit (S i) x → pinTrue v (pin b) x := by
      rcases roles b with (⟨dis,_⟩ | ⟨_,c⟩) | ⟨_,inc,_⟩
      · exact (ni (eq ▸ dis)).elim
      · exact eq ▸ c.1
      · exact eq ▸ inc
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
  have role' (b) : extraRole S (orientedOr o g idx) b.val (pinTrue v (pin b)) := Or.inl (roles b)
  have pat' (b) : extraPattern (S b.val) (pinTrue v (pin b)) := Or.inl (pats b)
  have cnt := charge_count hs pair src valid spec dv earlier ps role'
  obtain ⟨e,cover⟩ := one_hole (C := chargedAt idx dest) (K := K) (by omega)
  intro i
  by_contra ni
  obtain ⟨_,bad,_⟩ := conj_needs_mask hs pair src valid ok node spec earlier ps role' pat' clean
    (e := e) (mask := fun _ => False) (fun k hk => (cover k hk).imp_right Or.inl)
    (fun k hk lt => (cover k hk).resolve_right (Nat.ne_of_lt lt)) ni
  exact bad

theorem prior_shapes {e} (good : ∀ j ∈ K, j < e → goodGate S v j)
    (q : GatePin n) (pr : Prior K e q) : ∃ T, related (pinTrue v q) (hit T) := by
  by_cases ex : ∃ j, q.1 = some (.inr j)
  · obtain ⟨j,ej⟩ := ex
    obtain ⟨T,_,_,_,r⟩ := good j (pr j ej).1 (pr j ej).2 q ej
    exact ⟨T,r⟩
  · obtain ⟨T,_,r⟩ := raw_shape v q (by simpa using ex)
    exact ⟨T,r⟩

include ok node in
theorem rare_after_hole {t} {mp : GatePin n} (me : mp.1 = some (.inr t)) (mt : t ∈ K)
    (rm : rare (pinTrue v mp)) (good : ∀ j ∈ K, j < t → goodGate S v j) : False := by
  let d := disjunction mp (g t)
  obtain ⟨L,rl⟩ := prior_shapes good (negBy d (g t).2.1) (ok t mt).1
  obtain ⟨R,rr⟩ := prior_shapes good (negBy d (g t).2.2) (ok t mt).2
  obtain ⟨x,hx⟩ := rm.1
  obtain ⟨y,sy,el,er⟩ := shrink L R x
  have f := oriented_gate me (node t mt)
  have h := (f x).mp hx
  apply rm.2 y sy ((f y).mpr ?_)
  change (if d then _ else _) at h ⊢
  rw [← rel_agree rl el,← rel_agree rr er]
  exact h

include hs pair src valid ok node spec clean in
theorem rare_conjunctive [Fintype I] {t} {mp : GatePin n}
    (me : mp.1 = some (.inr t)) (mt : t ∈ K) (rm : rare (pinTrue v mp))
    (bound : K.card ≤ Fintype.card I + Fintype.card (largeRows S) + 2) :
    ∀ i, ¬ orientedOr o g idx i →
      (g (idx i)).2.1.1 = some (.inr t) ∨ (g (idx i)).2.2.1 = some (.inr t) := by
  classical
  choose dest dv earlier pin ps roles pats avoid using fun b : largeRows S =>
    rare_parent hs pair K v g o idx src valid ok node spec rm b.val b.property
  have cnt := charge_count hs pair src valid spec dv earlier ps roles
  let holes := K.filter fun k => ¬ chargedAt idx dest k
  have th : t ∈ holes := by
    refine Finset.mem_filter.mpr ⟨mt,?_⟩
    rintro (⟨i,ei⟩ | ⟨b,eb⟩)
    · apply rare_shape rm (T := S i)
      exact rel_trans (same_source v (by rw [me,src i,ei])) (Or.inl fun x => (spec i x).symm)
    · exact avoid b (same_source v (by rw [ps b,me,eb]))
  have hc : (holes.erase t).card ≤ 1 := by
    rw [Finset.card_erase_of_mem th]
    change holes.card + _ + _ = _ at cnt
    omega
  have two : ∃ e, ∀ k ∈ K, chargedAt idx dest k ∨ k = e ∨ k = t := by
    by_cases ex : (holes.erase t).Nonempty
    · obtain ⟨e,he⟩ := ex
      refine ⟨e,fun k hk => ?_⟩
      by_cases ck : chargedAt idx dest k
      · exact Or.inl ck
      by_cases kt : k = t
      · exact Or.inr (Or.inr kt)
      exact Or.inr (Or.inl (Finset.card_le_one.mp hc k
        (Finset.mem_erase.mpr ⟨kt,Finset.mem_filter.mpr ⟨hk,ck⟩⟩) e he))
    · exact ⟨t,fun k hk => or_iff_not_imp_left.mpr (fun ck => Or.inr (by
        by_contra kt
        exact ex ⟨k,Finset.mem_erase.mpr ⟨kt,Finset.mem_filter.mpr ⟨hk,ck⟩⟩⟩))⟩
  obtain ⟨e,cover⟩ := two
  have pre : e < t := by
    by_contra! le
    apply rare_after_hole ok node me mt rm (S := S)
    apply charged_prefix hs pair src ok node spec earlier ps roles pats
    intro j hj lt
    rcases cover j hj with c | rfl | rfl
    · exact c
    · omega
    · omega
  intro i ni
  obtain ⟨k,rfl,h⟩ := conj_needs_mask hs pair src valid ok node spec earlier ps roles pats clean
    cover (fun j hj lt => (cover j hj).resolve_right (by omega)) ni
  exact h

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

def under {n} (y x : Input n) := ∀ a, y a = true → x a = true

theorem hit_under {n} {x y : Input n} (h : under y x) {s : Finset (Fin n)} :
    hit s y → hit s x := fun ⟨a,ha,on⟩ => ⟨a,ha,h a on⟩

def compress {n} (d : ℕ) (P Q : Test n) :=
  ∀ x, ∃ y, under y x ∧ smallInput d y ∧ (P x ↔ P y) ∧ (Q x ↔ Q y)

theorem shrink_tests {n} (ts : List (Finset (Fin n))) (x : Input n) :
    ∃ y, under y x ∧ smallInput ts.length y ∧ ∀ T ∈ ts, hit T x ↔ hit T y := by
  classical
  have pick : ∃ s : Finset (Fin n), s.card ≤ ts.length ∧ (∀ a ∈ s, x a = true) ∧
      ∀ T ∈ ts, hit T x → ∃ a ∈ s, a ∈ T := by
    induction ts with
    | nil => exact ⟨∅,by simp,by simp,by simp⟩
    | cons T ts ih =>
      obtain ⟨s,sz,on,keep⟩ := ih
      by_cases h : hit T x
      · obtain ⟨a,ha,oa⟩ := h
        refine ⟨insert a s,by have := Finset.card_insert_le a s; simp only [List.length_cons]; omega,
          fun b hb => ?_,fun U hu hU => ?_⟩
        · rcases Finset.mem_insert.mp hb with rfl | b
          · exact oa
          · exact on _ b
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨a,Finset.mem_insert_self ..,ha⟩
          · obtain ⟨b,hb,bu⟩ := keep U hu hU
            exact ⟨b,Finset.mem_insert_of_mem hb,bu⟩
      · refine ⟨s,by simp only [List.length_cons]; omega,on,fun U hu hU => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact (h hU).elim
        · exact keep U hu hU
  obtain ⟨s,sz,on,keep⟩ := pick
  let y : Input n := fun a => decide (a ∈ s)
  have sub : under y x := fun a h => on _ (of_decide_eq_true h)
  refine ⟨y,sub,⟨s,sz,fun _ => of_decide_eq_true⟩,fun T mem => ⟨fun h => ?_,hit_under sub⟩⟩
  obtain ⟨a,ha,atT⟩ := keep T mem h
  exact ⟨a,atT,decide_eq_true ha⟩

theorem small_mono {n d e} {x : Input n} (h : smallInput d x) (le : d ≤ e) : smallInput e x := by
  obtain ⟨s,hs,sub⟩ := h
  exact ⟨s,hs.trans le,sub⟩

theorem scarce_rare {n} {M : Test n} (h : scarce 3 M) : rare M :=
  ⟨h.1,fun x sx => h.2 x (small_mono (d := 2) sx (by decide))⟩

def literalShape {n} (P : Test n) := ∃ T, related P (hit T)

def conditionalShape {n} (E P : Test n) := ∀ x, ∃ T : Finset (Fin n),
  ∀ y, (E x ↔ E y) → (hit T x ↔ hit T y) → (P x ↔ P y)

theorem literal_conditional {n} {E P : Test n} (r : literalShape P) : conditionalShape E P := by
  obtain ⟨T,rel⟩ := r
  exact fun _ => ⟨T,fun _ _ eq => rel_agree rel eq⟩

theorem cond_compress {n} {E P Q : Test n} (re : literalShape E) (lp : conditionalShape E P)
    (rq : conditionalShape E Q) : compress 3 P Q := by
  obtain ⟨T,rel⟩ := re
  intro x
  obtain ⟨L,hl⟩ := lp x
  obtain ⟨R,hr⟩ := rq x
  obtain ⟨y,sub,sy,h⟩ := shrink_tests [T,L,R] x
  have keep := rel_agree rel (h T (by simp))
  exact ⟨y,sub,sy,hl y keep (h L (by simp)),hr y keep (h R (by simp))⟩

def unionShape {n} (E P : Test n) :=
  literalShape P ∨ ∃ T, related P (fun x => E x ∨ hit T x)

def exceptionalShape {n} (E : Test n) :=
  ∃ L R : Finset (Fin n), (∀ x, E x ↔ hit L x ∨ hit R x) ∨
    (∀ x, E x ↔ hit L x ∧ hit R x) ∨ (∀ x, E x ↔ hit L x ∧ ¬ hit R x)

theorem keep_off {n} {E : Test n} (shape : exceptionalShape E) {x} (offE : ¬ E x) :
    ∃ T : Finset (Fin n), ∀ y, under y x → (hit T x ↔ hit T y) → ¬ E y := by
  obtain ⟨L,R,p | p | p⟩ := shape
  · exact ⟨∅,fun y sub _ ey => offE ((p x).mpr (((p y).mp ey).imp (hit_under sub) (hit_under sub)))⟩
  · exact ⟨∅,fun y sub _ ey => offE ((p x).mpr ⟨hit_under sub ((p y).mp ey).1,hit_under sub ((p y).mp ey).2⟩)⟩
  · exact ⟨R,fun y sub eq ey => offE ((p x).mpr ⟨hit_under sub ((p y).mp ey).1,
      fun rx => ((p y).mp ey).2 (eq.mp rx)⟩)⟩

theorem union_compress {n} {E P Q : Test n} (shape : exceptionalShape E) (lp : unionShape E P)
    (rq : unionShape E Q) : compress 3 P Q := by
  have mixed {A B : Test n} (u : ∃ T, related A (fun x => E x ∨ hit T x))
      (sh : unionShape E B) : compress 3 A B := by
    obtain ⟨T,rel⟩ := u
    intro x
    by_cases ex : E x
    · obtain ⟨L,R,p⟩ := shape
      have det (y) (hl : hit L x ↔ hit L y) (hr : hit R x ↔ hit R y) : E y := by
        rcases p with p | p | p <;> simpa only [p,← hl,← hr] using ex
      rcases sh with ⟨B,rb⟩ | ⟨B,rb⟩ <;>
        obtain ⟨y,sub,sy,h⟩ := shrink_tests [L,R,B] x <;>
        have ey := det y (h L (by simp)) (h R (by simp)) <;>
        refine ⟨y,sub,sy,rel_agree rel (by simp [ex,ey]),?_⟩
      · exact rel_agree rb (h B (by simp))
      · exact rel_agree rb (by simp [ex,ey])
    · obtain ⟨C,hc⟩ := keep_off shape ex
      rcases sh with ⟨B,rb⟩ | ⟨B,rb⟩ <;>
        obtain ⟨y,sub,sy,h⟩ := shrink_tests [T,B,C] x <;>
        have ey := hc y sub (h C (by simp)) <;>
        refine ⟨y,sub,sy,rel_agree rel (by simpa [ex,ey] using h T (by simp)),?_⟩
      · exact rel_agree rb (h B (by simp))
      · exact rel_agree rb (by simpa [ex,ey] using h B (by simp))
  rcases lp with ⟨L,rl⟩ | u
  · rcases rq with ⟨R,rr⟩ | w
    · intro x
      obtain ⟨y,sub,sy,h⟩ := shrink_tests [L,R] x
      exact ⟨y,sub,small_mono sy (by simp),rel_agree rl (h L (by simp)),rel_agree rr (h R (by simp))⟩
    · intro x
      obtain ⟨y,sub,sy,r,l⟩ := mixed w (Or.inl ⟨L,rl⟩) x
      exact ⟨y,sub,sy,l,r⟩
  · exact mixed u rq

def secondKind {n} (s : Finset (Fin n)) (P : Test n) :=
  (∀ x, P x → hit s x) ∨ ((∀ x, hit s x → P x) ∧ ∀ x, smallInput 3 x → (P x ↔ hit s x))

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
    (spec : ∀ x, hit s x ↔ pinTrue v q x) (big : 3 ≤ s.card)
    (masked : disjunction q t = false →
      (∀ x, smallInput 3 x → pinTrue v t.2.1 x) ∨ (∀ x, smallInput 3 x → pinTrue v t.2.2 x)) :
    ∃ a : GatePin n, operand t a ∧ profile s (pinTrue v a) ∧ secondKind s (pinTrue v a) := by
  have form x := (spec x).trans (oriented_gate src node x)
  cases d : disjunction q t with
  | true =>
    let l := negBy true t.2.1
    let r := negBy true t.2.2
    have f x : hit s x ↔ pinTrue v l x ∨ pinTrue v r x := by simpa only [d,ite_true] using form x
    have mk (a : GatePin n) (op : operand t a) (two : twoSingles (pinTrue v a))
        (inc : ∀ x, pinTrue v a x → hit s x) :
        ∃ a : GatePin n, operand t a ∧ profile s (pinTrue v a) ∧ secondKind s (pinTrue v a) :=
      ⟨a,op,⟨fun h => hit_zero _ (inc _ h),two,fun b h => (hit_point _ _).mp (inc _ h)⟩,Or.inl inc⟩
    rcases cover_three big f with h | h
    · exact mk l (Or.inl rfl) h (fun x h => (f x).mpr (Or.inl h))
    · exact mk r (Or.inr rfl) h (fun x h => (f x).mpr (Or.inr h))
  | false =>
    have f x : hit s x ↔ pinTrue v t.2.1 x ∧ pinTrue v t.2.2 x := by
      simpa only [d,Bool.false_eq_true,ite_false,negBy,Bool.false_xor,Prod.eta] using form x
    have mk (a : GatePin n) (op : operand t a) (dom : ∀ x, hit s x → pinTrue v a x)
        (eq : ∀ x, smallInput 3 x → (pinTrue v a x ↔ hit s x)) :
        ∃ a : GatePin n, operand t a ∧ profile s (pinTrue v a) ∧ secondKind s (pinTrue v a) := by
      obtain ⟨c,hc,b,hb,ne⟩ := Finset.one_lt_card.mp (by omega : 2 ≤ s.card)
      exact ⟨a,op,⟨fun h => hit_zero _ ((eq _ (small_mono (d := 2) sparse_zero (by decide))).mp h),
        ⟨c,b,ne,dom _ ((hit_point _ _).mpr hc),dom _ ((hit_point _ _).mpr hb)⟩,
        fun z h => (hit_point _ _).mp ((eq _ (small_mono (d := 2) (sparse_point z) (by decide))).mp h)⟩,
        Or.inr ⟨dom,eq⟩⟩
    rcases masked d with h | h
    · exact mk t.2.2 (Or.inr rfl) (fun x hh => ((f x).mp hh).2)
        (fun x sx => by simpa [h x sx] using (f x).symm)
    · exact mk t.2.1 (Or.inl rfl) (fun x hh => ((f x).mp hh).1)
        (fun x sx => by simpa [h x sx] using (f x).symm)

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

theorem exceptional_gate {n} {P U W : Test n} (d : Bool)
    (f : ∀ x, P x ↔ if d then U x ∨ W x else U x ∧ W x)
    {L R : Finset (Fin n)} (su : related U (hit L)) (sw : related W (hit R)) :
    (∀ x, zeroSign P x ↔ hit L x ∨ hit R x) ∨
      (∀ x, zeroSign P x ↔ hit L x ∧ hit R x) ∨
      (∀ x, zeroSign P x ↔ hit L x ∧ ¬ hit R x) ∨ (∀ x, zeroSign P x ↔ hit R x ∧ ¬ hit L x) := by
  rcases su with ul | ul <;> rcases sw with wr | wr <;> cases d
  all_goals
    first
    | solve | refine Or.inl (fun x => ?_); simp [zeroSign,f,ul,wr,hit_zero]; tauto
    | solve | refine Or.inr (Or.inl (fun x => ?_)); simp [zeroSign,f,ul,wr,hit_zero]; try tauto
    | solve | refine Or.inr (Or.inr (Or.inl (fun x => ?_))); simp [zeroSign,f,ul,wr,hit_zero]; try tauto
    | solve | refine Or.inr (Or.inr (Or.inr (fun x => ?_))); simp [zeroSign,f,ul,wr,hit_zero]; tauto


def few {n} (s : Finset (Fin n)) (P : Test n) :=
  ∀ a ∈ s, ∀ b ∈ s, P (point a) → P (point b) → a = b

theorem zero_zero {n} (P : Test n) : ¬ zeroSign P (fun _ => false) := by simp [zeroSign]

theorem zero_transfer {n} {P Q : Test n} (rel : related P Q) (x : Input n) :
    zeroSign P x ↔ zeroSign Q x := by
  rcases rel with p | p <;> simp [zeroSign,p,not_iff_not]

theorem raw_cases {n} {v : Signals (Fin n)} {q : GatePin n} (raw : ∀ j, q.1 ≠ some (.inr j)) :
    literalShape (pinTrue v q) ∧ ∀ s, few s (zeroSign (pinTrue v q)) := by
  obtain ⟨T,sz,rel⟩ := raw_shape v q raw
  have eq x : zeroSign (pinTrue v q) x ↔ hit T x := by
    simpa [zeroSign,hit_zero] using zero_transfer rel x
  exact ⟨⟨T,rel⟩,fun s a _ b _ ha hb => Finset.card_le_one.mp sz a
    ((hit_point _ _).mp ((eq _).mp ha)) b ((hit_point _ _).mp ((eq _).mp hb))⟩

section

variable {n : ℕ} {I : Type} {S : I → Finset (Fin n)}
variable {K : Finset ℕ} {v : Signals (Fin n)} {g : ℕ → Term (Fin n)} {o : I → GatePin n}
variable {idx : I → ℕ} {j : largeRows S → ℕ} {pin : largeRows S → GatePin n}
variable (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i l, i ≠ l → (S i ∩ S l).card ≤ 1)
variable (src : ∀ i, (o i).1 = some (.inr (idx i)))
variable (ok : ∀ k ∈ K, TermOk K k (g k))
variable (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun l => v l x) (g k))
variable (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
variable (early : ∀ b, j b < idx b.val)
variable (ps : ∀ b, (pin b).1 = some (.inr (j b)))
variable (prof : ∀ b, profile (S b.val) (pinTrue v (pin b)))
variable (kind : ∀ b, secondKind (S b.val) (pinTrue v (pin b)))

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

include hs pair src spec early ps prof in
theorem prior_local (b : largeRows S) {q : GatePin n} (pq : Prior K (j b) q)
    (cov : ∀ k, q.1 = some (.inr k) → chargedAt idx j k) :
    few (S b.val) (zeroSign (pinTrue v q)) ∧
      ((∀ x, zeroSign (pinTrue v q) x → hit (S b.val) x) → literalShape (pinTrue v q)) := by
  by_cases ex : ∃ k, q.1 = some (.inr k)
  · obtain ⟨k,sk⟩ := ex
    obtain ⟨i,ne,p⟩ := earlier_profile hs src spec early ps prof b pq sk (cov k sk)
    have small : few (S b.val) (zeroSign (pinTrue v q)) := fun a ha c hc pa pc =>
      Finset.card_le_one.mp (pair i b.val ne) a (Finset.mem_inter.mpr ⟨p.2.2 _ pa,ha⟩)
        c (Finset.mem_inter.mpr ⟨p.2.2 _ pc,hc⟩)
    refine ⟨small,fun dom => ?_⟩
    obtain ⟨a,c,ac,pa,pc⟩ := p.2.1
    exact (ac (small a ((hit_point _ _).mp (dom _ pa)) c ((hit_point _ _).mp (dom _ pc)) pa pc)).elim
  · obtain ⟨r,f⟩ := raw_cases (v := v) (q := q) (by simpa using ex)
    exact ⟨f _,fun _ => r⟩

end


theorem or_hits {n} (L R : Finset (Fin n)) (x : Input n) : (hit L x ∨ hit R x) ↔ hit (L ∪ R) x := by
  simp [hit,or_and_right,exists_or]

theorem literal_compress {n} {P Q : Test n} (p : literalShape P) (q : literalShape Q) : compress 3 P Q := by
  obtain ⟨L,rl⟩ := p
  obtain ⟨R,rr⟩ := q
  intro x
  obtain ⟨y,sub,sy,h⟩ := shrink_tests [L,R] x
  exact ⟨y,sub,small_mono sy (by simp),rel_agree rl (h L (by simp)),rel_agree rr (h R (by simp))⟩

theorem upper_literal {n} {s : Finset (Fin n)} {P U W : Test n} (d : Bool)
    (f : ∀ x, P x ↔ if d then U x ∨ W x else U x ∧ W x)
    (cmp : compress 3 U W) (dom : ∀ x, hit s x → P x)
    (sm : ∀ x, smallInput 3 x → (P x ↔ hit s x)) : literalShape P := by
  refine ⟨s,Or.inl (fun x => ⟨fun h => ?_,dom x⟩)⟩
  obtain ⟨y,sub,sy,eu,ew⟩ := cmp x
  apply hit_under sub ((sm y sy).mp ((f y).mpr ?_))
  simpa only [← eu,← ew] using (f x).mp h

def regular {n} (E P : Test n) := if literalShape E then conditionalShape E P else unionShape E P

theorem regular_compress {n} {E P Q : Test n} (sh : exceptionalShape E) (p : regular E P)
    (q : regular E Q) : compress 3 P Q := by
  by_cases h : literalShape E <;> simp only [regular,h,ite_true,ite_false] at p q
  · exact cond_compress h p q
  · exact union_compress sh p q

theorem regular_lit {n} {E P : Test n} (p : literalShape P) : regular E P := by
  unfold regular
  split
  · exact literal_conditional p
  · exact Or.inl p

theorem regular_transfer {n} {E P Q : Test n} (rel : related P Q) (h : regular E Q) : regular E P := by
  unfold regular at *
  split at h
  · rename_i he
    simp only [he,ite_true]
    intro x
    obtain ⟨T,ht⟩ := h x
    exact ⟨T,fun y eq et => rel_agree rel (ht y eq et)⟩
  · rename_i he
    simp only [he,ite_false]
    rcases h with ⟨T,rt⟩ | ⟨T,rt⟩
    · exact Or.inl ⟨T,rel_trans rel rt⟩
    · exact Or.inr ⟨T,rel_trans rel rt⟩

theorem regular_self {n} (E : Test n) : regular E E := by
  unfold regular
  split
  · exact fun _ => ⟨∅,fun _ eq _ => eq⟩
  · exact Or.inr ⟨∅,Or.inl (by simp [hit])⟩

theorem or_regular {n} {E P U W : Test n} (f : ∀ x, P x ↔ U x ∨ W x)
    (zp : ¬ P (fun _ => false))
    (l : literalShape U ∨ (∀ x, U x ↔ E x)) (r : literalShape W ∨ (∀ x, W x ↔ E x)) :
    regular E P := by
  have zu := fun h => zp ((f _).mpr (Or.inl h))
  have zw := fun h => zp ((f _).mpr (Or.inr h))
  have mixed {A : Test n} (sh : literalShape A) (z : ¬ A (fun _ => false))
      (eq : ∀ x, P x ↔ E x ∨ A x) : regular E P := by
    obtain ⟨T,rt⟩ := sh
    have pos := positive rt z
    have h (x) : P x ↔ E x ∨ hit T x := by rw [eq,pos]
    unfold regular
    split
    · exact fun x => ⟨T,fun y e ht => by rw [h,h,e,ht]⟩
    · exact Or.inr ⟨T,Or.inl h⟩
  rcases l with ⟨L,rl⟩ | el <;> rcases r with ⟨R,rr⟩ | er
  · apply regular_lit
    exact ⟨L ∪ R,Or.inl fun x => (f x).trans (((positive rl zu x).or (positive rr zw x)).trans (or_hits L R x))⟩
  · exact mixed ⟨L,rl⟩ zu (fun x => by rw [f,er,or_comm])
  · exact mixed ⟨R,rr⟩ zw (fun x => by rw [f,el])
  · exact regular_transfer (Or.inl fun x => by rw [f,el,er,or_self]) (regular_self E)

def andWitness {n} (s : Finset (Fin n)) (P : Test n) :=
  ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ P (point a) ∧ P (point b)

theorem lower_or_and {n} {s : Finset (Fin n)} {P U W : Test n} (d : Bool)
    (f : ∀ x, P x ↔ if d then U x ∨ W x else U x ∧ W x)
    (prof : profile s P) (inc : ∀ x, P x → hit s x) :
    (d = true ∧ (∀ x, zeroSign U x → hit s x) ∧ (∀ x, zeroSign W x → hit s x)) ∨
    (d = false ∧ ((¬ U (fun _ => false) ∧ andWitness s (zeroSign U)) ∨
                  (¬ W (fun _ => false) ∧ andWitness s (zeroSign W)))) := by
  cases d
  · right
    refine ⟨rfl,?_⟩
    have ff x : P x ↔ U x ∧ W x := f x
    obtain ⟨a,b,ab,ha,hb⟩ := prof.2.1
    have make {A : Test n} (z : ¬ A (fun _ => false)) (h : ∀ x, P x → A x) :
        andWitness s (zeroSign A) :=
      ⟨a,prof.2.2 _ ha,b,prof.2.2 _ hb,ab,by simpa [zeroSign,z] using h _ ha,
        by simpa [zeroSign,z] using h _ hb⟩
    by_cases u : U (fun _ => false)
    · have nw := fun w => prof.1 ((ff _).mpr ⟨u,w⟩)
      exact Or.inr ⟨nw,make nw (fun x h => ((ff x).mp h).2)⟩
    · exact Or.inl ⟨u,make u (fun x h => ((ff x).mp h).1)⟩
  · left
    have ff x : P x ↔ U x ∨ W x := f x
    have l x (h : U x) := inc x ((ff x).mpr (Or.inl h))
    have r x (h : W x) := inc x ((ff x).mpr (Or.inr h))
    have zl : ¬ U (fun _ => false) := fun h => hit_zero _ (l _ h)
    have zr : ¬ W (fun _ => false) := fun h => hit_zero _ (r _ h)
    exact ⟨rfl,by simpa [zeroSign,zl] using l,by simpa [zeroSign,zr] using r⟩

theorem witness_not_few {n} {s : Finset (Fin n)} {P : Test n}
    (w : andWitness s P) (h : few s P) : False := by
  obtain ⟨a,ha,b,hb,ne,pa,pb⟩ := w
  exact ne (h _ ha _ hb pa pb)

theorem or_literal {n} {P U W : Test n} (f : ∀ x, P x ↔ U x ∨ W x) (z : ¬ P (fun _ => false))
    (l : literalShape U) (r : literalShape W) : literalShape P := by
  obtain ⟨L,rl⟩ := l
  obtain ⟨R,rr⟩ := r
  have el := positive rl (fun h => z ((f _).mpr (Or.inl h)))
  have er := positive rr (fun h => z ((f _).mpr (Or.inr h)))
  exact ⟨L ∪ R,Or.inl fun x => (f x).trans (((el x).or (er x)).trans (or_hits L R x))⟩

theorem transfer_literal {n} {P Q : Test n} (rel : related P Q) (r : literalShape Q) : literalShape P := by
  obtain ⟨T,rt⟩ := r
  exact ⟨T,rel_trans rel rt⟩

section

variable {n : ℕ} {I : Type} {S : I → Finset (Fin n)}
variable {K : Finset ℕ} {v : Signals (Fin n)} {g : ℕ → Term (Fin n)} {o : I → GatePin n}
variable {idx : I → ℕ} {j : largeRows S → ℕ} {pin : largeRows S → GatePin n}
variable (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i l, i ≠ l → (S i ∩ S l).card ≤ 1)
variable (src : ∀ i, (o i).1 = some (.inr (idx i)))
variable (ok : ∀ k ∈ K, TermOk K k (g k))
variable (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun l => v l x) (g k))
variable (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
variable (early : ∀ b, j b < idx b.val)
variable (ps : ∀ b, (pin b).1 = some (.inr (j b)))
variable (prof : ∀ b, profile (S b.val) (pinTrue v (pin b)))
variable (kind : ∀ b, secondKind (S b.val) (pinTrue v (pin b)))

include hs pair src ok node spec early ps prof kind in
theorem pure_prefix {t} (cov : ∀ k ∈ K, k < t → chargedAt idx j k) (k) (hk : k ∈ K) (kt : k < t)
    (q : GatePin n) (sq : q.1 = some (.inr k)) : literalShape (pinTrue v q) := by
  induction k using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    have prior (r : GatePin n) (pr : Prior K k r) : literalShape (pinTrue v r) := by
      by_cases ex : ∃ l, r.1 = some (.inr l)
      · obtain ⟨l,sl⟩ := ex
        obtain ⟨ml,lt⟩ := pr l sl
        exact ih l lt ml (lt.trans kt) r sl
      · exact (raw_cases (v := v) (q := r) (by simpa using ex)).1
    rcases cov k hk kt with ⟨i,rfl⟩ | ⟨b,rfl⟩
    · exact ⟨S i,rel_trans (same_source v (sq.trans (src i).symm)) (Or.inl fun x => (spec i x).symm)⟩
    · apply transfer_literal (same_source v (sq.trans (ps b).symm))
      let d := disjunction (pin b) (g (j b))
      let l := negBy d (g (j b)).2.1
      let r := negBy d (g (j b)).2.2
      have f x : pinTrue v (pin b) x ↔ if d then pinTrue v l x ∨ pinTrue v r x else pinTrue v l x ∧ pinTrue v r x :=
        oriented_gate (ps b) (node _ hk) x
      have pl : Prior K (j b) l := (ok _ hk).1
      have pr : Prior K (j b) r := (ok _ hk).2
      rcases kind b with inc | ⟨dom,sm⟩
      · rcases lower_or_and d f (prof b) inc with ⟨hd,_,_⟩ | ⟨_,hw⟩
        · exact or_literal (fun x => by simpa only [hd,ite_true] using f x) (prof b).1 (prior l pl) (prior r pr)
        · have fewp (a : GatePin n) (pa : Prior K (j b) a) :=
            (prior_local hs pair src spec early ps prof b pa
              (fun k sk => cov k (pa k sk).1 ((pa k sk).2.trans kt))).1
          rcases hw with ⟨_,h⟩ | ⟨_,h⟩
          · exact (witness_not_few h (fewp l pl)).elim
          · exact (witness_not_few h (fewp r pr)).elim
      · exact upper_literal d f (literal_compress (prior l pl) (prior r pr)) dom sm

include ok node in
theorem hole_shape {e} (he : e ∈ K)
    (sh : ∀ (q : GatePin n), Prior K e q → literalShape (pinTrue v q)) :
    exceptionalShape (zeroSign (pinTrue v (gpin e))) ∧
    (literalShape (zeroSign (pinTrue v (gpin e))) ∨
      ∃ q : GatePin n, Prior K e q ∧ ∀ x, zeroSign (pinTrue v (gpin e)) x → zeroSign (pinTrue v q) x) := by
  let p : GatePin n := gpin e
  let d := disjunction p (g e)
  let l := negBy d (g e).2.1
  let r := negBy d (g e).2.2
  have pl : Prior K e l := (ok e he).1
  have pr : Prior K e r := (ok e he).2
  obtain ⟨L,rl⟩ := sh l pl
  obtain ⟨R,rr⟩ := sh r pr
  have el x : zeroSign (pinTrue v l) x ↔ hit L x := by simpa [zeroSign,hit_zero] using zero_transfer rl x
  have er x : zeroSign (pinTrue v r) x ↔ hit R x := by simpa [zeroSign,hit_zero] using zero_transfer rr x
  have f x : pinTrue v p x ↔ if d then pinTrue v l x ∨ pinTrue v r x else pinTrue v l x ∧ pinTrue v r x :=
    oriented_gate (show p.1 = some (.inr e) from rfl) (node e he) x
  rcases exceptional_gate d f rl rr with h | h | h | h
  · exact ⟨⟨L,R,Or.inl h⟩,Or.inl ⟨L ∪ R,Or.inl fun x => (h x).trans (or_hits L R x)⟩⟩
  · exact ⟨⟨L,R,Or.inr (Or.inl h)⟩,Or.inr ⟨l,pl,fun x hx => (el x).mpr ((h x).mp hx).1⟩⟩
  · exact ⟨⟨L,R,Or.inr (Or.inr h)⟩,Or.inr ⟨l,pl,fun x hx => (el x).mpr ((h x).mp hx).1⟩⟩
  · exact ⟨⟨R,L,Or.inr (Or.inr h)⟩,Or.inr ⟨r,pr,fun x hx => (er x).mpr ((h x).mp hx).1⟩⟩

theorem earlier_prior {a b} {q : GatePin n} (pa : Prior K a q) (lt : a < b) : Prior K b q :=
  fun k sk => ⟨(pa k sk).1,(pa k sk).2.trans lt⟩

theorem regular_and {E P U W : Test n} (f : ∀ x, P x ↔ U x ∧ W x)
    (pure : literalShape E) (same : ∀ x, U x ↔ E x) (r : regular E W) : regular E P := by
  simp only [regular,pure,ite_true] at r ⊢
  intro x
  obtain ⟨T,ht⟩ := r x
  exact ⟨T,fun y e h => (f x).trans (((same x |>.trans (e.trans (same y).symm)).and (ht y e h)).trans (f y).symm)⟩

include hs pair src ok node spec early ps prof kind in
theorem between_holes {e t : ℕ} (he : e ∈ K)
    (pre : ∀ k ∈ K, k < e → chargedAt idx j k)
    (cov : ∀ k ∈ K, k < t → chargedAt idx j k ∨ k = e) :
    let E := zeroSign (pinTrue v (gpin e))
    exceptionalShape E ∧ ∀ (q : GatePin n), Prior K t q → regular E (pinTrue v q) := by
  let E := zeroSign (pinTrue v (gpin e))
  have eqE {q : GatePin n} (sq : q.1 = some (.inr e)) :
      related (pinTrue v q) E := rel_trans (same_source v (show q.1 = (gpin e).1 from sq)) (zero_rel _)
  have prefixPure (q : GatePin n) (pr : Prior K e q) : literalShape (pinTrue v q) := by
    by_cases ex : ∃ k, q.1 = some (.inr k)
    · obtain ⟨k,sk⟩ := ex
      exact pure_prefix hs pair src ok node spec early ps prof kind pre k (pr _ sk).1 (pr _ sk).2 q sk
    · exact (raw_cases (v := v) (q := q) (by simpa using ex)).1
  obtain ⟨esh,ed⟩ := hole_shape ok node he prefixPure
  refine ⟨esh,?_⟩
  have all (k) (hk : k ∈ K) (kt : k < t) (q : GatePin n) (sq : q.1 = some (.inr k)) :
      regular E (pinTrue v q) := by
    induction k using Nat.strong_induction_on generalizing q with
    | ind k ih =>
      have parents (r : GatePin n) (pr : Prior K k r) : regular E (pinTrue v r) := by
        by_cases ex : ∃ l, r.1 = some (.inr l)
        · obtain ⟨l,sl⟩ := ex
          obtain ⟨ml,lt⟩ := pr l sl
          exact ih l lt ml (lt.trans kt) r sl
        · exact regular_lit (raw_cases (v := v) (q := r) (by simpa using ex)).1
      rcases cov k hk kt with (⟨i,rfl⟩ | ⟨b,rfl⟩) | rfl
      · exact regular_lit ⟨S i,rel_trans (same_source v (sq.trans (src i).symm)) (Or.inl fun x => (spec i x).symm)⟩
      · apply regular_transfer (same_source v (sq.trans (ps b).symm))
        let d := disjunction (pin b) (g (j b))
        let l := negBy d (g (j b)).2.1
        let r := negBy d (g (j b)).2.2
        have f x : pinTrue v (pin b) x ↔ if d then pinTrue v l x ∨ pinTrue v r x else pinTrue v l x ∧ pinTrue v r x :=
          oriented_gate (ps b) (node _ hk) x
        have pl : Prior K (j b) l := (ok _ hk).1
        have pr : Prior K (j b) r := (ok _ hk).2
        have normal {a : GatePin n} (pa : Prior K (j b) a) (na : a.1 ≠ some (.inr e)) :=
          prior_local hs pair src spec early ps prof b pa
            (fun k sk => (cov k (pa k sk).1 ((pa k sk).2.trans kt)).resolve_right (fun h => na (h ▸ sk)))
        rcases kind b with inc | ⟨dom,sm⟩
        · rcases lower_or_and d f (prof b) inc with ⟨hd,il,ir⟩ | ⟨hd,w⟩
          · have ff x : pinTrue v (pin b) x ↔ pinTrue v l x ∨ pinTrue v r x := by simpa only [hd,ite_true] using f x
            have usePin {a : GatePin n} (pa : Prior K (j b) a) (z : ¬ pinTrue v a (fun _ => false))
                (inc' : ∀ x, zeroSign (pinTrue v a) x → hit (S b.val) x) :
                literalShape (pinTrue v a) ∨ (∀ x, pinTrue v a x ↔ E x) := by
              by_cases ae : a.1 = some (.inr e)
              · exact Or.inr (zero_match (eqE ae) z (zero_zero _))
              · exact Or.inl ((normal pa ae).2 inc')
            exact or_regular ff (prof b).1 (usePin pl (fun h => (prof b).1 ((ff _).mpr (Or.inl h))) il)
              (usePin pr (fun h => (prof b).1 ((ff _).mpr (Or.inr h))) ir)
          · have ff x : pinTrue v (pin b) x ↔ pinTrue v l x ∧ pinTrue v r x := by
              simpa only [hd,Bool.false_eq_true,ite_false] using f x
            have witness {a : GatePin n} (pa : Prior K (j b) a) (z : ¬ pinTrue v a (fun _ => false))
                (wa : andWitness (S b.val) (zeroSign (pinTrue v a))) :
                literalShape E ∧ ∀ x, pinTrue v a x ↔ E x := by
              have ae : a.1 = some (.inr e) := by
                by_contra no
                exact witness_not_few wa (normal pa no).1
              have eq := zero_match (eqE ae) z (zero_zero _)
              refine ⟨?_,eq⟩
              rcases ed with pure | ⟨u,pu,cap⟩
              · exact pure
              exfalso
              have fewu := (prior_local hs pair src spec early ps prof b (earlier_prior pu (pa _ ae).2)
                (fun h sh => pre h (pu h sh).1 (pu h sh).2)).1
              apply witness_not_few wa
              intro a' ha b' hb oa ob
              apply fewu a' ha b' hb
              · exact cap _ ((eq _).mp (by simpa [zeroSign,z] using oa))
              · exact cap _ ((eq _).mp (by simpa [zeroSign,z] using ob))
            rcases w with ⟨z,w⟩ | ⟨z,w⟩
            · obtain ⟨pure,eq⟩ := witness pl z w
              exact regular_and ff pure eq (parents r pr)
            · obtain ⟨pure,eq⟩ := witness pr z w
              exact regular_and (fun x => (ff x).trans and_comm) pure eq (parents l pl)
        · exact regular_lit (upper_literal d f (regular_compress esh (parents l pl) (parents r pr)) dom sm)
      · exact regular_transfer (eqE sq) (regular_self E)
  intro q pr
  by_cases ex : ∃ l, q.1 = some (.inr l)
  · obtain ⟨l,sl⟩ := ex
    exact all l (pr l sl).1 (pr l sl).2 q sl
  · exact regular_lit (raw_cases (v := v) (q := q) (by simpa using ex)).1

end

theorem rare_reduced {n} {I : Type} [Fintype I] {S : I → Finset (Fin n)}
    (hs : ∀ i, 2 ≤ (S i).card) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {K : Finset ℕ} {v : Signals (Fin n)} (clean : irredundant K v)
    {g : ℕ → Term (Fin n)} {o : I → GatePin n}
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    {t} {mp : GatePin n} (me : mp.1 = some (.inr t)) (mt : t ∈ K)
    (rm : scarce 3 (pinTrue v mp)) :
    Fintype.card I + Fintype.card (largeRows S) + 3 ≤ K.card := by
  classical
  by_contra! short
  choose idx src using fun i => gate_source (spec i) (sturdy_hit (hs i))
  have valid i := ends i _ (src i)
  have masks := rare_conjunctive hs pair src valid ok node spec clean me mt (scarce_rare rm) (by omega)
  have select (b : largeRows S) := select_second (src b.val) (node _ (valid b.val)) (spec b.val) b.property
  have mask (i : I) (ni : disjunction (o i) (g (idx i)) = false) :
      (∀ x, smallInput 3 x → pinTrue v (g (idx i)).2.1 x) ∨
      (∀ x, smallInput 3 x → pinTrue v (g (idx i)).2.2 x) := by
    have no : ¬ orientedOr o g idx i := by simp [orientedOr,ni]
    have f := conjunctive_operands src valid node spec no
    have masked {q : GatePin n} (sq : q.1 = some (.inr t)) (dom : ∀ x, hit (S i) x → pinTrue v q x) :
        ∀ x, smallInput 3 x → pinTrue v q x := by
      rcases same_source v (sq.trans me.symm) with pos | neg
      · obtain ⟨a,ha⟩ := Finset.card_pos.mp (by have := hs i; omega : 0 < (S i).card)
        exact (rm.2 _ (small_mono (d := 2) (sparse_point a) (by decide))
          ((pos _).mp (dom _ ((hit_point _ _).mpr ha)))).elim
      · exact fun x sx => (neg x).mpr (rm.2 x sx)
    rcases masks i no with sl | sr
    · exact Or.inl (masked sl (fun x h => ((f x).mp h).1))
    · exact Or.inr (masked sr (fun x h => ((f x).mp h).2))
  choose pin op prof kind using fun b : largeRows S => select b (mask b.val)
  choose j ps using fun b => prof_source (prof b)
  have pr (b : largeRows S) : Prior K (idx b.val) (pin b) := by
    rcases op b with l | r
    · exact fun k sk => (ok _ (valid b.val)).1 _ (l.symm.trans sk)
    · exact fun k sk => (ok _ (valid b.val)).2 _ (r.symm.trans sk)
  have early b := (pr b _ (ps b)).2
  have cnt := counted_profiles hs pair src valid spec ps (fun b => (pr b _ (ps b)).1) early prof
  let holes := K.filter fun k => ¬ chargedAt idx j k
  have avoid {q : GatePin n} {s : Finset (Fin n)} (p : profile s (pinTrue v q)) : q.1 ≠ some (.inr t) := by
    intro sq
    obtain ⟨a,_,_,pa,_⟩ := p.2.1
    exact avoids (scarce_rare rm) p.1 ⟨_,sparse_point a,pa⟩ (same_source v (sq.trans me.symm))
  have th : t ∈ holes := by
    refine Finset.mem_filter.mpr ⟨mt,?_⟩
    rintro (⟨i,ei⟩ | ⟨b,eb⟩)
    · exact avoid (row_profile (hs i) (spec i)) (ei ▸ src i)
    · exact avoid (prof b) (eb ▸ ps b)
  have hc : (holes.erase t).card ≤ 1 := by
    rw [Finset.card_erase_of_mem th]
    change holes.card + _ + _ = _ at cnt
    omega
  have ex : ∃ e ∈ holes, e < t := by
    by_contra! aft
    have cov (k) (hk : k ∈ K) (kt : k < t) : chargedAt idx j k := by
      by_contra no
      exact (aft k (Finset.mem_filter.mpr ⟨hk,no⟩)).not_gt kt
    have pure (q : GatePin n) (pq : Prior K t q) : literalShape (pinTrue v q) := by
      by_cases ex : ∃ k, q.1 = some (.inr k)
      · obtain ⟨k,sk⟩ := ex
        exact pure_prefix hs pair src ok node spec early ps prof kind cov k (pq _ sk).1 (pq _ sk).2 q sk
      · exact (raw_cases (v := v) (q := q) (by simpa using ex)).1
    let d := disjunction mp (g t)
    have cmp := literal_compress (pure (negBy d (g t).2.1) (ok _ mt).1) (pure (negBy d (g t).2.2) (ok _ mt).2)
    obtain ⟨x,hx⟩ := rm.1
    obtain ⟨y,_,sy,el,er⟩ := cmp x
    have f := oriented_gate me (node _ mt)
    apply rm.2 y sy ((f y).mpr ?_)
    change (if d then _ else _)
    rw [← el,← er]
    exact (f x).mp hx
  obtain ⟨e,eh,et⟩ := ex
  have cover k (hk : k ∈ K) (kt : k < t) : chargedAt idx j k ∨ k = e := by
    apply or_iff_not_imp_left.mpr
    intro nc
    exact Finset.card_le_one.mp hc k (Finset.mem_erase.mpr ⟨kt.ne,Finset.mem_filter.mpr ⟨hk,nc⟩⟩)
      e (Finset.mem_erase.mpr ⟨et.ne,eh⟩)
  obtain ⟨sh,reg⟩ := between_holes hs pair src ok node spec early ps prof kind (Finset.mem_filter.mp eh).1
    (fun k hk lt => (cover k hk (lt.trans et)).resolve_right lt.ne) cover
  let d := disjunction mp (g t)
  have cmp := regular_compress sh (reg (negBy d (g t).2.1) (ok _ mt).1) (reg (negBy d (g t).2.2) (ok _ mt).2)
  obtain ⟨x,hx⟩ := rm.1
  obtain ⟨y,_,sy,el,er⟩ := cmp x
  have f := oriented_gate me (node _ mt)
  apply rm.2 y sy ((f y).mpr ?_)
  change (if d then _ else _)
  rw [← el,← er]
  exact (f x).mp hx

def essentialAt {n} (K : Finset ℕ) (v : Signals (Fin n)) (k : ℕ) :=
  ∀ q : GatePin n, Prior K k q → ¬ ∀ x, v k x = value v q x

def essentialSet {n} (K : Finset ℕ) (v : Signals (Fin n)) [DecidablePred (essentialAt K v)] :=
  K.filter (essentialAt K v)

theorem reduce_all {n m} {S : Fin m → Finset (Fin n)} {K : Finset ℕ} {v : Signals (Fin n)}
    (net : Realizes S K v) :
    Realizes S (essentialSet K v) v ∧ irredundant (essentialSet K v) v ∧
    ∀ k ∈ K, ∃ q : GatePin n, Inside (essentialSet K v) q ∧ ∀ x, value v q x = v k x := by
  classical
  have sub : essentialSet K v ⊆ K := Finset.filter_subset _ _
  have skip (k) (hk : k ∈ K) (no : k ∉ essentialSet K v) :
      ∃ q : GatePin n, Prior K k q ∧ ∀ x, v k x = value v q x := by
    by_contra! bad
    exact no (Finset.mem_filter.mpr ⟨hk,fun q pq eq => (bad q pq).elim (fun x ne => ne (eq x))⟩)
  obtain ⟨run,rep⟩ := thin net sub skip
  exact ⟨run,fun k hk q pq => (Finset.mem_filter.mp hk).2 q (fun j sj => ⟨sub (pq j sj).1,(pq j sj).2⟩),rep⟩

theorem rare_three_lower {n m} {S : Fin m → Finset (Fin n)} {K v} (net : Realizes S K v)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (mp : GatePin n) (inside : Inside K mp) (rm : scarce 3 (pinTrue v mp)) :
    tier S + 3 ≤ K.card := by
  classical
  let J := essentialSet K v
  have le : J.card ≤ K.card := Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨run,clean,rep⟩ := reduce_all net
  have lift : ∃ q : GatePin n, Inside J q ∧ ∀ x, pinTrue v q x ↔ pinTrue v mp x := by
    rcases mp with ⟨_|(a|k),s⟩
    · exact ⟨_,by simp [Inside],fun _ => Iff.rfl⟩
    · exact ⟨_,by simp [Inside],fun _ => Iff.rfl⟩
    · obtain ⟨q,pq,eq⟩ := rep k (inside k rfl)
      exact ⟨negBy s q,pq,fun x => by change value v (negBy s q) x = true ↔ _; rw [val_neg,eq]; rfl⟩
  obtain ⟨q,pq,eq⟩ := lift
  have rq : scarce 3 (pinTrue v q) := ⟨rm.1.imp (fun x h => (eq x).mpr h),fun x sx h => rm.2 x sx ((eq x).mp h)⟩
  by_cases gate : ∃ k, q.1 = some (.inr k)
  · obtain ⟨k,sk⟩ := gate
    obtain ⟨g,o,ok,ends,node,spec⟩ := run
    let I := {i : Fin m // 2 ≤ (S i).card}
    have h := rare_reduced (S := fun i : I => S i.val) (fun i => i.property)
      (fun i j ne => pair _ _ (fun e => ne (Subtype.ext e))) clean ok
      (fun i : I => ends i.val) node (fun i : I => spec i.val) sk (pq k sk) rq
    rw [tier,tier_count]
    exact h.trans le
  · obtain ⟨T,_,r⟩ := raw_shape v q (by simpa using gate)
    exact (rare_shape (scarce_rare rq) r).elim

theorem trace_deleted {n} {K : Finset ℕ} {v : Signals (Fin n)} {p : Fin n} {D : Finset ℕ} {g : ℕ → Term (Fin n)}
    (ok : ∀ k ∈ K, TermOk K k (g k))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (readers : ∀ k ∈ K, reader p (g k) → k ∈ D)
    (essential : ∀ k ∈ K, k ∉ D → ∀ q : GatePin n, Prior K k q →
      ¬ related (pinTrue (fixed p v) (gpin k)) (pinTrue (fixed p v) q))
    (shapes : ∀ q : GatePin n, Inside K q → ∃ A, related (pinTrue (fixed p v) q) (hit A))
    {x y : Input n} (away : agreeAway p x y) (k : ℕ) (hk : k ∈ K) (diff : v k x ≠ v k y)
    {T : Finset (Fin n)} (ht : T.Nonempty) (shape : related (pinTrue (fixed p v) (gpin k)) (hit T)) :
    ∃ j ∈ K, j ∈ D ∧ ∃ A, A.Nonempty ∧ A ⊆ T ∧ related (pinTrue (fixed p v) (gpin j)) (hit A) := by
  induction k using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    by_cases rd : k ∈ D
    · exact ⟨k,hk,rd,T,ht,Finset.Subset.refl _,shape⟩
    have left : (g k).2.1.1 ≠ some (.inl p) := fun e => rd (readers k hk (Or.inl e))
    have right : (g k).2.2.1 ≠ some (.inl p) := fun e => rd (readers k hk (Or.inr e))
    have unchanged : fixTerm p (g k) = g k := by simp [fixTerm,fixPin,left,right]
    have nd (z) := fixed_node p _ (node k hk) z
    simp only [unchanged] at nd
    have follow (q : GatePin n) (operand : q = (g k).2.1 ∨ q = (g k).2.2)
        (prior : Prior K k q) (raw : q.1 ≠ some (.inl p)) (change : value v q x ≠ value v q y) :
        ∃ j ∈ K, j ∈ D ∧ ∃ A, A.Nonempty ∧ A ⊆ T ∧ related (pinTrue (fixed p v) (gpin j)) (hit A) := by
      obtain ⟨L,hl,sub,rel⟩ := parent_subsets (g k) (ok k hk) nd (essential k hk rd) ht shape
        (fun a pa => shapes a (fun j hj => (pa j hj).1)) q operand
      have ex : ∃ j, q.1 = some (.inr j) ∧ v j x ≠ v j y := by
        by_contra! no
        exact change (val_agree away q raw no)
      obtain ⟨j,ej,dj⟩ := ex
      obtain ⟨mj,lt⟩ := prior j ej
      obtain ⟨l,ml,read,A,ne,small,r⟩ := ih j lt mj dj hl
        (rel_trans (same_source (fixed p v) (show (gpin j).1 = q.1 from ej.symm)) rel)
      exact ⟨l,ml,read,A,ne,small.trans sub,r⟩
    by_cases ldiff : value v (g k).2.1 x = value v (g k).2.1 y
    · apply follow _ (Or.inr rfl) (ok k hk).2 right
      intro eq
      apply diff
      rw [node k hk x,node k hk y]
      change Bool.xor _ (value v _ x && value v _ x) = Bool.xor _ (value v _ y && value v _ y)
      rw [ldiff,eq]
    · exact follow _ (Or.inl rfl) (ok k hk).1 left ldiff

theorem deleted_witness {n m} {S : Fin m → Finset (Fin n)} {K : Finset ℕ} {v : Signals (Fin n)}
    {g : ℕ → Term (Fin n)} {o : Fin m → GatePin n} {p : Fin n} {D : Finset ℕ}
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (readers : ∀ k ∈ K, reader p (g k) → k ∈ D)
    (essential : ∀ k ∈ K, k ∉ D → ∀ q : GatePin n, Prior K k q →
      ¬ related (pinTrue (fixed p v) (gpin k)) (pinTrue (fixed p v) q))
    (shapes : ∀ q : GatePin n, Inside K q → ∃ A, related (pinTrue (fixed p v) q) (hit A))
    (i : Fin m) (hi : i ∈ liveRows S p) :
    ∃ j ∈ K, j ∈ D ∧ ∃ A, A.Nonempty ∧ A ⊆ (S i).erase p ∧
      related (pinTrue (fixed p v) (gpin j)) (hit A) := by
  obtain ⟨hp,big⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨k,src⟩ := gate_source (spec i) (sturdy_hit big)
  let z : Input n := fun _ => false
  have yes := (spec i _).mp (bit_hit hp z)
  have no : ¬ pinTrue v (o i) (setBit p false z) := fun h =>
    hit_zero _ ((fix_hit _ _ _).mpr ((spec i _).mpr h))
  have diff : v k (setBit p false z) ≠ v k (setBit p true z) := by
    intro e
    apply no
    simpa only [pinTrue,lit,src,Option.elim_some,Sum.elim_inr,e] using yes
  have ht : ((S i).erase p).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp]; omega)
  apply trace_deleted ok node readers essential shapes (fun a ne => by simp [setBit,ne]) k (ends i k src) diff ht
  apply rel_trans (same_source (fixed p v) (show (gpin k).1 = (o i).1 from src.symm))
  left
  intro x
  apply Iff.trans _ (fix_hit _ _ _).symm
  apply Iff.trans _ (spec i _).symm
  simp [pinTrue,lit,src,fixed]

theorem reduced_forest_count {n m} {S : Fin m → Finset (Fin n)} {K : Finset ℕ} {v : Signals (Fin n)}
    {g : ℕ → Term (Fin n)} {o : Fin m → GatePin n} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    (tight : tier (fun i => (S i).erase p) = (essentialSet K (fixed p v)).card) :
    (liveRows S p).card ≤ (K \ essentialSet K (fixed p v)).card := by
  classical
  let v' := fixed p v
  let J := essentialSet K v'
  let A := K \ J
  obtain ⟨full,skip⟩ := fixed_full g o ok ends node spec p
  obtain ⟨cut,_,rep⟩ := reduce_all full
  have shapes := fixed_shapes (p := p) (v := v) cut (erased_pair pair p) tight rep
  have readers k (hk : k ∈ K) (rd : reader p (g k)) : k ∈ A := by
    refine Finset.mem_sdiff.mpr ⟨hk,fun hj => ?_⟩
    obtain ⟨q,pq,eq⟩ := skip k hk rd
    exact (Finset.mem_filter.mp hj).2 q pq eq
  have essential k (hk : k ∈ K) (nk : k ∉ A) (q : GatePin n) (pq : Prior K k q) :
      ¬ related (pinTrue v' (gpin k)) (pinTrue v' q) := by
    have hj : k ∈ J := by simpa [A,hk] using nk
    intro r
    obtain ⟨a,pa,eq⟩ := rel_copy q pq r
    exact (Finset.mem_filter.mp hj).2 a pa eq
  choose source mem rd supp ne sub rel using fun i : ↥(liveRows S p) =>
    deleted_witness ok ends node spec readers essential shapes i.val i.property
  let f (i : ↥(liveRows S p)) : ↥A := ⟨source i,rd i⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : source i = source j := congrArg Subtype.val h
    have same : supp i = supp j := support_unique
      (rel_trans (related_swap (rel i)) (by simpa only [eq] using rel j))
    obtain ⟨a,ha⟩ := ne i
    exact Subtype.ext (residue_owner pair i.property j.property (sub i ha) (sub j (same ▸ ha)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

def twoLoss {n m} (S : Fin m → Finset (Fin n)) (p : Fin n) :=
  ∀ (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (o : Fin m → GatePin n),
    irredundant K v → (∀ k ∈ K, TermOk K k (g k)) → (∀ i, Inside K (o i)) →
    (∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k)) →
    (∀ i x, hit (S i) x ↔ pinTrue v (o i) x) →
    (K.filter (fun k => reader p (g k))).card = 2 →
    (K \ essentialSet K (fixed p v)).card = 2 →
    (essentialSet K (fixed p v)).card = tier (fun i => (S i).erase p) + 1 →
    (liveRows S p).card ≤ 3

theorem net_four_of_two_loss {n m} {S : Fin m → Finset (Fin n)} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (two : twoLoss S p)
    {K v} (net : Realizes S K v) : tier (fun i => (S i).erase p) + min 4 (liveRows S p).card ≤ K.card := by
  classical
  obtain ⟨J,le,run,clean⟩ := minimize K v net
  apply le_trans _ le
  have three := net_three (p := p) pair run
  by_contra! short
  have many : 3 < (liveRows S p).card := by omega
  obtain ⟨g,o,ok,ends,node,spec⟩ := run
  let A := J.filter (fun j => reader p (g j))
  let D := J \ essentialSet J (fixed p v)
  let L := essentialSet J (fixed p v)
  let R (i : Fin m) := (S i).erase p
  obtain ⟨full,skip⟩ := fixed_full g o ok ends node spec p
  obtain ⟨cut,_,_⟩ := reduce_all full
  have lo : tier R ≤ L.card := net_lower cut (erased_pair pair p)
  have part : D.card + L.card = J.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have sub : A ⊆ D := by
    intro k hk
    obtain ⟨mk,rd⟩ := Finset.mem_filter.mp hk
    obtain ⟨q,pq,eq⟩ := skip k mk rd
    exact Finset.mem_sdiff.mpr ⟨mk,fun hj => (Finset.mem_filter.mp hj).2 q pq eq⟩
  have ad := Finset.card_le_card sub
  have ne : tier R ≠ L.card := by
    intro eq
    have fc := reduced_forest_count pair ok ends node spec eq
    change (liveRows S p).card ≤ D.card at fc
    change J.card < tier R + min 4 (liveRows S p).card at short
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (liveRows S p).card)
  obtain ⟨k,hk,rd,_⟩ := detect ok ends node spec hi _ (hit_zero _)
  have ka : k ∈ A := Finset.mem_filter.mpr ⟨hk,rd⟩
  have pos := Finset.card_pos.mpr ⟨k,ka⟩
  change J.card < tier R + min 4 (liveRows S p).card at short
  by_cases one : A.card ≤ 1
  · obtain ⟨mp,inside,rm⟩ := unique_reader_mask pair clean ok ends node spec many hk rd
      (fun j hj read => Finset.card_le_one.mp one j (Finset.mem_filter.mpr ⟨hj,read⟩) k ka)
    have h := rare_three_lower (restrict_net g o ok ends node spec p).1 (erased_pair pair p) mp inside rm
    have partition : A.card + (J.filter (fun k => ¬ reader p (g k))).card = J.card :=
      Finset.card_filter_add_card_filter_not _
    change tier R + 3 ≤ _ at h
    omega
  · have aeq : A.card = 2 := by omega
    have deq : D.card = 2 := by omega
    have jeq : L.card = tier R + 1 := by omega
    exact (Nat.not_le_of_gt many) (two J v g o clean ok ends node spec aeq deq jeq)

theorem circuit_four_of_two_loss {n m} (S : Fin m → Finset (Fin n)) (p : Fin n)
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (two : twoLoss S p) (gates : List Gate) (out : Fin m → ℕ)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (spec : ∀ w (x : Fin n → Bool), Circuit.eval ⟨gates,out w⟩ (List.ofFn x) =
      decide (∃ a ∈ S w, x a = true)) :
    tier (fun i => (S i).erase p) + min 4 (liveRows S p).card + PEqualNP.NotBracket.notCount ⟨gates,0⟩ ≤ gates.length := by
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
  have bound := net_four_of_two_loss pair two run
  rw [Finset.card_range] at bound
  change gs.length + PEqualNP.NotBracket.notCount ⟨gates,0⟩ = gates.length at sz
  omega

theorem representatives {n} {K J : Finset ℕ} {v : Signals (Fin n)}

    (skip : ∀ k ∈ K, k ∉ J → ∃ q : GatePin n, Prior K k q ∧ ∀ x, v k x = value v q x) :
    ∃ f : ℕ → GatePin n, (∀ k ∈ K, Prior J (k+1) (f k)) ∧
      (∀ k ∈ K, ∀ x, value v (f k) x = v k x) ∧ (∀ k ∈ J, (f k).1 = some (.inr k)) := by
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
  let keep (k : ℕ) := if k ∈ J then gpin k else f k
  refine ⟨keep,fun k hk => ?_,fun k hk x => ?_,fun k hk => by simp [keep,hk,gpin]⟩
  · by_cases h : k ∈ J
    · simp [keep,h,Prior,gpin]
    · simpa [keep,h] using pv hk
  · by_cases h : k ∈ J
    · simp [keep,h,val_gate]
    · simpa [keep,h] using ev hk x

def forestPin {n} (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (q : GatePin n) :=
  ∀ C : GatePin n → Prop,
    (∀ a, (∀ k, a.1 ≠ some (.inr k)) → C a) →
    (∀ k ∈ K, ∀ a : GatePin n, a.1 = some (.inr k) → literalShape (pinTrue v a) →
      C (g k).2.1 → C (g k).2.2 → C a) → C q

def forestExcept {n m} (S : Fin m → Finset (Fin n)) (F : Finset (Fin m)) :=
  ∀ (K : Finset ℕ) (v : Signals (Fin n)) (g : ℕ → Term (Fin n)) (o : Fin m → GatePin n),
    irredundant K v → (∀ k ∈ K, TermOk K k (g k)) → (∀ i, Inside K (o i)) →
    (∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k)) →
    (∀ i x, hit (S i) x ↔ pinTrue v (o i) x) → K.card = tier S + 1 →
    (F.filter (fun i => ¬ forestPin K v g (o i))).card ≤ 1

theorem forest_raw {n K v g} (q : GatePin n) (raw : ∀ k, q.1 ≠ some (.inr k)) :
    forestPin K v g q := fun _ h _ => h q raw

theorem forest_step {n K v g k} (hk : k ∈ K) {q : GatePin n} (eq : q.1 = some (.inr k))
    (sh : literalShape (pinTrue v q)) (l : forestPin K v g (g k).2.1) (r : forestPin K v g (g k).2.2) :
    forestPin K v g q := fun C raw step => step k hk q eq sh (l C raw step) (r C raw step)

theorem forest_shape {n K v g} {q : GatePin n} (cl : forestPin K v g q) : literalShape (pinTrue v q) :=
  cl _ (fun _ ha => (raw_cases ha).1) (fun _ _ _ _ sh _ _ => sh)

theorem forest_source {n K v g} {q w : GatePin n} (sq : q.1 = w.1) (h : forestPin K v g w) :
    forestPin K v g q := by
  apply h (fun a => ∀ r : GatePin n, r.1 = a.1 → forestPin K v g r) _ _ q sq
  · exact fun _ raw r eq => forest_raw r (fun k sk => raw k (eq ▸ sk))
  · exact fun k hk a eq sh l r b eb => forest_step hk (eb.trans eq)
      (transfer_literal (same_source v eb) sh) (l _ rfl) (r _ rfl)

def substituted {n} (f : ℕ → GatePin n) (t : Term (Fin n)) : Term (Fin n) :=
  (t.1,replacePin f t.2.1,replacePin f t.2.2)

theorem forest_two_loss {n m} {S : Fin m → Finset (Fin n)} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (forest : forestExcept (fun i => (S i).erase p) (liveRows S p)) : twoLoss S p := by
  classical
  intro K v g o _ ok ends node spec _ two spare
  let V := fixed p v
  let J := essentialSet K V
  let D := K \ J
  let R (i : Fin m) := (S i).erase p
  have sub : J ⊆ K := Finset.filter_subset _ _
  have skip k (hk : k ∈ K) (no : k ∉ J) : ∃ q : GatePin n, Prior K k q ∧ ∀ x, V k x = value V q x := by
    by_contra! bad
    exact no (Finset.mem_filter.mpr ⟨hk,fun q pq eq => (bad q pq).elim (fun x ne => ne (eq x))⟩)
  obtain ⟨f,prior,eval,keep⟩ := representatives skip
  let rep (q : GatePin n) := replacePin f (fixPin p q)
  let G k := substituted f (fixTerm p (g k))
  let O i := rep (o i)
  have pv {k} {q : GatePin n} (pq : Prior K k q) : Prior J k (rep q) := by
    apply replace_prior
    intro j sj l sl
    obtain ⟨mj,lt⟩ := pq j (fix_src sj)
    have pl := prior j mj l sl
    exact ⟨pl.1,by omega⟩
  have inside {q : GatePin n} (iq : Inside K q) : Inside J (rep q) := by
    rcases q with ⟨_|(a|k),s⟩
    · simp [rep,replacePin,fixPin,Inside]
    · by_cases eq : a = p <;> simp [rep,replacePin,fixPin,Inside,cpin,eq]
    · exact fun l sl => (prior k (iq k rfl) l (by simpa [rep,replacePin,fixPin,negBy] using sl)).1
  have ev {q : GatePin n} (iq : Inside K q) (x) :
      value V (rep q) x = value v q (setBit p false x) :=
    (replace_spec (fixPin p q) (fun j sj => eval j (iq j (fix_src sj))) x).trans (fix_val p v q x)
  have og k (hk : k ∈ J) : TermOk J k (G k) := ⟨pv (ok _ (sub hk)).1,pv (ok _ (sub hk)).2⟩
  have nd k (hk : k ∈ J) (x) : V k x = termVal x (fun j => V j x) (G k) := by
    change v k (setBit p false x) = Bool.xor (g k).1 (value V (rep _) x && value V (rep _) x)
    rw [ev (fun j sj => ((ok _ (sub hk)).1 j sj).1),ev (fun j sj => ((ok _ (sub hk)).2 j sj).1)]
    exact node k (sub hk) _
  have sp i x : hit (R i) x ↔ pinTrue V (O i) x := by
    change _ ↔ value V (rep (o i)) x = true
    rw [ev (ends i)]
    exact (fix_hit _ _ _).trans (spec i _)
  have clean : irredundant J V := fun k hk q pq => (Finset.mem_filter.mp hk).2 q
    (fun j sj => ⟨sub (pq j sj).1,(pq j sj).2⟩)
  have bad := forest J V G O clean og (fun i => inside (ends i)) nd sp spare
  let F := (liveRows S p).filter fun i => forestPin J V G (O i)
  have partition : F.card + _ = (liveRows S p).card :=
    Finset.card_filter_add_card_filter_not (fun i => forestPin J V G (O i))
  have rd (k) (hk : k ∈ J) : ¬ reader p (g k) := by
    intro h
    obtain ⟨q,pq,eq⟩ := (fixed_full g o ok ends node spec p).2 k (sub hk) h
    exact (Finset.mem_filter.mp hk).2 q pq eq
  let witness (T : Finset (Fin n)) := ∃ j ∈ D, ∃ A, A.Nonempty ∧ A ⊆ T ∧ related (pinTrue V (gpin j)) (hit A)
  let x : Input n := fun _ => false
  let y := setBit p true x
  have away : agreeAway p x y := fun a ne => by simp [y,setBit,ne]
  have liftGate {a : GatePin n} {k} (sk : a.1 = some (.inr k)) (mk : k ∈ K) :
      related (pinTrue V (gpin k)) (pinTrue V (rep a)) := by
    apply rel_trans (same_source V (show (gpin k).1 = a.1 from sk.symm))
    exact Or.inl fun z => by
      change value V a z = true ↔ value V (rep a) z = true
      have mem : Inside K a := fun j sj => (show j = k by simpa [sk] using sj.symm) ▸ mk
      rw [ev mem]
      simp [value,lit,sk,V,fixed]
  have rep_keep {a : GatePin n} {k} (sk : a.1 = some (.inr k)) (hk : k ∈ J) :
      (rep a).1 = some (.inr k) := by
    simp [rep,replacePin,fixPin,sk,keep k hk,negBy]
  let C (q : GatePin n) := literalShape (pinTrue V q) ∧ ∀ k, q.1 = some (.inr k) →
    v k x ≠ v k y → ∀ T, T.Nonempty → related (pinTrue V q) (hit T) → witness T
  have chase (q : GatePin n) (cl : forestPin J V G q) : C q := by
    apply cl
    · exact fun a raw => ⟨(raw_cases raw).1,fun k sk => (raw k sk).elim⟩
    · intro k hk a sk sh l r
      refine ⟨sh,fun j sj diff T ht st => ?_⟩
      obtain rfl : k = j := by simpa [sk] using sj
      have gs := rel_trans (same_source V (show (gpin k).1 = a.1 from sk.symm)) st
      obtain ⟨ap,sa,eq⟩ := orient_hit (gpin k) gs
      let d := disjunction ap (G k)
      let u := negBy d (G k).2.1
      let w := negBy d (G k).2.2
      have f' z : hit T z ↔ if d then pinTrue V u z ∨ pinTrue V w z else pinTrue V u z ∧ pinTrue V w z :=
        (eq z).trans (oriented_gate sa (nd k hk) z)
      obtain ⟨L,rl⟩ := l.1
      obtain ⟨H,rh⟩ := r.1
      have relL := rel_trans (same_source V (show u.1 = (G k).2.1.1 from rfl)) rl
      have relH := rel_trans (same_source V (show w.1 = (G k).2.2.1 from rfl)) rh
      obtain ⟨ln,ls,hn,hs⟩ := forest_parents d ht f' relL relH
        (fun h => no_copy clean hk sk (r := u) (og k hk).1 (rel_trans st h))
        (fun h => no_copy clean hk sk (r := w) (og k hk).2 (rel_trans st h))
      have follow (a : GatePin n) (pa : Prior K k a) (np : a.1 ≠ some (.inl p))
          (c : C (rep a)) {A} (non : A.Nonempty) (small : A ⊆ T) (rel : related (pinTrue V (rep a)) (hit A))
          (change : value v a x ≠ value v a y) : witness T := by
        have ex : ∃ j, a.1 = some (.inr j) ∧ v j x ≠ v j y := by
          by_contra! no
          exact change (val_agree away a np no)
        obtain ⟨j,sj,dj⟩ := ex
        by_cases surv : j ∈ J
        · obtain ⟨t,mt,B,nb,ba,rb⟩ := c.2 j (rep_keep sj surv) dj A non rel
          exact ⟨t,mt,B,nb,ba.trans small,rb⟩
        · have mj := (pa _ sj).1
          exact ⟨j,Finset.mem_sdiff.mpr ⟨mj,surv⟩,A,non,small,rel_trans (liftGate sj mj) rel⟩
      by_cases dd : value v (g k).2.1 x = value v (g k).2.1 y
      · apply follow _ (ok _ (sub hk)).2 (fun h => rd k hk (Or.inr h)) r hn hs rh
        intro de
        apply diff
        rw [node _ (sub hk) x,node _ (sub hk) y]
        change Bool.xor _ (value v _ x && value v _ x) = Bool.xor _ (value v _ y && value v _ y)
        rw [dd,de]
      · exact follow _ (ok _ (sub hk)).1 (fun h => rd k hk (Or.inl h)) l ln ls rl dd
  have get (i : ↥F) : witness (R i.val) := by
    obtain ⟨mem,cl⟩ := Finset.mem_filter.mp i.property
    obtain ⟨hp,big⟩ := (Finset.mem_filter.mp mem).2
    obtain ⟨k,sk⟩ := gate_source (spec i.val) (sturdy_hit big)
    have mk := ends i.val k sk
    have diff : v k x ≠ v k y := by
      intro eq
      have val := (spec i.val y).mp (bit_hit hp x)
      exact hit_zero _ ((spec i.val x).mpr (by simpa only [pinTrue,lit,sk,Option.elim_some,Sum.elim_inr,eq] using val))
    have ne : (R i.val).Nonempty := Finset.card_pos.mp (by
      change 0 < ((S i.val).erase p).card
      rw [Finset.card_erase_of_mem hp]
      omega)
    have rel : related (pinTrue V (O i.val)) (hit (R i.val)) := Or.inl fun z => (sp i.val z).symm
    by_cases surv : k ∈ J
    · exact (chase _ cl).2 k (rep_keep sk surv) diff _ ne rel
    · exact ⟨k,Finset.mem_sdiff.mpr ⟨mk,surv⟩,_,ne,Finset.Subset.refl _,rel_trans (liftGate sk mk) rel⟩
  choose j mem A ne subA rel using get
  let f' (i : ↥F) : ↥D := ⟨j i,mem i⟩
  have inj : Function.Injective f' := by
    intro i h eq
    have same : j i = j h := congrArg Subtype.val eq
    have e := support_unique (rel_trans (related_swap (rel i)) (by simpa only [same] using rel h))
    obtain ⟨a,ha⟩ := ne i
    exact Subtype.ext (residue_owner pair (Finset.mem_filter.mp i.property).1 (Finset.mem_filter.mp h.property).1
      (subA i ha) (subA h (e ▸ ha)))
  have le := Fintype.card_le_of_injective f' inj
  simp only [Fintype.card_coe] at le
  change D.card = 2 at two
  omega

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

theorem prof_two {n s} {P : Test n} (p : profile s P) : 2 ≤ (atoms P).card := by
  obtain ⟨a,b,ne,ha,hb⟩ := p.2.1
  exact Finset.one_lt_card.mpr ⟨a,by simpa [atoms] using ha,b,by simpa [atoms] using hb,ne⟩

def rawPin {n} (q : GatePin n) := ∀ k, q.1 ≠ some (.inr k)

theorem small_row_raw {n} {v : Signals (Fin n)} {K} (clean : irredundant K v)
    {s : Finset (Fin n)} {q : GatePin n} (iq : Inside K q) (spec : ∀ x, hit s x ↔ pinTrue v q x)
    (small : s.card ≤ 1) : rawPin q := by
  intro k sk
  rcases Finset.card_le_one.mp small with h
  by_cases ex : s.Nonempty
  · obtain ⟨a,ha⟩ := ex
    have eq : s = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,fun b hb => h b hb a ha⟩
    exact no_copy clean (iq _ sk) sk (r := (some (.inl a),false)) (by simp [Prior])
      (Or.inl fun x => (spec x).symm.trans (by simp [eq,hit,pinTrue,lit]))
  · have eq := Finset.not_nonempty_iff_eq_empty.mp ex
    exact no_copy clean (iq _ sk) sk (r := cpin false) (by simp [Prior,cpin])
      (Or.inl fun x => (spec x).symm.trans (by simp [eq,hit,pinTrue,cpin,lit]))

theorem forest_or {n K v g k} {q : GatePin n} (hk : k ∈ K) (sk : q.1 = some (.inr k))
    (node : ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (hd : disjunction q (g k) = true) (z : ¬ pinTrue v q (fun _ => false))
    (l : forestPin K v g (negBy true (g k).2.1)) (r : forestPin K v g (negBy true (g k).2.2)) :
    forestPin K v g q := by
  apply forest_step hk sk _ (forest_source (w := negBy true (g k).2.1) rfl l) (forest_source (w := negBy true (g k).2.2) rfl r)
  exact or_literal (fun x => by simpa only [hd,ite_true] using oriented_gate sk node x) z (forest_shape l) (forest_shape r)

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

include hs pair src valid ok node spec early jm ps prof down cov disj in
theorem bad_or_row (i : I) (ds : ∀ b : largeRows S, b.val = i → disjunction (pin b) (g (j b)) = true)
    (bad : ¬ forestPin K v g (o i)) :
    ¬ forestPin K v g (gpin e) ∧ (atoms (holeTest v e)).Nonempty ∧ atoms (holeTest v e) ⊆ S i := by
  classical
  let E := holeTest v e
  let badE := ¬ forestPin K v g (gpin e) ∧ (atoms E).Nonempty ∧ atoms E ⊆ S i
  by_contra no
  have nb : ¬ badE := no
  apply bad
  have pick {a : GatePin n} (ea : a.1 = some (.inr e)) (inc : ∀ x, pinTrue v a x → hit (S i) x) :
      forestPin K v g a ∨ atoms (pinTrue v a) = ∅ := by
    by_cases hf : forestPin K v g (gpin e)
    · exact Or.inl (forest_source (w := gpin e) ea hf)
    have eq := hole_eq ea (fun h => hit_zero _ (inc _ h))
    have sub : atoms E ⊆ S i := fun a h => (hit_point _ _).mp (inc _ ((eq _).mpr (by simpa [atoms] using h)))
    have empty := Finset.not_nonempty_iff_eq_empty.mp (fun h => nb ⟨hf,h,sub⟩)
    exact Or.inr ((atoms_eq eq).trans empty)
  have sec (b : largeRows S) (bi : b.val = i) : forestPin K v g (pin b) ∧ (atoms (pinTrue v (pin b))).card ≤ 2 ∨
      forestPin K v g (gpin e) ∧ forestPin K v g (pin b) := by
    obtain ⟨f,l,r⟩ := second_disj_data hs pair src ok node spec early jm ps prof down cov b (ds b bi)
    have both {a : GatePin n} (allow : rawPin a ∨ a.1 = some (.inr e)) (inc : ∀ x, pinTrue v a x → hit (S i) x) :
        (forestPin K v g a ∧ ((atoms (pinTrue v a)).card ≤ 1 ∨ forestPin K v g (gpin e))) ∨
          atoms (pinTrue v a) = ∅ := by
      rcases allow with raw | ea
      · exact Or.inl ⟨forest_raw a raw,Or.inl (raw_small raw (fun h => hit_zero _ (inc _ h)))⟩
      · by_cases fe : forestPin K v g (gpin e)
        · exact Or.inl ⟨forest_source (w := gpin e) ea fe,Or.inr fe⟩
        · exact Or.inr ((pick ea inc).resolve_left (fun fa => fe (forest_source ea.symm fa)))
    have ll := both l (fun x h => bi ▸ down b x ((f x).mpr (Or.inl h)))
    have rr := both r (fun x h => bi ▸ down b x ((f x).mpr (Or.inr h)))
    have eq := atoms_or f
    have ct := prof_two (prof b)
    by_cases fe : forestPin K v g (gpin e)
    · have get {a : GatePin n} (al : rawPin a ∨ a.1 = some (.inr e)) : forestPin K v g a :=
        al.elim (forest_raw a) (fun ea => forest_source (w := gpin e) ea fe)
      exact Or.inr ⟨fe,forest_or (jm b) (ps b) (node _ (jm b)) (ds b bi) (prof b).1 (get l) (get r)⟩
    simp only [fe,or_false] at ll rr
    have count := Finset.card_union_le (atoms (pinTrue v (orLeft (g (j b))))) (atoms (pinTrue v (orRight (g (j b)))))
    rcases ll with ⟨fl,cl⟩ | el <;> rcases rr with ⟨fr,cr⟩ | er
    · exact Or.inl ⟨forest_or (jm b) (ps b) (node _ (jm b)) (ds b bi) (prof b).1 fl fr,by rw [eq]; omega⟩
    · rw [er,Finset.union_empty] at eq
      rw [eq] at ct
      omega
    · rw [el,Finset.empty_union] at eq
      rw [eq] at ct
      omega
    · rw [el,er,Finset.union_empty] at eq
      simp [eq] at ct
  obtain ⟨f,l,r⟩ := output_disj_data hs pair src valid ok node spec ps prof cov disj i
  have out {a : GatePin n} (al : rawPin a ∨ a.1 = some (.inr e) ∨ ∃ b : largeRows S, b.val = i ∧ a.1 = some (.inr (j b)))
      (inc : ∀ x, pinTrue v a x → hit (S i) x) :
      (forestPin K v g a ∧ ((atoms (pinTrue v a)).card < (S i).card ∨ forestPin K v g (gpin e))) ∨
        atoms (pinTrue v a) = ∅ := by
    have z := fun h => hit_zero _ (inc _ h)
    rcases al with raw | ea | ⟨b,bi,sb⟩
    · exact Or.inl ⟨forest_raw a raw,Or.inl (lt_of_le_of_lt (raw_small raw z) (hs i))⟩
    · by_cases fe : forestPin K v g (gpin e)
      · exact Or.inl ⟨forest_source (w := gpin e) ea fe,Or.inr fe⟩
      · exact Or.inr ((pick ea inc).resolve_left (fun fa => fe (forest_source ea.symm fa)))
    · have eq := sb.trans (ps b).symm
      have h := sec b bi
      have atom := atoms_eq (zero_match (same_source v eq) z (prof b).1)
      rcases h with ⟨fb,cb⟩ | ⟨fe,fb⟩
      · exact Or.inl ⟨forest_source eq fb,Or.inl (by rw [atom,← bi]; have := b.property; omega)⟩
      · exact Or.inl ⟨forest_source eq fb,Or.inr fe⟩
  have ll := out l (fun x h => (f x).mpr (Or.inl h))
  have rr := out r (fun x h => (f x).mpr (Or.inr h))
  have card := atoms_or f
  have row : atoms (hit (S i)) = S i := by ext a; simp [atoms,hit_point]
  rw [row] at card
  have recover {a : GatePin n} (al : rawPin a ∨ a.1 = some (.inr e) ∨ ∃ b : largeRows S, b.val = i ∧ a.1 = some (.inr (j b)))
      (fe : forestPin K v g (gpin e)) : forestPin K v g a := by
    rcases al with raw | ea | ⟨b,bi,sb⟩
    · exact forest_raw a raw
    · exact forest_source (w := gpin e) ea fe
    · exact forest_source (sb.trans (ps b).symm) ((sec b bi).elim And.left And.right)
  apply forest_or (valid i) (src i) (node _ (valid i)) (disj i) (fun h => hit_zero _ ((spec i _).mpr h))
  all_goals
    by_cases fe : forestPin K v g (gpin e)
    · first | exact recover l fe | exact recover r fe
    simp only [fe,or_false] at ll rr
    rcases ll with ⟨fl,cl⟩ | el <;> rcases rr with ⟨fr,cr⟩ | er
    all_goals
      first
      | assumption
      | solve | rw [el,Finset.empty_union] at card; rw [card] at cr; omega
      | solve | rw [er,Finset.union_empty] at card; rw [card] at cl; omega
      | solve | rw [el,er,Finset.union_empty] at card; have h := hs i; simp [card] at h
include hs pair src ok node spec early jm ps prof down cov in
theorem and_needs_spare (b : largeRows S) (ndis : disjunction (pin b) (g (j b)) ≠ true) :
    ∃ a w : GatePin n, Prior K (j b) a ∧ Prior K (j b) w ∧ a.1 = some (.inr e) ∧
    (∀ x, pinTrue v (pin b) x ↔ holeTest v e x ∧ pinTrue v w x) ∧
    andWitness (S b.val) (holeTest v e) ∧ forestPin K v g (gpin e) := by
  have hd := Bool.eq_false_iff.mpr ndis
  let t := g (j b)
  have f x : pinTrue v (pin b) x ↔ pinTrue v t.2.1 x ∧ pinTrue v t.2.2 x := by
    simpa only [hd,Bool.false_eq_true,ite_false,negBy,Bool.false_xor,Prod.eta] using oriented_gate (ps b) (node _ (jm b)) x
  have work {a w : GatePin n} (pa : Prior K (j b) a) (pw : Prior K (j b) w)
      (ff : ∀ x, pinTrue v (pin b) x ↔ pinTrue v a x ∧ pinTrue v w x) (z : ¬ pinTrue v a (fun _ => false)) :
      ∃ a w : GatePin n, Prior K (j b) a ∧ Prior K (j b) w ∧ a.1 = some (.inr e) ∧
      (∀ x, pinTrue v (pin b) x ↔ holeTest v e x ∧ pinTrue v w x) ∧
      andWitness (S b.val) (holeTest v e) ∧ forestPin K v g (gpin e) := by
    obtain ⟨u,c,ne,pu,pc⟩ := (prof b).2.1
    have witness : andWitness (S b.val) (zeroSign (pinTrue v a)) :=
      ⟨u,(prof b).2.2 _ pu,c,(prof b).2.2 _ pc,ne,by simpa [zeroSign,z] using ((ff _).mp pu).1,
        by simpa [zeroSign,z] using ((ff _).mp pc).1⟩
    have ae : a.1 = some (.inr e) := by
      by_contra na
      exact witness_not_few witness (prior_local hs pair src spec early ps prof b pa
        (fun k sk => (cov k (pa _ sk).1).resolve_right (fun h => na (h ▸ sk)))).1
    have eq := hole_eq ae z
    have we : andWitness (S b.val) (holeTest v e) :=
      ⟨u,(prof b).2.2 _ pu,c,(prof b).2.2 _ pc,ne,(eq _).mp ((ff _).mp pu).1,(eq _).mp ((ff _).mp pc).1⟩
    refine ⟨a,w,pa,pw,ae,fun x => by rw [ff,eq],we,?_⟩
    have pre k (hk : k ∈ K) (lt : k < e) := (cov k hk).resolve_right lt.ne
    have sh := pure_prefix hs pair src ok node spec early ps prof (fun b => Or.inl (down b)) pre
    have allP (q : GatePin n) (pq : Prior K e q) : literalShape (pinTrue v q) := by
      by_cases raw : rawPin q
      · exact (raw_cases raw).1
      unfold rawPin at raw
      push Not at raw
      obtain ⟨k,sk⟩ := raw
      exact sh k (pq _ sk).1 (pq _ sk).2 q sk
    obtain ⟨_,pure | ⟨q,pq,inc⟩⟩ := hole_shape ok node (pa _ ae).1 allP
    · have cl k (hk : k ∈ K) (lt : k < e) (a : GatePin n) (sa : a.1 = some (.inr k)) : forestPin K v g a := by
        induction k using Nat.strong_induction_on generalizing a with
        | ind k ih =>
          have prior (r : GatePin n) (pr : Prior K k r) : forestPin K v g r := by
            by_cases raw : rawPin r
            · exact forest_raw r raw
            unfold rawPin at raw
            push Not at raw
            obtain ⟨l,sl⟩ := raw
            exact ih l (pr _ sl).2 (pr _ sl).1 ((pr _ sl).2.trans lt) r sl
          exact forest_step hk sa (sh k hk lt a sa) (prior _ (ok _ hk).1) (prior _ (ok _ hk).2)
      have parent (q : GatePin n) (pq : Prior K e q) : forestPin K v g q := by
        by_cases raw : rawPin q
        · exact forest_raw q raw
        unfold rawPin at raw
        push Not at raw
        obtain ⟨k,sk⟩ := raw
        exact cl k (pq _ sk).1 (pq _ sk).2 q sk
      exact forest_step (pa _ ae).1 rfl (transfer_literal (zero_rel _) pure)
        (parent _ (ok _ (pa _ ae).1).1) (parent _ (ok _ (pa _ ae).1).2)
    · apply False.elim
      apply witness_not_few we
      have fewq := (prior_local hs pair src spec early ps prof b (earlier_prior pq (pa _ ae).2)
        (fun k sk => pre k (pq _ sk).1 (pq _ sk).2)).1
      exact fun i hi j hj pi pj => fewq i hi j hj (inc _ pi) (inc _ pj)
  by_cases z : pinTrue v t.2.1 (fun _ => false)
  · exact work (ok _ (jm b)).2 (ok _ (jm b)).1 (fun x => (f x).trans and_comm)
      (fun h => (prof b).1 ((f _).mpr ⟨z,h⟩))
  · exact work (ok _ (jm b)).1 (ok _ (jm b)).2 f z
variable (op : ∀ b, operand (g (idx b.val)) (pin b)) (clean : irredundant K v)
include hs pair src valid ok node spec early jm ps prof down cov disj op clean in
theorem first_and_local (b : largeRows S) (ndis : disjunction (pin b) (g (j b)) ≠ true)
    (first : ∀ c, j c < j b → disjunction (pin c) (g (j c)) = true) :
    atoms (holeTest v e) ⊆ S b.val := by
  obtain ⟨a,w,pa,pw,ae,ff,we,ce⟩ := and_needs_spare hs pair src ok node spec early jm ps prof down cov b ndis
  have earlier {q : GatePin n} (pq : Prior K (j b) q) : literalShape (pinTrue v q) := by
    by_cases raw : rawPin q
    · exact (raw_cases raw).1
    unfold rawPin at raw
    push Not at raw
    obtain ⟨k,sk⟩ := raw
    rcases cov k (pq _ sk).1 with (⟨i,rfl⟩ | ⟨c,rfl⟩) | rfl
    · exact ⟨_,rel_trans (same_source v (sk.trans (src i).symm)) (Or.inl fun x => (spec i x).symm)⟩
    · obtain ⟨f,l,r⟩ := second_disj_data hs pair src ok node spec early jm ps prof down cov c (first c (pq _ sk).2)
      have pure {a : GatePin n} (h : rawPin a ∨ a.1 = some (.inr e)) : literalShape (pinTrue v a) :=
        h.elim (fun raw => (raw_cases raw).1) (fun ea => forest_shape (forest_source (w := gpin e) ea ce))
      exact transfer_literal (same_source v (sk.trans (ps c).symm)) (or_literal f (prof c).1 (pure l) (pure r))
    · exact forest_shape (forest_source (w := gpin _) sk ce)
  intro d hd
  by_contra nd
  have ed : holeTest v e (point d) := by simpa [atoms] using hd
  have nw : ¬ pinTrue v w (point d) := fun h => nd ((hit_point _ _).mp (down b _ ((ff _).mpr ⟨ed,h⟩)))
  obtain ⟨T,pos | neg⟩ := earlier pw
  · obtain ⟨u,c,ne,pu,pc⟩ := (prof b).2.1
    have eq x : zeroSign (pinTrue v w) x ↔ pinTrue v w x := by simp [zeroSign,pos,hit_zero]
    have sw : w.1 = some (.inr e) := by
      by_contra no
      have small := (prior_local hs pair src spec early ps prof b pw
        (fun k sk => (cov k (pw _ sk).1).resolve_right (fun h => no (h ▸ sk)))).1
      exact ne (small _ ((prof b).2.2 _ pu) _ ((prof b).2.2 _ pc)
        ((eq _).mpr ((ff _).mp pu).2) ((eq _).mpr ((ff _).mp pc).2))
    exact nw ((hole_eq sw (fun h => hit_zero _ ((pos _).mp h)) _).mpr ed)
  · have td : d ∈ T := (hit_point _ _).mp (by by_contra nh; exact nw ((neg _).mpr nh))
    obtain ⟨f,l,r⟩ := output_disj_data hs pair src valid ok node spec ps prof cov disj b.val
    have helper {u z : GatePin n} (same : u.1 = (pin b).1)
        (form : ∀ x, hit (S b.val) x ↔ pinTrue v u x ∨ pinTrue v z x)
        (al : rawPin z ∨ z.1 = some (.inr e) ∨ ∃ c : largeRows S, c.val = b.val ∧ z.1 = some (.inr (j c))) : False := by
      have zi := fun x (h : pinTrue v z x) => (form x).mpr (Or.inr h)
      have zz : ¬ pinTrue v z (fun _ => false) := fun h => hit_zero _ (zi _ h)
      have eu := zero_match (same_source v same) (fun h => hit_zero _ ((form _).mpr (Or.inl h))) (prof b).1
      have raw : rawPin z := by
        rcases al with raw | se | ⟨c,hc,sc⟩
        · exact raw
        · exact (nd ((hit_point _ _).mp (zi _ ((hole_eq se zz _).mpr ed)))).elim
        · have sc' : z.1 = (pin b).1 := by rw [sc,ps,show c = b from Subtype.ext hc]
          have ez := zero_match (same_source v sc') zz (prof b).1
          exfalso
          exact no_copy clean (valid _) (src b.val) (r := pin b)
            (fun k sk => (show k = j b by simpa [ps] using sk.symm) ▸ ⟨jm b,early b⟩)
            (Or.inl fun x => (spec _ x).symm.trans (by simpa only [eu,ez,or_self] using form x))
      have sz := raw_small raw zz
      obtain ⟨c,hc,cc,hcc,ne⟩ := Finset.one_lt_card.mp (hs b.val)
      have needs (c) (hc : c ∈ S b.val) : pinTrue v z (point c) := by
        let y := setBit d true (point c)
        have hy : hit (S b.val) y := hit_more ((hit_point _ _).mpr hc) d
        have ww : ¬ pinTrue v w y := fun h => (neg _).mp h (bit_hit td _)
        have zy := ((form y).mp hy).resolve_left (fun h => ww ((ff _).mp ((eu _).mp h)).2)
        obtain ⟨R,_,rr⟩ := raw_shape v z raw
        have ez := positive rr zz
        have nz : d ∉ R := fun h => nd ((hit_point _ _).mp (zi _ ((ez _).mpr ((hit_point _ _).mpr h))))
        exact (ez _).mpr ((same_off nz (point c)).mp ((ez _).mp zy))
      exact ne (Finset.card_le_one.mp sz c (by simpa [atoms] using needs c hc) cc (by simpa [atoms] using needs cc hcc))
    rcases op b with sl | sr
    · exact helper (u := orLeft _) sl.symm f r
    · exact helper (u := orRight _) sr.symm (fun x => (f x).trans or_comm) l

end

theorem one_spare_forest {n m} {S : Fin m → Finset (Fin n)} (F : Finset (Fin m))
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (apart : ∀ i ∈ F, ∀ j ∈ F, ∀ a ∈ S i, a ∈ S j → i = j) : forestExcept S F := by
  classical
  intro K v g o clean ok ends node spec size
  let I := {i : Fin m // 2 ≤ (S i).card}
  let R (i : I) := S i.val
  let O (i : I) := o i.val
  have hs (i : I) : 2 ≤ (R i).card := i.property
  have pr (i j : I) (ne : i ≠ j) := pair i.val j.val (fun h => ne (Subtype.ext h))
  have sp (i : I) : ∀ x, hit (R i) x ↔ pinTrue v (O i) x := spec i.val
  choose idx src using fun i => gate_source (sp i) (sturdy_hit (hs i))
  have val i := ends i.val (idx i) (src i)
  have sz : K.card = Fintype.card I + Fintype.card (largeRows R) + 1 := by rw [size,tier,tier_count]
  have dis := one_spare_disj hs pr src val ok node sp clean sz.le
  have select (b : largeRows R) := select_second (src b.val) (node _ (val b.val)) (sp b.val) b.property
    (fun h => False.elim (by have d := dis b.val; change disjunction _ _ = true at d; simp [d] at h))
  choose pin op prof kind using select
  choose j ps using fun b => prof_source (prof b)
  have prior (b : largeRows R) : Prior K (idx b.val) (pin b) := by
    rcases op b with l | r
    · exact fun k sk => (ok _ (val b.val)).1 _ (l.symm.trans sk)
    · exact fun k sk => (ok _ (val b.val)).2 _ (r.symm.trans sk)
  have down (b : largeRows R) x (h : pinTrue v (pin b) x) : hit (R b.val) x := by
    have hd := dis b.val
    unfold orientedOr at hd
    have f x := (sp b.val x).trans (oriented_gate (src _) (node _ (val _)) x)
    simp only [hd,ite_true] at f
    rcases op b with l | r
    · exact (f x).mpr (Or.inl ((zero_match (same_source v (q := negBy true _) l) (prof b).1
        (fun h => hit_zero _ ((f _).mpr (Or.inl h))) x).mp h))
    · exact (f x).mpr (Or.inr ((zero_match (same_source v (q := negBy true _) r) (prof b).1
        (fun h => hit_zero _ ((f _).mpr (Or.inr h))) x).mp h))
  have jm b := (prior b _ (ps b)).1
  have early b := (prior b _ (ps b)).2
  have count := counted_profiles hs pr src val sp ps jm early prof
  obtain ⟨e,cov⟩ := one_hole (K := K) (C := chargedAt idx j) (by omega)
  let D (b : largeRows R) := disjunction (pin b) (g (j b)) = true
  have badOr := bad_or_row hs pr src val ok node sp early jm ps prof down cov dis
  have badAnd := and_needs_spare hs pr src ok node sp early jm ps prof down cov
  have active {i} (bad : ¬ forestPin K v g (o i)) : 2 ≤ (S i).card := by
    by_contra! h
    exact bad (forest_raw _ (small_row_raw clean (ends i) (spec i) (by omega)))
  apply Finset.card_le_one.mpr
  intro u hu w hw
  obtain ⟨mu,bu⟩ := Finset.mem_filter.mp hu
  obtain ⟨mw,bw⟩ := Finset.mem_filter.mp hw
  let U : I := ⟨u,active bu⟩
  let W : I := ⟨w,active bw⟩
  by_cases ex : ∃ k, ∃ b : largeRows R, j b = k ∧ ¬ D b
  · obtain ⟨b,jb,db⟩ := Nat.find_spec ex
    have loc := first_and_local hs pr src val ok node sp early jm ps prof down cov dis op clean b db (by
      intro c lt
      by_contra dc
      exact Nat.find_min ex (jb ▸ lt) ⟨c,rfl,dc⟩)
    obtain ⟨_,_,_,_,_,_,_,ce⟩ := badAnd b db
    have own (i : I) (bad : ¬ forestPin K v g (O i)) : i = b.val := by
      by_contra diff
      apply (badOr i ?_ bad).1 ce
      intro c ci
      by_contra dc
      obtain ⟨_,_,_,_,_,_,⟨a,ha,t,ht,ne,aa,at'⟩,_⟩ := badAnd c dc
      have cap := pr i b.val diff
      exact ne (Finset.card_le_one.mp cap a (Finset.mem_inter.mpr ⟨ci ▸ ha,loc (by simpa [atoms] using aa)⟩)
        t (Finset.mem_inter.mpr ⟨ci ▸ ht,loc (by simpa [atoms] using at')⟩))
    exact congrArg Subtype.val ((own U bu).trans (own W bw).symm)
  · have allD (c : largeRows R) : D c := by by_contra dc; exact ex ⟨_,c,rfl,dc⟩
    obtain ⟨_,⟨a,ha⟩,su⟩ := badOr U (fun c _ => allD c) bu
    exact apart u mu w mw a (su ha) ((badOr W (fun c _ => allD c) bw).2.2 ha)

end PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpfour_aux


namespace PEqualNP.Outside.L_meta_139294_aux

theorem L_meta_tmpfour : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)) (p : Fin n), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ w : Fin m, min 2 (((S w).erase p).card - 1)) + min 4 (Finset.univ.filter (fun i : Fin m => p ∈ S i ∧ 2 ≤ (S i).card)).card + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length := by
  intro n m S p pair gates out fan spec
  apply PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpfour_aux.circuit_four_of_two_loss S p pair _ gates out fan spec
  apply PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpfour_aux.forest_two_loss pair
  exact PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpfour_aux.one_spare_forest _
    (PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpadjoin_aux.erased_pair pair p)
    (fun _ hi _ hj _ ai aj => PEqualNP.Outside.L_meta_139294_aux.L_meta_tmppoint_aux.residue_owner pair hi hj ai aj)

end PEqualNP.Outside.L_meta_139294_aux

theorem PEqualNP.Outside.L_meta_139294 : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)) (p : Fin n),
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
    (∑ i : Fin m, min 2 (((S i).erase p).card - 1)) +
      min 4 ((Finset.univ : Finset (Fin m)).filter
        (fun i => p ∈ S i ∧ 2 ≤ (S i).card)).card +
      PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ gs.length := by
  intro n m S p linear gs out fan works
  exact PEqualNP.Outside.L_meta_139294_aux.L_meta_tmpfour n m S p linear gs out fan works
