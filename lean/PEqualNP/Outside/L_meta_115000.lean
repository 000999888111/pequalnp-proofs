import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115000

abbrev Signal := (Fin 7 → Bool) → Bool
abbrev Pool := Signal → Prop
def neg (v : Signal) : Signal := fun x => !(v x)
def gate (b : Bool) (u v : Signal) : Signal :=
  fun x => if b then u x && v x else u x || v x
inductive Lit (A : Pool) : Signal → Prop where
  | var {v} : A v → Lit A v
  | const (b : Bool) : Lit A (fun _ => b)
  | inv {v} : Lit A v → Lit A (neg v)
def add (A : Pool) (v : Signal) : Pool := fun w => A w ∨ w = v
inductive Runs (f : Signal) : Pool → Nat → Prop where
  | hit {A k} : Lit A f → Runs f A k
  | step {A k u v} (b : Bool) : Lit A u → Lit A v →
      Runs f (add A (gate b u v)) k → Runs f A (k+1)
abbrev Run (A : Pool) (f : Signal) := Runs f A

abbrev Pin := (Fin 7 → Bool) → (Fin 7 → Bool)
def Maps (p : Pin) (A D : Pool) := ∀ v, A v → Lit D (v ∘ p)
theorem mapLit {p A D} (h : Maps p A D) {v} (l : Lit A v) : Lit D (v ∘ p) := by
  induction l with
  | var a => exact h _ a
  | const b => exact .const b
  | inv _ ih => exact .inv ih
theorem liftLit {D w v} (l : Lit D v) : Lit (add D w) v := by
  induction l with
  | var a => exact .var (.inl a)
  | const b => exact .const b
  | inv _ ih => exact .inv ih
theorem extendMap {p A D w} (h : Maps p A D) :
    Maps p (add A w) (add D (w ∘ p)) := by
  rintro _ (a|rfl)
  · exact liftLit (h _ a)
  · exact .var (.inr rfl)
theorem simRun {A f k} (r : Run A f k) {p D} (m : Maps p A D) : Run D (f ∘ p) k := by
  induction r generalizing D with
  | hit h => exact .hit (mapLit m h)
  | step b u v _ ih => exact .step b (mapLit m u) (mapLit m v) (ih (extendMap m))

def Flat (v : Signal) := ∃ b, v = fun _ => b
def Bad (x y : Fin 7 → Bool) (v : Signal) := v x ≠ v y
theorem litProp {A : Pool} {P : Signal → Prop} (var : ∀ v, A v → P v)
    (con : ∀ b, P (fun _ => b)) (inv : ∀ v, P v → P (neg v)) {v} (l : Lit A v) : P v := by
  induction l with
  | var a => exact var _ a
  | const b => exact con b
  | inv _ ih => exact inv _ ih

theorem gateBad {x y u v b} (h : Bad x y (gate b u v)) : Bad x y u ∨ Bad x y v := by
  unfold Bad gate at *
  by_contra! hh
  exact h (by rw [hh.1, hh.2])

theorem flatGate {p D u v b} (hu : Lit D (u ∘ p)) (hv : Lit D (v ∘ p))
    (h : Flat (u ∘ p) ∨ Flat (v ∘ p)) : Lit D (gate b u v ∘ p) := by
  rcases h with ⟨c,h⟩|⟨c,h⟩ <;> cases b <;> cases c
  all_goals change Lit D (gate _ (u ∘ p) (v ∘ p))
  all_goals rw [h]; unfold gate; simp only [Bool.false_eq_true,ite_false,ite_true,Bool.false_or,
    Bool.or_false,Bool.true_or,Bool.or_true,Bool.true_and,Bool.and_true,Bool.false_and,Bool.and_false]
  all_goals first | exact hu | exact hv | exact .const _

def Flats (x y : Fin 7 → Bool) (p : Pin) (A : Pool) :=
  ∀ v, A v → Bad x y v → Flat (v ∘ p)
theorem flatLit {x y p A} (h : Flats x y p A) {v} (l : Lit A v) :
    Bad x y v → Flat (v ∘ p) := by
  apply litProp h (fun _ hb => (hb rfl).elim) _ l
  intro w ih hb
  obtain ⟨c,hc⟩ := ih (fun e => hb (congrArg not e))
  exact ⟨!c, congrArg neg hc⟩

theorem dropOne {A f k} (r : Run A f k) {x y p D} (hf : Bad x y f)
    (nc : ¬ Flat (f ∘ p)) (m : Maps p A D) (fl : Flats x y p A) :
    ∃ t, t+1 ≤ k ∧ Run D (f ∘ p) t := by
  induction r generalizing D with
  | hit h => exact (nc (flatLit fl h hf)).elim
  | @step A k u v b hu hv tail ih =>
    by_cases h : Bad x y u ∨ Bad x y v
    · have l := flatGate (b := b) (mapLit m hu) (mapLit m hv)
          (h.imp (flatLit fl hu) (flatLit fl hv))
      refine ⟨k,le_rfl,simRun tail ?_⟩
      rintro _ (a|rfl)
      · exact m _ a
      · exact l
    · obtain ⟨t,ht,hr⟩ := ih (extendMap m) (by
        rintro _ (a|rfl) hb
        · exact fl _ a hb
        · exact (h (gateBad hb)).elim)
      exact ⟨t+1,by omega,.step b (mapLit m hu) (mapLit m hv) hr⟩

def PairFlat (x y : Fin 7 → Bool) (p : Bool → Pin) (v : Signal) :=
  Bad x y v → ∃ c : Bool, ∀ b, v ∘ p b = fun _ => xor b c
theorem pairLit {x y p A} (h : ∀ v, A v → PairFlat x y p v) {v} (l : Lit A v) :
    PairFlat x y p v := by
  apply litProp h (fun _ hb => (hb rfl).elim) _ l
  intro w ih hb
  obtain ⟨c,hc⟩ := ih (fun e => hb (congrArg not e))
  refine ⟨!c, fun b => ?_⟩
  have eq := congrArg neg (hc b)
  cases b <;> cases c <;> exact eq

theorem dropTwo {A f k} (r : Run A f k) {x y} {p : Bool → Pin} {D : Bool → Pool}
    (hf : Bad x y f) (nc : ∀ b, ¬ Flat (f ∘ p b)) (m : ∀ b, Maps (p b) A (D b))
    (fl : ∀ v, A v → PairFlat x y p v) :
    ∃ b t, t+2 ≤ k ∧ Run (D b) (f ∘ p b) t := by
  induction r generalizing D with
  | hit h =>
    obtain ⟨c,hc⟩ := pairLit fl h hf
    exact (nc false ⟨_,hc false⟩).elim
  | @step A k u v op hu hv tail ih =>
    by_cases h : Bad x y u ∨ Bad x y v
    · have absb : ∃ b, Flat (gate op u v ∘ p b) := by
        rcases h with h|h
        · obtain ⟨c,hc⟩ := pairLit fl hu h
          refine ⟨xor (!op) c, !op, ?_⟩
          change gate op (u ∘ _) (v ∘ _) = _
          rw [hc]; funext z; cases op <;> cases c <;> simp [gate]
        · obtain ⟨c,hc⟩ := pairLit fl hv h
          refine ⟨xor (!op) c, !op, ?_⟩
          change gate op (u ∘ _) (v ∘ _) = _
          rw [hc]; funext z; cases op <;> cases c <;> simp [gate]
      obtain ⟨b,c,hc⟩ := absb
      obtain ⟨t,ht,hr⟩ := dropOne tail hf (nc b) (D := D b) (by
        rintro _ (a|rfl)
        · exact m b _ a
        · rw [hc]; exact .const _) (by
        rintro _ (a|rfl) hb
        · obtain ⟨z,hz⟩ := fl _ a hb
          exact ⟨_,hz b⟩
        · exact ⟨_,hc⟩)
      exact ⟨b,t,by omega,hr⟩
    · obtain ⟨b,t,ht,hr⟩ := ih (fun b => extendMap (m b)) (by
        rintro _ (a|rfl) hb
        · exact fl _ a hb
        · exact (h (gateBad hb)).elim)
      exact ⟨b,t+1,by omega,.step op (mapLit (m b) hu) (mapLit (m b) hv) hr⟩

def Inputs : Pool := fun v => ∃ j, v = fun x => x j
def pin (i : Fin 7) (b : Bool) : Pin := fun x j => if j = i then b else x j
def row (w : Nat) (i : Fin 7) := w.testBit i.val
theorem pinMaps (i : Fin 7) (b : Bool) : Maps (pin i b) Inputs Inputs := by
  rintro _ ⟨j,rfl⟩
  by_cases e : j = i
  · subst j; simpa [Function.comp_def,pin] using (Lit.const (A := Inputs) b)
  · simpa [Function.comp_def,pin,e] using (Lit.var (A := Inputs) (v := fun x => x j) ⟨j,rfl⟩)
theorem pinPair (i : Fin 7) (w : Nat) : ∀ v, Inputs v →
    PairFlat (pin i false (row w)) (pin i true (row w)) (pin i) v := by
  rintro _ ⟨j,rfl⟩ h
  by_cases e : j = i
  · subst j; exact ⟨false,fun b => by funext x; simp [pin]⟩
  · exact (h (by simp [pin,e])).elim

def Lower (f : Signal) (n : Nat) := ∀ k, Run Inputs f k → n ≤ k
def Split (f : Signal) (i : Fin 7) (w : Nat) :=
  f (pin i false (row w)) ≠ f (pin i true (row w))
def Varies (f : Signal) := f (fun _ => false) ≠ f (fun _ => true)
theorem notFlat {f} (h : Varies f) : ¬ Flat f := by
  rintro ⟨_,rfl⟩; exact h rfl

theorem one {f n} (i : Fin 7) (b : Bool) (w : Nat) (h : Split f i w)
    (nc : Varies (f ∘ pin i b)) (low : Lower (f ∘ pin i b) n) : Lower f (n+1) := by
  intro k r
  obtain ⟨t,ht,hr⟩ := dropOne r h (notFlat nc) (pinMaps i b) (by
    intro v hv hb
    obtain ⟨c,hc⟩ := pinPair i w v hv hb
    exact ⟨_,hc b⟩)
  have := low t hr
  omega
theorem two {f n} (i : Fin 7) (w : Nat) (h : Split f i w)
    (nc : ∀ b, Varies (f ∘ pin i b)) (l : Lower (f ∘ pin i false) n)
    (r : Lower (f ∘ pin i true) n) : Lower f (n+2) := by
  intro k hr
  obtain ⟨b,t,ht,hd⟩ := dropTwo hr h (fun b => notFlat (nc b)) (pinMaps i) (pinPair i w)
  cases b
  · have := l t hd; omega
  · have := r t hd; omega

inductive Cert where
  | leaf
  | single (i : Fin 7) (b : Bool) (w : Nat) (child : Cert)
  | fork (i : Fin 7) (w : Nat) (left right : Cert)

def enabled (f : Signal) (i : Fin 7) (b : Bool) (w : Nat) : Bool :=
  (f (pin i false (row w)) != f (pin i true (row w))) &&
    (f (pin i b (fun _ => false)) != f (pin i b (fun _ => true)))
theorem enabled_spec {f i b w} (h : enabled f i b w) : Split f i w ∧ Varies (f ∘ pin i b) := by
  simpa [enabled,Split,Varies] using h

def score : Cert → Signal → Nat
  | .leaf, _ => 0
  | .single i b w c, f =>
      if enabled f i b w then score c (f ∘ pin i b) + 1 else 0
  | .fork i w l r, f =>
      if enabled f i false w && enabled f i true w then
        min (score l (f ∘ pin i false)) (score r (f ∘ pin i true)) + 2 else 0
theorem scoreLower (c : Cert) (f : Signal) : Lower f (score c f) := by
  induction c generalizing f with
  | leaf => exact fun _ _ => Nat.zero_le _
  | single i b w c ih =>
    simp only [score]; split
    · rename_i h
      exact one i b w (enabled_spec h).1 (enabled_spec h).2 (ih _)
    · exact fun _ _ => Nat.zero_le _
  | fork i w l r il ir =>
    simp only [score]; split
    · rename_i h
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      apply two i w (enabled_spec hl).1 (fun b => by
        cases b
        · exact (enabled_spec hl).2
        · exact (enabled_spec hr).2)
      · exact fun k hk => (min_le_left _ _).trans (il _ k hk)
      · exact fun k hk => (min_le_right _ _).trans (ir _ k hk)
    · exact fun _ _ => Nat.zero_le _

def cert : Cert :=
  let last := Cert.single 2 false 0 .leaf
  let common := Cert.fork 0 2 (.single 1 true 4 .leaf) (.single 1 false 0 .leaf)
  .fork 6 19
    (.single 4 true 5 (.fork 5 3
      (.fork 1 4 (.single 0 true 4 last) (.single 0 true 8 last))
      (.single 3 false 1 common)))
    (.single 3 false 17 (.fork 5 3
      (.single 0 true 18 (.fork 1 4 (.single 2 true 16 .leaf) last))
      (.single 4 true 5 common)))

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : Signal := fun x => Nat.testBit 312248725887031024954468600141943193792 (tableIndex x)
theorem floorNine : Lower target 9 := by
  have h : score cert target = 9 := by decide +kernel
  rw [← h]; exact scoreLower _ _

def witness : Circuit := ⟨[⟨.and,[1,6]⟩, ⟨.or,[2,7]⟩, ⟨.or,[3,8]⟩, ⟨.and,[4,9]⟩,
  ⟨.or,[1,3]⟩, ⟨.and,[5,11]⟩, ⟨.or,[10,12]⟩, ⟨.and,[0,13]⟩,
  ⟨.and,[1,2]⟩, ⟨.or,[14,15]⟩],16⟩
theorem witnessMono : Monotone2 witness := by simp [Monotone2,witness]
set_option maxRecDepth 16000 in
theorem witnessEval : ∀ x, witness.eval (List.ofFn x) = target x := by decide +kernel

def cost (g : Gate) := match g.op, g.inputs with
  | .and, [_,_] | .or, [_,_] => 1
  | _, _ => 0
def count : List Gate → Nat
  | [] => 0
  | g::gs => count gs + cost g
def Legal (g : Gate) := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2
def readWire (w : List Signal) (i : Nat) : Signal := w.getD i (fun _ => false)
theorem readLit {A : Pool} {w : List Signal} (h : ∀ v ∈ w, Lit A v) (i : Nat) :
    Lit A (readWire w i) := by
  by_cases e : i < w.length
  · simpa [readWire,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e] using
      h w[i] (List.getElem_mem e)
  · rw [readWire,List.getD_eq_default _ _ (by omega)]; exact .const false

def action (w : List Signal) (g : Gate) : Signal := fun x =>
  g.op.eval (g.inputs.map fun i => readWire w i x)
def nextW (w : List Signal) (g : Gate) := w ++ [action w g]
def words (x : Fin 7 → Bool) (w : List Signal) := w.map (fun v => v x)
theorem readWords (w : List Signal) (i : Nat) (x) :
    (words x w).getD i false = readWire w i x := by
  simp only [words,readWire,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[i]? <;> rfl
def stepB (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
theorem foldWords (gs : List Gate) (w : List Signal) (x) :
    gs.foldl stepB (words x w) = words x (gs.foldl nextW w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    simp [stepB,nextW,words,action,←readWords]

theorem advance {A : Pool} (w : List Signal) (hw : ∀ v ∈ w, Lit A v)
    (g : Gate) (leg : Legal g) {f k}
    (cont : ∀ D : Pool, (∀ v ∈ nextW w g, Lit D v) → Run D f k) : Run A f (k + cost g) := by
  have push {D : Pool} (old : ∀ v ∈ w, Lit D v) (new : Lit D (action w g)) : Run D f k := by
    apply cont; intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact old _ hv
    · simpa only [List.mem_singleton.mp hv] using new
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,hl⟩ := leg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hl
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at hl
  all_goals rcases hop with rfl|rfl|rfl
  · exact push hw (.const true)
  · exact push hw (.const false)
  · exact push hw (.const true)
  · exact push hw (by unfold action; simpa [GateOp.eval] using (readLit hw i))
  · exact push hw (by unfold action; simpa [GateOp.eval] using (readLit hw i))
  · exact push hw (.inv (readLit hw i))
  · apply Runs.step true (readLit hw i) (readLit hw j)
    exact push (fun v h => liftLit (hw v h)) (by
      apply Lit.var; right; funext x; simp [action,gate,GateOp.eval])
  · apply Runs.step false (readLit hw i) (readLit hw j)
    exact push (fun v h => liftLit (hw v h)) (by
      apply Lit.var; right; funext x; simp [action,gate,GateOp.eval])
  · exact push hw (.inv (readLit hw i))

theorem compile (gs : List Gate) (hg : ∀ g ∈ gs, Legal g) (w : List Signal)
    {A : Pool} (hw : ∀ v ∈ w, Lit A v) (out : Nat) :
    Run A (readWire (gs.foldl nextW w) out) (count gs) := by
  induction gs generalizing w A with
  | nil => exact .hit (readLit hw out)
  | cons g gs ih =>
    apply advance w hw g (hg _ List.mem_cons_self)
    intro D hd
    exact ih (fun u hu => hg u (List.mem_cons_of_mem _ hu)) _ hd

theorem compileCircuit (C : Circuit) (ok : FanInTwo C) (he : ∀ x, C.eval (List.ofFn x) = target x) :
    Run Inputs target (count C.gates) := by
  let w : List Signal := List.ofFn (fun i : Fin 7 => fun x => x i)
  have hw : ∀ v ∈ w, Lit Inputs v := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact .var ⟨i,rfl⟩
  have hl : ∀ g ∈ C.gates, Legal g := by
    intro g hg
    simpa [Legal] using ok g hg
  have eq : readWire (C.gates.foldl nextW w) C.output = target := by
    funext x
    rw [← readWords, ← foldWords, ← he]
    have h : words x w = List.ofFn x := by simp [words,w]
    rw [h]; rfl
  rw [← eq]; exact compile _ hl _ hw _

theorem cost_le (g : Gate) : cost g ≤ 1 := by unfold cost; split <;> decide
theorem count_le (gs : List Gate) : count gs ≤ gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => have := cost_le g; simp only [count,List.length_cons]; omega
theorem fullMono {gs : List Gate} (h : count gs = gs.length) :
    ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs with
  | nil => simp
  | cons a gs ih =>
    have hl := count_le gs
    have hc := cost_le a
    simp only [count,List.length_cons] at h
    have eq : cost a = 1 := by omega
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · unfold cost at eq
      split at eq <;> simp_all
    · exact ih (by omega) _ hg

end PEqualNP.Outside.L_meta_115000

open PEqualNP.Outside.L_meta_115000 in
theorem PEqualNP.Outside.L_meta_115000 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248725887031024954468600141943193792 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248725887031024954468600141943193792 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) := by
  rintro s ⟨C,ok,hs,he⟩
  by_cases large : 10 ≤ s
  · exact ⟨witness,witnessMono,large,witnessEval⟩
  · have lower := floorNine _ (compileCircuit C ok he)
    have upper := count_le C.gates
    change C.gates.length ≤ s at hs
    exact ⟨C,fullMono (by omega),hs,he⟩
