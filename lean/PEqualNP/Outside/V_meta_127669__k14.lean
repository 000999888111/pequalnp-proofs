import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127669__k14

namespace Core

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def isStrictAsc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictAsc (b :: rest)
theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem not_isEmpty_ne_nil {l : List Nat} (h : (!l.isEmpty) = true) : l ≠ [] := by
  cases l <;> simp at h ⊢
private theorem isStrictAsc_lt_all {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) :
    ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    simp only [isStrictAsc, Bool.and_eq_true] at h
    have hab : a < b := blt_lt h.1
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact hab
    | inr mem => exact Nat.lt_trans hab (ih h.2 x mem)
theorem isStrictAsc_nodup {l : List Nat} (h : isStrictAsc l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    | cons b tail =>
      have hlt := isStrictAsc_lt_all h
      simp only [isStrictAsc, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun mem => Nat.lt_irrefl a (hlt a mem), ih h.2⟩
theorem isStrictAsc_tail {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) : isStrictAsc l = true := by
  cases l with
  | nil => rfl
  | cons b rest => simp only [isStrictAsc, Bool.and_eq_true] at h; exact h.2
theorem isStrictAsc_cons_of_lt_all {a : Nat} {l : List Nat}
    (hlt : ∀ x ∈ l, a < x) (hl : isStrictAsc l = true) : isStrictAsc (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b rest =>
    have hab : a < b := hlt b (List.mem_cons_self ..)
    have hblt : Nat.blt a b = true := Nat.ble_eq_true_of_le hab
    simp [isStrictAsc, hblt, hl]
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, m => match Nat.beq m 0 with | true => [] | false => match Nat.beq (Nat.land m 1) 1 with | true => w :: maskWords ws (Nat.shiftRight m 1) | false => maskWords ws (Nat.shiftRight m 1)
theorem maskWords_sub {ws : List Nat} {m : Nat} : ∀ x ∈ maskWords ws m, x ∈ ws := by
  induction ws generalizing m with
  | nil => intro x hx; cases hx
  | cons w ws ih =>
    intro x hx
    simp only [maskWords] at hx
    split at hx
    · cases hx
    · split at hx
      · cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self ..
        | inr h => exact List.mem_cons_of_mem w (ih x h)
      · exact List.mem_cons_of_mem w (ih x hx)
theorem maskWords_strictAsc {ws : List Nat} {m : Nat} (h : isStrictAsc ws = true) :
    isStrictAsc (maskWords ws m) = true := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [maskWords]
    split
    · rfl
    · split
      · apply isStrictAsc_cons_of_lt_all
        · intro x hx; exact isStrictAsc_lt_all h x (maskWords_sub x hx)
        · exact ih (isStrictAsc_tail h)
      · exact ih (isStrictAsc_tail h)
def full : Nat := 18446744073709551615
def target : Nat := 12157898859776573371
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
def insertWordF (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => match Nat.ble w h with | true => w :: h :: t | false => h :: insertWordF w t
theorem insertWordF_eq (w : Nat) (l : List Nat) : insertWordF w l = insertWord w l := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [insertWordF, insertWord]
    cases hb : Nat.ble w h with
    | true =>
      have hle : w ≤ h := Nat.le_of_ble_eq_true hb
      simp [hle]
    | false =>
      have hnle : ¬(w ≤ h) := fun hle => by have := Nat.ble_eq_true_of_le hle; simp [hb] at this
      simp [hnle, ih]
def childFilter (a b : Nat) (ka kb : Bool) : List Nat → List Nat
  | [] => []
  | v :: vs =>
    match (ka || !Nat.beq v a) && (kb || !Nat.beq v b) with
    | true => v :: childFilter a b ka kb vs
    | false => childFilter a b ka kb vs
theorem childFilter_eq (a b : Nat) (ka kb : Bool) (l : List Nat) :
    childFilter a b ka kb l = l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have h1 : (ka || !Nat.beq v a) = ((v != a) || ka) := by
      have : (v != a) = !Nat.beq v a := rfl
      rw [this, Bool.or_comm]
    have h2 : (kb || !Nat.beq v b) = ((v != b) || kb) := by
      have : (v != b) = !Nat.beq v b := rfl
      rw [this, Bool.or_comm]
    simp only [childFilter, List.filter_cons, h1, h2]
    cases ((v != a) || ka) && ((v != b) || kb) <;> simp [ih]
def childF (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWordF w (childFilter a b ka kb l)
theorem childF_eq (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    childF l w a b ka kb = child l w a b ka kb := by
  simp [childF, child, insertWordF_eq, childFilter_eq]
def containsNat (z : Nat) : List Nat → Bool
  | [] => false
  | v :: vs => match Nat.beq z v with | true => true | false => containsNat z vs
theorem containsNat_eq (z : Nat) (l : List Nat) : containsNat z l = l.contains z := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have hbeq : (z == v) = Nat.beq z v := rfl
    simp only [containsNat, List.contains_cons, hbeq]
    cases Nat.beq z v <;> simp [ih]
def allowedF (d : Nat) (l : List Nat) (z : Nat) : Bool :=
  match Nat.beq z 0 with
  | true => false
  | false => match Nat.beq z d with
    | true => false
    | false => !containsNat z l
theorem allowedF_eq (d : Nat) (l : List Nat) (z : Nat) : allowedF d l z = allowed d l z := by
  have h0 : (z != 0) = !Nat.beq z 0 := rfl
  have hd : (z != d) = !Nat.beq z d := rfl
  simp only [allowedF, allowed, h0, hd, containsNat_eq]
  cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
private theorem mem_insertWord {z x : Nat} {l : List Nat} (h : x ∈ insertWord z l) : x = z ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord] at h; exact Or.inl h
  | cons a t ih =>
    simp only [insertWord] at h
    split at h
    · cases List.mem_cons.mp h with
      | inl e => exact Or.inl e
      | inr m => exact Or.inr m
    · cases List.mem_cons.mp h with
      | inl e => exact Or.inr (e ▸ List.mem_cons_self ..)
      | inr m =>
        cases ih m with
        | inl e => exact Or.inl e
        | inr mt => exact Or.inr (List.mem_cons_of_mem _ mt)
theorem insertWord_strictAsc {z : Nat} {l : List Nat} (hl : isStrictAsc l = true) (hni : z ∉ l) :
    isStrictAsc (insertWord z l) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [insertWord]
    split
    · rename_i hle
      have hne : z ≠ a := fun e => hni (e ▸ List.mem_cons_self ..)
      have hlt : z < a := Nat.lt_of_le_of_ne hle hne
      apply isStrictAsc_cons_of_lt_all _ hl
      intro x hx
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact hlt
      | inr m => exact Nat.lt_trans hlt (isStrictAsc_lt_all hl x m)
    · rename_i hnle
      have hlt : a < z := Nat.lt_of_not_le hnle
      have ht_ni : z ∉ t := fun m => hni (List.mem_cons_of_mem _ m)
      apply isStrictAsc_cons_of_lt_all _ (ih (isStrictAsc_tail hl) ht_ni)
      intro x hx
      cases mem_insertWord hx with
      | inl e => subst e; exact hlt
      | inr m => exact isStrictAsc_lt_all hl x m
theorem filter_strictAsc (p : Nat → Bool) {l : List Nat} (hl : isStrictAsc l = true) :
    isStrictAsc (l.filter p) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    split
    · apply isStrictAsc_cons_of_lt_all _ (ih (isStrictAsc_tail hl))
      intro x hx
      exact isStrictAsc_lt_all hl x (List.mem_filter.mp hx).1
    · exact ih (isStrictAsc_tail hl)
theorem child_strictAsc {ws : List Nat} {z a b : Nat} {ka kb : Bool}
    (hl : isStrictAsc ws = true) (hz : z ∉ ws) : isStrictAsc (child ws z a b ka kb) = true :=
  insertWord_strictAsc (filter_strictAsc _ hl) (fun hm => hz (List.mem_filter.mp hm).1)
theorem allowed_not_mem {d z : Nat} {l : List Nat} (h : allowed d l z = true) : z ∉ l := by
  simp only [allowed, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hm
  have hc : l.contains z = true := List.contains_iff_mem.mpr hm
  rw [hc] at h
  cases h.2
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def bitAt (w r : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem bitAt_eq (w r : Nat) : bitAt w r = w.testBit r := by
  simp [bitAt, Nat.testBit]; rfl
def successiveDropsF (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => Nat.add (match bitAt out r && !bitAt out q with | true => 1 | false => 0) (successiveDropsF out q rest)
theorem successiveDropsF_eq (out r : Nat) (xs : List Nat) : successiveDropsF out r xs = successiveDrops out r xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons q rest ih =>
    simp only [successiveDropsF, successiveDrops, bitAt_eq, ih]
    cases out.testBit r && !out.testBit q <;> rfl
def rowLeBF : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!bitAt w r || bitAt w q) && rowLeBF ws r q
def chainBF (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => bitAt d r
  | q :: xs => bitAt d r && rowLeBF ws r q && chainBF d ws q xs
def rowLeB : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!w.testBit r || w.testBit q) && rowLeB ws r q
private theorem rowLeB_mem {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    ∀ w ∈ ws, w.testBit r = true → w.testBit q = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons u us ih =>
    simp only [rowLeB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    intro w hw hr
    cases List.mem_cons.mp hw with
    | inl eq =>
      subst eq
      cases ok.1 with
      | inl h => rw [h] at hr; cases hr
      | inr h => exact h
    | inr mem => exact ih ok.2 w mem hr
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  exact rowLeB_mem ok w (List.mem_toFinset.mp hw) hr
theorem rowLeBF_eq (ws : List Nat) (r q : Nat) : rowLeBF ws r q = rowLeB ws r q := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [rowLeBF, rowLeB, bitAt_eq, ih]
theorem chainBF_eq (d : Nat) (ws : List Nat) (r : Nat) (xs : List Nat) : chainBF d ws r xs = chainB d ws r xs := by
  induction xs generalizing r with
  | nil => simp only [chainBF, chainB, bitAt_eq]
  | cons q xs ih => simp only [chainBF, chainB, bitAt_eq, rowLeBF_eq, ih]
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rowGrid : Nat :=
  let a := 1 ||| (1 <<< 66)
  let b := a ||| (a <<< 132)
  let c := b ||| (b <<< 264)
  let d := c ||| (c <<< 528)
  let e := d ||| (d <<< 1056)
  e ||| (e <<< 2112)
def diagonalGrid : Nat :=
  let a := 1 ||| (1 <<< 65)
  let b := a ||| (a <<< 130)
  let c := b ||| (b <<< 260)
  let d := c ||| (c <<< 520)
  let e := d ||| (d <<< 1040)
  e ||| (e <<< 2080)
theorem rowGrid_eq : rowGrid = grid 66 := by decide +kernel
theorem diagonalGrid_eq : diagonalGrid = grid 65 := by decide +kernel
def rows (w : Nat) := rowGrid * clip w
def diagonal (w : Nat) := (diagonalGrid * clip w) &&& rowGrid
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/66
  let p:=j % 66
  have hp : p<66 := Nat.mod_lt _ (by decide)
  have pos : 66*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,diagonalGrid_eq,rowGrid_eq,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 66 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 66 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 66*q+0 = 65*q+q := by omega
      rw [align,tileBit 65 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 66 (fun _=>clip w) 64 := by simp [rows,rowGrid_eq,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 66 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget : Nat := rows target &&& cols (full ^^^ target)
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := rfl
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<66) :
    (rows w).testBit (66*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 66 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (66*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/66
  let p:=j % 66
  have hp0 : p<66 := Nat.mod_lt _ (by decide)
  have eq : 66*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 66 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets : Nat := rows full &&& (rows target ^^^ cols target)
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := rfl
def difTable : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, rows w ^^^ cols w) :: difTable ws
theorem difTable_eq (ws : List Nat) : difTable ws = ws.map (fun w => (w, rows w ^^^ cols w)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [difTable, ih]
def except (i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => if p.1 == i then except i ps else p.2 ||| except i ps
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => cases mem
  | cons cur tail ih =>
    cases List.mem_cons.mp mem with
    | inl eq =>
      subst eq
      have hne : (w == i) = false := beq_false_of_ne ne
      simp [except, hne, Nat.testBit_or, h]
    | inr later =>
      simp only [except]
      split
      · exact ih later
      · simp only [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (66*q+r)=v.testBit r ∧ (cols v).testBit (66*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 66 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (66*q+r) = true ∧ (except w (difTable ws)).testBit (66*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : (except w (difTable ws)).testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws := by
      rw [difTable_eq]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def sensList (ds : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, sensitive ds w) :: sensList ds ws
def allEdge (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdge a b && allEdge a bs
def allPairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdge a rest && allPairs rest
private theorem allEdge_sound {a : Nat × Nat} {bs : List (Nat × Nat)} (h : allEdge a bs = true) :
    ∀ b ∈ bs, sensorEdge a b = true := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b bs ih =>
    simp only [allEdge, Bool.and_eq_true] at h
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact h.1
    | inr mem => exact ih h.2 x mem
private theorem mem_sensList {ds : List (Nat × Nat)} {vs : List Nat} {w : Nat} (hw : w ∈ vs) :
    (w, sensitive ds w) ∈ sensList ds vs := by
  induction vs with
  | nil => cases hw
  | cons v vs ih =>
    cases List.mem_cons.mp hw with
    | inl eq => subst eq; exact List.mem_cons_self ..
    | inr mem => exact List.mem_cons_of_mem _ (ih mem)
private theorem allPairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allPairs (sensList ds vs) = true) :
    ∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true := by
  induction vs with
  | nil => intro i hi; cases hi
  | cons v vs ih =>
    simp only [sensList, allPairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    intro i hi j hj hij
    cases List.mem_cons.mp hi with
    | inl ei =>
      subst ei
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; omega
      | inr mj => exact allEdge_sound hp.1 _ (mem_sensList mj)
    | inr mi =>
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; have := hlt i mi; omega
      | inr mj => exact ih (isStrictAsc_tail hord) hp.2 i mi j mj hij
def matrixCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  isStrictAsc ws && Nat.blt (budget+2) (ws.length+vs.length) &&
    allPairs (sensList (difTable ws) vs)
theorem matrixCliqueM_sound {s : State} {mask : Nat}
    (pass : matrixCliqueM s.words mask s.bin = true) : ¬Possible full target s := by
  simp only [matrixCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨ndb,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 2 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  have covered := allPairs_sens nvb hp
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (covered i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def allBinatePairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSigns a.1 a.2 && allEdge a rest && allBinatePairs rest
private theorem allBinatePairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allBinatePairs (sensList ds vs) = true) :
    (∀ i ∈ vs, bothSigns i (sensitive ds i) = true) ∧
    (∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true) := by
  induction vs with
  | nil => exact ⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩
  | cons v vs ih =>
    simp only [sensList, allBinatePairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    have hsub := ih (isStrictAsc_tail hord) hp.2
    refine ⟨?_, ?_⟩
    · intro i hi
      cases List.mem_cons.mp hi with
      | inl ei => subst ei; exact hp.1.1
      | inr mi => exact hsub.1 i mi
    · intro i hi j hj hij
      cases List.mem_cons.mp hi with
      | inl ei =>
        subst ei
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; omega
        | inr mj => exact allEdge_sound hp.1.2 _ (mem_sensList mj)
      | inr mi =>
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; have := hlt i mi; omega
        | inr mj => exact hsub.2 i mi j mj hij
def binateCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  (!vs.isEmpty) && isStrictAsc ws && Nat.blt (budget+1) (ws.length+vs.length) &&
    allBinatePairs (sensList (difTable ws) vs)
theorem binateCliqueM_false {s : State} {mask b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateCliqueM s.words mask s.bin=true) : False := by
  simp only [binateCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 1 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  obtain ⟨hboth,hcov⟩ := allBinatePairs_sens nvb hp
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (hboth i hi))
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (hcov i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
theorem binateCliqueM_sound {s : State} {mask : Nat} (pass : binateCliqueM s.words mask s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateCliqueM_false fit small apart pos total pass
def rowsF (w : Nat) : Nat := Nat.mul rowGrid (Nat.land w full)
def colsF (w : Nat) : Nat := Nat.mul (Nat.land (Nat.mul diagonalGrid (Nat.land w full)) rowGrid) full
theorem rowsF_eq (w : Nat) : rowsF w = rows w := rfl
theorem colsF_eq (w : Nat) : colsF w = cols w := rfl
def variesF (scope w : Nat) : Bool :=
  let yes := Nat.land scope w
  match Nat.beq yes 0 with
  | true => false
  | false => match Nat.beq yes scope with | true => false | false => true
private theorem variesF_eq (scope w : Nat) : variesF scope w = varies scope w := by
  have h0 : (Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0 := rfl
  have hs : (Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope := rfl
  simp only [variesF, varies]
  change (match Nat.beq (Nat.land scope w) 0 with | true => false | false => match Nat.beq (Nat.land scope w) scope with | true => false | false => true) = ((Nat.land scope w != 0) && (Nat.land scope w != scope))
  rw [h0, hs]
  cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def sensorEdgeF (a b : Nat × Nat) : Bool :=
  let shared := Nat.land a.2 b.2
  variesF shared a.1 || variesF shared b.1
private theorem sensorEdgeF_eq (a b : Nat × Nat) : sensorEdgeF a b = sensorEdge a b := by
  simp only [sensorEdgeF, sensorEdge, variesF_eq]; rfl
def polarityPartF (m : Nat) (pos : Bool) : Nat :=
  match pos with | true => Nat.land m target | false => Nat.xor m (Nat.land m target)
private theorem polarityPartF_eq (m : Nat) (pos : Bool) : polarityPartF m pos = polarityPart m pos := by
  cases pos <;> rfl
def bothSignsF (w m : Nat) : Bool :=
  variesF (polarityPartF m true) w || variesF (polarityPartF m false) w
private theorem bothSignsF_eq (w m : Nat) : bothSignsF w m = bothSigns w m := by
  simp only [bothSignsF, bothSigns, variesF_eq, polarityPartF_eq]
def allEdgeF (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdgeF a b && allEdgeF a bs
private theorem allEdgeF_eq (a : Nat × Nat) (bs : List (Nat × Nat)) : allEdgeF a bs = allEdge a bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [allEdgeF, allEdge, sensorEdgeF_eq, ih]
def allPairsF : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdgeF a rest && allPairsF rest
private theorem allPairsF_eq (xs : List (Nat × Nat)) : allPairsF xs = allPairs xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [allPairsF, allPairs, allEdgeF_eq, ih]
def allBinatePairsF : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSignsF a.1 a.2 && allEdgeF a rest && allBinatePairsF rest
private theorem allBinatePairsF_eq (xs : List (Nat × Nat)) : allBinatePairsF xs = allBinatePairs xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [allBinatePairsF, allBinatePairs, bothSignsF_eq, allEdgeF_eq, ih]
def collapse66 (x : Nat) : Nat :=
  let a := Nat.lor x (Nat.shiftRight x 66)
  let b := Nat.lor a (Nat.shiftRight a 132)
  let c := Nat.lor b (Nat.shiftRight b 264)
  let d := Nat.lor c (Nat.shiftRight c 528)
  let e := Nat.lor d (Nat.shiftRight d 1056)
  Nat.lor e (Nat.shiftRight e 2112)
private theorem collapse66_eq (x : Nat) : collapse66 x = collapse 66 6 x := rfl
private theorem lor_comm (a b : Nat) : a ||| b = b ||| a :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_comm]
private theorem lor_assoc (a b c : Nat) : (a ||| b) ||| c = a ||| (b ||| c) :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_assoc]
private theorem lor_left_comm (a b c : Nat) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← lor_assoc, lor_comm a b, lor_assoc]
def orAll : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 ||| orAll ps
private theorem except_eq_orAll {i : Nat} {ds : List (Nat × Nat)} (h : ∀ p ∈ ds, p.1 ≠ i) :
    except i ds = orAll ds := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have hne : (p.1 == i) = false := beq_false_of_ne (h p (List.mem_cons_self ..))
    simp only [except, orAll, hne, Bool.false_eq_true, ite_false]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
def DifValid (ds : List (Nat × Nat)) : Prop := ∀ p ∈ ds, p.2 = rows p.1 ^^^ cols p.1
theorem difTable_valid (ws : List Nat) : DifValid (difTable ws) := by
  induction ws with
  | nil => intro p hp; cases hp
  | cons w ws ih =>
    intro p hp
    cases List.mem_cons.mp hp with
    | inl e => subst e; rfl
    | inr m => exact ih p m
def skipLt (w : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => match Nat.blt p.1 w with | true => skipLt w ps | false => p :: ps
private theorem skipLt_valid (w : Nat) {ps : List (Nat × Nat)} (h : DifValid ps) : DifValid (skipLt w ps) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    simp only [skipLt]
    split
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    · exact h
def mergeSplitMask : List (Nat × Nat) → List Nat → Nat → Nat × List (Nat × Nat)
  | _, [], _ => (0, [])
  | pds, w :: ws, m =>
    match skipLt w pds with
    | (pw, pd) :: ps =>
      match Nat.beq pw w with
      | true =>
        let r := mergeSplitMask ps ws (Nat.shiftRight m 1)
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, pd) :: r.2) | false => (Nat.lor r.1 pd, r.2)
      | false =>
        let d := Nat.xor (rows w) (cols w)
        let r := mergeSplitMask ((pw, pd) :: ps) ws (Nat.shiftRight m 1)
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2)
    | [] =>
      let d := Nat.xor (rows w) (cols w)
      let r := mergeSplitMask [] ws (Nat.shiftRight m 1)
      match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2)
private theorem mergeSplitMask_step {pds : List (Nat × Nat)} (hp : DifValid pds) (w : Nat) (ws : List Nat) (m : Nat) :
    ∃ pds', DifValid pds' ∧
      mergeSplitMask pds (w :: ws) m =
        let r := mergeSplitMask pds' ws (Nat.shiftRight m 1)
        let d := rows w ^^^ cols w
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2) := by
  have hsv := skipLt_valid w hp
  cases hsk : skipLt w pds with
  | nil => exact ⟨[], (fun _ h => nomatch h), by simp [mergeSplitMask, hsk]⟩
  | cons p ps =>
    rcases p with ⟨pw, pd⟩
    cases heq : Nat.beq pw w with
    | true =>
      have hpw : pw = w := Nat.eq_of_beq_eq_true heq
      have hpd : pd = rows w ^^^ cols w := by
        rw [← hpw]; exact hsv (pw, pd) (hsk ▸ List.mem_cons_self ..)
      exact ⟨ps, (fun q hq => hsv q (hsk ▸ List.mem_cons_of_mem _ hq)), by simp [mergeSplitMask, hsk, heq, hpd]⟩
    | false =>
      exact ⟨(pw, pd) :: ps, (hsk ▸ hsv), by simp [mergeSplitMask, hsk, heq]⟩
private theorem maskWords_zero (ws : List Nat) : maskWords ws 0 = [] := by
  cases ws <;> rfl
private theorem mergeSplitMask_spec {ws : List Nat} (hnd : ws.Nodup) :
    ∀ {pds : List (Nat × Nat)} (_hp : DifValid pds) (m : Nat),
      let r := mergeSplitMask pds ws m
      r.2.map Prod.fst = maskWords ws m ∧
      r.1 ||| orAll r.2 = orAll (difTable ws) ∧
      ∀ i ∈ maskWords ws m, r.1 ||| except i r.2 = except i (difTable ws) := by
  induction ws with
  | nil =>
    intro pds _ m
    exact ⟨rfl, by simp [mergeSplitMask, orAll, difTable], fun _ hi => nomatch hi⟩
  | cons w ws ih =>
    intro pds hp m
    obtain ⟨hw_ni, hnd_ws⟩ := List.nodup_cons.mp hnd
    obtain ⟨pds', hp', hstep⟩ := mergeSplitMask_step hp w ws m
    obtain ⟨ih_map, ih_or, ih_ex⟩ := ih hnd_ws hp' (Nat.shiftRight m 1)
    let r' := mergeSplitMask pds' ws (Nat.shiftRight m 1)
    let d := rows w ^^^ cols w
    rw [hstep]
    change
      let r := match Nat.beq (Nat.land m 1) 1 with | true => (r'.1, (w, d) :: r'.2) | false => (Nat.lor r'.1 d, r'.2)
      r.2.map Prod.fst = maskWords (w :: ws) m ∧
      r.1 ||| orAll r.2 = orAll (difTable (w :: ws)) ∧
      ∀ i ∈ maskWords (w :: ws) m, r.1 ||| except i r.2 = except i (difTable (w :: ws))
    cases hbit : Nat.beq (Nat.land m 1) 1 with
    | true =>
      have hm0 : Nat.beq m 0 = false := by
        cases hm : Nat.beq m 0 with
        | false => rfl
        | true => have h0 : m = 0 := Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
      simp only [maskWords, hm0, hbit, List.map_cons, orAll, difTable]
      refine ⟨congrArg (w :: ·) ih_map, ?_, ?_⟩
      · rw [lor_left_comm, ih_or]
      · intro i hi
        cases List.mem_cons.mp hi with
        | inl ei =>
          subst i
          simp only [except, beq_self_eq_true, ite_true]
          have hni_r : ∀ p ∈ r'.2, p.1 ≠ w := fun p hp' hpw =>
            hw_ni (maskWords_sub w (ih_map ▸ List.mem_map.mpr ⟨p, hp', hpw⟩))
          have hni_d : ∀ p ∈ difTable ws, p.1 ≠ w := fun p hp' hpw => by
            rw [difTable_eq] at hp'
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp'
            exact hw_ni (hpw ▸ hu)
          rw [except_eq_orAll hni_r, except_eq_orAll hni_d, ih_or]
        | inr mi =>
          have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
          have hbf : (w == i) = false := beq_false_of_ne hne
          simp only [except, hbf, Bool.false_eq_true, ite_false]
          rw [lor_left_comm, ih_ex i mi]
    | false =>
      simp only [difTable, orAll]
      have hmw : maskWords (w :: ws) m = maskWords ws (Nat.shiftRight m 1) := by
        simp only [maskWords]
        cases hm0 : Nat.beq m 0 with
        | true =>
          have h0 : m = 0 := Nat.eq_of_beq_eq_true hm0
          subst h0
          exact (maskWords_zero ws).symm
        | false => simp only [hbit]
      rw [hmw]
      refine ⟨ih_map, ?_, ?_⟩
      · change (r'.1 ||| d) ||| orAll r'.2 = d ||| orAll (difTable ws)
        rw [lor_comm r'.1 d, lor_assoc, ih_or]
      · intro i mi
        have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
        have hbf : (w == i) = false := beq_false_of_ne hne
        simp only [except, hbf, Bool.false_eq_true, ite_false]
        change (r'.1 ||| d) ||| except i r'.2 = d ||| except i (difTable ws)
        rw [lor_comm r'.1 d, lor_assoc, ih_ex i mi]
def sensFrom (pt out : Nat) : List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (0, [])
  | (w, d) :: rest =>
    let (suf, acc) := sensFrom pt (Nat.lor out d) rest
    let ex := Nat.lor out suf
    (Nat.lor d suf, (w, Nat.land (collapse66 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
private theorem sensFrom_spec {ins ds : List (Nat × Nat)} (hnd : (ins.map Prod.fst).Nodup) :
    ∀ {out : Nat} (_h : ∀ p ∈ ins, out ||| except p.1 ins = except p.1 ds),
      (sensFrom pairTargets out ins).1 = orAll ins ∧
      (sensFrom pairTargets out ins).2 = sensList ds (ins.map Prod.fst) := by
  induction ins with
  | nil => intro out _; exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    intro out h
    obtain ⟨hw_ni, hnd_r⟩ := List.nodup_cons.mp hnd
    have hrest : ∀ q ∈ rest, (out ||| d) ||| except q.1 rest = except q.1 ds := by
      intro q hq
      have hne : w ≠ q.1 := fun heq => hw_ni (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hbf : (w == q.1) = false := beq_false_of_ne hne
      have h1 := h q (List.mem_cons_of_mem _ hq)
      simp only [except, hbf, Bool.false_eq_true, ite_false] at h1
      rw [lor_assoc, h1]
    obtain ⟨ih1, ih2⟩ := ih hnd_r hrest
    have hni_r : ∀ q ∈ rest, q.1 ≠ w := fun q hq heq => hw_ni (List.mem_map.mpr ⟨q, hq, heq⟩)
    have hex_w : out ||| orAll rest = except w ds := by
      have h0 := h (w, d) (List.mem_cons_self ..)
      simp only [except, beq_self_eq_true, ite_true] at h0
      rw [← except_eq_orAll hni_r, h0]
    simp only [sensFrom, orAll, sensList, List.map_cons]
    change (d ||| (sensFrom pairTargets (out ||| d) rest).1 = d ||| orAll rest) ∧
      ((w, collapse66 (pairTargets ^^^ (pairTargets &&& (out ||| (sensFrom pairTargets (out ||| d) rest).1))) &&& full) :: (sensFrom pairTargets (out ||| d) rest).2 = (w, sensitive ds w) :: sensList ds (rest.map Prod.fst))
    rw [ih1, ih2, hex_w, collapse66_eq]
    exact ⟨rfl, rfl⟩
def matrixCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  let (out, ins) := mergeSplitMask pds ws mask
  Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length) && allPairsF (sensFrom pt out ins).2
def binateCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  let (out, ins) := mergeSplitMask pds ws mask
  match ins with
  | [] => false
  | _ :: _ => Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length) && allBinatePairsF (sensFrom pt out ins).2
private theorem matrixCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) {ws : List Nat} (hnd : isStrictAsc ws = true) (mask budget : Nat) :
    matrixCliqueF pairTargets pds ws mask budget = matrixCliqueM ws mask budget := by
  have nd := isStrictAsc_nodup hnd
  obtain ⟨hmap, _, hex⟩ := mergeSplitMask_spec nd hp mask
  have hnd_ins : ((mergeSplitMask pds ws mask).2.map Prod.fst).Nodup := by
    rw [hmap]; exact isStrictAsc_nodup (maskWords_strictAsc hnd)
  have hall : ∀ p ∈ (mergeSplitMask pds ws mask).2,
      (mergeSplitMask pds ws mask).1 ||| except p.1 (mergeSplitMask pds ws mask).2 = except p.1 (difTable ws) := by
    intro p hp'
    exact hex p.1 (hmap ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
  obtain ⟨_, hsens⟩ := sensFrom_spec hnd_ins hall
  have hlen : (mergeSplitMask pds ws mask).2.length = (maskWords ws mask).length := by
    rw [← hmap, List.length_map]
  simp only [matrixCliqueF, matrixCliqueM, hnd, Bool.true_and, allPairsF_eq, hlen, hsens, hmap]
  rfl
private theorem binateCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) {ws : List Nat} (hnd : isStrictAsc ws = true) (mask budget : Nat) :
    binateCliqueF pairTargets pds ws mask budget = binateCliqueM ws mask budget := by
  have nd := isStrictAsc_nodup hnd
  obtain ⟨hmap, _, hex⟩ := mergeSplitMask_spec nd hp mask
  have hnd_ins : ((mergeSplitMask pds ws mask).2.map Prod.fst).Nodup := by
    rw [hmap]; exact isStrictAsc_nodup (maskWords_strictAsc hnd)
  have hall : ∀ p ∈ (mergeSplitMask pds ws mask).2,
      (mergeSplitMask pds ws mask).1 ||| except p.1 (mergeSplitMask pds ws mask).2 = except p.1 (difTable ws) := by
    intro p hp'
    exact hex p.1 (hmap ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
  obtain ⟨_, hsens⟩ := sensFrom_spec hnd_ins hall
  have hlen : (mergeSplitMask pds ws mask).2.length = (maskWords ws mask).length := by
    rw [← hmap, List.length_map]
  simp only [binateCliqueF, binateCliqueM, hnd, Bool.and_true, allBinatePairsF_eq]
  cases hins : (mergeSplitMask pds ws mask).2 with
  | nil =>
    have hmw : maskWords ws mask = [] := by rw [← hmap, hins]; rfl
    simp [hmw]
  | cons a rest =>
    have hmw : maskWords ws mask = a.1 :: rest.map Prod.fst := by rw [← hmap, hins]; rfl
    have hlen' : (a :: rest).length = (a.1 :: rest.map Prod.fst).length := by simp
    rw [hins] at hsens
    simp only [hmw, List.isEmpty_cons, Bool.not_false, Bool.true_and]
    rw [hsens, hlen']
    rfl
theorem matrixCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (hnd : isStrictAsc s.words = true) (pass : matrixCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  matrixCliqueM_sound (matrixCliqueF_eq hp hnd mask s.bin ▸ pass)
theorem binateCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (hnd : isStrictAsc s.words = true) (pass : binateCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  binateCliqueM_sound (binateCliqueF_eq hp hnd mask s.bin ▸ pass)
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 8 u).words 43 (rootState 8 u).bin = true := by
      change Matrix.binateCliqueM roots 43 8 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [2, 3, 23]) run (by decide +kernel)
    have two : successiveDrops target 0 [2, 3, 23] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 9 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end MorningSuffix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := isStrictAsc ws
  pairs.filterMap fun k =>
    if nd && Nat.blt (bin+1) (count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (isStrictAsc_nodup nd) ha hb fresh ka kb (inv==0)] at card
    have greater := blt_lt large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
def gateOutF (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  match conj with | true => Nat.land (Nat.land a b) d | false => Nat.land (Nat.lor a b) d
theorem gateOutF_eq (d : Nat) (conj : Bool) (a b : Nat) : gateOutF d conj a b = gateOut d conj a b := by
  cases conj <;> rfl
def inverterF (d a : Nat) : Nat := Nat.xor d (Nat.land d a)
theorem inverterF_eq (d a : Nat) : inverterF d a = inverter d a := rfl
def failureMaskF (mono : Bool) (pos neg : Nat) : Nat :=
  match mono with | true => Nat.xor pos (Nat.land pos neg) | false => Nat.xor pos neg
theorem failureMaskF_eq (mono : Bool) (pos neg : Nat) : failureMaskF mono pos neg = failureMask mono pos neg := by
  cases mono <;> rfl
def maskF (mode : Bool) (w : Nat) : Nat := failureMaskF mode (Matrix.rowsF w) (Matrix.colsF w)
theorem maskF_eq (mode : Bool) (w : Nat) : maskF mode w = mask mode w := failureMaskF_eq mode _ _
def bankF (mode : Bool) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, maskF mode w) :: bankF mode ws
theorem bankF_eq (mode : Bool) (ws : List Nat) : bankF mode ws = bank mode ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [bankF, bank, maskF_eq, ih]
def restCombine (a b : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | p :: ps =>
    match Nat.beq p.1 a with
    | true => restCombine a b ps
    | false => match Nat.beq p.1 b with
      | true => restCombine a b ps
      | false =>
        let (cnt, msk) := restCombine a b ps
        (Nat.add cnt 1, Nat.lor p.2 msk)
theorem restCombine_eq (a b : Nat) (ds : List (Nat × Nat)) :
    restCombine a b ds = ((rest ds a b).length, combine (rest ds a b)) := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have ha : (p.1 != a) = !Nat.beq p.1 a := rfl
    have hb : (p.1 != b) = !Nat.beq p.1 b := rfl
    simp only [rest] at ih
    simp only [restCombine, rest, List.filter_cons, ha, hb]
    cases Nat.beq p.1 a with
    | true => simpa using ih
    | false =>
      cases Nat.beq p.1 b with
      | true => simpa using ih
      | false =>
        simp only [Bool.not_false, Bool.and_self, ite_true, List.length_cons, combine, List.foldr_cons]
        rw [ih]
        rfl
def reserveF (pred : Bool) (x : Nat) := match pred with | true => x | false => 0
theorem reserveF_eq (pred : Bool) (x : Nat) : reserveF pred x = reserve pred x := by cases pred <;> rfl
def countF (n : Nat) (a b : Nat) (ka kb : Bool) :=
  Nat.add (Nat.add (Nat.add n 1) (ka && (!Nat.beq a b || kb)).toNat) (kb && !Nat.beq a b).toNat
theorem countF_eq (n a b : Nat) (ka kb : Bool) : countF n a b ka kb = count n a b ka kb := rfl
def flagsMaskF (base zmask amask bmask : Nat) (ka kb : Bool) :=
  Nat.lor (Nat.lor (Nat.lor base zmask) (reserveF ka amask)) (reserveF kb bmask)
theorem flagsMaskF_eq (base zmask amask bmask : Nat) (ka kb : Bool) :
    flagsMaskF base zmask amask bmask ka kb = flagsMask base zmask amask bmask ka kb := by
  simp only [flagsMaskF, flagsMask, reserveF_eq]; rfl
def bothFlagsF : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def oneFlagsF : List (Bool × Bool) := [(false,false),(true,true)]
theorem bothFlagsF_eq : bothFlagsF = bothFlags := rfl
theorem oneFlagsF_eq : oneFlagsF = oneFlags := rfl
def flagsAuxF (st : Nat) (ws : List Nat) (bin inv tlen base zm : Nat) (a b : Nat × Nat) (z : Nat) (nd : Bool) : List (Bool × Bool) → List State
  | [] => []
  | k :: ks =>
    match nd && Nat.blt (Nat.add bin 1) (countF tlen a.1 b.1 k.1 k.2) with
    | true => flagsAuxF st ws bin inv tlen base zm a b z nd ks
    | false =>
      match Nat.beq (Nat.land st (flagsMaskF base zm a.2 b.2 k.1 k.2)) st with
      | false => flagsAuxF st ws bin inv tlen base zm a b z nd ks
      | true => ⟨childF ws z a.1 b.1 k.1 k.2, bin, inv⟩ :: flagsAuxF st ws bin inv tlen base zm a b z nd ks
theorem flagsAuxF_eq (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) :
    flagsAuxF Matrix.sparseTarget ws bin inv (rest ds a.1 b.1).length (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a b z (isStrictAsc ws) pairs =
    flags ws bin inv ds a b z pairs := by
  induction pairs with
  | nil => rfl
  | cons k ks ih =>
    simp only [flagsAuxF, flags, List.filterMap_cons, countF_eq, flagsMaskF_eq, childF_eq] at ih ⊢
    cases h1 : (isStrictAsc ws && Nat.blt (bin + 1) (count (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
    | true => simpa [h1] using ih
    | false =>
      have hne : ((Matrix.sparseTarget &&& flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2) != Matrix.sparseTarget) =
          !Nat.beq (Nat.land Matrix.sparseTarget (flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2)) Matrix.sparseTarget := rfl
      cases h2 : Nat.beq (Nat.land Matrix.sparseTarget (flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2)) Matrix.sparseTarget with
      | false =>
        simp only [h2, hne, Bool.not_false, ite_true]
        exact ih
      | true =>
        simp only [h2, hne, Bool.not_true]
        exact congrArg _ ih
def flagsF (st : Nat) (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (nd : Bool) (pairs : List (Bool × Bool)) : List State :=
  let (tlen, base) := restCombine a.1 b.1 ds
  let zm := maskF (Nat.beq inv 0) z
  flagsAuxF st ws bin inv tlen base zm a b z nd pairs
theorem flagsF_eq (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) :
    flagsF Matrix.sparseTarget ws bin inv ds a b z (isStrictAsc ws) pairs = flags ws bin inv ds a b z pairs := by
  simp only [flagsF, restCombine_eq, maskF_eq]
  exact flagsAuxF_eq ws bin inv ds a b z pairs
private theorem flagsAuxF_strictAsc {st : Nat} {ws : List Nat} {bin inv tlen base zm : Nat} {a b : Nat × Nat} {z : Nat} {nd : Bool} {pairs : List (Bool × Bool)}
    (hord : isStrictAsc ws = true) (hz : z ∉ ws) : ∀ t ∈ flagsAuxF st ws bin inv tlen base zm a b z nd pairs, isStrictAsc t.words = true := by
  induction pairs with
  | nil => intro t ht; cases ht
  | cons k ks ih =>
    intro t ht
    simp only [flagsAuxF] at ht
    split at ht
    · exact ih t ht
    · split at ht
      · exact ih t ht
      · cases List.mem_cons.mp ht with
        | inl e => subst e; simpa [childF_eq] using child_strictAsc hord hz
        | inr m => exact ih t m
def unaryLoop (st : Nat) (ws : List Nat) (bin u : Nat) (nd : Bool) (ds : List (Nat × Nat)) : List (Nat × Nat) → List State
  | [] => []
  | a :: rest =>
    let z := inverterF full a.1
    let cur := match allowedF full ws z with | true => flagsF st ws bin u ds a a z nd oneFlagsF | false => []
    cur ++ unaryLoop st ws bin u nd ds rest
theorem unaryLoop_eq (ws : List Nat) (bin u : Nat) (ds : List (Nat × Nat)) (xs : List (Nat × Nat)) :
    unaryLoop Matrix.sparseTarget ws bin u (isStrictAsc ws) ds xs =
    xs.flatMap (fun a => let z := inverter full a.1; if allowed full ws z then flags ws bin u ds a a z oneFlags else []) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    show (match allowedF full ws (inverterF full a.1) with
      | true => flagsF Matrix.sparseTarget ws bin u ds a a (inverterF full a.1) (isStrictAsc ws) oneFlagsF
      | false => []) ++ unaryLoop Matrix.sparseTarget ws bin u (isStrictAsc ws) ds rest =
      (if allowed full ws (inverter full a.1) then flags ws bin u ds a a (inverter full a.1) oneFlags else []) ++
      rest.flatMap (fun a => let z := inverter full a.1; if allowed full ws z then flags ws bin u ds a a z oneFlags else [])
    rw [inverterF_eq, allowedF_eq, oneFlagsF_eq, flagsF_eq, ih]
    cases allowed full ws (inverter full a.1) <;> rfl
private theorem unaryLoop_strictAsc {st : Nat} {ws : List Nat} {bin u : Nat} {nd : Bool} {ds xs : List (Nat × Nat)}
    (hord : isStrictAsc ws = true) : ∀ t ∈ unaryLoop st ws bin u nd ds xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [unaryLoop, List.mem_append] at ht
    cases ht with
    | inl h1 =>
      cases hal : allowedF full ws (inverterF full a.1) with
      | false => simp [hal] at h1
      | true =>
        simp only [hal] at h1
        rw [allowedF_eq] at hal
        exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h1
    | inr h2 => exact ih t h2
def binInner (st : Nat) (ws : List Nat) (b1 inv : Nat) (nd : Bool) (ds : List (Nat × Nat)) (a : Nat × Nat) : List (Nat × Nat) → List State
  | [] => []
  | b :: rest =>
    match Nat.blt b.1 a.1 with
    | false => binInner st ws b1 inv nd ds a rest
    | true =>
      let z0 := gateOutF full false a.1 b.1
      let c0 := match allowedF full ws z0 with | true => flagsF st ws b1 inv ds a b z0 nd bothFlagsF | false => []
      let z1 := gateOutF full true a.1 b.1
      let c1 := match allowedF full ws z1 with | true => flagsF st ws b1 inv ds a b z1 nd bothFlagsF | false => []
      c0 ++ c1 ++ binInner st ws b1 inv nd ds a rest
theorem binInner_eq (ws : List Nat) (b1 inv : Nat) (ds : List (Nat × Nat)) (a : Nat × Nat) (xs : List (Nat × Nat)) :
    binInner Matrix.sparseTarget ws b1 inv (isStrictAsc ws) ds a xs =
    xs.flatMap (fun b => if b.1 < a.1 then keepFlags.flatMap (fun op => let z := gateOut full op a.1 b.1; if allowed full ws z then flags ws b1 inv ds a b z bothFlags else []) else []) := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [binInner, List.flatMap_cons, ih]
    cases hlt : Nat.blt b.1 a.1 with
    | false =>
      have hnlt : ¬(b.1 < a.1) := fun h => Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
      simp [hnlt]
    | true =>
      have hlt' : b.1 < a.1 := blt_lt hlt
      dsimp only
      simp only [hlt', ite_true, keepFlags, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        gateOutF_eq, allowedF_eq, bothFlagsF_eq, flagsF_eq]
      cases allowed full ws (gateOut full false a.1 b.1) <;> cases allowed full ws (gateOut full true a.1 b.1) <;> simp [List.append_assoc]
private theorem binInner_strictAsc {st : Nat} {ws : List Nat} {b1 inv : Nat} {nd : Bool} {ds xs : List (Nat × Nat)} {a : Nat × Nat}
    (hord : isStrictAsc ws = true) : ∀ t ∈ binInner st ws b1 inv nd ds a xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons b rest ih =>
    intro t ht
    simp only [binInner] at ht
    cases hlt : Nat.blt b.1 a.1 with
    | false => simp only [hlt] at ht; exact ih t ht
    | true =>
      simp only [hlt, List.mem_append] at ht
      rcases ht with (h0 | h1) | h2
      · cases hal : allowedF full ws (gateOutF full false a.1 b.1) with
        | false => simp [hal] at h0
        | true =>
          simp only [hal] at h0
          rw [allowedF_eq] at hal
          exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h0
      · cases hal : allowedF full ws (gateOutF full true a.1 b.1) with
        | false => simp [hal] at h1
        | true =>
          simp only [hal] at h1
          rw [allowedF_eq] at hal
          exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h1
      · exact ih t h2
def binOuter (st : Nat) (ws : List Nat) (b1 inv : Nat) (nd : Bool) (ds : List (Nat × Nat)) : List (Nat × Nat) → List State
  | [] => []
  | a :: rest => binInner st ws b1 inv nd ds a ds ++ binOuter st ws b1 inv nd ds rest
theorem binOuter_eq (ws : List Nat) (b1 inv : Nat) (ds : List (Nat × Nat)) (xs : List (Nat × Nat)) :
    binOuter Matrix.sparseTarget ws b1 inv (isStrictAsc ws) ds xs =
    xs.flatMap (fun a => ds.flatMap (fun b => if b.1 < a.1 then keepFlags.flatMap (fun op => let z := gateOut full op a.1 b.1; if allowed full ws z then flags ws b1 inv ds a b z bothFlags else []) else [])) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [binOuter, List.flatMap_cons, binInner_eq, ih]
private theorem binOuter_strictAsc {st : Nat} {ws : List Nat} {b1 inv : Nat} {nd : Bool} {ds xs : List (Nat × Nat)}
    (hord : isStrictAsc ws = true) : ∀ t ∈ binOuter st ws b1 inv nd ds xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [binOuter, List.mem_append] at ht
    cases ht with
    | inl h1 => exact binInner_strictAsc hord t h1
    | inr h2 => exact ih t h2
def childrenF (s : State) : List State :=
  let st := Matrix.sparseTarget
  let nd := isStrictAsc s.words
  (match s.inv with
   | 0 => []
   | u+1 =>
     let ds := bankF (Nat.beq u 0) s.words
     unaryLoop st s.words s.bin u nd ds ds) ++
  (match s.bin with
   | 0 => []
   | b1+1 =>
     let ds := bankF (Nat.beq s.inv 0) s.words
     binOuter st s.words b1 s.inv nd ds ds)
theorem childrenF_eq (s : State) : childrenF s = children s := by
  simp only [childrenF, children]
  congr 1
  · cases hs : s.inv with
    | zero => rfl
    | succ u =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bankF_eq]
      exact unaryLoop_eq s.words s.bin u (bank (u == 0) s.words) (bank (u == 0) s.words)
  · cases hs : s.bin with
    | zero => rfl
    | succ b1 =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bankF_eq]
      exact binOuter_eq s.words b1 s.inv (bank (s.inv == 0) s.words) (bank (s.inv == 0) s.words)
theorem completeF {s : State} (pos : Possible full target s) :
    doneAt target s = true ∨ ∃ t ∈ childrenF s, Possible full target t := by
  rw [childrenF_eq]
  exact complete pos
theorem childrenF_strictAsc {s : State} (hord : isStrictAsc s.words = true) :
    ∀ t ∈ childrenF s, isStrictAsc t.words = true := by
  intro t ht
  simp only [childrenF, List.mem_append] at ht
  cases ht with
  | inl h1 =>
    cases hs : s.inv with
    | zero => simp [hs] at h1
    | succ u => simp only [hs] at h1; exact unaryLoop_strictAsc hord t h1
  | inr h2 =>
    cases hs : s.bin with
    | zero => simp [hs] at h2
    | succ b1 => simp only [hs] at h2; exact binOuter_strictAsc hord t h2
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def pAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => pAux (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws : List Nat) : Nat := pAux 0 ws
inductive T8 where
  | z
  | l (v : Nat)
  | n (a0 a1 a2 a3 a4 a5 a6 a7 : T8)
def T8.get : T8 → Nat → Nat
  | T8.z, _ => 0
  | T8.l v, _ => v
  | T8.n a0 a1 a2 a3 a4 a5 a6 a7, i =>
    let j := Nat.shiftRight i 3
    match Nat.beq (Nat.land i 4) 0 with
    | true =>
      match Nat.beq (Nat.land i 2) 0 with
      | true => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a0 j | false => T8.get a1 j
      | false => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a2 j | false => T8.get a3 j
    | false =>
      match Nat.beq (Nat.land i 2) 0 with
      | true => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a4 j | false => T8.get a5 j
      | false => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a6 j | false => T8.get a7 j
abbrev Z := T8.z
abbrev L := T8.l
abbrev N := T8.n
structure Codebook where
  lengths : List Nat
  symbols : T8
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => Nat.land v 63 :: extractRows k (Nat.shiftRight v 6)
def packedHint (pt : Nat) (pds : List (Nat × Nat)) (s : State) (code : Nat) : Bool :=
  let tag := Nat.land code 3
  match Nat.beq tag 1 with
  | true => Matrix.matrixCliqueF pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
    match Nat.beq tag 3 with
    | true => Matrix.binateCliqueF pt pds s.words (Nat.shiftRight code 2) s.bin
    | false =>
      let p2 := Nat.shiftLeft 1 s.inv
      let rs := extractRows (Nat.add p2 p2) (Nat.shiftRight code 2)
      chainBF full s.words (rs.headD 0) rs.tail && Nat.ble p2 (successiveDropsF target (rs.headD 0) rs.tail)
theorem packedHint_sound {pds : List (Nat × Nat)} {s : State} {code : Nat} (hv : Matrix.DifValid pds) (hnd : isStrictAsc s.words = true) (pass : packedHint Matrix.pairTargets pds s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · exact Matrix.matrixCliqueF_sound hv hnd pass
  · split at pass
    · exact Matrix.binateCliqueF_sound hv hnd pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have hp2 : Nat.shiftLeft 1 s.inv = 2^s.inv := by
        change 1 <<< s.inv = 2^s.inv
        simp [Nat.shiftLeft_eq]
      rw [chainBF_eq, hp2] at chain
      rw [successiveDropsF_eq, hp2] at high
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqListNat as bs
  | _, _ => false
theorem eqListNat_eq {xs ys : List Nat} (h : eqListNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [eqListNat] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [eqListNat] at h
    | cons b bs =>
      simp only [eqListNat, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => Nat.beq s.bin t.bin && Nat.beq s.inv t.inv && eqListNat s.words t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true] at h
    have hb := Nat.eq_of_beq_eq_true h.1.1
    have hu := Nat.eq_of_beq_eq_true h.1.2
    have hw := eqListNat_eq h.2
    cases s; cases t; simp_all
def edgesAux (pt : Nat) (pds : List (Nat × Nat)) (syms : T8) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Option Nat
  | [], s => some s
  | t :: ts, s =>
    match Nat.beq (Nat.land s 1) 0 with
    | true =>
      match packedHint pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
      | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
      | false => none
    | false =>
      match Nat.beq (Nat.land s 2) 0 with
      | true =>
        match packedHint pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
        | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
        | false => none
      | false =>
        match Nat.beq (Nat.land s 4) 0 with
        | true =>
          match packedHint pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
          | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
          | false => none
        | false =>
          let r := Nat.shiftRight s 3
          let code := Nat.land r emask
          let tail := Nat.shiftRight r ebits
          match Nat.blt code split with
          | true =>
            match eqOptState (next code) t with
            | true => edgesAux pt pds syms next split ebits emask ts tail
            | false => none
          | false =>
            match packedHint pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
            | true => edgesAux pt pds syms next split ebits emask ts tail
            | false => none
theorem edgesAux_sound {pds syms next split ebits emask ts s rest}
    (hv : Matrix.DifValid pds) (hord : ∀ t ∈ ts, isStrictAsc t.words = true)
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask ts s = some rest) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    have ht_ord : isStrictAsc t.words = true := hord t (List.mem_cons_self ..)
    have hts_ord : ∀ z ∈ ts, isStrictAsc z.words = true := fun z hz => hord z (List.mem_cons_of_mem _ hz)
    simp only [edgesAux] at ok
    split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound hv ht_ord hcut
        | inr tail => exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact packedHint_sound hv ht_ord hcut
          | inr tail => exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h => subst h; exact packedHint_sound hv ht_ord hcut
            | inr tail => exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · split at ok
            · rename_i hfound
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact later _ _ (eqOptState_eq hfound)
              | inr tail => exact ih hts_ord ok _ tail
            · cases ok
          · split at ok
            · rename_i hcut
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact packedHint_sound hv ht_ord hcut
              | inr tail => exact ih hts_ord ok _ tail
            · cases ok
theorem rowOK_sound {pds syms next split ebits emask s code rest} (hv : Matrix.DifValid pds) (hnd_s : isStrictAsc s.words = true) (past : ∀ i t, next i = some t → ¬Possible full target t) (hnd : doneAt target s = false) (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask (Fused.childrenF s) code = some rest) : ¬Possible full target s := by
  intro run
  rcases Fused.completeF run with terminal | ⟨t,mem,r⟩
  · rw [terminal] at hnd; cases hnd
  · exact edgesAux_sound hv (Fused.childrenF_strictAsc hnd_s) past ok t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : T8) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => match Nat.beq v 0 with | true => [] | false => T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: extras dictionary k (Nat.shiftRight v 9)
def insertAll : List Nat → List Nat → List Nat
  | [], acc => acc
  | w :: ws, acc => insertWordF w (insertAll ws acc)
def decodeState (dict : T8) (total code : Nat) : State :=
  let u := Nat.land code 7
  let xs := maskWords roots (Nat.land (Nat.shiftRight code 3) 63) ++ extras dict 5 (Nat.shiftRight code 9)
  ⟨insertAll xs [],Nat.sub total u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem A {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (_i : Nat) (_t : State) (h : (none : Option State) = some _t) : ¬Possible full target _t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix MorningSuffix
def fieldsAt (pages : T8) (width i : Nat) :=
  let word := T8.get pages (Nat.shiftRight i 4)
  Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def pageBank (dict : T8) (total n width : Nat) (pages : T8) (i : Nat) : Option State :=
  match Nat.blt i n with | true => some (decodeState dict total (fieldsAt pages width i)) | false => none
def chunkAux (pt : Nat) (syms : T8) (bank next : Nat → Option State) (split ebits emask : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      match doneAt target s with
      | true => false
      | false =>
        match isStrictAsc s.words with
        | false => false
        | true =>
          match edgesAux pt (Matrix.difTable s.words) syms next split ebits emask (Fused.childrenF s) code with
          | none => false
          | some rest => chunkAux pt syms bank next split ebits emask (start+1) len rest
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) (start len code : Nat) : Bool :=
  chunkAux Matrix.pairTargets book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem chunkAuxSafe {syms bank next split ebits emask len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunkAux Matrix.pairTargets syms bank next split ebits emask start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    simp only [chunkAux] at pass
    cases e : bank start with
    | none => simp [e] at pass
    | some t =>
      rw [e] at pass
      dsimp only at pass
      cases hnd : doneAt target t with
      | true => simp [hnd] at pass
      | false =>
        rw [hnd] at pass
        dsimp only at pass
        cases hord : isStrictAsc t.words with
        | false => simp [hord] at pass
        | true =>
          rw [hord] at pass
          dsimp only at pass
          cases he : edgesAux Matrix.pairTargets (Matrix.difTable t.words) syms next split ebits emask (Fused.childrenF t) code with
          | none => simp [he] at pass
          | some rest =>
            rw [he] at pass
            dsimp only at pass
            intro i lo hi z get
            by_cases eq : i=start
            · subst i
              rw [e] at get
              exact Option.some.inj get ▸ rowOK_sound (Matrix.difTable_valid t.words) hord later hnd he
            · exact ih pass _ (by omega) (by omega) _ get
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len :=
  chunkAuxSafe later pass
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  cases h : Nat.blt i n with
  | true =>
    have hlt := blt_lt h
    exact safe i (by omega) (by omega) _ get
  | false => simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def B : Codebook := ⟨[], (N (N (N (L 0x13) (L 0x403) (L 0x343) (L 0x247) Z Z Z Z) (N (L 0x23) (L 0x36d1820) (L 0x25d71c0) (L 0x3cd2800) Z Z Z Z) (N (L 0x2b) (L 0x21b) (L 0x6f) (L 0x1926100) Z Z Z Z) (N (L 0x11b) (L 0x2515544) (L 0x3cd618c) (L 0x1e3) Z Z Z Z) (N (L 0x174d240) (L 0xbb) (L 0x287) (L 0x31cd50c) Z Z Z Z) (N (L 0x603) (L 0x28b) (L 0x2e9e5d4) Z Z Z Z Z) (N (L 0x253) (L 0xd3) (L 0x170c210) Z Z Z Z Z) (N (L 0x7) (L 0x6b) (L 0x218db0c) Z Z Z Z Z)) (N (N (L 0x203) (L 0x97) (L 0x1f) (L 0x202820) Z Z Z Z) (N (L 0x283) (L 0x10b) (L 0x167) (L 0x11f) Z Z Z Z) (N (L 0x17) (L 0x3cd5504) (L 0x1a7) (L 0x25d5544) Z Z Z Z) (N (L 0x113) (L 0x63) (L 0x9f) (L 0x2ab) Z Z Z Z) (N (L 0x27) (L 0xab) (L 0x40b) (L 0x3cd5500) Z Z Z Z) (N (L 0x123) (L 0xcf) (L 0x39d5500) Z Z Z Z Z) (N (L 0x8b) (L 0x2882104) (L 0x29b) Z Z Z Z Z) (N (L 0x24b) (L 0x263) (L 0x3aed924) Z Z Z Z Z)) (N (N (L 0x183) (L 0x1cb) (L 0x18f) (L 0x174d924) Z Z Z Z) (N (L 0x53) (L 0xcb) (L 0xa7) (L 0x137) Z Z Z Z) (N (L 0x223) (L 0x1545924) (L 0x2c3) (L 0x29ada0c) Z Z Z Z) (N (L 0x187) (L 0x15b) (L 0x157) (L 0x201504) Z Z Z Z) (N (L 0x12b) (L 0x293) (L 0x1241820) Z Z Z Z Z) (N (L 0x2daea28) (L 0x163) (L 0x39edb2c) Z Z Z Z Z) (N (L 0x47) (L 0x14f) (L 0x201820) Z Z Z Z Z) (N (L 0xe3) (L 0x1a2820c) (L 0x19b) Z Z Z Z Z)) (N (N (L 0xf) (L 0x1926180) (L 0x313) (L 0x1b0c200) Z Z Z Z) (N (L 0x1c3) (L 0x20b) (L 0x228e104) (L 0x1ab) Z Z Z Z) (N (L 0x2a28200) (L 0x207) (L 0x1506180) (L 0x2e38240) Z Z Z Z) (N (L 0xa3) (L 0x3b) (L 0x16b) (L 0x1501820) Z Z Z Z) (N (L 0x22b) (L 0xe7) (L 0x1822800) Z Z Z Z Z) (N (L 0x3145820) (L 0x1822880) (L 0x39edb4c) Z Z Z Z Z) (N (L 0x147) (L 0x1d3) (L 0x150618c) Z Z Z Z Z) (N (L 0xaf) (L 0x1b4d200) (L 0x2228200) Z Z Z Z Z)) (N (N (L 0x303) (L 0x93) (L 0x413) (L 0x2281820) Z Z Z Z) (N (L 0x143) (L 0x1a3) (L 0x31d6510) (L 0x2cb) Z Z Z Z) (N (L 0x8f) (L 0x443) (L 0x483) (L 0x3145550) Z Z Z Z) (N (L 0x2f) (L 0x171c610) (L 0x1945514) (L 0x182020c) Z Z Z Z) (N (L 0x213) (L 0x227) (L 0x1a28204) Z Z Z Z Z) (N (L 0xc7) (L 0x2821840) (L 0x323) Z Z Z Z Z) (N (L 0x33) (L 0x30b) (L 0x170c280) Z Z Z Z Z) (N (L 0x107) (L 0x67) (L 0x2821800) Z Z Z Z Z)) (N (N (L 0x43) (L 0x233) (L 0x2282820) (L 0x29ae800) Z Z Z Z) (N (L 0x103) (L 0x2282104) (L 0x5f) (L 0x34b) Z Z Z Z) (N (L 0x39edb0c) (L 0x73) (L 0x36d1504) (L 0x3aed804) Z Z Z Z) (N (L 0x5b) (L 0x2182820) (L 0x280020c) (L 0x1945504) Z Z Z Z) (N (L 0x9b) (L 0x37) (L 0xf3) Z Z Z Z Z) (N (L 0xb3) (L 0x423) (L 0x393) Z Z Z Z Z) (N (L 0x18b) (L 0x1f3c200) (L 0x1b3) Z Z Z Z Z) (N (L 0x14b) (L 0x197) (L 0x39d5550) Z Z Z Z Z)) (N (N (L 0x1b) (L 0x3145514) (L 0xeb) (L 0x29ae880) Z Z Z Z) (N (L 0x10f) (L 0x193) (L 0x13b) (L 0x174c200) Z Z Z Z) (N (L 0x83) (L 0x217) (L 0x39d5514) (L 0x3f) Z Z Z Z) (N (L 0x383) (L 0x12f) (L 0x77) (L 0x218da0c) Z Z Z Z) (N (L 0xb) (L 0x2a3) (L 0x1551820) Z Z Z Z Z) (N (L 0x117) (L 0xb7) (L 0x611544) Z Z Z Z Z) (N (L 0x503) (L 0x2820200) (L 0x2b3) Z Z Z Z Z) (N (L 0x153) (L 0x38b) (L 0x95) Z Z Z Z Z)) (N (N (L 0x1a28200) (L 0x57) (L 0x20f) (L 0x39aea28) Z Z Z Z) (N (L 0x170c200) (L 0x1c7) (L 0x31d5550) (L 0x1841504) Z Z Z Z) (N (L 0xc3) (L 0x127) (L 0xdb) (L 0x7b) Z Z Z Z) (N (L 0x4b) (L 0x4f) (L 0x25b) (L 0x2a8c200) Z Z Z Z) (N (L 0x133) (L 0x2104200) (L 0x2925944) Z Z Z Z Z) (N (L 0x1651504) (L 0x87) (L 0x1506100) Z Z Z Z Z) (N (L 0x243) (L 0x1945550) (L 0x170c228) Z Z Z Z Z) (N (L 0x307) (L 0x173) (L 0xd7) Z Z Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xffaaffaaffaaffaa) (L 0xfcfcfcfcfcfcfcfc) (L 0xff00ff00aa00aa00) (L 0x337f337f337f337f) (L 0xa0a00000ffa00000) (L 0x30303ff030303ff) (L 0xfa00fa00fa00fa00) Z) (N (L 0xffaaffaa00000000) (L 0xff00ff00ff000000) (L 0xaa00aa00aa00aa) (L 0xaaaaaaaaaaaa0000) (L 0xaaaaeeeeaaaaeeee) (L 0x33333333ffbbffbb) (L 0xfcfcfcfcf0f4f0f4) Z) (N (L 0xffffffffff00ff00) (L 0xf0f50055f0f50055) (L 0xf0f0f0f000000000) (L 0xfafafafa00000000) (L 0xe0e00000e0e00000) (L 0x5f5fffff005fffff) (L 0xff13ff13ff13ff13) Z) (N (L 0x33333333) (L 0x5555555500550055) (L 0x5555555500000000) (L 0xffff0000f0f00000) (L 0xf0f0f0a0f0f0f0a0) (L 0xaa000000aa000000) (L 0xffaaffaaffaaaaaa) Z) (N (L 0xffaaffaaff00ff00) (L 0xffaa000000000000) (L 0xf0e0f0e0f0e0f0e0) (L 0xffffffff00cc00cc) (L 0xffaaaaaaff000000) (L 0xaaaabbbbbbbbbbbb) (L 0xffff000011110000) Z) (N (L 0xff00ff0000000000) (L 0xccffccffccffccff) (L 0xffaaaaaaffaaaaaa) (L 0x333300003333) (L 0xffffccccff00cc00) (L 0xdd11dd11dd11dd11) (L 0xffffaaaaaaaaaaaa) Z) (N (L 0xa8a88888a8a88888) (L 0xf0f0f000f0f0f000) (L 0xffffff00ff00ff00) (L 0x77007700770077) (L 0xffffffffffff0055) (L 0xececececa0a0a0a0) (L 0xffffffffff33ff33) Z) (N (L 0xcc88cc88cc88cc88) (L 0xaaaaaaaaa0a0a0a0) (L 0xff000000ff00) (L 0x1313131313131313) (L 0x55000000550000) (L 0xf0f01010f0f01010) Z Z)) (N (N (L 0x55005500550055) (L 0xff55ff55ff55ff55) (L 0xff550055ff550055) (L 0x33ff33ff33ff33ff) (L 0xa0a0aaaaa0a0aaaa) (L 0x357035703570357) (L 0xfaaafaaafaaafaaa) Z) (N (L 0x5555555555555555) (L 0xffffffff005f005f) (L 0xcc00cc00cc00cc) (L 0xaaaaffffaaaaffff) (L 0xaaaaffaaaaaaffaa) (L 0x3333ffff3333ffff) (L 0xfeaafeaafeaafeaa) Z) (N (L 0xf0a0f0a0f0a0f0a0) (L 0xffffaaaaffffaaaa) (L 0xf0f0fffff0f0ffff) (L 0xfcfc0000fcfc0000) (L 0xeca0cc00eca0cc00) (L 0x88aa88aa88aa88aa) (L 0xff44ff44ff44ff44) Z) (N (L 0xff33ff33ff33ff33) (L 0xaaffaaffaaffaaff) (L 0xa8a8a8a8a8a8a8a8) (L 0xffff0000ffaa0000) (L 0xfc00fc00fc00fc00) (L 0xaa00aa00bb33bb33) (L 0xffaaffaaffaaff00) Z) (N (L 0x33003300330033) (L 0xffffffff00440044) (L 0xf1f11111f1f11111) (L 0xffffffff11551155) (L 0xffeeffeeffaaffaa) (L 0xaabbaabb00110011) (L 0xffff0000ffff3333) Z) (N (L 0xaa00aa00aa00aa00) (L 0xffbbffbbffbbffbb) (L 0xffaaffaaffaa0000) (L 0xcccc0000cccc) (L 0xffffccccffff0044) (L 0xdddddddd00000000) (L 0xffffcc00ffffcc00) Z) (N (L 0xffff0000) (L 0xf0f0f0f0a0a0a0a0) (L 0xffffffaa00000000) (L 0xee00ee00ee00ee) (L 0xaaffaaff) (L 0xecececececa0eca0) (L 0xffffffffffffff00) Z) (N (L 0xff00ff00) (L 0xaabbaabbaabbaabb) (L 0x13001300130013) (L 0x333333333333ffff) (L 0x55005500440044) (L 0xf0f4f0f4f0f4f0f4) Z Z)) (N (N (L 0x3333333333333333) (L 0xfff0fff0fff0fff0) (L 0xffccffccff00ff00) (L 0x5555000055550000) (L 0xa8a08800a8a08800) (L 0xf0a0f0a0f0a0f0a) (L 0xfafafafaaaaaaaaa) Z) (N (L 0xeeeeeeeeeeeeeeee) (L 0xffffffff11111111) (L 0x303333303033333) (L 0xbbbb3333bbbb3333) (L 0xaaeeaaee00440044) (L 0x5511551155115511) (L 0xff00aa00ff00aa00) Z) (N (L 0xffff0000ffff) (L 0xf00ff000f00ff) (L 0xffecffecffecffec) (L 0xfcfdccdd00550055) (L 0xececcccca0a00000) (L 0xa0a0a0a0b0b0b0b0) (L 0xff55ff5500550055) Z) (N (L 0x8888888888888888) (L 0xffa00000ffa00000) (L 0xaa88aa88aa88aa88) (L 0xffffaaaa00000000) (L 0xff00cc00ff00cc00) (L 0xaa22aa22aa22aa22) (L 0xffaaffaaffbbffbb) Z) (N (L 0xffffffffaaaaaaaa) (L 0xffffffff00ff00ff) (L 0xf1f1f1f1f1f1f1f1) (L 0xffffffff55005500) (L 0xfff0fff0ff00ff00) (L 0xababbbbbababbbbb) (L 0xffff0044ffff0044) Z) (N (L 0xcccccccc00000000) (L 0xffffffff33333333) (L 0xffee0000ffee0000) (L 0xffaa0000ffaa) (L 0xffffffff000000ff) (L 0xeaeaeaeaeaeaeaea) (L 0xffffffff03033333) Z) (N (L 0xccccccccffffffff) (L 0xfcf0cc00fcf0cc00) (L 0xffffffff88888888) (L 0xff000000ff0000) (L 0x11005500110055) (L 0xeeeeeeaaeeeeeeaa) Z Z) (N (L 0x3333333300000000) (L 0xcc80cc80cc80cc80) (L 0x4c004c004c004c) (L 0x333333ff333333ff) (L 0x550055005500ff) (L 0xf0f50000f0f50000) Z Z)) (N (N (L 0xaaaaaaaa00000000) (L 0x2222222222222222) (L 0xffff005500550055) (L 0xa0a0a0a0f0a0f0a0) (L 0xa8a88888a0a00000) (L 0x1111111111115555) (L 0xfca0fca0fca0fca0) Z) (N (L 0xffaa0000ffaa0000) (L 0xffffffff55555555) (L 0xa8a0a8a0a8a0a8a0) (L 0xc0c0c0c0c0c0c0c0) (L 0xaaeeaaeeaaeeaaee) (L 0x5555005555550055) (L 0xff00f000ff00f000) Z) (N (L 0xaaaa0000aaaa0000) (L 0x550055ffffffff) (L 0xffeeffee00000000) (L 0xffaaff00ffaaff00) (L 0xeeaaeeaa00000000) (L 0xa0b3a0b3a0b3a0b3) (L 0xffaaeeaaffaaeeaa) Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xffaaffaaff000000) (L 0xaaaaaaaaffffffff) (L 0xfffff0f000000000) (L 0xff00ff00ffffffff) (L 0xaaaaa0a0aaaaa0a0) (L 0xffccff00ffccff00) Z) (N (L 0xa0a00000a0a00000) (L 0xfffffffff0f0f0f0) (L 0xfafafafafafafafa) (L 0xffffffffcc00cc00) (L 0xfff50055fff50055) (L 0xb3b3b3b3b3b3b3b3) (L 0xffff0050ffff0050) Z) (N (L 0xcccccccc00440044) (L 0xffffffffffaaffaa) (L 0xffeeffee00440044) (L 0x11001100550055) (L 0xffffffff0000cccc) (L 0xec00ec00ec00ec00) (L 0xffffffff13131313) Z) (N (L 0xffaaffaa) (L 0xffaaffaaffa0ffa0) (L 0xffffffffaa00aa00) (L 0xff00ff00000000) (L 0x11333300113333) (L 0xeeeeeeeeaaaaaaaa) Z Z) (N (L 0x55555555ffffffff) (L 0xcccc8888cccc8888) (L 0x30f33ff030f33ff) (L 0x5555550055555500) (L 0x55005500555555) (L 0xf0f5f0f0f0f5f0f0) Z Z)) (N (N (L 0xf0f00000f0f00000) (L 0xaaaaaaaabbbbbbbb) (L 0xffff00ffffff00ff) (L 0xa0a0a0a0ffa0ffa0) (L 0xa8a8a8a8a0a0a0a0) (L 0x111111111111ffff) (L 0xfca8fca8fca8fca8) Z) (N (L 0xffff000000000000) (L 0xaaaa000000000000) (L 0xaaaaaaaaaa00aa00) (L 0xcccccccc004c004c) (L 0xaaffaaff00000000) (L 0x5555111155551111) (L 0xff00ff00cc00cc00) Z) (N (L 0xffa0ffa0ffa0ffa0) (L 0xaaffaaff00550055) (L 0xffff3333ffff3333) (L 0xffaaffaaaaaaaaaa) (L 0xeeee000000000000) (L 0xa0f0a0f0a0f0a0f0) (L 0xffaaffaa00550055) Z) (N (L 0xfcfcccccfcfccccc) (L 0xaaaa8888aaaa8888) (L 0xcccccc00cccccc00) (L 0xfffff0f0fffff0f0) (L 0xff00ffffff00ffff) (L 0xaaaaaaaa000a000a) (L 0xffccffcc00000000) Z) (N (L 0xfcfccccc00000000) (L 0x11001100110011) (L 0xfcfcccccf0f00000) (L 0xffffffffff55ff55) (L 0xfffa0000fffa0000) (L 0xcccccccc88cc88cc) (L 0xffff0055ffff0000) Z) (N (L 0xfff0ff00fff0ff00) (L 0xf0fffff0f0fffff) (L 0xfffafffa00000000) (L 0x55005500000000) (L 0xffffffff00330033) (L 0xeca00000eca00000) (L 0xffffffffaaaa0000) Z) (N (L 0xcccc0000cccc0000) (L 0xffffcccc00000000) (L 0xff00ff) (L 0xff00ffffffffff) (L 0x22002200220022) (L 0xeeeeeeeeeeaaeeaa) Z Z) (N (L 0xbbbbbbbbbbbbbbbb) (L 0xcccccccccc00cc00) (L 0xa0a0a0a0a0a0a0a) (L 0x5555555555005500) (L 0x55005511551155) (L 0xf0f5f0f5f0f0f0f0) Z Z)) (N (N (L 0xa0a0a0a0a0a0a0a0) (L 0xffeeffeeffeeffee) (L 0xffffccccffff0000) (L 0xaaaa0000ffaa0000) (L 0xaaa0aaa0aaa0aaa0) (L 0x1111111111551155) (L 0xfcf00000fcf00000) Z) (N (L 0xff00ff00ff00ff) (L 0xaaaaaaaa88888888) (L 0xcccccccc00cc00cc) (L 0xeeee0000eeee0000) (L 0xcc000000cc000000) (L 0x5555ffff0055ffff) (L 0xff00ff00f000f000) Z) (N (L 0xffffffffcccccccc) (L 0xecececececececec) (L 0xffffcccccccccccc) (L 0xffb3ffb3ffb3ffb3) (L 0xeeeeeeee00440044) (L 0xa0f5a0f5a0f5a0f5) (L 0xffaaffaacc88cc88) Z) (N (L 0xffff0055ffff0055) (L 0xf0f0c0c0f0f0c0c0) (L 0xccddccddccddccdd) (L 0xffffffaaffffffaa) (L 0xff333333ff333333) (L 0xaaaaaaaa88880000) (L 0xffccffccff44ff44) Z) (N (L 0xffffccccffffcccc) (L 0x55ffff0055ffff) (L 0xfcfcfcfc00000000) (L 0x55555555) (L 0xfffafffafffafffa) (L 0xcccccccccccc0044) (L 0xffff111100000000) Z) (N (L 0xffffff00ffffff00) (L 0x5500550055005500) (L 0xffff000000550000) (L 0x5500550055ffff) (L 0xffffffff00500050) (L 0xeca0a0a0eca0a0a0) (L 0xffffffffaaffaaff) Z) (N (L 0xaaaaaaaaffaaffaa) (L 0xffffffffcccc0000) (L 0x3333ffff) (L 0xffffff00ffffff) (L 0x3300ff003300ff) (L 0xeeeeeeeeeeee0000) Z Z) (N (L 0xdddddddddddddddd) (L 0xcccccccccccc0000) (L 0x1111333311113333) (L 0x5555ffff5555ffff) (L 0x55005533773377) (L 0xf1f10000f1f10000) Z Z)) (N (N (L 0xffffffff) (L 0xfff00000fff00000) (L 0xffffffff000f00ff) (L 0xaaaaaa00aaaaaa00) (L 0xaaaa888888888888) (L 0x1111115511111155) (L 0xfcfc0000f0f00000) Z) (N (L 0x1111111111111111) (L 0xeeeeeeee00000000) (L 0xeeeeaaaaeeeeaaaa) (L 0xf0f0f0f0f0a0f0a0) (L 0xccccccccffccffcc) (L 0x55ff55ff55ff55ff) (L 0xff00ff00ff33ff33) Z) (N (L 0xcc00cc00cc00cc00) (L 0xaaaaaaaa) (L 0xffffffffa0a0a0a0) (L 0xffc0ffc0ffc0ffc0) (L 0xf0f00000f3f33333) (L 0xa8a00000a8a00000) (L 0xffaaffaaeeaaeeaa) Z) (N (L 0xffffffffffff0000) (L 0xf5f5f5f5f5f5f5f5) (L 0xee00ee00ee00ee00) (L 0xffffffff0000ff00) (L 0xff33ff3300000000) (L 0xaaaaaaaaaaffaaff) (L 0xffeeccccffeecccc) Z) (N (L 0xffffffffff000000) (L 0x3300330033003300) (L 0xfcfcfcfcf0f0f0f0) (L 0xff33ff33) (L 0xffff0000cccc0000) (L 0xccddccdd00550055) (L 0xffff1111ffff1111) Z) (N (L 0xff11ff11ff11ff11) (L 0x5f5f5f5f5f5f5f5f) (L 0xffff111111111111) (L 0x550055005f005f) (L 0xffffffff00550000) (L 0xecececec00000000) (L 0xffffffffc0c0c0c0) Z) (N (L 0xe0e0e0e0e0e0e0e0) (L 0x550055) (L 0xffffff00) (L 0xf0f00000f0f0000) (L 0x3f003f003f003f) (L 0xeeeeeeeeeeeeaaaa) Z Z) (N (L 0x5f005f005f005f) (L 0xe0a0e0a0e0a0e0a0) (L 0x3333000033330000) (L 0x8888000088880000) (L 0x55115500551155) (L 0xf1f5f1f5f1f5f1f5) Z Z)) (N (N (L 0xffffffff00550055) (L 0xffffffff0000ffff) (L 0xffffffffff550055) (L 0xaaaaaaaaa0a00000) (L 0xaaaaaaaa00550055) (L 0x135f33ff135f33ff) (L 0xfcfcfc00fcfcfc00) Z) (N (L 0xff000000ff000000) (L 0xf0a00000f0a00000) (L 0xf000f000f000f000) (L 0xf0f0f0f0f0f00000) (L 0xccccffffccccffff) (L 0x5f5f5f5f005f005f) (L 0xff111111ff111111) Z) (N (L 0xffccffccffccffcc) (L 0x44004400440044) (L 0x135f135f135f135f) (L 0xfff0fff000000000) (L 0xf0f00050f0f00050) (L 0xa8a80000a8a80000) (L 0xffaaffaaf0a0f0a0) Z) (N (L 0xfffffffff0f00000) (L 0xfcf0fcf0fcf0fcf0) (L 0xeeeecccceeeecccc) (L 0xffffffff00110011) (L 0xff88ff88ff88ff88) (L 0xaaaaaaffaaaaaaff) (L 0xffeeffaaffeeffaa) Z) (N (L 0xf0f5f0f5f0f5f0f5) (L 0x3377337733773377) (L 0xff22ff22ff22ff22) (L 0xff000000ff) (L 0xffff005500000000) (L 0xcceecceecceeccee) (L 0xffff333333333333) Z) (N (L 0xeeaaeeaaeeaaeeaa) (L 0x88cc88cc88cc88cc) (L 0xffffff0000000000) (L 0x5500ff005500ff) (L 0xffffffff005500ff) (L 0xecececec004c004c) (L 0xfffffffff000f000) Z) (N (L 0x1155115511551155) (L 0xffffffffffff) (L 0x333333333333) (L 0xf5f0f5f0f5f0f5f) (L 0x50005000500050) (L 0xf0f00000f0f03030) Z Z) (N (L 0xeca0eca0eca0eca0) (L 0xf0f0a0a0f0f0a0a0) (L 0x33333333ff33ff33) (L 0x88cc88cc00440044) (L 0x155015501550155) (L 0xf3f33333f3f33333) Z Z)))
def p9u4d0 := pageBank E 13 1 9 (L 0x1fc)
def p9u4d1 := pageBank E 12 10 14 (L 0xff0ffb3bee77b77eddbbe76c7eb57ed5f3)
def p9u4d2 := pageBank E 11 45 23 (N (L 0x501ff4a03be9413bd281dfa503b74a0e769403f5280ff2501de4a09dc940ef9281db25073a4a01f8800afd0001fa) (L 0x704e740077e821cedf00fdae01db5c09d6b80eed701d9a080fd6303fa8607750c276a183bd43076a861ce50415f3) (L 0x5fb081ff6103bec007fd04277b981ef53039e820eddb80ffa701df4e09de9c07dd380eba) Z Z Z Z Z)
def p9u4d3 := pageBank E 10 41 31 (N (L 0x10504ee541303de6826073c88281db200000bf540e03fe681c077c803805ba105073a420a01f8a80607f4802805f2a0700b64001057c80140efc800003fa) (L 0x83b7401c0176843807ed08700eda10e04eb421c0766800602f5080c0fea10181dd400303fa440613b5080c1daa30701fd22030e72841407f908280ef2) (L 0x80ffa00101df400103fe800413bd084c0f7a10981cf420e03ee841c075d0838273a) Z Z Z Z Z)
def p9u4d4 := pageBank E 9 7 29 (L 0x41303de60981cf38080fe940607f480203fe40101df200005f9)
def p10u3d0 := pageBank E 13 1 9 (L 0x1fb)
def p10u3d1 := pageBank E 12 30 15 (N (L 0xabf60fec6ed97fb1ff43be93fd277a3bf476e9cfd39da0ff41fa8afd15f2) (L 0xdfdd3fb47f6b7ec4fdc7fb43f777ec5edebfb9bf6a7ed7fdb1fb) Z Z Z Z Z Z)
def p10u3d2 := pageBank E 11 267 27 (N (N (L 0x882be416057c81499f913015f20802be42e057c80a0ae90d415f21302be40a61fc82e0af906015f2051bbe442057c8be0ae90f815f2) (L 0x803b742e076e80a0eed001e7fa00217f417076e8300edd0a81dba0083bf401076e80c0eed02c1dfa0022bf40034fe81c89fd00113fa) (L 0x3c7e800f5fd0016bfa00067f4001e7e800e6fd001edfa003a3f41602f6c2005ad800dbda) Z Z Z Z Z) (N (L 0x1502be401057e8020af9028ddfa001bbf400217e80c0aed01815d22f82bb4002ff68160af90007dfa0503bf20a01fe41a0af90a415f2) (L 0x84ef4135cdea3a13bd018275a4904eb40b09de826eabd440277a6504ef40d077e8520edd0441dba0203bf423077e800f4fd000c7fa) Z Z Z Z Z Z) (N (L 0x882bf416057e8080afd01015f21182be4004cfe8980afd00099fa1702bf405057686a0afd09815fa0a02be40061fe82e0afd06015fa) (L 0x2e7f4008efe80092ed02c27fa003abf400887e800cafd0a4277a0884ef41609de80813bd08c277a2404ef41709de83013bd0a8277a) Z Z Z Z Z Z) (N (L 0x800fd42e01fa80a03e505007ea01affd49501fa85403f500407ea0199fd41a01fa80c03e500c89ea0181fd20001fe41a0afd0a415fa) (L 0x8e01df40603b6816077d0cc0efa0395df49c03be81a13bd05827fa00123f41009de85c13bd014275a1a84ef42609de82813bd00427fa) Z Z Z Z Z Z) (N (L 0xc00fd40101fe80067fd00035fa0300fb40b01fa80044fd00c0ff90184ff203077e41a03f50a407ea0880fd40401fa84603f500c77ea) (L 0x581ff40019fe80057fd00139fa0801df42e03be80a076d0d40efa1301df41403be80e327d05c0efa0c01df42a03be802077d01c74fa) Z Z Z Z Z Z) (N (L 0xb873b4180e768541ced00439da05873b4005ef681a03fd05807ea000eff40501f686a03f509807ea0a00ff4005ffe80095fd05c07ea) (L 0xb01df40403be846077d0400ffa1701ff40503f684c07fd0500ffa000cbf41703fe85407fd0040ffa038ebf4001d7e8011cfd0180fda) Z Z Z Z Z Z) (N (L 0x3483b740e44ee8b40edd00439fa06873b4290e768221ced05839da02073b4230e768201ced0b839da1a873b4260e768281ced001efda) (L 0x84bb601017e80002fd0580ddb0201bb6170376c3006ed8040ddb001bfb40d05fec0a0bed8001ffa0681df42903be82207fd0440efa) Z Z Z Z Z Z) (N (L 0x16bf40d076e82c0edd0101dba1183b740e7a6e8c60edd0141d9a1a83b7426076e8280edd039e7ba4283b740607668160edd03915ba) (L 0x52bf40074fe800fefd00061fb0030bf400117e8014ffd03403fb00827f60104bec2201dd80409fb00813e601065ec000cbd8040bdb) Z Z Z Z Z Z))
def p10u3d3 := pageBank E 10 411 35 (N (N (L 0x4a82bf22e0a01fa400340afc800f807e9000003ff2000a7efc930520a7900029f9f2160282ba420050554844146ed90038c15f20021267e41a3e057c8147c0ae90c0f815e2) (L 0x160181dd20a0303f64980607f48a00c0ff900018cbf22e0303fa4040607fc800680ff9060181fb2160303fa4000019fc8012007f9006500ff20c0307764000022fc8000debe9) (L 0x60395db4029c03bc8002619fc8b014275a0024016b40048135e8009014bd06804277a0024007f4020509d68000413fc80001bffa0002ae6b40000857e8000292ed0000205da) (L 0x951f400015aee800023cfd0000479f20106012e60001335e8000066bd00004dbda0109013a600017c768001202fd0002404fa010200be4000800fe80010017d00030057a) Z Z Z Z) (N (L 0x2603bf20063057e414140eec8021415f9002103bf20c0a077657c140eec8002915f9002d02bf2000a017e4001c02fc8000005f90d0500ff20a0a01f64d41403f48030c07f9) (L 0x7f00ff2003001fa8000602fc8b01807ca00030efb42e0601f28600c03e500018cfda000d01bb41a0b01fa800163bf50282c07ca0006913f4000522768003044f50000151fa) (L 0x1038e974010f03ba8006c077d000d80ef2170301db4300603b68040c076d0301c74da050581db41607193e81466076d198500efa330301db4163303ba8040e577d000e8aefa) (L 0xaffe800012bfd00002c1fa0002867b400057b568002c6ded00040db5a00000e3f400013c7e8000254fd00824a8fa) Z Z Z Z) (N (L 0x4c0302ba42e0605748600c0ae903028ddd25f0202ba4025f0574800be04ed00004bfda0d0582be40a0b05748001a3efd000147dda000c0fbd41a0a077e410140efca60281df9) (L 0x104873b402090e36844021ccd0081039da0102073a4020c0e56800181cad00005efda0000d0fb41a0b0e7680008bded000057bda00019e3f22c0501f28000a3bed0005077fa) (L 0x100281cb40a0719168980e323d0a01c647a001801df4020c039e80018073d008140eda01038c9f4021203b68040e347d0000468fa00038d1f400001a3e80404077c800080ef9) Z Z Z Z Z) (N (L 0x4c0082be4020c055c800180ab90081415d2010902ba400e3057e800020af900044ddba000038ff4000000fe8008404f90201815d2002601bb4020605748000c6eed0b01815d2) (L 0x160303b340806076698c0c0ecd0682c1dba050583b34000e796e801c20edd03039159a008603b74d20607668101c89d92d0181d9a003803b54001c017e400601ced0680439da) (L 0x40301db4020603f68000c3aed0682c0efa050581fb4000b197e8001e07fc8001467da0019853f4003303768001633f5000a4aefa000095ff400062bf6800029cf90001d6efa) Z Z Z Z Z) (N (L 0x5067f2004c14be80000fcfd00029d1f9160282bb4000a74fe400600af90002985f9000508bf20204057c8009801fd0680415f2010482be40209053c844020ad90000533f2) (L 0x10303b340000797e8001e0efc80001c3fa000322bb40000867e800d206ed000041dba0002227e400112d6e800b406ed00000e1ea004703b54c604072e8580a0ecd428141d1a) (L 0x10281fb40001197e8042407ed0000469fa00000d3f4020203fe4000407fc8081c75ba001b01ff4003603fc800083a7d0000475ba000043fd400001b7e8000036f90b0180eda) Z Z Z Z Z) (N (L 0x2a0181fd2020303fa4680607f48181c75e900018ebd20c0303f240c8807f48003407f9000280fb2001401fe4002e03f48000407f9000006bf2000601f640000fdfd000296bf9) (L 0x42816b40030076e834020edd008241dba0104839740204076e804080ed90018c03ba010603a74000c074e8040a0ecd008481d9a040303bb40063037685c0c0ecd0c0181d9a) (L 0xbff400005bfe8580a076d080140f5a00028cab40026195e8002832bd000c00ffa0d0081df4020903be8440207dd088040eba010201df4020403bc8041807bd000300f7a) Z Z Z Z Z) (N (L 0x40300f940c031df28040c03e50300ccfca1a0300f941a03227a8140644e50006889ea005400fd4220303fa40c7607748800c0fe92e0181fd20a0303f24500607f4ca80c0fe9) (L 0x6f84ef4010a09de8580c13ad02018275a170304eb4300609d68040c13ad00a48275a008104eb4900b09de8025813bd00424277a000739bf20000477a800c6047d080141d1a) (L 0x3067b400061e768000040ed8001985da000308bb402040374c000c02ed00058dfda00021bfb4001737f6800306fed00004dfda00059e3f4000b36f68001a0ffd000141fda) Z Z Z Z Z) (N (L 0x1e00fd2003301fa414063be508014074a14018efd41a0101fa8041203f50082406ea110080f54020401fa8040803f100830076a000600ed4020501f28042403e5001a407e9) (L 0xd0584ef4004805fe8141613ad0003c27f900004b3f4000084fe8006013bd00824277a010484cf4220109ce8040813bd008102772480084ef4021209d680002ebbd00001d77a) (L 0xf006f4001201768000228ed0003405fa000880b740004017e8000802f90002005fa0000023f40008013e80000087d0001405da000f00af400000f5e8005002ed0000405f9) Z Z Z Z Z))
def p10u3d4 := pageBank E 9 215 41 (N (N (L 0x1002fc800000047e400004009f200000010f900000a02ec80001e015e40000300bb20000a005d90000014dfc800000a5fe400d1f00fd20028f807c90000343ef480000d07fe40000283fb20000005ff9) (L 0x5e07fc800a0b19f280001983fd2000008aff90004cc073c800066039e4205038c8b40040040ef9002002347c80000800be40000401df200002068f9003004073c80240203b64002038d1f200000868f9) Z Z Z Z Z Z) (N (L 0x11c0af48000002cfe40002618df200000299f902140a0aac900c0a077440007082bf20001c015e900000002fc80004c017e40000402bf200002014f900003c0abc80005f017640000680bf200001005f9) (L 0xa802fc8004071d6e40002c81ff201b1640ff10000043adc800036023c80001b31ae40000d989d200006c59f884080603b480060101fb20000d80dd2000000c5ed000a0b195680050781fb200003c65f9) Z Z Z Z Z Z) (N (L 0x4063ad4800000607a4c031d81d9210300c0fc9d0180607e4800c031d724a032201f9205400c0fe9005c0c03e480001a037640009582bf200282833d900000038fc80000a997e40002002ba40000f845e9) (L 0x8347d0000041a3c80090101df21020080ef100300407bc80240203f64000010d3f20068080ef900440407dc80220203ae40040101df20040080ef900140407ec803c0203de4000010cbf20140080fd9) Z Z Z Z Z Z) (N (L 0x280c760764c00a0303d268031d81dd210480c0ee988040607d484180303da400c0181ed210280c0fc908480607e48002031a7a4000018d3d200000dcfe9080c0e3ad4806c0303fa40360181fc20003000fe9) (L 0x2402ec8000004c768001030f3a400201805d20004086fe900000f3c7e4000079b7b20000e00ff9083008073900026603de40003301ef2000814655a08480807690000091a3e8001020d1e400002003f9) Z Z Z Z Z Z) (N (L 0x282c0607e48000050cf6400003067b200001845d900146603e480661401fa400101953d210480ca8e900047803f484180401d882120200f840030f007c900cc0c03e484080601f080690300f9200000d6fe9) (L 0x10097d001001023c800c0200ae400901005d200000478fc80003c017e400802009e400400868f90000102c75000008023e800004011e40001b405d900001202fc800009013e40010200be20000300579) Z Z Z Z Z Z) (N (L 0x800ecd04080607648000031c3940470181d8a00005e0edc800c700762820c02072a400010007ca0014163be5580a0303b24005018cab200a00c657900c00607f480000073fe6c060181d9200d0180fd9) (L 0x541a3e8001060f2e4000810cd720004243ce90002047c7480092a009f20008f005f1) Z Z Z Z Z Z) (L 0x282c0e322d14163303b280020395df200284c335901200205ad000048017e40006f816b400024805d901200a0bad00004807fe42120204ea4000100275a08100c13a9041804074c82120203b240002380dca) (L 0x1404076c803c02039e4002038c9f20140080ed9015004077c800054013e4002038e9720001640ef900d98c0739006cc403b480001b0d1e401b1640ef1000080076d000c0203b640360301da40003140eda))
def p10u3d5 := pageBank E 8 36 41 (N (L 0x28080e322c806d4e039c4000040d9e20631640e710310b207688000591a3c40062c81da20004040e5a0002a0076c840c3c01f04009018d1d200031407c900000cc0e4800008163a400004011f200201805d1) (L 0x103c7c801804015c40120200ba20030f005d10810cc0738b00802039c64040101da200200868f100140432ac8000082a3e48060101da2000002035a00141e32ac800a3307f2400004025f200400408f1) (L 0x20023c7880183c015c40121e00ba200002292e9) Z Z Z Z Z)
def p10u3d6 := pageBank E 7 1 27 (L 0x5440e59)
def p11u2d0 := pageBank E 13 1 9 (L 0x1fa)
def p11u2d1 := pageBank E 12 33 17 (N (L 0x14fd297ea43f487fa17fd0c7e8abf403faccfd20fe81bf40ddaa4fd0dfe82ff407f9) (L 0x1ffd14fe847f523fa64fd15fe85bf409fa23fd087e8bbf40bfa05ed6efe8d7f44dfa) (L 0x1bfa) Z Z Z Z Z)
def p11u2d2 := pageBank E 11 366 27 (N (N (L 0x1afff29501fe42e03fc85c07e90c00ff22a01fe40203fc80ccff90d00ff2000d7e40c03fc81807d90d80fd20b01fe40644fc8007bf9) (L 0x853f45200fe80212fd00425da0004bb52600fe80239fd00073fa23007f401487e88601fd10c03ba0085ff41800fe8022afd00455f2) (L 0x17017b42d02f683a05ed001b9fa00633f400ae7e82c35fd000edfa1a813f4051af68019cfd23c6bfa0023ff4263afe80075fd0981bfa) Z Z Z Z Z) (N (L 0x1480ff21101fe45603f485807f90200ff22301fe4063bfc800d7f90800ff22e01fe40a03fc81407d91a80ff22601fe42803fc94807f9) (L 0x813e42300fe8020cfd00019fa00832f400065e9bc01fd001bdfa00843f401086e85c01fd0040bfa00817b4dd00fe80235fd09803fa) (L 0x83f41602fe82005bd0005bfa00077f40d02f683e05ad0a40bda08817b42002f680a2bed0580bda02813b42302f682005ed0400b5a) Z Z Z Z Z) (N (L 0x5853f45205fe8169ffd0013ffa0011bf40b0bfe8300bfd00417fa058dfb4001bf681606ed02c37ea0583ff20007fe41a03fc87c07f9) (L 0x6807f41f00fe80209fd00013fa00825f40004be8d801fd000d9fa008a7f41100fe82201dd00523fa32007f40115fe82c01fd00409fa) (L 0x11843f40054fe85cb0fd00161fa006cbf42e06fe8c82efd0585dfa17013f423177e85c71ed000e3da00277f42e63fe800c7fd1900bda) Z Z Z Z Z) (N (L 0x682ff41f05fe8520bfd04417fa0593ff40027fe8162bf505817fa05813f41005fe85c0bfd01417fa0282fb40b677e81635fd09817fa) (L 0xc017b4180a7e8309bfd00137fa23063f418117e40022fc83455fa088abf416157e8082afd08c55fa5a0abf4005a7e80a2aed002b3fa) (L 0x87742340fe80081fd1b047fa119cbb400397684629fd04447fa11813f423027c846047d03421fa13843f40013fe82c10fd04009fa) Z Z Z Z Z) (N (L 0xa81b34560376800d1fd29009fa00607f401527e81a1bfd04437fa0206ff40059fe80a1bed05037fa0c06fd4010dfe80120fd01837da) (L 0x1185ff4050bfe80a17ed0021dfa006abf4170a7e8c017ed000c1da1805ff400187e81a18fd0033bfa08863741815fa84618fd0600bfa) (L 0x29fb400ba7e82d27fd0031bfa0b13bf400277e82c0dfd07c2dfa0b067f2000cfe43e047d0a408fa08813f421027e80021fd08409ba) Z Z Z Z Z) (N (L 0xb01bb404037684606ed25c0dda0801bb42e037686a06ed0980dda0a01bb452037680024ed05c0dda0c01bb42a037680206ed0540dda) (L 0x894bf416297e8018bfd00101da001f3f400d87e80182fd001b1fa21a47b443027e80047bd0020dfa21a43b40d0bfe800e4fd05c09fa) (L 0x237f41106fe83e11fd04453fa088a7741114be80123fd00307fa00367f400c77e80079fd03457fa088aff400435e80083fd00107ba) Z Z Z Z Z) (N (L 0xb01bf404037e80097fd10c0dda0b81bf418037e80206fd0002bfa000577441037680056fd0340dda0f81bb429037682206ed0ac0dda) (L 0x15853f4160a7e80814fd0509bfa00137f400d6fe82014bd01429da1a853f4260a7e800d4fd05049da0a3fff4a00a7e800a0fd001b7fa) (L 0x1620dfd00163fa4b037f4004b7e801a9fd00093fa00343b4003f7e800c9fd07c1b7a6a8a7f4006afe8007dfd0451bfa) Z Z Z Z Z) (N (L 0x8ab7401017e40002fc8035ffa0035ff401667e8016bfd0014dfa17107f400697e88205ed10429fa0046bf40120fe8009afd1900dda) (L 0xf89af411137e82c26fd09809fa1189bf4008dfe84c5eed000bdda13177f4002efe84c05ed03429fa0f852f4290a7e82214fd19029fa) Z Z Z Z Z Z))
def p11u2d3 := pageBank E 10 753 35 (N (N (L 0xb0b80fd2001a05fe4006e03ec8680c89f90501913b22e03227a4003444fc802a007f900068f7f200111efe4007a04fc800147bd9001e853f20000357e400023dfc800f40dd9) (L 0x89aff2002701fe4015203fc800023df9003880fb2009d01fa4005a03fc8007407e90d0280fb23e0501d64440a03ec9001407d9051580f922c0501f64140803ec9181407d9) (L 0x180a81b3400061ff64582a06cd0a8100d9a152d81a342a7b0366a4c2a06cd008540d9a15030ff32016f03768012e56ed005b00dda004981bb400152b768002a56cd00019f3d9) (L 0x4009f20000043e4002002fc800b805f9000280bf200050176401ba02fc800d405f9001300bf20014017e400a402fc8000a73f9000f00bf2001e015e4012002fc8010c05f9) (L 0x13807742c01086e8042004d9002c003fa00009c7b4000163fc9900205ed0008003fa00168077400010efe8340205ed0f8040b5a0104817b4020902b68440205cd100040bda) (L 0x50013f400005f7e400a419fc8005901da0023812f4004748568000073fd003900bda0039817b4000039f68002e8ced0018009da000061bb400600a76800008ced001fc2fda) Z Z) (N (L 0x150300fb22a0601e64180667ec8d01807d9000d01bb2016403764343603f48886c07e9040d80fd20a1b01f24503603f48086c07e9000d06fd20c1b01f24341603fc8282c07d9) (L 0xc03ff2000107fe4005e0ffc800005ff9000303fb200a307f6400360ff4800f81fe900d4037f2007e01fa47c1a03bc801f407e90d1580fd2222b01fa47c08037c801ac1bf9) (L 0x4819b4220103668040806ed008100dd2010601ab4000c03568000224ed000e40dda011501ba4020601764000c02ec8a8100dda002d81ab4007b03768000206ed0a85c0d9a) (L 0x11400bb200012c7e404b402f88003405f9000f80bf20029017e4002202fc8024405f9003200bf2002b017e4002c02fc8001005f9001180bf2000276fe4001002fc8000011f9) (L 0x110083274020c025e8041804b900830a15a0006186f4000c14de8001804bd00030a15a00cf832f40001065e8016401fd002c802fa0000c67b4002700fe8041210dd0082420ba) (L 0x1f13010f40000ca7e8002c5eed00044bbfa000b177f400490a5e8014e14ed0013829f2000a067f200270a5e801a804fd00000197a00003c3f200247ff680028befc8007d417a) Z Z) (N (L 0x110300fb2560601f24580c03ec8201807d9970300fb20c031df6400d606ec8801807d92e0300fb2280601f65480c03ec8009007d9170300fb22e0601f24600c03ec8081807d9) (L 0x883ff2002b07fa4002c0ffc800101ff9002583ff2000025fe400200ffc800b81ff9000283ff2000507f64006a0ffc800981ff9000a03ff2005207fe4034e0ffc8005c1ff9) (L 0x8701bb4001712768006006ed001002fda002001bb4000020768443006cd0c0ac0dca000c093b4300611764000c22ec802d00dda0d0081bb4020903768001206ed008240cda) (L 0x4005f2000c017e4041802bc800300579006f00bf20210016e4040a02ec8f0040579010900bb20012017e4002402ec8049805f9001c80bf20046017e50c0202dc8090805b9) (L 0x1100813640221026c8000281dd00004e5da2300813e41a01065e800120cfd0002418fa0000987f4020c027c8001a0cbd00824197a0004832f40209061e800120c3d00830c37a) (L 0x2d0801634000529f64004a05ed000803bda100e816b4002d0ef68000a31ed0001517d9001a867f20000af7e80000b6fc801d808fa00004dbf2001647fe8000129fd0009833f9) Z Z) (N (L 0xd013f200230d7e4003405fc800680bd9000d053f2001aadfe4003417f48006035b9000086bf22e0601fa4002a03fc8005407b9000d01bf21a0601f647c0c03ec9481807d9) (L 0xd0581bb4004f03768001624ed0682c37ea050586f941a0b07fe4009e0ffc8012c17f9050583fb200ce07fe4013e0ffc800bc17f9001b83fb2000d07fe4003e0ffc800a41ff9) (L 0x4081bb446040374a5c08066d0009c0dda2e0201bb4009d037687c4c06ad130100dda003e01bb4001f12568005624ed0005849da0002093b400101256801c806ed0b8100dda) (L 0x1060aae402121574804122a5d002d003ba0d0080bf20209017e4001202fc8082404f90004809f2006c017e4440202dc8081005f9010200be21001017e4001001fc8400404f9) (L 0x48bf4008300ee80002a7ed000032dfa000093be400010cfe40412047d001b009fa1100813740221026e8000221dd0f80408f20104811e4d801027c800d804f9008a408f2) (L 0x1f08816b40005647680000a5ed0b0149dda000293bb43e1602d68580a19ec8001433d91f02810b41a1002d689c2005ad0009c0b5a2008016b42c1002d68400a04ad118400b5a) Z Z) (N (L 0x600ef2021001ee4040a03fc8081407d9010900fb2001201f64047203f4800e407e90035007f2021701fa45c0667d48005c07e9000686bf2001a8ffe40001b1fc8006857e9) (L 0x197f2000b117e400024ffd0082c09f200000c3f4000b1cfa800029fdd0002c05f90d058dfb4004f1bf68001711ed000586fda001b813b400370bf68003037ed000046fda) (L 0x3e7f200490376800fc06ed001f40dda004301ab40000b8f68589c06e9001380dd21603067b200060cf64a408066d088100dda210201bb4002103768840806cd000840d9a) (L 0x4600813e400ab00de80002a1ed00004cbf9006c007f4004700de8000306f92180412ba4300a47348601026c8008e019d00004c1da0000a6fe40001117e400122a7d0082454f2) (L 0x6d006f4000167f6800d809fd00004eff900001dff2000146fc844028dd90883403ba1f0880774220104ee84402095d0048c03ba006c807f40000cc7e8000279f900218037a) (L 0x40811f400100cfe4004e047d0000243fa000b2a7f4002e0cfe4002c71ed00002e7fa00003eff200053cf68000a19fc80000a7f90000097f4000018fe800008bfc801240b5a) Z Z) (N (L 0x230b80fd20a1701fa4142e03e48b85007e9600b80f92601701fa4340203fc8082407f9010480df2220101ee4045603f48081007f9010200fe2006b00fe4001803fc808300779) (L 0x160282fb40a0b02768400a0bad1681417da1d0282f94004f677e8001715fd001d817fa003a82ff4005e05f6800165df90002c9bfa00059f3d4000d237e8002246dd001180bda) (L 0xa813f400002dde8002a17dd000602bba00000fff200160aee8002a04dd00054b73a000a9ef7400930aee8000215dd000547fb9005301bb4011a03768002a41ed00054839a) (L 0x943b4021509668002c12ed0004809da000084bb400ad00fe8015a017d00494037a00048e7f400091cbe8047204f900004d1f9001c813f40000347e4012801fd0025002fa) (L 0xb1068077400b100ee8012c01fd0000155fa0000927740001687680002c9f90680412fa0110827740001027e8000204f90000413fa0104985f4022104ae80042095d0000412fa) (L 0x65ff401270cfe4009c19fc800588bf90006867f2001f0cfe4034419fc800031ff90019867d200450cfe4000045fc8012408fa00119dff200813976800e404ed0008c43ba) Z Z) (N (L 0x40a00ff2284d01fe4009a03fc8a00c77f90035853f2201401de4142803ec8035007f9141200fb200cb0a7e4010003ec801f007e9001800ff200000d7e4342e03f48b81007e9) (L 0x1206fb430060df28040c1be900002edfa00059fbd4000b3efa834162bf50002c33f9001382ff4001d05fa8340a0bed0f814175a110282fb4400505f6814164fed0282c57ca) (L 0x16907b40000c57e80002a6fd00005a5fa0120817b40000c2fe8008202fc8001535da0000563f400014d7c8000c19fc8011c0d5a0000103f40006117e4040806f90001805f9) (L 0x977e402040a7c800024dfd0036c03fa0000a03b40212027c8340212ed0082425da000484bb40209093680012126d08804259a0109013b4021202748041812ad00030255a) (L 0xc197f2009b117e4008c22fc80060f5f9000688bf2002b117a4004622fc800025bf9000288bf2000511764002822fc801a445e900114d7f2007a117e400007afc800a833f9) (L 0x41ff400005c7e4000199fd00002effa00003ebf20000cd7e8003e96bd00002ebfa0008b5774002946be8000074fd00000e9ba0008a1af4012241ee8000187ed000020bda) Z Z) (N (L 0x5018efb2006b02f64400a03ac9681407d91d0280f92018002f6400ec03fc8023c07f9003a80ff2005e01f6400ba03fc8685007f91f0a00ef2221401fe4ac2803f48b05007f9) (L 0xb47f400a4017e414081bed0205037f2002686ff422180dea8003622f48081037f20059807f4001b017e4024004fd0000003fa00003c7f21a060df68100c1be9002cc0dda) (L 0xb80bf20018017e4005402fc8000405f9002100bf200029c7e4005002fc800a005d90001163f200002c7e4013c02fc8016805f900004dff200d700ee8019802fc8000311fa) (L 0x1600817b4020502768040a04e9008300b5a0006016b4021002d680420058d168040b9a010e817b400dc00fe800ec01fd0000341fa003a807f4222600ee800031bdd00004bdda) (L 0x300c3b400171c7e4001a30fd000c229fa0018013f40030027c8000a30ed000c0ffda00180e3f200001c7e4005a18dd000603bea110c017345a1802e68603a05e50886029ba) (L 0x3571f9) Z Z))
def p11u2d4 := pageBank E 9 720 43 (N (N (L 0x8060d80f8200481b01f2408183603e0800d01837c900370b80f9200001a1bf6400147a04ec801e81029f100001e937f200006a027e400047a04f880068f40dd9003d0201ba200003d127640000d406ec80008f40dd1) (L 0x4b0283fb200004b02f6400400a0fac80168141fd9001d0283f920000a207f64000000a2ec80001d81ff900003a83ff200005e07f6400009a0ffc80001f01fe90000d303ff200017907f6400000169fc80008101ff1) (L 0x4503067a20000450374400000cfbec8000124495a00000044fb40000240cf6400004e24ad0000002ddda00000044bb40060040374800000c38ec800001931d9000020013b4000000b6f6800008098ec801581845c9) (L 0x11821f20010ae013e40020580274800401004f90000042b9f2000131043e4000010297c800002058f90000040b1d2000008023e400035c087c800009c05f900000020bf20000b0017e40000e202ec803201405d9) (L 0xe50400572001001163a4002002047c800400408f1000d0600af2000061017e400300802f880048300579000906008f2041804015c40020020cbc80040041879000c3080af2001804015e400300802b880040300579) (L 0x710e3f2000000717e400000a38ec80005fc71d900000c14f7200001818fa800600a53cc80168603b8a0018028c79400001d117a400740a22e4800054845e90000b408bd200000d3d7e400000a7aec8000002b5f9) Z Z) (N (L 0x170300f92001a1a03764006a3e06ec800d0ac0dc9001a0201bb200001a1276400682e06e4800c0680d9900150d01b320000d60376428103603e4840a06c07e1004d0d80fd204081b01f840068081bf48d0306c07c9) (L 0x2bff200007e07fa40000fa0ff480068ac1fe90000d083ff200001f25be400004e0ffc800000321f900000e83fd2001a0507f64007c0a0fac80088141fd900200283fb2000a2b07f2400580a0fec80028101fd9) (L 0xaaeb72000215026c800002a02dc800a8107fb9000025057720000931fee400002abbdc80001047fd900152d90634000015c26680054823fcc8000019f5d90000005cbb4009c060cf4400588a06e8801981833c9) (L 0x157f20000720176400034a02bc80005f405d900005700bf200102c017a400005802f4800001005f9000806809f200000876fe40000102cf4800000059e9000004035f200001f043e40000102b7c800002009f9) (L 0x12a813e2000255017c400000255f8807282003b90008008b3d2000001167a400201a017c800002013f90011040077200220800ae400200204f8800402404f9100102009e20010ae00be4002002097c800002012f9) (L 0x22fbf20000800cf64000000bcfc800001579d900000040fb40000735e76400000157ed00000c119d20000300e3b200607f0274800022838fc801801071f10000710c3f200007f1c76400001a38fc800001071f9) Z Z) (N (L 0x35893b200202401d6400008003ec80000680dd92e040300f92002e2401f2401002e03e4810201807d100390300f9200b60601d6401ec0c03e4950b81807892a5b0300e3254f60601e2403582a06cc970300ccf89) (L 0x1b867b20000371176400046e04e900000dc05d900005782ff2000a4f07f64012c0a0bec800028817d900008a83ff200000017fe400005e4ffc80068dc1fd90000258dfb200011107f6400005e37ec80002bc1ff9) (L 0x507f200004129f6400000140fc800000285f900005300bf20000d2017e401040a02ec800081535d2000000263f2000806017c400002a22dc80000107ff900000012bf20000181fee400002a19dc800005583b9) (L 0x213f2000049016e40001a002ec800032405f100000064ff20000d9017e40000f202f88000218057900004180b720000a70176400000167fc800000275f900210200b72000021016e40000aa04fc800015405f9) (L 0x42007f2001a09013e400841202dc800002005f9000000023f2001261013e4008412025c800002004f9000000021f20000da015e400019e02ec800481004f9000000957f2041204013c488040802d8811081005b1) (L 0x10095b400202502d680080201dad00000b44bda00000e94fb200002018f6800005a31ed00006ac0bd9001002a2eb2000005b1f6400011e19fc80000027ff900002f067b200005d0cfe4000008f0fc800000261f9) Z Z) (N (L 0x200d017b200341d02f2400542e03d4800a96c073900153d80f520000d60aee400002a1adc803f01807c9007d0300f92004e0601f6400023c06ec804e81807c9007c0300f92003e2401d6400ac4803e4800209007d9) (L 0x505867b2004e0505d6800141653ec801281417ca00200e82f94005a1d05f28000016b6fc80089180b9a000006997f200001132ee400000a65ec800000071f900002780bf2001604017c40000100bfc800002016f9) (L 0x3100bf2000062013e400034602bc800064805b90000bd00bb20000042c7e400000062fc8000000c4f900000427bf20000084f3e400013c58f4800043405f9000004169f2000155017640000e002f4800035c05b9) (L 0x91400bb20012280136408a00802e8800400451d90008008a1b20018280156400780228ac8000024b1f9000004961f20002042c7c40000c401fc800018802f900018680be20010012d3c400012c02fc800021005f9) (L 0x21509013240000120cf6400042404e90000024d1f90000049a1f2000204347c400000868fc80558040972000150813a400020432fc40001c001fc800038002f900470082474008e01024c80000028ce90000004f5f1) (L 0x51ff20000008bfe400000087fc800000209da000527067b2002c0522f64007c0a19ac800045c0bd900051986792000a450cf6400000a45ec8024814085a001002866b2004e050216800024205ad000021c0bd9) Z Z) (N (L 0x10e80fd244020501e6500040a03ec8006014075902100280e32b4020501e6408740a03e4810901007d100091c80fd200123901ba408e40803f0801c81007e9000035027f200006a04be401a80204f880000683be9) (L 0x2b0ffb2002a5b2b46800002a40cd000a9587f990000d601bb2000191037640001a202fc80002cc05f900000406df2000000017e4000008f1fc800209037d200060d88b92000000a2fe400004a0bf5000029417ca) (L 0x900bb2000008217e4000010427c8000078857900009700bf200012e013e400034802bc80068a005d900280200bb20010280176400001028ec80040a004d90000040a1b200017b0176400785002ac80000785159) (L 0x9280af2000094017e4000128027c802301005f100000411bf2000008233e400015602bc800028405d986010200b6200104300ee4002086015c8023804053902420200b62001001216e4002002425c800f0048539) (L 0x2c0108016340420050244800044a05ed00100043bda002d008773400020518f4800040a8bec80000056df90000004cff200012900ee80044025dd90010824249a020909011a40442120264808302404a9000094009d2) (L 0x6d87f20000009e7e400000144fc800000277f900000051bf200000077fe40000e8095d00001d1dfb9000041bb3720000009efe40002f019ec800054c33d9000019917d200000d22fe400015219fc80001c433d9) Z Z) (N (L 0x201d0280e92005a1d01f2400146203e480138500779000065937f20000cb127640000e603f4803981407c900003980f92002e8c01f2401fc2e03e480068300779020c0200ee200186101de40030a003ac801380407b9) (L 0x4030ffb200004a0376400600c3fcc800001977d900150306732002a0660e6400540cbacc810a8100d9200150300b325408061fe6401282a06cc80498187f990015032ef320000065d7640000b656ad000000081da) (L 0x1e0200af200101e015e40000101ebc80040780479000004078f2003d18015640001b002fc800011c057900003000bb2000008153e400001202fc800002404f900010200be200000800fe4000010017c80000300579) (L 0x800849b20018120156400480802f8800684805d900120200bb20024040174400202402ec800002025d9000809009b2000008093640000a002ec800f048055900150900b320000280176400015a02fc80002b404f9) (L 0x8c7e400000145fe400015405ad00009240b1a3e1100816340002056474800040a4ee9000081433d93e0102810a400120c02d68002418052d01060140952002700816b404121002c68082420050d00138040b1a) Z Z Z) (N (L 0x17a8fb2001a1b07fa40014360fe480000bc37e9000d1f03fd200016a07fa400147c0fe480000bc7de900001280fd200003101fa400014a03e49f02810065900270280eb280200501d6400940a03e4801007407c9) (L 0xc0300ab2001a060176400100c02ec800201805d100080300bb20000080376400200c026c80000200cd900001200bb2003c060156400000c58ec800055805d9000003307b20002040374800000c02ec800a8184599) (L 0x3b00bf2000075017e40000bc02ec800205005f100002680bf20000db017e4000010527c800020005d900009780bf200012f013e40002f802ec80004a005f9001e0680af20001180176400780a02ac800f4a00579) (L 0x902809b2040a040174400200205ec80040040ad9000c0280ab20420050146400000251ec800f0240579001e04808f2780204015c400203c01bc8004078027900090900bb20012120136408480802e8800400425d9) (L 0xd04830f4004209060e8002418613d010483008720221060126400120c28568002418502d010614009520000064d2f200020c025c80004b8095d0000004b9ba00010806772004e01022c800040a79e900000044bfa) Z Z Z) (N (L 0x25807f200003907fa40000962ffc80000345ff90000178afd200002f027e400005e05fc80000bc0bd900000c0bf7200000117ee400340c0fec800012c0dd900001203fb200002f037640035460fec80005f81fd9) (L 0x9681bb20000241176401a40c22e480005500dd9002104819340412040334808840806c901060100d52000102093a40072040374800000c68ec800481805d9000903009b20408060174400200206ec80040040cd9) (L 0x1000bf200001d017e400340a02ec800f814055900200280bb2002c050176400140802ec800401405d9000004017b200100501364000010056c80080140559001d0280bb20000510176400000051ec800037005f9) (L 0x4032f200100c011e40000100c3c8006140055900000f00af20000b2017e4000164027c800046405d900090800b72001210012e4009c0202dc810801005b100080084372001001082e400000282dc800481405d9) (L 0xc1fe40000015c7e4000000eefc8000024eff9000008aab74000000767e400000305e900000027df900000066ff200000122fc400000877fc800092408b200da00812e40002cf0274800040877f880009c809d2) Z Z Z))
def p11u2d5 := pageBank E 8 236 46 (N (N (L 0x80021d01f242d0087407890040a3101f0400000684be9000001a18fa4000d0940bc9000401a0ef24000d01463c9000011301f2400138900759000011201f24390201807c1010481b01f041a0201837c10007a041274400350100dd1) (L 0x15604015c4005081005d10208601022c447008100531000104700ce4000411c0239000012400ce4080090808b10780242024c4000402450d90200228023440c140100551078022802544000000159f900000ac04be4000000158f9) Z Z Z Z Z Z) (N (L 0x2f0efa400100bc0bd90005e1d02f2400002bd47d9000010401f24001009406c90404a0501d24200807407490005a2501f2400100c407c90005a3101f24000040c07c9000022501fa400008c407e109c020501c64011281407c9) (L 0x24240401344000402424d90200212023440c090100551084240401644000004859c9020240401344000404858c9000101202364000404808d1000a004017441e090100551054240401644000002128f90000008563e4000411808f1) Z Z Z Z Z Z) (N (L 0x5a2505f28000e82ca7c9000220532e6400000022df9000000827be400000222cf9000100b023c4001b81005d1000002507fa400002941fc90003e4b0296400138141f590004a0507f2400100741fc90005a1d07f24000012d45d9) (L 0x282026c400040240ad90200205023440c0281005510242005014640908014041909c02050146610028100511020021002c6408008400a19000028202c64000094409d1000000c28d640000840a319000101e049e4080f0040871) Z Z Z Z Z Z) (N (L 0x102c0332400040100cd9000100403344000209005d10780806015440002018b1d100008060174400003340dc9000940403364150201805910002acd036244a0a8100c99000004a2b7640025054ad990010e0505f64001009416ca) (L 0x84065e421060100531000000c165a408060100471000100c161a400040300879000100c021c40c280100551000b809012e4000017005b909c0204012c4001382002b90001009082e4004402002b90200210022c4000022003b9) Z Z Z Z Z Z) (N (L 0x8383a4000012808f90002a04016c400000559ba90009415022e400199140dc10000000a4764000201871d1000080634744090201804d100010090336408008100cd103008060154421020180591000002c03724080201804d1) (L 0x8404be40000024aaf900002212aec4000081201e100002092abc400008b009e10441001022c4000408412b90001009163a4000002458e93941001022c408008b008e10200221022c4090601004710001009061e408008300871) Z Z Z Z Z Z) (N (L 0x828b64000014409d9000101e161a400040780879000000804be4000400408f10001804015c4000901005d100000841476400040a058c900010280236400040785159000101e14164000f0a00959000000085fe4000018808f9) (L 0xcafe4000000211f90000001847c40000015dd5900022aa02c6801248140812004b8090286800009700b1a00420050cc6427008140812000400112b6800168044b9a000400118f48001680463920000001b17c4007000408f1) Z Z Z Z Z Z) (N (L 0x1021022e4000002042b90000008b2ba400029e405d10000025017e4002481405190000ac801744000f8200a59002620802964000401458c900010050236400138140559000008202d64001281405d9000401d017640000020a3d9) (L 0x4a3a6e40000128e8b90000a3322f2400100404a5a00000870ef6400000c4a7d90000130023e4003f81071d1000301d29e240016860638a0000031117a400028c445c9) Z Z Z Z Z Z) (L 0x185fc4000018812f9000c401023c40000084abb90000004807a4000002058e90000008023e400000210c79000002c027a4000002043b90000008b33a400000225479000112a161a4000467858a900011891632400040b008e9))
def p11u2d6 := pageBank E 7 37 51 (N (L 0x69817b20000402501364004084080648800000056e1990000870e82f920000402507b240000b44a0fe48000000bc4be900002f12817920000402f0ef240100404a032480200089406c9005a011280f120080023101f040168046203c080001006863c9) (L 0x88008116201701205010640001700a028cce01028100411004e080081432002012100286404402002050c90010801408110000880081632000504050244400009c02518c8001081440911001021090112200208e01020c4000490020498800000001a7f9) (L 0x251d2bab1000000438c7b20000303129e24004084180418800000020b8b9) Z Z Z Z Z)
def p11u2d7 := pageBank E 6 5 44 (L 0x41700a1988008140811270094408110000081a6d900100bc4ac9)
namespace Cp9u4d4
def R := chunk B p9u4d4 (fun _ => none) 0 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u4d4 i n := chunkSafe noNext ok
theorem a0 : R 0 7 0x185db6d84a4e176029328a0014042244502922a48ca9002a180149409145650bb6db6db6c3604edb6db6d8072ec36db6c051b6d2e1b0d65d6101826566101cb28000d40009080500240001210005011880009080084828404009470448d923b296299221124228a21104881104810591080248a912145428a6b48a145588a14029228a00a48a1114502a160000a4a022428a2a16210504ac2a26b150a28aa0b8d6431454b24b6499c9d6925aa5143580d24932a24b64b144ac600c000360202ea141a00c40056104141a00c089290091050282401a4a28a4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u4d4
namespace Cp9u4d3
def R := chunk B p9u4d3 p9u4d4 7 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u4d3 i n := chunkSafe Cp9u4d4.safe ok
theorem a0 : Q 0 0x3324b1800da0a040130a2c61020828145148a4458892822812412869bcfa0f2c1c9820b04d04d00664863001b514080d080c61021584105200c45228225141104a20925f1efc85f07d60fcc105820b04d15d62e408b9691405170984b5300e1309681910b2bae4a48a4ac45240a1d62f292892fac542100502a425a8a29096108a28a09096a47545048ea93362280001b010502834018800ac208283401811250412208450480349451b6dbe7960b6c1e583eb04038268a2a8a282a81b5052622d42924944a22622d24a25145200d24945148db6dabcb07260fcc15d82db07e600cc90c60036a20201a1018c2042b0000a40188a08244a002081051234de7d05b60fcc1341f58268a902a2492c54408a4a8a2045551e45428b88a4a04525022aa8140a05028104668107e68105368104669204139a0502810446a288140a05028151405d408233408201d405d00664863001b5100c81a1018c2042b0000a40188a089400481081234de7d0403836826820b04d := by decide +kernel
theorem a1 : Q 8 0x187603180c18082158400ae12c65942a32856ca2c601949411088202b405692092df5bfcf2f90bfcfb1b0bfcfbc9ab0b96172c2e44aa23149c0350ea4526145a545850b2ca89156fcb88a3b028545e524cc23e8950a26145a5080502895ab58ad5840154350a64430a2d02480c42a100c28b50c2cb40a876db5396fe21e01eb89db6a6972fa9d4ea6921eaea49da9d4ea753ac6c9cabef3ed54dea557daafb2446a9cd55401990182404140806c130a2c12056104140240188a28a4522084422482527cfe7c85f05b60e4c1f983682680006c0405d42834018800ac20828340181125201220a0504803494514805c07f217c15d839304160b6c1345150a5b153cc552a12b2132a5e42654a08a9e685140410a28a92413297cd21da58a40a4084c8410ad2482492492886293280290174a240a4ca40a505c9e62bcd4a2caca665358accb0a35ca28b85d2d0c27bb959d48a6b79fce5e68615c535ea65d58a5b94509b26bcd8baca6b17579b4c2608a084c597597f72f32fee5fd8a0cb2ca0bcc672bcd9a65e6566579bcc07ca0f23397997994b728228aa2829ae281b5052622d42924944a22622d25125145200d24945145148abd57aa17c15d82bb05b6080706d := by decide +kernel
theorem a2 : Q 16 0x1b661ecb6db6c30cb425aca2d4655dad64b290205b4b2082482816a77f566fafcf5bde1eef3340f82c925924b88b26d7006492e70c925ce192c324924964e248ec91d92c9a61300fc15aad364d30afc923b1d9212e3b3a71d4491d92d12522eb528a3b4522114ab84b44a8b50ab8516894a152041442b4104ab48208ef9df41acd06b3418ff8d85f8dfbc82d1451d092e12a0a1b8a081b5a101a252ad24108948035145048a20828908a25f3f9a0d660aec1c983f306d04162063504f27303bd4638d41ac323541b06b5036cb049aed609103103000a140c122c0c1209048247cd42956818786012446190828220402928094ab00a83140a0502ab11a0612d272ca4c24b84a81b94371411130a2d12a24821128a09116a290211242208abded063fc1058393041609a082c00090300350100a0009000001205140009020000b0008200322adf4db5f346a4be8d1b5018c350350820281ac218cb2854656ac80c60194941116c2086a8249250d6b7cd6db35fccd66bcc7b9acd34d := by decide +kernel
theorem a3 : Q 24 0xcc80c120202b2100d8261458240ac20828048031145148828108920a296dbc98c15d82bb05760fcc13514540da82e8a088e8035124928845a00d25221129120845144a41148034fe9fd06b5c15d820b0796080704d470448d92289ad2314c910886c228a200a8c64220902481081245152240ab84fe03fa2ae8d46ed987b2d96d96c32cb2d186b0cabb5ac92904409490412c82896a55f54ffa87fd7bc69acd34d4491da2d125223b488a3b45221144a852ae30d121570a2d4292904414482092ad0412acab95741ad741a17dd8ff8dfbcfbc9a8a2893092e12a0a1b8a081b42b8586894925108945148c350489041288451441fc3fa0d0b82bb07260e4c1b413514540da82e8a088e80351255a4821168034a29104a45104229006929145013b3741acc15d820b07d6080704168e0891b247652c532442248451442209102209020b2210049152240ef804e3e60aba4be8d := by decide +kernel
theorem a4 : Q 32 0x58544d62a145154171ac8628a96496c93393ad24b54a286b01a492654496c9628958c01bcc17bcd57bcd3ffed9bbcdb66b340b807000240c00d40402800240000048145009020100b022104008298d01756a3501f46a147691428b85505d080d0a9649689339285250a514840694292654496c9265430060dc17aa17e36b5d559abcbe7de40381491b6176db6145870a28a19005145640a09032228a2a10802a090a8515a14506e298c52ae133be2adf14ddb00f6db6170ef37b0c3bcdedb6db6c3604edb6c2ec36c11185c36145c0bf18f157c77f2df359a63f45142240aca450b1415014d605c40a28a0504802c028ac810041290552216214c6957a0febe6be68d171ac062b289ac5428a2a1d8a28a8d7806b2d5651946b1ddad6496a928924924a289458a7998de6abde61fff7f379fccd66db68b8360315948a1450d8a851da1543806b28b29143196b24a14944a14924945124a18cc6a85f8da175566a85fe7de6d := by decide +kernel
theorem a5 : R 40 1 0x28a8514d691428ab1142805245140149142228a0542c00014940448514542c420a09141ba55e93fa04e9b68d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp9u4d3
namespace Cp9u4d2
def R := chunk B p9u4d2 p9u4d3 41 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u4d2 i n := chunkSafe Cp9u4d3.safe ok
theorem a0 : Q 0 0x292180d8b80e9219d721b2c874d34d2d37d88e9a6919d27dc4748cc6623a5970b43f07db6db43e6a974fe69a69b480e901d2031992d364ba69a694dbec4623a6919d27dd3749f7198cc468b4d9ce0fc1fe5f2d4bfaa5d1bfbe97f34924101c4583018092088e30c11192232446482482482232690690690616080c14d82330410411182e82e82082730466082705d6db6dc7cbc5e4dc6ffc07daadc07480e9d98ccd3a2f674b77a69a53749cc474d233a4fb88e9198cea60303e336db6d8ff2d4be4d4bfcf476b6cd30e03a516eecdd30eea2e9a69a5374ba6be9a694da6dd11baebaebaea1f34d54fee4f2691d1b9a6dccd2180c46037486e90fa68ba69a6774b4e925d2ed29be1a6c46ebb3b75d75d4fe9fcbfa377fff32fe8dc160bb99acb32492461c21c7592182aab53541e5569ab4822366980820c74102e088c139c91d750fc763b1d76771d8ec763a69a77fd01fa3299a530590c063301ba4375864b21d34d33ba467488e9769198cdd00eebae9af75d74d34bffb6db7336e60b34d := by decide +kernel
theorem a1 : Q 8 0x51d8a3b408a6b40c88191406170984b50119c2612d0a88ee2145c45250ec52451d8aca4928847a65328140a4a44dea28a425a8a28a28a28a29096a47548ea909708770aff304d04179acd66b5ff2135c2431d90e13ae3b21c23b055fdaa0d26b10ef369aafb75aa082080c66cbc1a41198348ccfb8208348233046608cc104165823305960b2df61bc27fcdf66d6d039a6aad560c0687080e12c1198ec9608ec15558d834f21fd54daafb5550410466eadf06904660d2333ee08233069046608cc119820829b04e60a6c14d8770de5bcb7d6fdad96f3be68a902a2492c54408a4a8a2045551e45428b88a4a04525022aa8140a0502810466810433a0414da04119a48104e68140a04111a8a205028140a054501750208cd02085f501742b84f29e5bd479351bff35c20c063cc0718608ccd669c19c967541e5539ab4829be6905504106919cec1a41198348ccfb8208348233046608cc104139827304238233f9fce565beb793adfcc079a5de19249b38cb8e86cc3c80aa0f2a9cd5a414df34c7790418e820fc14d829b80c763b1d8ec91d74d7c763b1d74d79a6b3ff727932982ca66bce19249b38438e86c87202aaafb555a55a4169f34aaac063a083705360f0e031d76771d8ec75d9dc91d8ec763a0bd039ef2defffe6530594cd2496490e52480e52480e52480e0cc925924924b27124764b24b26984e30b2cb27326992425c763b24760ce3b186cb83edb6db2cde9a7f34d := by decide +kernel
theorem a2 : Q 16 0x664863001b5116420342031840856104148031141128a4414082431c5ff22bc119e08a7044b820dc100e492c925c45936b8032497386492e70c961924924b271247648ec964d309831e0ad569b26989be491d8ec90971d9d38eb2d7789ff9b2d3382f4ffd3340675c06c5c960325b2ed6cb2580c960317fc3699cc960365e03198cce633198cd9603398cd0faef68ff343f7b40e9fd4b9a2dc168b4588c966dc9659d869b2588c463315e59d3673118cd6f88c66334d88db38cc669b11a6f86bbd77acccbb3741e5bd1ba97f4bf82c92414dc45833180c04471160d2488c91193893c92088c9a41a41a41a4114e0f0c14d8273041041741741041741a414d829b13ed1f16b3c5e4dffbff71daadc074b0c8603e1b0d36cba5bbd34d259c462311d33ba4663311d2331988c47c3e1fcfe6c7ccbb37c9fcfe6a5ed5982cc3a2c968b99cce66cb751623119cc4655c46e9af11ba25e66d37446ebae9af75d7533ded53a0fc9e4c168dd239a5fc1600cc90c60036a20201a1018c2042b0000a40188a08244a002081051211e21f90fe08270433820fc106e0807 := by decide +kernel
theorem a3 : Q 24 0xa4074dac86032af6b4d987a69a56fd29ba53749afa69e1b4ce62369b4d374be1d2cc66333e65ccf9972dfcb31fac7ed24904071160c06330111c6182232446488c9049e4904464d20d20d20c2c1018233047f820829b04174174104139823305d04676dae331e2f26e35980f6d803324b1800da08b21004c28b1840820a05145222c44948a0490510ef1cfc8df047b8235c112e083f04039255c9cdc65936b83326d72664b0e0cd96192492486c9855c90d95726924983be32ab1192239248ec85c2af21578ec763b334ce63cc7f0d339a6b2cd699d769e6d879b19b9fcdccf36d3698cc738cda673698cc6633199cda63373e33998cce63338e99cc798f66f7b34d43e69a688d9623b5ccd863361ba55c4623746fba9b3988c6633198cce62375ebbaebaebaf5d33a6764e65d9ba0ff7d52feaa734924111c65833180c0537006088c911824f248223241119348223044608cc11ae08cc11982082082230690536082e83482e82e98f31f8b64e7bc9e4f278bb4eba2c479b51ec319b0f868b1188df62319a1f11a6c4633198cc669b118cd0f8ce1623398ccc798f70e65d9be4f279352f6e4cd := by decide +kernel
theorem a4 : Q 32 0x122324eb9349203269251709cc901c2fb659649249309271db23b11934924c3332612517088c9a71d58ec562b11934c2cc28b24070a6e16598cc6734ce735de1de0fb2cda4076b45d247cebe6cc3a2e9a6938f4bee943e23a69a4b3a6c46237dbed3749ccff98cc667d3399f5de1be0fa1f34c7e8033203048080ac840360985160902b0820a01200c45145220a04224828a11721fc90704238235c114e08670403864320964461966d6351a8d432b90ca9cb2c12c80c32190c8005099048ac82412090c8250ed117408eea6012406022ee141102014932220402a0c5320140b22340c258ecc7c98fe44f8576db2436737ae6d965935b23bcdb2031db3ad3ad2cb4d911f349ac87e2736446cea6b51faf233669c75e7f7cb4f5a71d5e633669e59c447cb2d4798ce798f39ed1c27b6edb5969b2cbd755591db3ca6d901aacab4eb4aad365a6ad3c90754e6c9cd5d793ffaf2336695754daaaaad35695555466ad2aaaaa6d54d98cc673d939cf5996fe5b8ed24c3924326924064d24a2f13992036536cdac930e492496c965964c3934924e29bc964964464d38eac7648ac46480d96594592031da6f1a9957319ccc79cfe7f36dda690eaf80c979b34e43cddacab90e9a6965f4a6e911d34d259c462311b4da69ba4e67373e6333e63ccffcfe6dbb4db6d := by decide +kernel
theorem a5 : R 40 5 0x1b0101750a0d0062002b0820a0d006044948048828141200d25145214727fc92f0423823dc119e082704038001206006a02014001200000240a280481008058110820041493a28e88ba1de863a11e36a03186a06a10140a06b08632ca15ab2031806525222d841608249250d647cd64fcd643cd639de62fcd621c9b8072496490e52480e52480e52480e32c925924924b27124764b24b26984e30c26ec9cc9a64855e4763b24760ce12e3acb31db6b2cde98b734d187603180c18080a3b08015c258cb2850ad9458c032929108825584056920912723fc92fe483f237e362bf90ffc807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp9u4d2
namespace Cp9u4d1
def R := chunk B p9u4d1 p9u4d2 45 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u4d1 i n := chunkSafe Cp9u4d2.safe ok
theorem a0 : Q 0 0x292180d9b80e9219f721b2c874d34d2332ae23a69a466efe911d2331988e9658cd1f93723e41d1f8df56e2bc3b83f29e01e901d203a406cb25a6c974d34d23328e2311d348cdfbd29ba50b8cc662345a6ce64fc9b9171feadc6bab714e1bc1b99f00e492080e22c180c6602238c30446488c91192093c92088c9a41a41a418582030466092f0410536082e82e820827304660ba08cc9391f71917c58cf7189f0ce0bd6b80e901d3b3b5b0d17b3a5cbd34d29ba4e623a6919a3fa44748cc6753019cce643c83b3f1feadc63ab712e17c138f700e69c074a2ddd997765ba8ba69a694dd2e9cfa69a5d1dee88dd75d75d39ee8e71beb1c6b8cf18e99c4785703f7300e430188c06e90f3643e9a2e9a699dd2d3a4974bb4ba2fd3623751fbaebaeba2dc5799f14e27c4b99f11e13c0bdcc03b2cc92491870871d64860aaad4d507955a6ad2088d9a6020831d0443822304e72475d47f1d8ec75d9dc763b1d8e87f0ee7fc378670be530ae5309e43018cc06e90dd61ba43a69a67748ce911d2ed2331988ce6ebaebb3b75d08e0fccf83705e09ee607ee605c07807 := by decide +kernel
theorem a1 : R 8 2 0x332431800da880640d080c61021580005200c45044a00240840915f2afc94704b3824bc11de08bf0443924b2487292407292407292407196492c924925938923b25925934c2718615f64e64d3242ef23b1d923b0670971d6593f24e43d9639fa62dc3f847 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp9u4d1
namespace Cp9u4d0
def R := chunk B p9u4d0 p9u4d1 10 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u4d0 i n := chunkSafe Cp9u4d1.safe ok
theorem a0 : R 0 1 0x43018cc06e90dd6192c874d34cee919d223a5da466337427baeba2ddd75d08e0fc4383705e09ee607ee605c07807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u4d0
theorem close9u4 : ¬Possible full target (MorningSuffix.rootState 9 4) := Cp9u4d0.safe 0 _ (by decide +kernel)
namespace Cp10u3d6
def R := chunk B p10u3d6 (fun _ => none) 0 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d6 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0x36c30036188005c06145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d6
namespace Cp10u3d5
def R := chunk B p10u3d5 p10u3d6 1 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe Cp10u3d6.safe ok
theorem a0 : Q 0 0x180b86000db60c8036c0002ec40d8514000600000009844370008a22808ec06176140db6030120b11d023801804c90880004423a9ad6600903606a091359a89000004c220001108ea00900d462048000361801b00301201a802604890000000000001b08920488c800a0224a28a311442204451451 := by decide +kernel
theorem a1 : Q 8 0x5005128a89288a0581a28a328000a28ac8a28ac8006c00006c05180d80005cc8d85140026980c481b000122400010122400014000002ea00c40142688005d80a05240005c40188000a8e20002ca88011d80a05240048140048000a88000a00240028149149240005c40188000a8e20002ca88011d80a05240db0180180d40176185175b75bdea686c03c0cd := by decide +kernel
theorem a2 : Q 16 0xa88a00a48151145028a31000a48028a28a05048000006c00005000020142224800000005140088140005028000a0500221301e601228a05240a4c0cd75da1b5986cd0dfa1314014508c098005260a28a28a28a00a2802a228145145140a28a000261300000000037240061000000001800361004c0 := by decide +kernel
theorem a3 : Q 24 0xa000000292023a81223200000300000000880000300000000880004400350022050d8000440a05028251c28a00bb0145028445140a00a05145140a28a28445140a00140a28a28145140149088a28140a00a48145145145145 := by decide +kernel
theorem a4 : R 32 4 0xc001b080009818800003000002ea00440000180000ba80022001b2380c481b0001224001206a01224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk B p10u3d4 p10u3d5 36 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem a0 : Q 0 0x20285060042104328300920a08828141200d44a2836451514520b144724956924945924928a28928945200d489452290514502e0925940b0a92c06c28028a281450da450ab1170a2a1544b2c92492c8569242b5942a149265950c2942c80000a2811000085610410522112502092814828a28028092490a82805c00a30b8514514514514369142a845145448b9449248959249244a15a50a8522568406a185286150c2008300a2811020c021584105145045044908844940a2 := by decide +kernel
theorem a1 : Q 8 0xd400a002ea000006c0400adb014000180140446191440186106d36474618c31230c308369b23061807b6c60360001b0000c0908a20001b01402b6c0800ac20828340181125201220a05048034945149b4d3402f807b6f4d807a627492492445c9001d81830101750891856031a8aed610411230ac0600ad25ac2063aa495611230ac0692c542b5d4000360202ea141a00c400561040089290091050282401a4a28a44515036a0a01e282224c45a892492ad088988b4948828a41104228a45222c000360202ea141a00c40056104141a00c08929009105024a28a4 := by decide +kernel
theorem a2 : Q 16 0x1b0101750a0d0062002b0820a0d006044948048828141200d2514520000d400a002ea000001800060050111864450000000a0119030500c000020056d8182806000000011d40c3228a2880000a015b6328300056105a8ca0c024a08a088292d62282401a8a28a0000080ba8ca0c2002b082158ca0c024a08a088292d62282401a8a28a00006c0405d42834018800ac20828340181125201220a4494514800000c00030021010140500c00a02230c88a00a850280280f145140a2014944514202c02a22807084029228a90b05145175 := by decide +kernel
theorem a3 : Q 24 0x101751941800ab082d465060128a08a088293962282461a8a28a0000080bae2db1941a00c002b082d4650680301250450441494bc45048035145141b0d80600186d960312061a2c16030c02c000120210210812120000101750a0d0062002b0828465068030125028220a05048035128a0d801d800202ea32246122085632158c024b502b44815a4b555dac6448c2b01a35a55ac52ac00ab02a01104800008800402222a28835a0044800a0a2222c14000e000000a00a01828060004053580060000800023a8186451451451514174c91111c9255a5960845925140845149cb502114803514514 := by decide +kernel
theorem a4 : Q 32 0x835942000020d505a80120208208a082459890241272ca4c254524b0444a2524821434a45141145140828a2080000404640c14030000ba8006000000011d40c3228a288a851400124004100104310022da09049204a50a04a4c8000080ba8506000ac208283009281411050282401a89451482a140a484c8028a28005028010446200149405140a9404a1621202400368000360001260300209a424d27d9cb9cb883e1a28aa42a29245124ab4924924a44929125124a45144a4 := by decide +kernel
theorem a5 : Q 40 0x45147424b92c1436cc16221b8a14956920844a25128820a499a422814da6db5d03d3645ed713a49232e403f24910a88b0362c16322e82a49448d6a2c925145124a28a24a28a4000840c00c01df0a5400c40014006284025022010890000108180012211ac00000200310222000024801001040ab02c140d60002c40020d408941020209016008a404e22900f8a28af3145942728b28a2ca3b02922802cab348845244041300549204a1594510891b247652ac91011451004460441204160420092292 := by decide +kernel
theorem a6 : Q 48 0x2385508d923b2951477f2442248451444088240b2546210049148c491c8a05e3648eca54539fc9118224845144220902895115080248a46248c048c09186048b9cfb9f185358246c00240a00048c00a8802088e2001041402458480c416128b048030c05558149048d80048140020c00a881d8104471000820a0416082c2516001a800081044600202508401401b08400202e594b141b0ab11b214514620502a1511514a0c42231094028250828144420a8123024618122e230aab04800902e200048c00a8802088e200104140244048b01209048241209171048aab04800902800123002a207604111c4000910500910122c := by decide +kernel
theorem a7 : Q 56 0x5358a28a28a28ec5c3b258b08a8a228a28ba8a3b170a28a1b145145d51d4546545914768e151171147628ec7609181209249630245c4614d60900915175800918024544010764b191c40020c28048c09145685428c2e490a3222a21b411965c2a2a01477944280051510d8472451094210401781925924a24824921080924a242844914588888a2119b04c514378544545108a440c24460a1b90544363647222ed82688a77f0a8a20910220902c28a28815115084049148c290246106101320d2024004814500123002a200824c40020900264124451d82248d91476c934451de15108921145d688598441205088240c9344541560291a291652 := by decide +kernel
theorem a8 : Q 64 0x304ca29183202a21b08a288442303611175888b221609403709228a28a4000000050113be882d159a2bb0982d168e8da00000002602277d159a20b4577282d168e8da061001b41437248000026f3089ac6a88001bc94368cc431209893006e492092400012408004c003235413200104480804114504120510825005028a93102613901df0b300b0bb00de505ca68004220d6040000410a099000912020120908622820902400c06005c40a6b036001205000246005440104471000820a0122082c := by decide +kernel
theorem a9 : Q 72 0x28a2bcc516509894902e945165b4514016559a02a4112404504c514504a185145490b08048000a4e000d812100012300900091920c8048c1235920950800090408026000209902024048082081002411488b1140008441020202400104c8101224090104822004822822828b8a28a14584902817658a58b7b3582092596082d5645b0ca0832b024948d6000280001020004804132920a218241288e08947648eca58a648a02a21b08a2884606c408824591080248a9121510d84724510942104017a4b2494492490840492512 := by decide +kernel
theorem a10 : Q 80 0x14044500514502816d46fd5a8dfa05a355a30c30c30245758c2923b04e209028000ec002a20008e20000500014924003061904a21164123164004865115164628c0091834476111d8c511111dcab344761994d05b4422ca2ca22a28a202288a2808a21103b144b28a11c184659501511d848c151172ca50a0d8558e428a00a8222a4112404a014128414542c481200c3016601903600120500083002a38010414081810402882c244160c30c30c630c690698c120000b88000022388004000020931000640c0018208000202080081a100010084080 := by decide +kernel
theorem a11 : Q 88 0x40280012200009006c01a4034903b612df1771773970d088000a88a05022303688b418c2ec2ec5a2aed13400026200004423a80240d81a802098db898e5b39712fc058000a0500002815d6001000090240d94fb4565be2ee72e2ee5a8a2a4254520b145112956924925145145145224a24944944a00041600001710001002408006e466d64b7ce5c5dc5dcb400004c0000a89a8e4d1f515d84c1689a2d000d910001b000093000903500484dec959c5dcc9c41f0d := by decide +kernel
theorem a12 : Q 96 0x88b80a2e02e186028a0514d14c6296f09fa29e715662fa28aa282a9240a0170a28a00a133ce28a00b80146170a28a28a2800014000014c6294714c68fa2acc5f45a0002814000122a248000b280d8009151000b0331c25bc5679e159c3e926a200a0045145144228831828e0c61663d17d44d0000050280001d8b68abb14a3a2bb15762da2d000000140a00c45b45318abb45762aec5b45a0010220002000122424000990481db0331cb601f9cb993 := by decide +kernel
theorem a13 : Q 104 0x165028ec4a2594502816596596d46a3beaf68d94d94c62cb28a884c262ec2814594c613b653653bf2db29a2da0541322a1400825434894905124925430024944990001190281412096400124c84c824043b00925404a4802db2828a28a01800001804981b04424c000d0630efc18c7a8acc7a0003501002ea02806000006003bf028030028088c32228030db2200186d91006c0002460908a24da4da4da4fb8c67f7d0000d8080ba8506803100158ad04141a00c089290091050282401a4a28a4 := by decide +kernel
theorem a14 : Q 112 0x180000180b80030000d85175b7537563fa86779877819a001b0170000d80358030000d8517531eb6eac7f50bef3360668009028180000a88000a06000140a4b26366d159acbff358572437a151358a85171d4338b91ac5c6b218a2a492cb54cad524963a85f591ad63580d2593cd329e69235b215d629958b268030c00000db6000d86000a88c05d4c7adbadef5bdbccd24d1800004f50a0da9af440035c12798d96211ac24b51101b54354f3d6d6922513186001b0170000d80358030000d8517531eb6eac7f509ef336066800602ec11c0006db0103030c0002ed86c28ba98f5b75bdea6d0c1fc0cd := by decide +kernel
theorem a15 : Q 120 0xb8d643145145145d45c6b218a1fc5451358a28bb0a2b385758a2c8c5d45159471ad478a884c26136426f314262ec28b88a48b8b24346b151358a8514514548d692cf34b535a75a496a932b1ad47a492653cd25b258a2562c90c0a287f165140ac8a2800512a449488a051da48ca90012188a28aca160a2b2b0a89ac5428a2a82e35a8f1454b24b6499c9d6925aa4925aa892d92c512b1803428a2a0991454924eb49042b49241409248249609258851622a388a85145145105d890d2c525896d015a4ce2922504229880d20812a258ac7115d62a165150aeb945048a92c524eb482ceb01a493ac209d6892550d32094eb08563b25a2dbad0a89ac5428b88b94171ac8628a924b2d544ca492c7509eb28a1ac0692c9e69951217642b65628958c := by decide +kernel
theorem a16 : Q 128 0xd006a0046b011a0024000004815100502c08841080080011ec90c00da8a0021c0d080c61021580005200c45044a0024084090246106106149c0318590610900120500024600544010414081810402882c048b2024120918618524b6ffc614934d04800902800123002a200820a040c08201441612c3048b090deb0a89ac5428a28ba9ac8628a91c8558e153393ad24b54a286b01a492d5449638a46b44ac630d6151358a85145505c6b218a2a46b49639267275a496a96a6b01a49265449638a46b44ac630d0a826451451504924eb493ad2410ad249249254301258a48d691291a9446b151358a851455a8b8d64314548d692c5e696a6b4eb492d526563580d249329e6950d638a46b589a03 := by decide +kernel
theorem a17 : Q 136 0x8a21608e48a95146b452202288005011420105450952452462285005088a00a28a2e028b6af55a8d425d1bf468a2c8a4920a85d12425d249249249251251251489451482a145160149028a28029228445140a84000149404485828a28a4ed807b6db0b9e79b1a066bf6db6db61b0276db61761b6088c2e1b0a2edb6dae276d807a1c6bc9db6ba93a1d0e861143200a28ac8145642228a28a28ec0028a287f16d14d09dec534534531800120064008d602802009000001205440240800a05811082004 := by decide +kernel
theorem a18 : Q 144 0x80bae2db1941a06f000ac20b58796328340180928228220a4e588a09006a28a288a28808881e4510023b006302bc5a0ef8351a89a0001e60002bc21428040c00040c20051404624440800841440d202001b000811c0002003b00912000132090335566396c05ca5f0d006102380004000260629c49800d804c82026130336066396c04f0d993098028a2816044901309c00514594d09db29b289f956729a2fa28a2bcc5165098b2bcc594512b205245005944fa08a413000a4a098a28a2a42897145152048a0914514014516513e2ca00a48452000a4a428a28a90b05162420a09 := by decide +kernel
theorem a19 : Q 152 0x145428b8a450a2a358a80100a2dc5145100a4a228a85800a1080525210542c14514542a142645156228a29ac5145411145488b8caa5140150805428ac8a28a2a152285156205242805245140029228140082231000a4a028a2214014442c420a0914542a450a2ac40a484c8149145188005245028010446200149405140a85141285884141228a8c428b88ae282c1437142924928a24944944a461a4944a2914514800240a05c0000544000914238000502b26366dc4d65cfe2db64d000140b80000a88000a00ec01d814502c0cd86d559b082e1e5c251c0020470000800ec024480004c8240cd5598e5b0173970d := by decide +kernel
theorem a20 : Q 160 0x2a228a05145828a8a328a28b88a05828a28a00b0290514582eb05048b85451d28a2e385160b858eb44d628a28a28a29ac5145445798a2a26b15196596582ca2e388a2e228b8c428a28a2a09915249246b48215a02bd2482892490492c52c52494145428b9222a798a2ac45485140149142228a0542c000149400a90a28a8588414516e28a29ac514535a2884c5145c4502b205245171005245145f8445140a8584000525002a428a2a175409141228a8514d691428ab1142640a48a28a1114502a160000a4a00548514542c420a09145145005240a28a88bf14500525114502a10000525002a428a2a162105048a2a14535a450a2ac450a0149145005245088a28150b0040448514542c420a09 := by decide +kernel
theorem a21 : Q 168 0x500000002ea00b03000140a2814524514531ab51a9cfa351a280f001205000000a881a802800002814914925931b368acd65cf9acd25b628a85411228491ad2492c501490924125004112804924928944091451ae2a15043b090cf492431d24828120a24960d2494145428a6b48a145435c58a0149145029228445140a85800029280890a28a858841606c5150a29ad2285150cf162805245140149142228a0542c000a4a022428a2a1621058c8a2a14535a450a2a18e28a99029205145005245088a28150b0000525002a42c145150b0514914500524508514d68a2851450a014902a228a05140029205145140a09 := by decide +kernel
theorem a22 : Q 176 0xa01200000140146b8a37c5b513453be29a2d145758db0bb6db0a28dfc28a281d8028a2b228240b0a228a2a10802a090a8515a14618618618584616103b0001450012300286c0a09104465004185009160b051d8048000001205140240028159465029a28bf16d44d156629a3d00014024000500531a19ead46a3be8d168000000d4015102920000502e0888200d8030a6346ab51a817a3408f00900000902a20002800531a18ead46a73e8d021c00300315028006400008f0300036a200087006000d82202600 := by decide +kernel
theorem a23 : Q 184 0x3602028ef0a0d0062002b0820a0d00604494804892804803494514800102200020001224c002448042640ef62b3cf1773273970d0000000004c00006e4068f40e716806e89a89a00a0224a28a31144220445145102bc1470bb00b039c56ce89a00000002611011811351f516ce8aee505a26a26c8280a514016508a400149485145152145152105048a286d4aa114262a645c1315449249959489249954349685286150a5b28522542ca2c5150a91428ab114280524500502808000525014448514542c420a09 := by decide +kernel
theorem a24 : Q 192 0xd86006c00c04806a0098122425ff9251e2ee64e1078db0000000000006c2248122320a68a51c55da39314162b6c51fe001b4c00d8000480001b1049093497ef1b7173c6df1b68a23b488ed222e44544128e5580d1ad56b5d24929088565580d25a142148566b48204a852ad2d80ad32ab018000640402d4050011e00000c00802405d40180140446191140004007610142834cd80c8092d4011f0060329290091050282461a4a28a4006a0000087007b80000c803bc0a880000d880368a2016c0003602028f70a0d0062002b09200570060429290091050282401a4a28a4 := by decide +kernel
theorem a25 : Q 200 0x984c000000000dc9001840003414702dc2ec64d10586d8000006000d84013001a0a386d85d8c9a20b047c00060000000110051ae294715768e4c5058a45c5a00030000000088028cf14a38abb4726282c521e2d145145005250a28a00a48a2a228a0542c000149400a80a28a90828245428a05400147f8a28a05100a4a228a10b00151039c2100a48a2a42c14514500000018000083444014638a51c56da39314162b6c087145428a6b488a9e628a8638a28a00a48a1114502a160000a4a005485828a2a160a28b7 := by decide +kernel
theorem a26 : R 208 7 0x145005088a28140149000800a20a1b028b05170a6356a3541f46a34516e00000088000a00ec1a08b8f45a0d45a38b40000c05000028df14a38a51d1f45598be8b40000000440098188347a0878b41a8b4716800000608808a26a3ea3934577282d1345a28a85142089496292491ad0145ba4928020820894824944801a80000011f008b80000c8043c0a881750058006c401b451 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26))))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk B p10u3d3 p10u3d4 215 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem a0 : Q 0 0x186186d86108c060361760060001b0000140a6b14525fbc9349f496d926e3eb34dda621cc6bc4e9807aea4a2e198072190c9200e434d11b6c47e88cd39fafa66824004c0012001000090091000040012013209092e2f1b6c9acfb0d9eb86c6d8c308369b2306106030836440800d80006c00030d914496d92693e92db24dc7d669a001805100004c8000892090020082814359f413636e1b3d70d145140b82496502c921701b0a0514d17d14d15b613345345f58a68a286d228546b172150aa259649249658a42b49650a49429984d355f636db54d54d57d6a9a000042a281000042b0820829006148125204124a426f3e835fe0b6c13417cf06d := by decide +kernel
theorem a1 : Q 8 0x19100000140ba8c29230042a158e85455411558e8cad22aa081f8cad200e40aa8045e461551801451550a8a48545951555698c29232b48aa8aa8aa8aa8a9249451651022e490b238d8a8117909e172045c1315259028140a0502a280bab02f4eb2056061692d1d40820b40829b40c75020a05028140a2932a249205235a88147545945548d8f945222f28aa8147551028105031d408233408206e8106949028140a05028149020bd3a05028104668104668140a04101f02f864926ce10e4901555027541a5f34aaaaaac0413983c380c0407e3b1d8ec923aec75d91d7405e19248ec923a1b7ff0555403d50795558ef34c04106031d0401e48ec8ec75d9dc75d91d763ae8000080184180048410106012020822084104803484519359f416d82683eb04d05b600124500006580002400090020082894349f416dc361b3d70d0000104041840090801841804808208801041200d2114819bcfa0b6c1341f582683cb := by decide +kernel
theorem a2 : Q 16 0xa928924a288d6a2045d5022a3c8a85155155179155408baa40a4a028104668140a04111a4a02ea88107968140a04119a0410c751028140a0502085f8a9289249b6a20450b75050af0429d022a3c8a85179155408bca82f2084fa40a48104668140a04119a04149020f2d0281408212ea280ba8140a050281510208cc5481512491ad2054408a48223408aaa3c8a85145408aaa04524111a05028140a04119a050208cd240a40a05028104469205028140a050208cd0208478ac19a30603021db701741fc1dc1bc19c169aa8305f541e79541779a415cc608233041046633041398cc104104f0417417411e7608209cc1741198cd2145145028a05145145028a10b2c1541458d8b296c58a8505171165544545145440a2a2284c260b688098a5b440a2e228afde05645140bc514d145358a280b8a31154154a1395540b94b6a195517194d508a08b2aa2f32aa2e32aa2e32aa2f32d8c271b17995517909b22f32c6c5e65565565555a58aacaacaaab4b95515595554e72aaabf7caaaa9b9555409e55553655557dcaaaa01f2aaa9cc54924a0af345b51022e490b2aa2cb8555022e32822aa920502b20502814945160696b2056061692d1d4082fb40829b40c74555540a05028100000023541418827346880054004728822828aa1500020149020140804020140850405d40805028140829b10174554140a05031d408273 := by decide +kernel
theorem a3 : Q 24 0x9101209cc6803008829209cc41496412088c6843009048325e09005029220246243bc1209048140009181230b8a388358f98a040c0246028c461591750c8824123a228087f88a47468035010f71a10c01040101752db6c6506543bc00ab082d465060128a093d6a4d9888293962282461a8a28a0aa114d69568a21342e2891591491794ab179e5b5c5e45145c45245e45245545e790df45547915516362e2a9cc5e79f98acaa9b179e5a62d8c5c50673149179449e4462aa2f2132d84e361364271b09c6d18d8aaf353179c5a62f3c82f8aab2230c8800000a05d46149180208563a151410a8aac7465691550439c65690080473c86f8140baf2d3185246069005445542a292151422aaad31852465691551551551550002200440105020440082402151c84050810a804028100a80a0410bf00805028150174028204204029204028140c7400088000d711240881a820042a002d85426830811ca042a01008041198041f9a05028106d00823340805240805022280ba010796810446a005020827a80ba2a40a8924b15102292a2881155479150a2e229281149408aaa05028140a04119a041f9a0414da04119a48104e68151028140a0502a280ba810466810425d405d1524920522da8811715050cf42d8e362a14271b155408b8a82f29205028140a0502810524083cb40a05020c2d4510209cd028140836a80ba81061dd0209cd405d := by decide +kernel
theorem a4 : Q 32 0x28b80a2e092585c16490b86180a05028a68be8a68b0ee1334593f15fbc5345143691428b85ca1150aa259649249642b4925a101ac942942998532a134d57d8dc3baa6ab27eabf7aa68a28a05c124b2816485580d85028145345f45345b42668a68a05e29a28a1b48a151ac5c85145512cb24924b2c5215a4b285250a4cc299509a6abec6ed54d54d5409d5340000854500a00010ac20820a40185044948104940a486de7d0441c1b41341b417cf485145000a05145140028150228aaa28a145171029210205245500aaa288a28a2e205f9815902ea88c40029288145028a05159145d451423c5048410628a1948b22a1416d0a28a28a2a08549248b697cd20520521da46b4035d248215a49249249448d628a4a5120520874a0a85408aa242a050ab115021442a04514282a060155145145000a1144514517102fcc0b0302ea88c40029300a281451056451751450b7809 := by decide +kernel
theorem a5 : Q 40 0x351a88351759331a8b06a06a20140a351ac00502ea00451035000a051b626e26e3ee3cb0dbd386cd0d9a8a2a28a4d5408a4928b546b4129028104108a410f1145216cd2dfa0f2c17a7079609a09a8a2a4d548548a045450a49235a0845045148140820a292134b7e82fde0f2c17a704d04d000c40510106a20016200106a025048920209266a45200d9359f41e582f4e09a09a0f2c02440208241800c8140ac8c28005164119018a318241a49241b4371f716dc3654bc361a00ccb0c60036a20201a1018c2042b0000a401a820912800822491a6f3e82db07e609a0fac1340244020806240048140a01230028a006c410901c1190d883482490d1dfa2b6ff86c05c361a00ccb0c60036a2003606840630810ac00029006a089400489091234de7d0425c1f9826820b04d := by decide +kernel
theorem a6 : Q 48 0x61841b4d91830246030836440180d80006c000302422893692693e936926e20b34d00664863001b5100c81a1018c2042b0000a40188a089400481081234de7d042fc1b41341058268184184105800005640000a28a041a0a00831104921acfac9b1b70d920f0d145264460b050d882928a228a29ac5d456e7140a28b223036cb0886c0a3b1241006e4920a4eb19661a1bf435f47241e1b0d868241220245264cc122921b101201220140a4824024014000908a200048a281436686cd81fb0392f0d82c36686cd000ed9998d400da080806b0b2c4220410ac00a2824480820810884869bcfa0f2c1f9820b04d04d0000d8028404048800412ac08090145008100209116a41200db9cd41fa0da082c1341341b46a35106b20d46b26635000175900000a05d401201a80208368fdf89b8fb3971e9e1b0d := by decide +kernel
theorem a7 : Q 56 0xc00c540a0006200000c001b0440088001a0d1e86d8f98351f583437386e6630000ed0a808428600c650422182042b00009420084408285234d57d7cfaafcd5355f5aa6ed34d34d3601e82b98cd21924900721a688fd11f2dd35df5ba680eb199218c03ad24d00c818560318422bd9800042bc03191ac0ac324a5ab00322108215a469bcfbcb6f9f9a0cde7d7c9a00c59998c006d44040342031840856000141048940041020a2469bcfa0fac1f982683eb04d000010119030500c0003050000000008ea0619145144511714d17d174689a282c0199218c006d44040342031840856000148031141048940041020a2469bcfa0b6c1f982683eb04d04800980400010000900910000400360026412125c5c06f196b26b3ec3602e1b2d := by decide +kernel
theorem a8 : Q 64 0x54944944a28a4c54510b2c6c542cb1b155408b8a82aa9280a40a05028140c4948fdea28a485a8a290e6a28a410752291d523aa47548e80190001000c8000000640a2814002000361080369228808d17d4db5f346a05a351a0018018a814003200c4000018003608844000d068f405b8f98351058340030000c0003018010a400036088011000347a0d0db1f306a3eb0680060062854008006e7000005c4220000449002014000d1e86d8347cc1abd60d03b0dccc60032026c80004cc998ca06448062920204a10041020994877eaadb34d57e6a9aafad5346206803105c60188c401b1105806200ec4aeb0001036208462488206e49f334d15fb1b70d9eb868020c062a20210204c80008a04041928008204140a1bcfa0b6e5b0d964f0d := by decide +kernel
theorem a9 : Q 72 0x515249405290952132442a224f10a2e2292a06292a0bca49288140a05440a4a47ef5145242d45145145148a47548ea91d523a00124500900032c000120004800204204a1a4fa0c97c361b0170d00001014083080121003083009010411010082401a422836819bcfa0da09a082c1341b45492492c54408a4a828978a0822a3c8a85171149408a48aa829248140a05028105240827340a0502088d450175028140a0502a280ba810796810446a02e80000132060a103000000000000017500506b145145424e29abd5a346a058aa0a9152a171448aa8a48aa8a1b145455165808a2aa2922aa2922aaaa288a28aa8bc8ac8bc8b05045945555398a48aaa24aa23155462aecaacaacaacaacaaaa2aaa88c58aba2c55d15556a68a2a282e994111492ad2cb04124a28108948035020a28a0914469a83f41d182682db041609a2a4924962a2045254510a8c6c5428b88a4a04524554555248105028140a0540524083cb40a05020c2d405d51028140a05020a80ba810466810447d405d := by decide +kernel
theorem a10 : Q 80 0x3187678e2a96d539e20b66164d86d6a9cf154e78d2ae2a92f1a55dd96ce7888d5e5939e2d35695696ad4d55446ab4d54daa0b54d55f6040000a8d6508b22144d0480405405472282aa2a8e401a8e511518014506390a85515422aab5311154132ab2aa8c55d0aab4b9559554555496158eeda699d9b3660336c73d8e7a9d713b6041059608cf3b9d39c278227f81c0ba082c11988c10514a155d51289205451205447955d45540a363e5140a28315117945540c75028104e6810786818ea04119a40a0502a440a05028140a40a05028140a075d7521c018301808ce6335a55a4157f6d3541d79541741a41198cc17411982082330466082082089b82088c1659923b0172490d93305506a6ca6d5555a9aaad4d5118227e082e0301761a089bc763b1d8ec763b1d8e80000801841800484101060120208220a0104803484506cc9acfa0da09a082c1341b4515020a49258a881149160285479150a2e229281149408bca4902814083f340836a05020a48104e68140a04111a8a205028140a05450175020b6d02088d405d := by decide +kernel
theorem a11 : Q 88 0x171172045cb488191404670984b40c885471828aa0a4814622ea9290200a0544a28108a242282282475499b11446f68e448f392d1275ad1ad11dfd7b5a5a1a8eeeeee8e5fb44d68923ae39e8929d68a4c71d115108859a283437f09689510ac0dbaac6bd024d2942a4080233e2fe8142ce8200a0520b340c05805022063504a0c9609d6d6351a8d46ab902b42be5a635048240103028140b03048809500ad0ad5634e012690124cc408050af8410201549e10ac0281408ac46206311ae2730ab1c8c4320b68363104aaed60081800502c0c128760900019f50a04ea230c8412ac02a08ab25a495601500cbaac63d2ad02a255aac61c92414d929b266326f1570901a6c12494d93893c92092c9a41041045fc1e18208ab820820ba0ba9b84f04105d04169b05822305369b177c5f7f17178e4f890e3bbe2c3803c5f7e0b7e2c3c712de21b7dfc59c597dfc5b5e0b3cc5f7e0afb22af0b4e48b38ec91d8fff0171d16f62bcd022d0d032206440c8a023384c25a16514f928b28b28ec5265598bca492549ea214740a0544928a28a29145145148ea91e7c5861451098a2e22e028c45c8a213c45170b80a091723115426a8aa8ba3a2ec4e61915504aa4b172ad3145170a4844128ea2e09e0ca209470645058a68a6b := by decide +kernel
theorem a12 : Q 96 0x1860036a22101861021584105045045044a28140a0412147bdf2b305660aec10583eb04d048244048b0122c04825569b0482412488c6048b88c29ac1200240a00048c00a88ef8540244269471000820a0122082ce4d66b1ff83de3b84770b2c764b84760aa0fec1e5a608cf96986d5045bc1041046608cc104107a608cc1018208273046608cc6609181230848cc12492c604ac465c82412482491f702e200048c024eb0002308095116c40c804764b1a6cd6200048c8024604a0412492c13ad609181230c09171185358241309609160244048255640e31348249048140009180151001232388001230a0123024554925924b25c43928b2609c901924bc5c9c9258ec7fc9cd923ee4e248ec91d92d96b3269249c471c770381a6c9a717df2477031d88c971714f64764b25f63b058ed362e22e38062e22e47238cbab170b896dc9c52712c51ef171171151c45149c40a3165662ea8a228a2c149028c45d452d8a2e25b7df160142a8ab2ca3195503b460c612c55717d8c455412492c13ad60918120918122e230a3b04824120984b048b012091dacc6269001205029388246005440048c8e200048c28048c09155 := by decide +kernel
theorem a13 : Q 104 0x28a4c813175260a1b02ca13098a13358ba84de628164a42f24b037331286c4a206e49049248eeeeb59acd77241e113c05c340000428d60002558414235012884504422822114520b786d660aee3d3c05c3610fa4e594770cce6aa06e52178a08b58666a15124a86821145205020a242cf7b41acc10582bb0416082c13400210144041a8002c400208404a09101048cb004525ed959833af1e9e02e1b083c01a8d409420201a8840410ac00a08a08901048224057ef7cacc15982bb05e9c1058226e28a00a02490a920890b0000028a2dec5598ab3157613058b20e29a28178a286d228514542a645ca249244ac92490ad12856a14922542a18453ef6aace36bb5416ac83aa6aa04e000028885000021584104108920a0502149f7be691c1b415d820b0641c101f := by decide +kernel
theorem a14 : Q 112 0x6b0340188286e06e0800183620a89ac40076257970884440d890881b10493e63bf7bd5ace02e02e7ae1b82651488c2a21b08a28844230362222c8823259485c248a292777156681697681681688fd1a06106101ae0b00237019013642211129178444147720660920923bb8ed660b05c5dc05c8df9686e70dccc60001da1512370828600c650422042b0820942a1882842090ebded505f2b35576a82d5f5aa6ed34c1bd34d807a184986690c9267249073ef6235988d76e82ddf5ba68183199218c03cba91a2c84061580c6108ad8610410af00c6508252a1a6614150c2090e3def959f20be577bb05f3ebe4d000ed9998c006d4448bc20342031840856104141128a4414082437f7be566082c15d820b07d609bb494b926ce00e4936c73d8e7a9d713a6c7345820c04674c763b083e491d8ec39a6e4 := by decide +kernel
theorem a15 : Q 120 0x1967372d7ac6606c879b8edae33aebae6d979764779b6691db321847f1be6b4d90e35d9a60ae113c8ec76484b25c91d8ee38c92474473198b0c078aaeb25f54b74bc69257c59c60209cc1a6030119c763b087e491d8ec85f4e46180c8000a06240ac2082246640602481289192ac208905b4314c884763ffcacf95df20b05fad935925fda621cdae15e9807056c324998072184c61c9241f7bd88dc1c46b31182c67eb399a28a020804142804020ab082490112240828f78ab31576282e57a7156689a892b8006000180006030021491080d80a1102a4d1bda2b34566882d15da4c168fad13400300036850a04006e70000051d814002241164202892a1e74566816893d2ed02d7ad1a0761b998c006404d9088442664cc6503201ad25020942a44142104876b3541648f36eaaed505abeb54d := by decide +kernel
theorem a16 : Q 128 0xec6a0106b101198c6147804440c8a02686630c0188c401476050d86451d86462210128a02874080541145148e89087d411411411451484dea4745bd8af3408b4340c8a028b84c61a064501b6442ca4ff25261328b28b2acc5e5244a8524902815212d45124a28a4523cfa91d5145145148e924c924769909258603249249dc9c4981931d26980820c0608c1a6484df23b1d920ce171d8e8b8e28822c09c160b8827317401882c18c745d0862e22c28a213145c45c05188b9144278baddfc5170bb19770efe28259258b85145c2921104a3a8b82783288251c1915662fa29ac54924815942446a242d510b2aa2ac2f2150402282151554964080502100502b2c202ea8014014080414da99d40a04031d40823340a040008801100490222820042a0118802f205e42a810a80415d80419d70080502814083680415da04028140a04159880907a0402a00502015002a024ce8106dc7192972439c9208e30c155d673541c506ac755a6020ba73041041199ce484cf23b1d89b9066738ec74926122325c93872482339824924b27127927925934c0603010537c38fbf248ec7648ec763b1d := by decide +kernel
theorem a17 : Q 136 0x492c96192d32587006492e0cc961cb5f0e3a7324924adc9c491d923b26132873555930a3e49249248eb0c321966d6190c8d460c33adac12c95ba23b0ca2c8ecd04b2430c804825108b2094591d9578c4004865115164628b231048c1a23b088ec628aa1d688ee527f4551da6c16d925f94d05b4590aa2cb24ee8aac9cc12492c139860904ecd8241230245c461476090482412492c122bac122923b04c79f189a40048140a4824123ba57180151001232388001230a01230245651451a1a45228aa18a8e291450ec231146845e61144500508a2a7088a80a1108a21103b028444b2a16047068854224af2ca8ca2a23b0222a228aa88b034515432190000c825108b20910b200645655e012096695d12a708b23b6582400486511516462882010482511d8447609460888ee559a208ec96232eca682da30028c65d44164e609048241209048848cc124dad62095c8240048048251000246012108c4023082124b58800023288a7c622b00aad363485a00918028114502aa13228aa87234826f34550d04c14827fb08d605810a91140a8a1020ca50a510c5265005249249029208249200a40a49289029028e28e44e24b449c03591cb4b963a9470651c51251252293c5148844628eaa225638a8b118b252e812694962a108028148143a00a040ad0050388cc6281 := by decide +kernel
theorem a18 : Q 144 0x1272ca4c254524b0444a2524821434a45141145140828a208a1ef68377f06d0576082c17a7072628b80a2e092585c16152586180a28a2816f62acc5598abb0982c5058afde29a28b22924d054915fa4924924a24928944929328a4b5d5dd5c1b63abc05c365a28a1b48a145c2e145457e2a896592492590ad24968406b285250a86150a649fef6aace36bb5416a82d57ef54d145140a0249242a0890b0005005145145345f45345b42668a0b14d14d1450da450a85145508b94492489592485692250ad250a44a8542a150c269aafb1bb5535505aa6aa6800010a82850000215841041411411241411408436f2f9e082c1b417cf05f3c1b401860036a2000c30810ac0002822820822510820084091a6f3e836836826820b04d := by decide +kernel
theorem a19 : Q 152 0x20000546b2845518a268240202a02a39445055441051547200d47288a882014506390a85515422a88aba8aa09955955462ae8555a5caaab2ab2aa8aaad2d1563a8a2a282e985d6289255a5964924945144929006a28925144a14fdee36b30576082c105820b04d15251240a89e6902a282e209cd022d8e362a045e426284e362aaa0b8827348140a05020a40a05020a05028148140a8a02ea0502810536a02ea05028105405d4082731a8d441acd632c6b20d46b00005100d44200a05d401201a802410178947e2b38bb8f4f0170d000106b0200008264064120448082081402027511450486f3e836c05c361b0d000106b284000041aa0b5002404104114104858e24090c6f78bbf82bb05660bd3839304d0041a8108a1010082101042b0028a082091202082089086f7cacc105833ae0bd3820b04d00084081010120008264080910448081002411488b10486f3e836c05c361b0d := by decide +kernel
theorem a20 : Q 160 0x96496090036822c840130a2c12204105028a24a450249288d379f41c983930659c13417c71450050054804f059209a482228c05145099a13f4266a4d7613c984c1613342668184000a4e83100014516060981b0044599040da2e09241209248686fd55e4e4b3c361b0d0012c92c12006d04590802614582440820a05144948a049234de7d07260e4c196704d04d0240000c825108b209455c400c804825108b2094591d80090ca22a2c8c5104020904a23b088ec128aa2223b95668c1dba15269729a0b68b2222ab34b4632e8c30c36c30b08c332060360061860001b0000d40028a482c92b725664aec90582fd789a28b8a28a145c2e02ac52410256c406924484095920ca04a798457e2ec214cb26b3eb36a0cd641669a5b3400050100012020104ca01040b60240129444d47d46d44d441729a89a0d := by decide +kernel
theorem a21 : Q 168 0x1800ca0140800dce0002544024002241164202408d47d59346a5da05a341a0761b998c006420884c851429984b0c80ab4940824a4502482650efd572669aaaed505aa6aa681581a22c410370480019910226b1001d88111036248606c49040dc8dfe69aabf664e02e1b0dc1328a4461510d845108846515181b16441192595246328a48d17d5934bb40b46a351a06106101ae08016780c8442223225963220b206606c490490d1dfb93c9c5dc05c365a1b9c3733048000ed044b3c20a28543116091024828424a18a049050a34d5727cfaaaed505aa6aa6924c26121b2613098ab86188b2643219249222e1a6a6fd4daedd05ba6ba6803324b1800da08b21004c28b1840820a28a44588929140920a234de7d06c1c1b4196704d06d := by decide +kernel
theorem a22 : Q 176 0x14551492e84cb1450a49644a4924a461a8a249488b514892514515b6aa6305760aec1f9830ee0da008350050800488210105a8004803114102004802531b7170706d05760f2c15d8268a2b28a328a05640b99471145145140a05151151028165965444a05c6015980366d65c1cb6bba1aecb769acdc5b60001901b94200620064428264080485ae204000244a0eed55c1c15d83683cb05760da49309c4984c24945930930984c2d7924924925b6a6dc1d36bbd1b6f86bb11da8a4a2054491ad205451124111a051479455488a8a051e5444904468140823349020a40823340a04140a05028150175405d49028140a88140a04150175405d0001864111d8400048c820a01044940828a2911622890511a6f3e82bb0726082c1341340030000240006030021411086440240145089a8fa89a8e4d15dc8c1689a0d := by decide +kernel
theorem a23 : Q 184 0x1a8d66b18635906a20d401ac14400002817500080000484cf9e36e2e0f1773971770d145265145359328af3029328a1314266b17509bcc5028797944960940a0b72cb25824a3b8def2ca5b75daeb707a1aee87a3a1db435dda681580d80dc2e71ac0dc6180dc0dc6180d8000a4814086002815d60010000903190372d6e7b456e0f1773971772d1450051404804f059209a4823824c5028a13b4266309db235d84fe6135d84e1dc53451436a4613c2e508a13150ab2c924942b2ac06b254354349285650c29256daab83fed76afcd55dab0ef1b345154524b145212a14924928894944928a28928a2894514b6d54c60aec15d830ee0da096f8c091061499b3185809101209020149803204009028000140818000a0614567e6cdac98e06bb6577a36d936802001441410300042b0828056a048488282211452db7970705760f2c15d83682bb := by decide +kernel
theorem a24 : Q 192 0x2440041062400c8140a200054640c86598208249242610e1b8fa6bb61b1670d64d048009824324000100b08140d44028144130988986925b8db8b83c6ff80b86c6da28a98a82e3091608a24942890862921208a050485dea241336b26306d041609a0f2c17f7da69b5d34d807b5d3492490bbe4925b688cc623b446dfe18edb4d82c92492612c930925c9c984c24c26485cf2492461c96db53707e9aeea6bbd1b6ce7680c8640640ac8643200005000009028004a00103220b0622bb47744e2b5d8ad762b6d8eed66d18618614d6306460301b6000c00009d86a00028028a4fcc9b49707d576caef46db24d24925924c24b24b24c24c24c3ab15b2c91592cc2c930c36da9bb53735f53af79af6d88ed := by decide +kernel
theorem a25 : Q 200 0x45144d70b0e06d414bde28206d0ae161a852492ad08945048220821144a5b6a0cc60aec15d83f3057609a8a2a28a41629324956924945924a25148928945144a28a296db1b31836839305660c3b8200e2a40a892052481149514408aad8e362a14262a04525022aa8140a05028140a04119a0412df4902902810446a288105204140a88105440a80ba81044630c20da0c8e8c3184186006d323a01880360001b0108030242289252e4da498c9b496ffc56619edb000104a1010120008215810122089010482200450452db793183682b307960e4c1137451514520accc2c492ad24995924925144a24a445a8a25200d4522b6d8d98c1b416ff0416081b830ee000488094200001012800090a45140008a499882089050d41fa0db0d841f0d868033203048080ac840360985160902b0820a01200c45145220a04224828a5b6f26305760aec15d83f304d := by decide +kernel
theorem a26 : Q 208 0x7986d8609000405317080ec43116095142a402b0920a04142108920a286db555df2dbeaaed55dabf354d24984c24d64c24945931570c3099230e4924925b69cdc1c66bb19aec67cb119a00ec66496090101590860c122b45825041320560578060950a55a661492ac202b4904ca66db7931f2bbe5771b5df3f3e4d006acb0c120202987840360985160902b0820a05145224a04224828a5b6f26305760aec15d83f304d028245004446145140a2a32cb2a2297ba96216014052c80362a504144828b418c2cc06b8b564c120904c84c30704c264cc120988b04800904c08e0001000091242006c0264121b03b6066396c59ce5cc9800080372840000402b41320008010411410485fe2401283bb7970705760da0f2c15d8268020d44128400844108082d400a2820824110020802531b713182bb0675c1e5839304d := by decide +kernel
theorem a27 : Q 216 0x6d9bdb635e2760180cd7857b6d752457ad0c945ec5576da23b447688dfdce60b0df6d8000c094111d84042012094104048031105020a28a08a241296daa98c15d83a305760e8c134003000024000600901014202103015102a20016d14c62da2aed15d8abb17e60d000c020140801d80f3000006a05440a02405642003688015a298d2ed5a976976be60d03b0db0c12006420284c80cc61825450a900494080ed05084224828a06cc6aaeedb555daabb57e6a9a284c8a0502c14535814502814544d625160a88a5ee10028a94159885515a298d2ed2ed2ed7cd5a8d009101204106248317019028140ac8061e054456718208199209198cb9686cc6bb6dc5dc5dcb65a3102190363181b00372660018760301316018c007625c1800081b1042200d8921b6daab31c5dc6ff8bb9eb := by decide +kernel
theorem a28 : Q 224 0x763b8c86c37198cb3438ab8ab61c30c9249200e465cccc66370719acddf5df5b1cd51412922615492c005150142248098a28a09028a28b2fb298c266397d95b7e559cbe8be8c308368306461012300340061001b0006019006028180a498c931b263d7d6567efa4fa85510a2e9858854924ca8524925230d45125145144928a288c66354c60fa0acc16df07d56d0002200020590a08090402150c800508104a04120100804028140a0414d80411180810a08810082234902220402a005020a04111a0608f69b6989d36b5e989d24803924860f24b6d3998ce76c2dbfce62ee1fedb009120240a48149048009028140000a8c034021203142380028a0564d64c6cda2b6ff65665b6db36924c13924c24b24b2492480e1c59d4901a2e1a18ad964e2480d985926185176da9bb536e0f537076d76d88cd := by decide +kernel
theorem a29 : Q 232 0x61841b6183230641220030003200d80030103030c0500122926324c6c98f5f5959fbe936a152285173203170ac8a854924ca15a65250a4a42c35142928532a26524a16516a285946331aa638dfaaacd56df57de6d02b0c8acc618645819103200660a0500002a20320094000002b23b85f1d98d56e0e3b59d0fd1dfac9a2922ca28af3260ba88284c270531f9055586d86050d8143cbca24b04a051249048c881b86331b83d0d673d9ecf43668000820613080019652019002000112ac4108acc9c422001323b31f2e0fcbbff26341fbcfac9a190c802b0c80984005142206440c865948064002b4000004c8ecc7cb6ff263e56683f79f59351798ed8688ed223b488a63e8a4422856a10ab8596a1490ee04ab0a015a0820825598cc6836df4198d06b341fb1bf793461d80c6030602028ec200564a2c65942856ca2c6019494884412ac248246331f2dbfc98f9f636b3e7de6d := by decide +kernel
theorem a30 : Q 240 0xee30c6161443628ed94580d80c802a228ac0a006454451586c503b14223b0281d8a28a051616df3198e131aafd85670fa3b3461580c00c8a05660143233200140ac8140c18151a18b83028447605183145140a2aacc66331aadb7d57ed0d66abf45668159170a301511d8098a28ac8a88a2a028ac544531f080a28a90a2a145318adbe298c5f426b317d17d14d02b1860c802815900cbc0a88a3b00322a22c03b140ec5088140ec5145028b098db7db7e131aafd85670fa3bb40240c00640400a3b001200080240a2804800508808817d14c62b6f8a6347d15662fa3d0c8ed86090306020299784142a142b65160900569215c42249561015a48246331f2dbfc98f9f636b3e7de4d048ed1609030602028ec200564a2c12a14ab00569290a02b412ac202b49248c663e5b7f931f3ec6e7ff9f7931924924c24b24b24924c38b22b64945c248ad964b24a2d985985984c6634d98d37ed4e7ffdf44663 := by decide +kernel
theorem a31 : Q 248 0x150a92425242c94a85140a112404c500516531cbe84cc72fb2b6fcab397d14d145514c2e130aa49051701450999fe170145c30c05028a68a6317d15c1c27e8a66e2acc5f50a8272930950596214cfd244a85249429484b5128a25228a291248c66355c1c1f4177f05660faa9a2b6fa82a954aaa954aa8a4caa8a66e2822c6e554177f1559411559411559550466292a88e50984c594595517909822832cb2aa2caaca4aa23955962aecaaab2caaab2832ab2aaacaaca0cb15765555118c308369b0b06048c06106c2c00603600603600018120514931926327d25764fb8acfdf4000040564614002108224643009282208291162281451456daafa0da0fa082c103f07d000186411358400180ad25084041592c4412ac210aca264450a4123198d531f3eaadbeaacd5f506681800c8028028ac0a00640a28048000ac0480a3b080028440a6315b7c5318a6347d15662fa0d := by decide +kernel
theorem a32 : Q 256 0x60300315100190001800060024cd7c01b0442200068318f41ab8318f51598f4123b258240c18080a3b081af815c2582542a142b651609005692910ac4492ac0158ad24123198f9957e4c7cfb1b59f3ef268adbea1152ad141342e285545279118bc8a6ae2e3c9cc5e51e799571791551791551791555466293c88d1471145171545159c45045071698a88a83145551279118bca20f268e130984d909aa2828c6c5c7117914114164462f2a88c61841b4d91830246030836440006d8d3c00091b0000c0908a24da4da4fa4da4fb882fdf4924926125925924d3c9261c5915c3ab15b2c924068b661661661b6d4dda9bf6a73ffefa23b40000405671018c2920400561044c2328460125045020a44588a0514515b6f3e83683e820b0439c1f40199218c006d4403206840630810ac56000a40188a0894004810812b6de7d04d1c1b413415983e924c26121b25926130985964b28b26492465c923639ad8fedb6bab374d74d := by decide +kernel
theorem a33 : Q 264 0x206c41941800128b50a0d504905048c31225145218c376837b86c361b0d1a8100d4202e0281a8496b880c2d590032929028105020825098cd6db06d04d062dc1361a190c800055902815904825904864322b36704824322b738645579118259118000a28ac8045641200bc8159119858aa825194564120b6c8ac8c45545545563a2aac88c120910122c048809000149800180145001205943206c05000ac9b3b26365c1c57eb2b3f7d24dd6bdb10cd789db6c4335e276daea49afb2f325bdf6267e4b34966331b8392fd77f59fbe8d80d858001801b0a00036c430191b0000141205149349319356e4b8393ee32efefa09000a05241209048000a05009048028a0002810300981b7b814502bcc7668ecc7037071dfaefeb31dfa3bf40240080048048005602028000240a2804800508814c62fa2b6f8a6347d15662fa0d := by decide +kernel
theorem a34 : Q 272 0x5798b2e174a2ca2ca6fe2cb2309e14d61316514262cb8d64b174b2bcbcb85965959974a3b79cb29bbcb2d0cc6f2f6d0cda1bbbd0ef74334d36546fe10ac4a85940a9014760242842b28416595296248c72da8d4eeeaf68d94d94c7b6db00f6d80a0562edb6db6028db6db0d45128676129bb8c4897531eb6ea6ea6eb7b34d2d9a000c841000201108eaa5440b30d28c3014046346d46a355ed1a8d0680191804423a80061806520200228a081402090248d66335da09a0dec1341361a8594dde4b251651651524a14924944928925200d291291246331feed04d05ddc1b41365a05810a1042009265249279a500412543485318a6de2da29a13bd8a6a351a0064002840940001949e6846405a84194124194194b1652659018ecc7cdbc9bcccbfecd66d64d := by decide +kernel
theorem a35 : Q 280 0x14b62a25b150a28a28a0762a2da48b68b6894912920a16d86904116d3cd41116dd663759e7eecd75dedd669a696eddb10f6dae674db33a93a48d8f2492491966369dacb35a716e69a4bb50a89ac5428bae018b85358b851524932b54cad52494cc3511af1c7ac926544ca79a48d6c80d458b2b17998de76bccdfddede678ef334d376c43db1aceff33b6d99d49276359dbec732f324b6c9d7e39b31b4ed699ad38b73a76d9a68000c3608e000d92019002000116106d4e7c1220496a63d6dd6f7adba9a3b359346180030470014584184186c900c82408500032125a98d58b7d6d56f6a9aa9ac9bb661ecb65b61761965866e77475925a046b04a1aa0820b25a98f5397d6dd6f7a9af334d340000149028048c01201296ac425048004884b63ad40831271e908a8649c3e263c6dc6f789a1b35b9cd26d := by decide +kernel
theorem a36 : Q 288 0xa3b028a8a278a281450c8028a2b205159032228a2a147602090a90ba8a6314fbc5b4534277b14d14d14c636ac3186a06a10140a1650ad59218640d525ac45b092c104924b53598cd682e6bb4d66bcef66b34d340a2b085140a1064041649245b0916c0410492543496a92d45318a81e2da29a13bd8a6a352238da80c61a81a84050281ae218cb23581aa4b535a2d84160824950d2d4d66335a039aed359af3997359a87e86e00640028159048ac8c00092646448c026e70891941124c8c8911901a6562ca88d6c80c7663e6de4de6f669ac9aca17ed887b6d49649db635eacedb5747c4e65e6ce01b26b3afcd98da76b4cd69ccb9a6a138338a6b35a0fa358a6b489ad0a28a85358ba9acc628a89acd682e29ac27fb15e629ad03d01c535a289ac514535bcc5d4d63315d628a88ba8a29ad1d4d6f8e2a2130984de613798a1314d66b198a29ac5c45c4d34d643359acffcd7fb35bccd6f3199ac867ee633ef359acd74fede6f3a69359adf74bacf3cd6f3fdbcce5cd6f3199ae93e77672dfeff7fbfdb4ff63375fede74d26def36d96c467be7aecb767 := by decide +kernel
theorem a37 : Q 296 0x1b5af6675b593b625eccea492c9db5747c492cbcc9cce39bb7376b6b9b9bbdb6b9a69a2b81b2cc289e3b66125b2c8ae1998ae115a2e11580c766fe3b15c22b859859b6d76f36f77b34d659acb31801915b2c0b08143200028a28140028ec0a0508ca28149028140ecc63bb55668eef669ac9ac98d0a8a285428a2a2454944a193349249242b492492cca50c2943080c376aa6deef6a9aa9b09b098c01a81864110880061aa4b50809a92c4416082ca264446b4925a9acc66bb4d669adddff77b359a69a358c3185c886c5d456031a8d40d40a88a05006a2a22ea6b14b60508e088145145145d4d683e6b45f35da6b35e77b359a69bb6cdedb564764cdb0ef515e9230e4924923a3a2bb4ed199a33bd8ccd34d1b5cd8c35d6d6050281513c0d710c617226b1756486301a8a88ba8ec52d816468e088145145145d4d663359ff9aed359af3bd9acd34d := by decide +kernel
theorem a38 : Q 304 0x540014549281241248040b69042219249e60d1e8b41a0d04af29a0d145924924260a0549428948205b4a28940828a28228940a43507e836c3610fc361a28b22924d2482a491dd24924925124944928948434a452df7d06d86c46f8eaf0d00024121000001200080240322440400041467d66d04d04d0665c1361a00640000001200000240a28104811082111a2fa919d5a8d4b3468340c200206c6803609c000281606006c12044400d88208008206e672490d0dfadcf6c59c361a1b3401060315100cc1081026400056140809006128009004204a1bc98c16dcb61b0172d003200140a30ac8c0009219123009b9c20a08921912226428311d98f9b79379bd9a6b26b263 := by decide +kernel
theorem a39 : Q 312 0x42a160b0362e81b140b92492dd446b8c30a0250884502084514514894863b6d05dde1b0d86c351c2a846c9144d6914525be4884436114510054440c0b1188a10049148c4818c2578b40b38351a008200292050098000828181012044a01020041222c45225388a449f6e735066306d0455c1341365a28128a85960949132165828a05089202600a28b298e534276ca6caeef2dee5345345145798a2ca13129205c2caf31651450059525d0152089202613413141286145485477154a6309db29b2a47ca4ff29a28a00a28a2ca92e25240b28152089202690a09420a2a42c8a5365f4276ca6ca90f2ace5345f4577715e68116868191404672206450119c266cd0b2a47c42ca2a82932a438bca4924a247f40a0525128a425a8a291291452237a9145148ea909628a6b451428b0e170b85151ad265e6c35924925aac96a92653cd245b4a15924772d9a5bf4b76bacd2d9a5b25f34d := by decide +kernel
theorem a40 : Q 320 0x28a8548a142805c13205245028ec0028000400ac802c0c2020150a282548288858298d5a8d432e93bd1a0918604824617024320900120502060123002a200820a040c082014414d60916326366d159ac8c7a73b6c00c80001400480032142d81190180090800c84000c846b6535c62c8ecc7cdbc9bcc9ba0cde4d66d00684060040564b6006e084055841050081288281092669251450d3636630537c134117f04d96ed34d313a6c03d313a49249222e484bb447e88ed11d1b9cc1669a0000202926b18524d69ae3000561044c28b1912300928228220a44588a44a711451450d37931836826820b043dc13769a69894d7d3601e9894cfd249249131e4869a233188ed119a7305a5fb6c3230c346630c6906120000a05640004440640100103224926fc766335db0a3e1b0d64d := by decide +kernel
theorem a41 : Q 328 0x1a80481801a8028028ec00480306055a7001205140240c00a055584424c20032298c551f16d44d1471c53400090000012000b4e05009028a0120400502c088410020a68be8aa1e2da89a2acc5347a000c81801a80804b3e00240000a2804810080581108200414c6955d5a8d437e8d0005970300350100963c0001200000240a88028160442084004468a634a9ead46a1b7468587048241230c30a5b185255fd5dc123600120500024600544010414081810402882c24860916120364d64c6cda2b3591af34d241dc5150aade2a358a2a35a282690aace90a6b0911c51557c542a08c6284955d2492a7840a48289020209f1d04924a248148148d1551c535a798aa7e6b53746b4686bf62d0d62a5edb14d6a3cc66292a4e85eb115151f150a28aa0a4a8b98c550f1794b149625b499c5029ee9be8149257a51450725a05029265440a05638a46740e2db40b22349ff09628a1322a450b14140ba8a28a05145140811005650a28aa4828a6349ee8d433e8d16d := by decide +kernel
theorem a42 : Q 336 0x9000a00240c00d40405000048145009000a2a205318a68aa8e2da89a2dec5341a006c00000032120965c0c00d404828000105084104008298c556f14d16d44d1479c5341a0024080580010002802b200002006444100188b68a63154fd13451df14d0c81b5018019140acc02c2d8d40d40a050281a815182ea20a11358440a28a28a2b38da6b319ad4dcd66d0ef66b34d345160428a05012812495fc24905aa45b492dc2092492890a63154bc5b453426eee29a29a8d0b7e04007610140a3059f09258f655dc00ca4a08a408208249292131ab3b6c1b4134177704d96801b030000d40140156fc004814500902100000502c21108200422aaf8ab6e2da89a28eb8a68241220c20d20d20240048145001230028a0082400360410412404c83b5af15db0d839f0d := by decide +kernel
theorem a43 : Q 344 0x8300a2811020c021584105145045044908844940a247f777e5dfc1b412df0726082c193f0301801460c81b000902800123002a200820a040c08201441602458c9ac98d9b4566b240e69a498c61861861851d8c31230c000c8036000d83200028db01499bf64c6cdba9ac95b9a69268c30c09249630245c3064120122a2060c1230048a8802324b185940ec0830141229ac122eacdacdaab3591f7559a4924924b2d92c92490c864938e2cad3b24b271758edb1c91d92c36525d92db38b2cdb6d659a55eb334d25fa09000028006c00249258147600145000142619000144140ac9ac98d9b6066b34ae69a4fa00000a05640ec123b000145140b000286c0a3b0db638144b28a1d628145988a2c640709adcf6c26953ace13613477e8000004032012ac000200040121108580128414200444c6ad46a5c7453e8d := by decide +kernel
theorem a44 : Q 352 0x28ba4460a293a41514451451456452456e71451622bbf223036cb15e62c0dc9249206f1905261a1bf726bb80b86c361a8a2a28a42458224928890844a40844904228229006a464d67d05760e4c1c9826826a28a909521520b04511292410894504514810894412919359f41c98393041609a09a001db33304801b4115df0802614582440820a05145222d252281448290d379f41c982bb041609a09b2002a945005940a9044901348504a105152154a6cbe84ed94d9575e559ca68a68a286d4a13c2e508a1314262a8912b24929164ab4924942c80d12a185429428d355f776bb5573d505aa6aa68a28a00a0249242a0a0170028c2e14514514515ddc56df1575c5f984f26282c593f14d1450da450aa114515122e5124922564924912856942a14895a101a8614a185430a47bbbaaeff1bf9aab9ea82d593f54d := by decide +kernel
theorem a45 : Q 360 0x12081004c000413204048090104102004822911622926ff985f07e70171fbe47fc34517488c160bae8286c488a228a28a2b738a1914914588af78443623cd862c01b8209200de32490d0dfb6db089e1b0d868006d00006c00024c0600404880939f24c9e17fc5f7858f043c000014202024001042b02104812240412040090411488b11b9ede4c60da0acc1e5839304d0008441020202400104c8101224090104822004822822922df96df05770171fbe64c13400000004c0102296e898fa2bce897bca42e8af7a2bbe8a2a06d41579e282224c45a892492ad088988b4948828a41104228a45222d2bce5d06dbe0aec10583cb072609a0904880984c998244048000a4c140000a000489001a8900849323fd9359f62ee02e1b0d := by decide +kernel
theorem a46 : Q 368 0x61841b4d91d18630c48c30c20da6c8c18663762f180d80006c00030242289269285e4b6f92bb2727882c2bdb60001b01402b2781001584105068030224a40244140a09006928a29191d01f96df05760e4c10582db050df69a68c7f98dd8bf4d807a627492492445c9109cd11b6f88d7623c99cc1614edb0076060c0405d422461580c6a2bb58410448c2b01802b496b0818ea92558448c2b01a4b150ad7551f3ffe655f95df2c4f1b05f2dbe4d0000d8080ba85068031001584100224a40244140a09006928a29145cfdf96df066bc1c9820b05b6098f69a6989d007b00f4c2bd249249117243198c47e88e6bc46fee730584fb6c000360202ea141a00c40056104141a00c08929009105024a28a45073e7e5b7c15d839304160b6c17c70030faac2e20100413078408587050dc72ab0385402072101420420c13180415ff00a0502002920410082ea0810810082f8e9205028105d := by decide +kernel
theorem a47 : Q 376 0xcce6c60036a20190057080c408561001480311411280090210246331f3e820ae0aec17f704160fac000360202b3385068031001584105068030224a402449402401a4a28a4557417e5b7c15d839304160fac1340199618c006d44006c0d080c61021580005200d41128009121024f8ef8fcd5b8208e0aec13410583eb000006000180108080a0280600501118644500554715b7c565f15768e4c5058adb068d401ac135821235000805d442406c60c40288037040d880372490cd759a353f53755b6fcc9c05c6dc345428140158dc5145028805251145080b00a88abce10805245152160a28a2ea94bc56df4bb59340b4db4cae8d009048d40140a3327b178d40d40a05028d40d454458350cea28440a35145145149d716de2dbe6b6d9af26f3059adb6c1f68000d400a002ea000006c0400ac9e02800030028088c3228802aa78aa4e2b6f8abb4726282c56d8587 := by decide +kernel
theorem a48 : Q 384 0x884c00b3e0cbc333830f0d2e8917869f000ed9998c006d045a5c20098516308104140a28a445a4a450248288d379f41c982bb041609a09a000190100b5014019fc0000180100480ba8030028088c32228095bc56df49fe976b268169b60d004007610142834cd80c8092d4067f8030194948048828141230d25145242dbed1e7ae0aec1c9820b05b6a9a00d40000677019bc000064066702a2000036200da28805b4ace2b6fa5dac9a05a687000c00c540a00190000cfe060006d4400677006000d822026000684470dbe01fc2ec64d1058f58019fd921801b514019dc0d080c61021580005200c45044a00240840921f9bcb6f820de0aec1c9820b07d60001b010159bc2834018800ac248015c01810a4a40244140a09006928a29157d07f96df05760e4c10583eb54d := by decide +kernel
theorem a49 : Q 392 0x35d58630d40d42028140d630c65942b56b70180ca4a445b082c104924a6263c4f5cd769acd79cdb9acd34d0048004056400dc10802b0820a010251411050211249452db793183a305bfc1f983f38680090000020190000000c814502920402c0115ef01228a402345f532bab51a88fd1a8d03083083182c0240d5e032026c800095a7c22016c982e2008cb2c082490d1dfad0edb96c3646fcb400004401400b7e19bc3538317059e891b86af0f31db0c603060202b538400ae22c659428570a2c065242b884412ac202b490496dd17f96dfe5b7f9f636b3e7de4dda69877a1336d0570932461c900724922d7a2ba6dc1c67e8cd6633f44668183199258c060d0459088048ad16306456f3e1041455ac9568562b458c926614ab09208568d379f79627e577fb05f26a0cd := by decide +kernel
theorem a50 : Q 400 0x1200029380036048400048c0240024648320123048d6482542ccdfb26cecfcd06faec82c49dfbc93492613092c92c924384a2e1c60ade7d945b2e48cb9200e4924b6d4dda9bf6a6b3e1fa233461861858460c8c06036c00030c00189d80000a00c4525f5c9349f495db20b34d24dda66f7db5c3b27682b79f25164cd1984b2649222e1a688dc1c47eb4c17c3344668000080ba8506000ac208283009281411050282401a8945148b8eeefcb6f83a30726082c16d8268001200028048000a01205140240800a05811082005345f4565f16d44d156629a0d000240c00640402802003600000640a28149020160442480111a298d27fab51a893d1a0d0036000000190904b2e00d40482800414210490020a6315a3c5b5134524714d := by decide +kernel
theorem a51 : R 408 3 0x80a48c28c00d420891900125044220a40188a05044b1b713183682dfe082c13416d8c308369b2306048c06036c88c09006c0003600018121144934931926325764c3fe2b312fe58000080ac8c28100d42089190c024a088441488b1140a089636e26306d05bfc10582683cb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25)))))) (A (A (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (A (s a33) (s a34))) (A (A (s a35) (s a36)) (A (s a37) (s a38))))) (A (A (A (s a39) (A (s a40) (s a41))) (A (s a42) (A (s a43) (s a44)))) (A (A (s a45) (A (s a46) (s a47))) (A (A (s a48) (s a49)) (A (s a50) (s a51)))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk B p10u3d2 p10u3d3 411 10
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem a0 : Q 0 0x1887807b00f6db9c4ed4ea7534cef53cbba9db53b9a467cedb5d49e757993a9c7934d3db71cf7e9edb72b34f7eb34d2490603012412417492188e76092488c90796691182082082082230690410411182e82e88e76082088c174d3717ee2db78b37d7eb6b79a7bf75d4180c0602ec6183a82aeacf7541d4119eb483a82082330182082082e82e8cdaae0823304104460ba69b2bf656db6ef9b2bf5cadb669baea08ce00c18c306023380ea0d2ad20aaf369aa0ea0ea0ba0d20ba09cc10411980c10410410466082007a59a7bf4f6e0f3db6e9669efd669a4920c017830180920ba4809c11192488c904904904464d20822304105d1182082088c174174473b04104460ba236ab9a6b8fd71b6f166b8fd669a7b6de38824380306030180807f10695690552d9cd507907105d06905d04e60820820ba23041041398209a6b8fd719adb6db8cd71ffadc6690c063301ba437586e90e9a699dd233a4474d348cc662339baebae9a6b43fd6db6ee66dce16e69a0178649230e10e481b0555401ea82fbe6907907980823304e60820070418ec76491d8eba69befadb6d94cd299a53f594cd := by decide +kernel
theorem a1 : Q 8 0xd4e01c7700e0cf00e015f00f6d48ce69a6db00f4d349230e00be49200e411b6cd3447e88db6233617eb34dd4e01ca700e3b8071dc43db69836c3771db601fed713a492492461c90b707eccdf7d85b6e166c2fd669a493249316486e824924b241241263a4d2ecee0208208201f8e834c923b1d8ebb3b923b1d659acbf5b6db299a53f594cd299b8878078678079dc430d90dd6abe21ec43c04fdb06f3243776c43cce276daea4e2ce2710f10d92cd259a4bf5b6db259bb3f59a6edb67710f40703b534ea6901be0703a9d8104111839dd482330466088c1398381d48209a69efd3db6cf7ef8cd3dfada9e6e21e01edb6cae276a5d9dea5519ea49023ea7534ea72b89db2aa92aab89d4aaa9a69ef967bf4f6dbf19a7bf59a690c06ebf6980e921bec07e4b21d2037a5f7488e9a6967bb4c467369bec474cece600f34d687fadb6db43cdf5facd3596418ac07505d64860b20aaabed5e691982c820820823306904104105d05d04119820822305d6a39b2bf656db6a39b2bf5cafd34d := by decide +kernel
theorem a2 : Q 16 0x19664924815f8438eb24305556a6a83caad35690446cd20820831d042ae088c139c91d75b5f1d8ec763a69ad6ff419fa3299a530590c063301ba43758614f21d34d33ba467488e9a69198cdd0a3baebb3b69fbae9a6b43fd68fb47ee66dcc1669a13f8649230e00e3b206c155509baaad2ad20f20f30106907860820831d76771d924763aec763a69befae9774b94cd29bd7ca6e0f299a12f8649230e10e4901555093aa0bef9a41e55560208cc139820847e031d8ec91d91d763b1d34df7db6d299a5334a6067299a117e547a30746a305460843db60f2d476841c1fea334107ba8dabf13d1b69c1df1351b37d9be7b899ed478b66f9ed46d6f89839d475b51d6d47a351c13d467badb6d47007f9fcd46e3f9daa306fd6f46a351a8cf60d7e5a8fc6a3c5a8fc60cf68fa8ca6a329a8e56a374ba8dc6a3b5460c7519aa329c01cd5182fcf6db5182dc15e0a75194dc66827d504106025380b06171d04a736609b1d51c4e260978a3047b37c17136e3c4cf6a3043b37cf713362607f0555181dd505825351fad46e355c7e09aa3037825304a6094ca6dc704a6094c12994ee6094c129825329dcc12994dc1e094ca6dd704a6530338253299a094ca7db04a65302f825329dcf10c87b6c6bc4edb10f3389d9dd4ea710d97733dc97710f6d7527167138878805c96692fd259adb6d92cdf5facd376d48ce49a6027ed1dd4e69e0703a60410418ee19c74119c741e1c920ce4459a7bf4f6db3d9a8b34f7eb34d := by decide +kernel
theorem a3 : Q 24 0x196649248ec21c64155569aa0eb1d56905980820823305d923b1d91d8ec76405d399a69efd3db6ca6694fd65334a66801955d1008020846e220408bc32aba150081c8405e42a8108300c74028140a04111800a4818ea04031d41020865c0281008214740a05028134d66ffaa305ba8fe6a335460b1138ac43e4310bb55e00c1820f06030110387fd07487dc3dead20d2d5dd879d505060a0c10efbb3b06904660f0c174460827304105d05d0410410ab8209a6fbefadb7007f99a6fafd669a2a4a2492c54408a4a82875d022a3c8a85171149408a4a045e5205240823340a04111a481042ce8140a04111a8a02ea05028140a05405d40821cf34d66ffaa3f9a8cd5182d460bf24906071c180c6602e921bf0446492232412792411193482088c10411982e8208218f04174174473b04104460ba236ab821b774d35c7eb8edc59ae3059a69eedc7104870060c0603190d7c0695690552d9cd507965505d06905d04e60bae82082082e82e820829b04104d35c7eb8cd06fe8dc66b8fc16e335a0f0c9240d3c65c91d0d867c1541e5567baa9b55b1ea829be5360831d0432f017410c7829b8ec7648ec763aececd35d9fe835f46530594cd6b3b2f376b7430eeb59dd0bfb4da6fb69bedb5e9b39a6c2ee16f75a6daf0b3a6dd75d75d9dcecd35e2fef2f96dc76e3ba1cd34d := by decide +kernel
theorem a4 : Q 32 0x19100000140ba8c29230563a151410a8aac746569149044de32b480411c8140ba8c2923002a22aa151490a8a11555698c29232b48aa8aa8aa8aa9a6c4c4cecdff627a3899b1305b2cb6ff915aacaa25f1de6d921aa4b6486af4f957955a6cd2a88d9a5541c6f955a7c879f911b27355555a6d8f6d7ab4aa23569a9ced57daa13754e6a849cd35adfe83bf46d6f3412e0b1524924a0aca1da88115942a2a8a2aa08aa8aaa04565249028140a05028149451020bed028140823340a05028140c75020d2d02088d031d84d87d51e8e1354608f87d0c88042000281751852460085472ad4c2a2f2ad4c65691798e8ccd200e40aa822f230bc8c00a28ba8418a48e4509a3af2d3185246e6917917917117934d66f895d9bfeb37f46da7359be0b6596dfebaaacaba8ef36c90d565569eaab4d957954e6cd2ab26be55775a7165555569b3ddb5eabaaaad355d55f6aaacd349a69efd3df2cf66b71db8ed5f35ade6924830180923b80ba490c473b0492446483caa9b56904104104104460d20820a6c105d05d11cec10411182eab4d269b8bf7176e2cd04382dade69eed1524924a288d6a2045d50a8c6c542a045e45358aaa045d5240828140a0502928a02ea0410bba05028104668140a0502818ea041127a04111a063a69aedff547a3519aa303ba8c48e2a40a8944902942a2045d5022aa9109f22a145e4555022eaa205031d4083c340c750209cd240828140a0502920410b7a05028104668104668140a04108faa6b37fd5447ea3827aa6aa0b := by decide +kernel
theorem a5 : Q 40 0xc88208811148e8d006a0228f1a00c0120080ba8ca0c00158416a32830094504820f52071c441496b1141200d45145011439a6f3e83a304d04161910022082291d1a00d48e8d086000049206c6988c0012f8416a3224601250450441481871141230d45145209fe1befa0e8e1b01628b8a0455148cc25a80b2e3285447710a28ec56451d8aca1d8a4a4928846ea2063a994ca4a40d3a8a28a29029ea28a28a2919648609b0fa10fd1826820b04d65925c19eb1981b8cb6487aebae6d91dea3bcdb348ed98c9ae18eeb4b0e778b21af923b1d902bf1d8ec8c90c870b35a8feb6db70b3616f27199a69ba9c0394e01c21bb3bc038ee01c21bbb4d34d0878873621e9a6924924908723a692cd25fbcbe5ba6bbeb74d24992498c65c21824924b241255263a4d2ecee0208301103c741a648ec8ec75d9dc91d8ec2190d966b2fdb6d299a530594cd299a19100220824663a246630c06440041191a10e331d00320502b230a48c00a2c6407fc5246304643617f1a123324381b81b98c0dc361a3bf420fa386c05e21e01e19e01e7710c364375aaf886c90c97b10f09df6c1bcc90f10f6c43cce276daea488bd9c4867f621b259a4b3497e83ff464b37660b34d := by decide +kernel
theorem a6 : Q 48 0x493254e49248ec21824929b271279263a4d3010410446238367924763b24763bc3bdb81d66e077fbf0c160bf5b8cd718e1c924921c01830182b80c2e134934824eec464f24f2482e83482e8223041041044623046be082082347045df7bc5acf16b3c5aedcae0b05facf629f6b3b59f376b1bfccdd6b38dde66d369bed9eefb6d7a6db1e9b746deeb4db5e3671afbaebae8b5ef6f1759acd760b6e3ba1c16297346af0c9249247610c15551a7aaaaaaaaa92d5a60301808d1e3a08cfe3b248ec763ae8b3ef6b359acd76530594de4e5334a606725dec96ea745dec66f7b45b89c97037e1b65c977be18cbdb7f0371938c7d16317258c3c96cb183b2d664b697a2c962ff17bf0c5de2e716f92c16d4716ba2d968b65b43d1773167f4d96b34582f860be1b75c58e733dc2ca6e94ee70b05f4dde99aeb55cf67b6bf8afcf72b599ec162b73db8cd3d98ca72b958abcf60b298a9dc669ec53e53b994ee65314b94ca77329f6ca6dd72982ca6694fb61964000502b230a48c00640a056461491840a8542a2c11b1591de6c654862931d199218028a2b2044e292311422cb41dace30a48cc90c5358a13f1711425e3b3477e8ecd08be8c766827c160090041404662283413b802064721017519023009280140804400a881523a0104e6a474020f0d05266c450483351451404d55faa3d1826826820b := by decide +kernel
theorem a7 : Q 56 0x6db67710f4d60ae6a69d4d23e7ca8cf13b60417d820e77520ba0b3dc17411182d3c0e041193def16b3c5b49f16b3f182de7feb3d9b887807b6db6b95da97677a955dd492eea7534ea76b89db2aa924aad3c4e55518fdef16b3c5acf16bbf182c17eb3d9a4301bafc4603a4879b218fbd1748f9e969d24ba69a5363974d88da6dafa446231a79cc62f7b687acd66bb68782c17eb15f9bac2c3d755616dbc26bcdc2431efc2a8cf555a7af34b4d5e55d55e55775a71e557daaab4df6daf55d5555555496aba30fbd9ed667b5d9ec16f3f6e3b57d662b734924964924923b27925525924324924964aacb3488c9255e79e55749a556c792a92a88c975555525aaeb2ef6cb59b81d76cb0582fd6e33516b3c43c03db6d99cced4ea752ecef52abba9db53b9ccd223d955492554de249555183dedc6f9771acf16bb7182c17eb3d98f5d649248ec21c80aaaa6d55558eab4aaac04175d0418ec8ec764923b1d17fdecf6b33daeca60b29faca6f8f299a3d7158f3c863c7737c0183077e0c1db8ebe0310748e9c73ead20bed5fd8e5d5e55e550471eecec1a4174111820f0c175d041046de08208208bdef6b35982c16b35d82c160bf58a9cd := by decide +kernel
theorem a8 : Q 64 0x32d9f56a6cb22b5456e365663b5477eaa731db8d9213b2e365c62b71b95db3ecb8c568b677acd971b8df2f136cfb2e31db2dadfeb27b7198c5783c1b8d9c58ed9be3b71b27b1db8d93d8ad162b45aadade2b55b2d93d8edc62b29b8ee63b6b7c4d663b71e2df2e2b95a2d6713f4572b1db8e2641f1db8dc6631db8d97eb2cb2d307a6830506e307a7c83cb95c139f3d304e6cb8d971b97dc6ca0dc6ce2db4ec8edc6c9ec76e364f68369a0da68371b53d76ce2da6b3e6b6a35df2e367bdac9edc6bb41b8d06e5751905d07ce2d93df25364a7cb81d46b3e5c6e0759a0e16e31c3a8ed41cad465341caf971b8c81fcb8dc76e2190f6d99ccedb10f6b89d9dd4ea710d9cde21924bc23db51eb924b2d67c4e1abe24bbd92d664b59acd764b0582fd62c7376d488e496b926d1dd4e11ed713a680c063b8871d07871d04473372491177b45acf16bb45901d160b05facf66ea700e3b8071dc038ee01eda911cdae9b6c03dae274920efe54e4b5c92411acc66f7b11acc46d271182c17eb859acb39b96bd6321b21e6e33aebae6d96dbb23bcdb348ed990c1db8ebe3bad39b9dc15c1bfc8ec764923b1de1b65da8eb359aef860b05bc9f863ffe99ba9c0394e01c21bb3bc038ee01ed34c1b21e6d9d3621e8713a49249339248e82c977b25acd66bb7416efadd3596649232cccc962b55063ef547becf2cf24b66980c06030b8e834c1bbc923b1d93671d8ef0c65eb359be7d77c30582fd7d337a63f7 := by decide +kernel
theorem a9 : Q 72 0x492088e00c194b06330185c0692690492d88c9e4964905d06905d0786088d36082082088c111824cf0410412478353bde2d675305e2d67530582fd67b3514a155d51289205451205447955d45540a363e5140a28315117945540c75028104e6810786818ea04119a40a0502a440a05028140a40a05028140a0489f7b66fb67d464ef51aed46e9f51fac9264a5c92491d84304924e64824a0c98e934c04145822304192131e4763b2023311c763bd335c7eb8ede99ae3059a6c2cdd75d4870060c06023398cd69569055fdb4d5075e5505d06904663305d046608208cc119820820824bf0411182447bd9edb3e7bb4f6bb6efba7cf60b037fad96648ec273c92426fc9982a83536536aaaad4d556a6a88c126b824cf80c05d84c70497f1d8ec763b1d8ec763a43fbdb5bdb3e4175d94db8e53c992de19249b38039212be02aaa4a7555a55a5555556020d20f0e03018ebb3b8ec76491d763b1d21bded66b359aeca60b2982ca6e0f299a49f864924923b0860aaa925d50795555496ad301041247c063a0921e48ec8ec763b1d8eba69befb6da5334a60b299a53359bdb36b0736cb4c169c1983d369b89e36fda647f05f3f0660f4dabe6cd98cdb0ecb22b23bc15a2d9237919d91db2d9318ec8bec9ec1550645756a60913c1e9b2447e5c6ad2c145828b0487e082cb0516094c12983c30486e094f86dd70617d31fb826830b07a6094c1e9f4c85e094fa773 := by decide +kernel
theorem a10 : Q 80 0xc7192494cd9cc7155d650f54b78941f164978d30104185c063a0d32426fc8ec764257c61ece3b1de99befae57b7a66f4c1669b0b37187678e2a96d539e251766164a1f0dad539e2a9cf1a55c5525e34abbb2d9cf111abcb273c5a6ad2ad2d5a9aaa88d569aa9b5494ea925d57d91def6e36cfb8d76d4f6fb825fd7b69a67710d98ccdb1cf2aa928b569db1cf520820839dce8353c0e05d05f6ad34820a2ef68b59b8d768b74fb8d6608ff5cacdc43c03d807b6cce676a753a9a677a9e5f7a966925eda9dce669d4edaa0c92594de249e71237dedc60b71be5f16bb7182c17eb3d9a040000a8d6508b22144a0e090080a80a8e450554551c80351ca22a30028a0c72150aa2a845556a6222a82655655518aba1556972ab2aa8aaa92c2b1d233dee26d9f6d3aee26e9f89b71e264ff24925924924aa4b24aa4b2486492492c9569c69559249c7157955d26954956a64aa2325d555c69a5525aaeb2cd65fae3b5966b8c1669a8b3710f00f6db65713b53a9d4bb3bd4ab48cd57753b6a72b4ea79db2aa92aaaa9223caaa63319efd3d98cf6bb95b85cf60b03fb6f6d34cecd9b3019b639ec73d4eb89db02082cb04679dce9cdcde0935f038174127b823311820915ef6e36cfb8d76e5774fb8d66077f5cacd := by decide +kernel
theorem a11 : Q 88 0xdb4d33b366cc066db6a752ce069da9a410410410410417412c782e823376760c2c134df1fbe35db3bdd3ecef68f9a6b77cddb53007a52f531980cd4ea76d90781a702e83c305dd4ea6904104105a60820830b06a66f8fda9e4fc793a982cd36966ebac92491d8d17901541d55563aad31dd4104175d80c91d8ec91d91d8e9a69efd3daeca60b299a5334a66961c5657f68b95ddcdf0060c2b7830ace55f80c4188caae54f56906a6a8283e5504a8e830690786094fdd69f83482082eba0ba08208208252704d37df72793c9aedd3e0b34d34d29bc32425c01c7649202aaa235690636aab1d8d83483c304180c063aeb4fe3b1d7648ec34df7dc9aeca7932982ca6694cd68ba2e168b776652f65bacb1188e16234d88dd69f88e170b74a4ee88dd75d74d35c6fee4f26dd77c39a6dccd161851442628b88b80a311722884f1145c2e028245c8c45509aa2aa2e8e8bb13986455412a92c5cab4c5145c2921104a3a8b82783288251c191496e2927c535b37b65b3ec947d95de0dd3e09ff5ea700e538071dc038ee01cd9f4f6da6674d9e11ed8a2fb5c4e92492139e49274c16dbf23facd67d35df4c160bf5c2cd := by decide +kernel
theorem a12 : Q 96 0x32cb39e32f58c86d37b38cebaeac86d90db39d9a6339d965985672afc77511b39da7f19923b1d9214be4763b333667ee4d77c3059a6cccd659ba9c0394e01c7700e32dd69fe01ed34c1b4dece1334d0e8cbd2492492465c74d6739ace7f726bb7416e9ae9bb6d9dcd17db58093a9a76553781a753b020d4c10753a905d05360ba088c1041041118269b8bf71793c5facef05b5bcdf19b9a2f807b6db6b952753a955dd4ab4bad3fd4ea69db9cad3b65552495552495446a9a6e2dbef8bf716bb67782cd37c66eda6d9dcd17d6030eda9a55c0d3b6d4ea41041041041041741a982e82e830b05b7e6f8fdf1aed9dee9f677fa69ad4737345f00f601edb33992753a9e5b1fa966975a7fa9db534f399a76daa0c92598d924b223c4d35c6df771fb8b5db8c1669b2b36070ccc76ab56061b8436ce78596ac2aa6f9579e694daa9be5941abcaaef22357955555d5696aaaaa6d55536eb4fd5399a6b81fd703aedd3e0b7679ae0737166b45c074a2ddd9b39d96eb2e9a69a5374d34ba5477446ebaebaeb4fdd34d71bfb6dadd77c39a6dced := by decide +kernel
theorem a13 : Q 104 0x36d300e22f4d603187a97b53a9d952412753a9d812db8208208cf52082080c4608223b5a9e6369aeda76b4d77a36dcacdc6106030b65af80c04471a6f89cd50795550550446ad20820c2c104104460d2082082088c119827319db6b8cc72b5db77d772bd1da69ef478c20c0616c07116cc0630f139aa0e2ad2a88d554139aa08208cc46daf06904b4e082088c1a988cb3e0d208208209cc676dae331b8d76d4f5db8edd1b6cf76800955d10080111050204404aae82402020c2a822102106018e804111a0502818e8041a4020105369291031d00a04028100a48100a050269ada7f54659751aed460b519b9964bdb667324edb40f32d17d9dc23cee39b2ce7c9b65d2447b6a58724964a6e492cb45f16739ace7f59ce6e4d76e9f059a692cddb08e99a32e42768eea761de94eda03018eea63a0a6e3a088e49242e32cd65fbe35db2cde982cd35166e11e01ca700e3b8071d2517b611d336ba13b4cabd117a4a5c856f9249222e26da3e69a9bf53793e982cd34466e11e01ca700e3b8071dc03db6c03759d09db681e9b3d24924924d9ce9b7ddb7e6fbef4d77d3059a6c2cd := by decide +kernel
theorem a14 : Q 112 0x1b69b6a7391f580cd4ed4d2ae055db53a905a781c0820e04660b4c111830b04125da4b31e6d76cef5de6d77a36dcacdce47c03d807b6cce249d4d2f07d4f2cf7d4b29bd4ea76a69e7324edaa6f13998db3b9c6db5c6d277198f16bb71aef46db3d9a6b85d1fc8ad581bce179b59e1b596e1e537cabcf34a6d5e536a9af97df3ca6df6dafe69e795555466ad2aaaaaaa88d539db6cacc6e075daed7703fe5b81f478b35964180c1dc0590446cb51f139aa0b2aaac88c460820d2c104104460d2082082088c1a4104e6088c119db6b8cc72b5db5bd772b6db8cd3d98c969b928b24924954964964924474b61c9a5585934aa332446488c466072552794d92c88c46a92aa6c9549555549555b6d71dae331e2d76e35de8db67bb5aced671997fcbeec319b59db1e5ef69a6df6cf77db6bd374b4d8cc663319971cb6f0b2d39cdb1ed3fb6d78bb49d76bbd1f2dd0ebbb4d2f3c20ca180e00c119ca1c067ecbbeaab4ab4831b55505506919bc1c1a4104119820820975c1a41198cc104106db4c663adaeeb7f3adaeeb6e97b4d65906035383b80c0446c973d075354165554154111b22304104b8e0820822306907860820311820822304b7f6dad6f31be7d76d6f5de8db6e3b5c6bb := by decide +kernel
theorem a15 : Q 120 0x35d41863706030d6c3803c6022357569aa0ebcb4d5a7154104460820ba7304e60ba0820bb4b4fc17413178209ce931382e820db69ecc67bb4f6d1f9582cf6682fdb7ad64bdb667124e723ed8d7992753a9d4ea596b3e69922324e7b6ad67c4e64bcecec7168bdad1731b45ed6b3aed76bbd1b6ed375380729c03833c0389bc8bda6c03a59d09c60fdb40f426485ff92492488bf9a2ed3198ed6bbb5aef46db859acb243d75d5935b0c078b2617d5aceceacbcd91db59d9a476cebabccbee2b358cf5a716687431d8cf5a477a96cb5ece22365170b6c39ced6ff98d9eebb67baef46db67bdb69ba9c038c3a5b0f80729c0389b2517b4d31ad860384eb5e9a1d099230e4924921cfe68bb4e66319aec66bb19f2ed34924180cc6322325929b24124b6482c822326904105b1e082082230690410410446080c10411182334ddace7319cd76735de8db78b34476934928b9b3a5b0e480e6ce1661f2517366336c3928b24924984b26172591192c96a393098496499217be49248c3918753b6db6a663e9aeea6bbd1b6ce76b91c06ea7a5c8f4983dacf6b4db51e9a53749cc46607a694db6be91188da65dfa9d2ce673b6d757b49e11ebb5daef46dbb4d := by decide +kernel
theorem a16 : Q 128 0x12aa2c40088020a0408809544609008547210142042a0104460140a05020ba0100a0502a02ea08108100a48100a05031db6d66f98d460af51e4d46b351c01cdde2b37380cdbed8788b06030dae6cf80c363f22335f9add511a0cd5ea83cf2a8353541353d2f07069061608cc174e6082099fc104174104104174176db4c6635daed76bb5daefe7f3b4d81aac16b3c65830d3f0180a6e1a5c14daa9b079e55e536a829b544609a3c1343823304cfe08cc14d8208208265f04c9e0ba098bc17414ddb6b81cc641759835f96e07c98a902a2489510292514408aad8e36284c91494284c5408aaa05028104468104668140a0502810446814902945102099dd405d40828151440db6bb7cc6a3c9a8ccdea359a8dd2f8e20c0602738cc05dc4cce0abbb39aa0e283541771a4104139820304104660304104cbe082e82e829b04174132bdb6b8cc6e3b5caed1f71acc18edb3d8a7f691872461c01c926d99efb3ef520e274c08cc06080c119820c763b24327c8ec764859b2bf6576c2cd859b0b1c39a68a902a249235a51440a881155479150a28a81155408a4a05028140a04119a05020991d240a51440a05240a0502814082edb6b37cc6a3c9a8d66a3803a8c1becb32492431fc8ec2182aab53541e55563aad3010418e82e821b77648ec8ec7648ec74d35adfedb694cd29acca66b8cd := by decide +kernel
theorem a17 : Q 136 0x24906925c8e4c0496633091188ce0e4824f29b25939934834834834834823305a64d2230410536082082082082088edb4f66371db8bc9b8da4ed5f6d9ecd25a6e4a2c924925525925524911d2f0726956164d2a8cc911aa2339922325527925511922354955364aa4aaaaa4aaadb6b8d76e331e2d76e35de8db67b349251649cc94592496c964964464dac91188ce0e488f12792591193488cdfe4d2488f1a5e2736537c9abf1ddf29b27911934b31b64e64b3df9a9e2d3b6d7198f16eb771acc1dedb2492603018cc05d24864d2488c91192092a920820820835326911820829b04174174104174174174174d35c7eb8edc59ae305b5bcd3d9b887807b6db2b89da9a752ecef52a8cf52abba9d4ea75349bff2b8911ed95549555c488f2aadb69eed3d98cf76f8da3e7b05839db78c20c06034cd9b30198d2d5071069c446aaa0aa0820d20d30b6c38268f041041041a98203046609bdc10180c106db5a9e6372baeda9ebb6a7dba36dcacddb00e00f4c038cc0630f53a9c73db20d5055d4ea41198233040753d81343820820a6c1040780608223b5c66311aeda79369ace09edb3d9acb20c060ee02338d3706729b54165554119ab482a8208233041198348208208233069041046609cc1399cedb65663adaeeb6bbadb6eb76b8cd := by decide +kernel
theorem a18 : Q 144 0x6388301c610192da7f0070c0710555636aa6d5a41e5554104119baf6706905d04104e60b4c11182082082733998cc6e331b8fd6cfacdc7eb8ffd3dda09246048028001230241209028001230c0d209244609048a082432090482e8c4b4c6185c51c1906ef140818048c05188c2b22eacdac98d9b6079365661176deda6ccb4e122394ea7538e7b635e649d4ea753a9046608ce53b3d816b3820820820e04111dae331b4ed69aeda6bbd1b6cf66934928b94920390b24070664a2e08d164930984b24c11927325164c25564c2648cb9249230e431ba6edb6d4d98d3793e9b49f46db119a0321965a6190001632a02593878643219000a05641299048d40ac321943b50dae6cf408ec660164460234f840805411240805322286b31f8c5405d188233e6d1d98f9c9f2b3087b6f9b412208088c13116202231102208088c6803004048080b19106101209080020c208a282088080410210451404e3ecdac98c1c982b30796493298239249092491192093c931d26980820c0600c47244dc8ec7648ec19c763acb3597ee2ed659bd3059a692cdc43c03948ce30dd9de21c618cce2f807186eb55f00f694e01ed31270fd36b5e989d248c390d8f2434bc90e66db69ccc673b616d1f39acc1eedb := by decide +kernel
theorem a19 : Q 152 0x3e392cf7ed871580f9159edd07438dd0cf5e7a715f279f419e5c46ef7e698dd3cbef93c7a6cf0fcd28341bee37cf23319f3cf4f9fdf274fe79419d1e371be637cf26331b3fd9fe6331fbeb67d67efbe9a4924924938b2ab2a88c93bf924924abcb22311924f2d8f2554d922354464d2236c3aaaaaaaa232695536aaa2354eee63319ecc67bf4f6b3f7d71dae331924b24064924925b25925924911934ab4934aa33269249c71579e9b22311aa4aa9b2552446aaaa92aaa6331b8fd7198f17eb8d66d6ff4f66b2d96333b79d9d86eb39dd6739d7ceaee9d3dd4dbd9db1e9b198cdd19f0d96ebaebaf673198cc6d276cfacfdf61ffeb8dcda4060301d2036592d364ba69a69199d1c4623a69199cfe9198cc468b4d9ccc66331b49dc4feb89d67efad0fb637430650c0700608ce8743809cdc1555a557dab1b0636aaa088c66ef7069041046608208cc14d82230466330410413198cc663adfb5b67fd6d675bf7d34924180923b80b2088c939782492483caaaaa232690410786082088c11183488db0e082088c46082088c139398cc67b319efd3db67fdf5c7eb8cc64920c25170060922b8092d3704956926954b60c6d52413983482082cb04105160d4c111820822311820a6cc6d4f31a6fd4dfad4f59fbea2cd := by decide +kernel
theorem a20 : Q 160 0x1a9c03d4e01b233c036537807a9a76d99cc93b6d4b22b3db924ec2b65e6700d9a1924b3888cc66331a6cc69bf5a6b3f7d119ba9c03d4e01d0c67806ca6f00f6db00e967324edb3343249d85676fcce01b34324967111b9fd16636998da7eb4d67efbe9aca6d9d75d591d92c070d4d9d7565984f5e7a78466cd2cb6c3e2cc3ac2767d6119eb4c3ab2e87431d8cf5a4762b8618536cb51ce6633198d9efeb3dd67efacf7f5966ea700e12e96c3e01ca700e26f00f69b61d92c07099b68456c932461c9097249222d9fe8b3198cc633f466b319fa4b349a490193492032dd2480d96592032492492d92c92c92d364938e2c9e7d92712476ce725925924b64e6ec92d3764978b2fd6598cc66365fad9f59fbe92fddb6db53806ce571db534ab1b271db53a9a5b0ec9d7f2ba95552555466a9f3c911ab0b5553198d9de63677facef6cfb3bcc7efb2b3753807b53b6a73399c753a98d8cf97d9223d4eda9a59e49c76419d5f33a965371b24b6cc6d166371b3fdc663b5fae359fbe9ecd659062acc3082336496ab20aaab3c8cc66aaa0820ba0823306904119820823306904104104460a6cc6636af98eb7ed6d675bf6b7eb8cd := by decide +kernel
theorem a21 : Q 168 0x24904926024b30174941382232446488c4681f2412794d924d2230410410410410536082e82e88e76082088c174174140bdb6b8fd71db8bf5c60bf7d3ddbb621c01e9a03099a9a753a9d4e0713b3ba905dd482eea76041041a5838111e04134d3dfa7b34f663719a7b05b8cd2180c66036190dd6192c874d34cedb0e33a4474d348cc66ea03dd75d403baebb6dad0ff6db6e66dcd67efa29ffd4154aa525132aaa552aa29fdc50458dcaa827ef1559490446292ad32822ab2822ab284c2648bc84c59450982283292a88c5265965545955962aecaaaa239612ecaaab2832ab2ab2826331bb7cc713f6267e789ace27e92483098092cc05d24fbe092488c90446488d5249a446082082082088c1a410414d820ba0ba239d82082e827d73198dc7eb8d778bf5c6f97f7d3d98f661edb667be01ab8b7b6cfbca8cc66a8cf9a49e76d467a9d7927955a79d57124bca9cf3aaaa8b3517ecaed459a8b3656b334d659060301d476c321b61e00c770155569aa0f2a88ce6a9cd5a410410411183482082082e9cda7e0ba09cc104e60ba0836da7bf4f769efd20f82cf66b5bfdd4d3b6cca6f324edb33c924ea753a9d4b233e5f6488c925ec2b65e6752cc6c9259c446637198d36634dfad359fbe9ecd := by decide +kernel
theorem a22 : Q 176 0x310c878678079dc43358cf00c925e01e21e01edb1af13b6c4369ba17f3390ae4a13f6daea4a0fd9c4b45f627f7259a4b3192fd31b49c97e909d67efbb6a712f4d99259276d81e7a6488c9a753a9d4ea4119ab5326911ec0a6f034ea4104104111826331b8cc6e3f717eb8d66f9ff4f66924b24064924925b2592592491188ddee4d38d24d3c8cc911b22311924e38b3cb2232447893ca6c964911b31b6496713198dc6637198f17eb8d67efa7b34e68b1192e168676592d364b42f88c474b39a6d06e9b40f88ce70b4dbd9c46236c3b61ea67ef4da2d36733198cc6d277f3fad9f59fbeb43cddb4db538970c071db6d4ea418d92aeda9d483d3c0ea4104111823304660f4c119a2c106a66367798ea7eb3bd6753f7df6566924b2406492492a92c92a9285726926924462377b934abc3269544623249c7157964955555364aa488d555511aa235553198dc6637198f17eb8df2fefa7b3556ab0603038642cb84b047684f05555060f208cf911aa9b5410417410536ebd9c1a41053608208cc185820829b04e609cce66331b81cc6e07f5b3eb371ffae07f71668423815824764b04802b005028ec0bc841f8279118279118579e98e4728341b8e458d8e45e4723924460914b68f22f2c88c024d20322a22aaa8a08055a58a11e40bc80794078a28a08e45e4504c66366fa0bd9be636d3facdf59b37fd := by decide +kernel
theorem a23 : Q 184 0x1807807b625ed8764b24ea753a9d4aa33d4edb2bab3488f6559cf89caaaae5556598d966b3bed659acefbd9a692cd6b3b59ed79b61b39d86f2fcdccd9ce8df46b8cd19e336b3bcbd18ece7198cc663385a27d0fe3385ccdaae63b6dbddecd35aae69a6bcde74345fca180e00e86f3a1bcd16ef3055fdd2abeff6a82f375aa080c66ea70690410466082083d306904663304144b82098cc76db5b36b6d97addeeb669a6ed915f300f10f645396c565bdb53a9da907f683da9d4ec0a27f038119ea410512e0d2230413198d9df6b3bcd6779acefbd9a6c2cd65915b2e32cc2cc2c92c165b2430556550511fca21d50446cd20820a1fc104104460d2082082088c1a596d870466336c798edb5b1e6be7ef669acb35966e38e2d4790e2cb2e96d7c01c38b3882a96d565a6ad209ad0eecaa08208cc66f2f0690466082082330690410410466337d98edb5f66d6ef6fb35f66c2cd2492492d92c92ca6c9219349349223269c692696cb2c925924325924e38b2847649c491db39c964925b27ff6496716598d97e98cc6cbf5b3eb3f7d259a092446312030482412094a82412a88c6240609048000a49200246181209250ce32c091030480900091100c804884b0c2048c095ab286f64c6c98d07eb2b3f7d := by decide +kernel
theorem a24 : Q 192 0x6a700f10c06ea7c0335ba3f00d9e9e21ed887b00e9d73296fdb6ccea4edb5cde2732f327338dacc76b31e6edb59b6bbd9a69a6eacf7d756b3eacea3b21b2e14b38ef5d59d6135c233d5c8eeb1db3ac2c3d6165b0de5fad30eb43a1c233d406eb453c30c2cb8596fb31b87ed7d9b7bbdbecd7d9a69acb22b65a6d2eecb2ca5be14b3b2c90d962b1db2cc293f1db3088d9a5915c33315c22b84462ba4768b71d8ae1118ae98598596cb51db1e63b6d6c79b7bbd9a6b2cd6598f6cd37db6a710d9ccedb534b2f3276da9d4d2d87651bf89dafec9cc8cff695f2447a964b76b31daed6779b6bbddaed34d34dd4e01ed887b6d733b53a954666b7d9223d4eda9a59359223db2a8d7c4e55a6a93a9555cd98f36ed7cddacef37377b34da59acb3ae6e32cc2c823364870b20aacb26b198cf1541041198208cc1a410410411983482082082230596fb31b57ed7d9b5bbdbecd7d9a69bae6d2ae94fd487adaf5d528fabcf535ea93fd7549b80dd4fad2f3a4d6fb497a49d23e917d69d757dbccd66b198ccb68ffd4d7fb35a33f5c7f6f37996ff688f35a1dcc663487a41edb4d36f77b34d34d24924964924bac91d93c88c92192492488f12da3fd9a446493bb46393c93c88c9a446d87c5d7ca0f91193488d1efca21d9e446eb47788d1ced47319eed3d9a7bbd9a69a688ed := by decide +kernel
theorem a25 : Q 200 0xa9e715e68116868191405170980350119c881910b2a77e4a4c250b28b2a75c5e5244a8524902815212d44944a28a4d9a91d5228a44d7a8a18cc76da09a0a73c121b8269acd72491da6531870366b57f69c755e6fb35d2f335a6fcd70104660d20823380c763b244dbc8ec7644d7c2cdf7d6efdb0b36166c2c7ee69a4924b89a726130984b2496490c96492492c9c491d930964d309c61899f8e934c9132f23b1d923b1d25b55d966b2fdb6d659bd3599a692cd65992481b84b19c19c2182aab53541d551180db0ead2aab0104104460d3014c7c91d75a7f1d8ec8ec764859ad4731db694cd2982ca6694cdc03a710c8697fdb6acf7ccedb6675b593b53a9d4ea5919eb9b24464a2f6d5acf89ccbcc9cce39b31e6edcddacef37377b67b9a69b88603753e01ea700cd633c436530f8078074e21edb5ccedb6675276dab59f1399799399c73663cd98f376b59cdcddecd34d348697f2180c86d6721b2d2ee4301b91da6e43cda51c964b0180d96f2f01a2d176b45f92d15ecb6a3b6bcc76dadaf36f77b34d34ddb00f601d2ce676db6a752cbcc9db6a752cdaf13b5a1939919aaed6488e185b30b4cc76bb5a66b4ef6d3bd9a6b51cd := by decide +kernel
theorem a26 : Q 208 0x492c92192492496c964924064324924968b56f93892ad71dab3c9249c71654eec92c9a712476ce72476e92eb29d764965b75925e353659acbf6db5966917d6669a4bf45c45cb0b96472c2e53522938061917142a388a85588a4814622ea92849080281494531258650050210050222563805939a060cc628164c6cdac9a8322bb369a686432010c804400888111404660984b0032001428091590480029102010140a08a089282282282291d5212e131f36826822ff04d04d0abf1a82556e4b04ea0306b0aafd554e351434f31435153ea971a82551ea87048c180a7f080a0553b8418537c2582516d4294ceca97c024d2032929102a47513805049f708100a48140a4cfa06263cc66352ba93edb4d3489e2f734d0c82432488c321060904865721904b203003200140ac8253209000652523825901809a0e10ac02a08c92d24082da64464969900a8947eca8dc7663e6de4de45ce69acda492080c9019301259517c24060304924e64824c0c904964d208208203041513820829ef04174174e6d5704104e608cce6a1f05d0542e735079a6b8cc6e3b5cae6b8c5be69a73b76c3319e19ca740613353a9db5381c4eceea4177520bba9d81041041c088f02092cd25fa4b37c7692cda582cd359673b2ce78cb81b59e0cd9503c4ff86d87066cb39c77036590db21b673b21b673b29b65989f7903673b41d3dec88e4923b136f132f1d8ec673cccc76da43f16b9a6cccd := by decide +kernel
theorem a27 : Q 216 0x1897807a9c0394e01c19e01c7447b6577eda064b24cdb4a1b3a48a0792491d8039046fdf3198da76b4cd6991fcd37666b2c8ad972166166165b2438592582ab2a82a9f54b823366965b61f9517aa0820a7fc104660d208208208cc1a410411982330466336c798edb5b1e6be7db2e69ad8f35966924324072924070974b61c901ca4901c25b2c924925938923b25926138c3356499230e492490971d659acb31db68ccd19dec66692cd048c30c26a412492c6196183209049209255ce100ab009180480c180461012b150881900b24b1a30d003b00918200a3582502c98d9b59b5066b2327559a09249609c03048c30c30c2e18320904c258245c412202412cabdc626904920902800123002a200246140818048c05048aa824555931b26366d819ac8c7cd34925924b21ba9c92192e472406492cb603255decb2c92592ae727124764b24b65ab7c9a49271c5953fb273269c5d63b673923b1192d37653bec9ccb69c764978d4d9663b6d659a47718b9a682492582700c1209c43186186170c1904824120924960914760904cd98c4d200240a4e20025956b8c00a28009185098640246028245358245d5931b26366d819ac91bcd340ec0ec76e8f0ab06b1a8d450c40c5840ec566165824764b0ab0076001491d8a3b8559e090001451602458182401436051d86d9ce20aa826594581d62aa137e28ec55451dc258aab24b84c6d07b61348ce30f84d84d := by decide +kernel
theorem a28 : Q 224 0x1a2ecb25a2dd5a3acfd96ce74588c474b11a6d369b69f88d66eb2f7564e9b6d788dd75d75d69fb4fcd35c6fee4d7793059a6b8dcd145c05170492c2e0b242ac30c05028a9e714ffe2ac7c52f384ca6e2ac3c525b8a13f1450da450a2e172845145512cb24924b215a492d080d64a150a4cc29df45faa7ef8d977d558baab075494ea84dd61f0c92476491d0db87c1555583aa0f2aab1de6980820c063a0abfe48ec8ec75d9dc75d91d763aea73db2e7e767f99bfe653c994c16537af94cd24924964e248ec96596490c9a4901920324078d24b4dd965924b248643249c716557ec938923b673923b2594f3b25b6716598d966db6b2cdbddecd34966eda9c43c439b2af33b6d813592232467a9d4ea75208cd57d9233a76059781c0820820a69c14d98f376a6cd4d9b9bbd9a6a2cd048244048a5b04880904b2730482412480c61852d8c1904800902800123002a2a80aaf04884d22810302080510580916336b26366d159ac8cdcd3712f00f53807a9c036467806c80c47b6723ed8d64b24edb00d9d554ec80f00f6d5acf89ccd0d9cce223b5ace6369dad335a77b34d34d := by decide +kernel
theorem a29 : Q 232 0x18b3331800da88061f81a1018c2042b0000a0894004810812537a4df93cb82bf704d4e0b0dc11c7821df0030bd561388040104c1f0810c170581e395580e150081c8405081083057fe01057ee0140a04005240820105d410210201057de9205028105d52ba43d9becff51aed47935182d47eb5f38ac18bdf060317aebcf80babc75dfaedd75e0b4d541ae9d5079e5505de695cfae5c1046608208cc66082731982082b4f0417417571f3b04104e60ba08cc66a4f483a0bd9fe0af5d965f264ef0582ddb6b87341209101309933048809000149828000140009120001320916feca81d93b7c2ffc273c0c3c5a38a2e911828a4e8286d14451451456452456838a28b115abc88c0db2e221b81b9249249244ff86cece69f2fbc1bfc0d3c5bbc59fa28a8a29091608924a224218a5204144821141148b6f651bec9d7c1347824d7056ce085dc159ba28a909521520b04511292410c528a08a29020a2882651aec9d5c15af826870499e085bc159780076cccc12006d0456ae1004c28b048810410ac28a24a44228924fba33f93a782b4f04cfe08dbc10cb82b27 := by decide +kernel
theorem a30 : Q 240 0x6006285400800683800002e21100089200320500055b83e386178647837382bfa1e7810f81d86e6630019013640002664cc65032062920204a100481064243b3dfaac27643b1fd536faa5775478ea885c6206803105c6018c000d8882c03100762575800081b1042200d89231dd55eaa7159ede2f7e15be0efe083c00480000190000000c8145020020456ae02451492a7c53d7a5eba36ba2b3a1dba11ba637818418418c1600c5f019013640004ac3f08882e200819104922a5c767a760faf3e1b3e157e0ebe319c341c373318000768540317c28600c650422042b000094200860421092a3d2aeab01f962baa6bf54aaea8e9d50fbed34d333a6c03d0564c33486432445c9150e94f11b13c466b774a9ee8e7dd0f780eb199218c03ad24d00c818560318422bd9800042bc03191ac0ad2d5801964202b0929fd28fca0df95d3f26af41b11f91cbf21e7 := by decide +kernel
theorem a31 : Q 248 0x12483098092cc6497086092492c9071a446aaaa92d9608208208209cc1a41041a9820ba0ba082088c460ba08cd977b65fae35db2fd71acfdf6566924a2c92492552592551192e1f24924464aaed24aa4934d24938e2af2aba4d2aaaaa6c954464ba239daaaaafb11aa2355d3198dc66371b49f16df77182c4aedc73d9a492dbf2492495491d92a92c92192232491192af2ab3488d511a6c9271e55e7911934aa4aa9b2551192e88e76aaaaba4bed51188cd3717ee2f478b349feb36b79b8b351454505d3280989255a5960824945021129006a0422514512b1d2be833e7826f704b1e0b27c127b8224f2490603018cc049718609249cc90494192c92c9a4104104460304104e68b041056ce082eb4da7e0ba08209cd360ba08cedb5c66371dae5768fb8d662476dcacdc7192972439c9208e30c155d673541c506ac755a6020ba73041041199ce48b5f91d8ec4dc83339c763bd376bb8d9fee35df4f26e30588fdc1e7b3492649249212e10c12491192092a92088c9a6020830175d044633923b23b1d923b1d8eba69ae3f5c7694cd29be3ca6694cd000c00030000c06004290000d8221100055f8423864b85f3837782c3a23d70227 := by decide +kernel
theorem a32 : Q 256 0x2499248ed32124b0c064924b2fc9c4981931d26980820c0608c1a648b7f91d8ec90670b8ec77a6fdf437b9fdcaff3e9b7dfa60b13fb83e16692492e22c984cc6324325c7596492492c91d923b25925934c2718631bd8cec9ced6d87269922dde4763b24763b0964b659acbf6db5966f4c7fe69acb34926492131d65c2486e824924b24125524111934c0410602088c1a648ec8ec75d9dc91d8ec75d659acb67f9c7fe65334a60b299ae9a4920924c04966324b8430491188c91188d96e4824aa9b25511a6c104104106a6088d360820a6c105d05d04104e60ba0ba08cedb5c7eb8edc5fae359b5bfd3d9a4924c06031980ba4b33c911d249223241279249a6904104104106911820829b04174174473b04104460ba0ba0b31cc6637198dc6bbc5b7ddc6b3133f2cf668c30c36c306460301b0bb0030000d80000a09028a4b2fc95779286724c1e4b2bf128b897c07fb4c4398d789d300f5d60af67300e43219222e48ae74bf88ce0e2365b88d94e731f3f4c06ed1701c3de945d2caf673b2d9ce8ba594f4d34a6e94db4fddef4d29b62388c46d358b88c469b69f9ccd35c6febadd76df7059a6b43cd := by decide +kernel
theorem a33 : R 264 3 0x12492c864924925b2592591192c924925938923b25925b2c9271c5964bb273269c491db39c91d88c975958fb2e92fb64978bacb3597edb6b2cd28faccd34966924c2446039213197208c46092492c90491d92c92c9a6020830104e75392339e4763b24763b1d8eb2cd6598dc76b2cd71901cd34f669249203a603018cc25860324924464824f24822326904104101820b1dc1a4060820a6c105d05d04104460ba0ba0b35edb71663c5db8b68fb95d662876d88cd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))) (A (A (A (s a25) (s a26)) (A (s a27) (s a28))) (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33)))))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk B p10u3d1 p10u3d2 267 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem a0 : Q 0 0x96e233da5788d29fc70b95c2d27d25f1691e734873da3f9ed1dfc68de7b959ef167b71a339ed17e5739fe39cf95a2b9ed13dc688e87e86e7b95fc5a17f8f17733df6dc684ee341f95a0ba07a039ecffedb4c66389fc991bacc27db67ef50f39f20f39e7de7ce7be7ae79f80e78f29e77e76e75f80e74e73f15f39f81e72f39f45f39f34e71e70e6fe6ee6df6da6331aed76bb5de8db769a4b11a2c4653b9bb3de5385b2dd29dcdd9df8fc68b88f25d17c63caf164b29dcc9715e53b992e8be57e965336729dcc9715e53b994ee6539b729dcca65329dcca7db29dcca751e69b6dfec4faeec9c1669a6bf17e6ae69f7334733f3379578bf32f32731f31730fa2f957307a2f2ff2f72ef2e7957a2f9572df957b9cab96bd4b9a6fbee4d7743e0b34d34d2cf399ee165374a77385963f4dde995fbb1ae7b3dc7f95b9ee5655e7b2a729f3db8ca5cf651e5395caca1cf64fe53277719379ec99ca77329dcca64be5329dcca7db29cab94c95ca649e53ed923dec8fe47c8dd7764f43e12feb22f9d91390fdce7bc85c83c81e7bc7fc7de53c7be2bc79e2bc77c75ee715e39e38e37e36f51e35f7388fb98d3dcc67ef6b359acd760b0582fd632e68c7d4c61c5fca6e94c5dc5bc59dd15f298ab8a78a3c6789fc6789bb8c4bc49e3bc47dc715f1de22ee38af29b8c43c41ca61fe1ee1de1ce1bee30d72994ca751e19e18e53ed94e23ca7db0bf0b729f6ca615e53b994c29cd37df427f4669a12e0b08f9d84383ff6e35fb60ee0de0ce0be0af29e09f15e08e07e06f15fdb8af02f02701f017edf6e23fb601f7300734df7d6db6cd37d7eb34d := by decide +kernel
theorem a1 : Q 8 0x4932492491d84304924464824aa4c749a6020820baec91d91d8ec91d8eb57b0bb8d41dc688e532ef298e794c3fca6f9ef8e2b7bf21bdbc6bc01831ebc180c7a779f883a5e5de3d5a41a5abbb78754141f2a82efeecec1a411983c30413982082eba0820ba382082d4ec1eb0e9feeeeede87e86e6ce5ce4ee38e1ee1df12ecb25a2dd76775f65bb12e2311d2c469b4da6e2fc46eaee9eeba3ba238bf75d75d6875f79b74e742f39725f1af0cf0c79b773f7378649230e00e3b2405555cbd55695690795558083483c304180c75d9dc7648ec8ebacfebdeace9ae84e71e532df29b9394c95ca615e4b71f25d13a2dc5dc3dc1d1739e4b90785ce7ecdbfd96dee4b6ef6e76df45b6b92e31db3db1c96cb6bf25c57a2c96d6f4b6af6a769f69725b47c2d16cb68745b2ee68bedf4d9ffa77385b3bb2d9be16cce6331db69a69238cf9a6b2fb2bd43b27c83b23b1fb1bd13b17d13ce7ca7b13b0fb0bb07b03affcee73e4bd7de73e2fe73e69d7bee3d79d77d75cc663b6d34dbddecd34d3496b9e23a773d88d164b95ae3b2c96cb88f25adf9ed6dcf6b5e8b88fb8f5a725c47cad67cf6b2f8b58f25c47a2c972b3db8d61dc6afe7b5773da2d9736e8b65c47a2fb711eadee356771aafa2d55d9711e7b54f3198cc663b6ff48fd67efaa8ea7f39f20f39ea6ea5ea4f6cea3f39f11ea2ea1ea0e9fe9ee9df39f39f6ce9cf39f6cf39e9bf34e9ae99e98f6ce97e633198cc7efb23eb3f7df4d := by decide +kernel
theorem a2 : Q 16 0x1b6d9dc43d01c4cd4d3a9a603f038911ed8104106979dd4823304660ba09cc1c088f020b73b2f9ed6dcf68fe7b827f19979ec7fe33c17f10f00f6db65713b52ecef52a8cf524bba9d4d3a9cae276caaa4aaae24479555b7d95cf703e7b5af3da3bf8cc9cf63ee27e0ae4301d1fb4c07490df702e4b21d301f4bee911d34d30eed311bc3b4df6238bfa4e6e5edaec9f11eb4e8de78f11f00e56e3de26e09ecb20c5603a82eb2431dc05555f6af348cd55410410411983482082082e82e834b041041741a5c63b23cad67e5677f18e63f2b2af95bff897823e21e01ec03db6e713b53a9d4d33bd4f353d4eda9dcd233e76daea4a0f5799223d8f2d9ec7e7b7f73dacb9ecede5662e7b2a712703f24993f2492495491d923b259243244649223255e59a4464938f2af2aba4d2a92aa6c954469b8bf25d55555d55f6d8ec6f8b58fc59d7e2cc3ca7c79e3bc47f16fdfaea0c0603017630f180abac3baa0ea08cf5a715410411980c104104174174671ae0bab820820ba0bf3b5bb13cad45e568af2be5ff2b28795bef887817eba82338030630c1808ce4301a55a4155e6d3541d79541741a41741e182082330182082082e9e082230696c3e7b50f3dbeb9ed13e965ee7b27f107027 := by decide +kernel
theorem a3 : R 24 6 0x310c87b6c6bc4edb10f3389d9dd4ea710d97743b924bc43db5d497c7671312fb173725b8f92d73c970ae96e7ee4b35f2cf22f18f08fdb523392688b9b477539a781c4e98106031dc338e82338e82739212e488b7173daa39ed2bcf709e8b3573d9138c3843ea700e3b8070678071dc03db52339a6276d807a62749230e47af9222e482384770f70711a9f88d29c4669f0b21f17f07fd4e01ca700e3b8071dc03db69836c3771db6817dae2749249247679242e0ff66dfeb8ea6f0b3ef859a3c2cb1c5dc1dc924971164c2662c90c96492492c91d923b25925934c271863d3bcfc749a4973b923afc8ec7648ec7596deecb52f49f3e76599ff4c85c5bc59d9706fa9c0394e01c21bb3bc038ee01ed34d3324325cd887a627492492465c91d82f25b7792d49d25cf7dd3377483dd15f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk B p10u3d0 p10u3d1 30 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem a0 : R 0 1 0x1df3b1ce37fb65bfb635c678c717e2dcf38af28e29c4f89728fdb28e23c4387f0efdbed9270dfdbb98670be15c2784707e0dc1782703e05c07807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d7
def R := chunk B p11u2d7 (fun _ => none) 0 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d7 i n := chunkSafe noNext ok
theorem a0 : R 0 5 0x93000498440 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d7
namespace Cp11u2d6
def R := chunk B p11u2d6 p11u2d7 5 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe Cp11u2d7.safe ok
theorem a0 : Q 0 0x70984c038445c4516468a20545115191a28a200a884511450004d94426110984c2613c93 := by decide +kernel
theorem a1 : Q 8 0x3d10048e47239180f498000a30a023b6000a280884f222a201d1451451 := by decide +kernel
theorem a2 : Q 16 0x24c00001f000000fa4c0012600c93000005c2200000174984424c002a4c5145151498a28a12613145152628a28000 := by decide +kernel
theorem a3 : Q 24 0xf8000005d4004e8e19100002ea0027000470c88006a00000f81a8151093005d1440c400013a4c0000c4000608e00004e130004c0009d260000003e0000003e93000498 := by decide +kernel
theorem a4 : R 32 5 0x93145145452628a284426135de170098a130984c261309800000004e00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk B p11u2d5 p11u2d6 37 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem a0 : Q 0 0x1900544500618302e188000b2e200180ec0185147600000002600028093028028a050301b2200186c00036c002461a80322880000130130980980130981030000001d8a12628a351451451450000938130984e04c3613464176c28c13152728a3b145145145174a304f0a930984c261309c := by decide +kernel
theorem a1 : Q 8 0x44262544138a88a93918170984d103e8a328ec596512cb8ca88a259459659407896509a22e21302e2ca2ca1b940b2cb280f12cb2cb2391c8e472316472472349a4c261391a4e596594596594232cb2391c8e471fe4723918b23d2391cb926939646304e472e96472391c8e3fa4c48f48d112300e1300f2349cb2cb2ca2cb2ca11965965 := by decide +kernel
theorem a2 : Q 16 0x1269308a4f11527927926301f12302468a2134451d814768a28a229205818a00b8074510884c269308ca3b82815102eb2cb280f128b2cb28940d40140a001a8140ba800594d606a06205141228a0502c8c220509a22e213098b28b2ca2cb2a38312cb2ca88a28145088a0514ab8a0544220514500514514504e284c0a0591803e05 := by decide +kernel
theorem a3 : Q 24 0x2611c2625445965951965965030c0dc260fc1b897595116596546596500000002e0000002d802a2280006c0a05d40ec016575803b01038147628c5147115262a2111417a4c5c8e211088a93009c24e3f8818a11145358a132d8a1305e0009e4984c2723005c28b88b0272920000262a22e22ca4c01114260bc0b23445005 := by decide +kernel
theorem a4 : Q 32 0xa88a2a211c51451451450190054450281830281d8a0502ca28143ac51d81451d8baea30180b80006c2e0091b0000141205151145020a2802e140145185c28a28a28a2a22857098a13c1f8a28ec5145145151442688a3b14228a288a15c544500dd144228a2130984f4651d8b2894512cb28b2cb28965940005c050000c8140000 := by decide +kernel
theorem a5 : Q 40 0x228da71ce3da71c279a1338e17e59511659659503ca8cb2ca4cb2a32a22a32a21145108a32ca8a28a28a20608e44047081190268cd0444044408e10221b90490680044408e10221b90268cd20d0230228e102386011000180000004440 := by decide +kernel
theorem a6 : Q 48 0x1a4451d323040886d109c92002a20224a229ad145144230261188a28a3a800404a20120122024004890902410368c88a28a288a8c10221b09c09a31114514262c0d8a28a2e140b36145140442628a284c338a2c0d8a28a55c5145c2814268ed85028a0238222e9705f445442288a68a71edb4538e285714d := by decide +kernel
theorem a7 : Q 56 0x44900010120024481b0002641037a223220008800221b442613904000099200c022000484426006f0090984c04c224a20908a21125144d68a28a28844221145145100501125146228844088a28a2000012004c04c001300002808928a28c45108811145144002025100010120024484800132081b := by decide +kernel
theorem a8 : Q 64 0x4c009800228845144220224c45108896228b28a2000040d802880000001b902248004013000000048002613004000a0224a288460a8844088a28a28a2280886f45145102809c451c514400202512400040480091206c00099040d802a21144044988a211002711451449 := by decide +kernel
theorem a9 : Q 72 0x132380c00d80004800035020800000130803611124800186035000011011141213036db6d361b6db61b0d3413082604c90000000098401b0884604e0000a49228000140009120001320801204a11000242200048465d8004896504844944001188a20088a288 := by decide +kernel
theorem a10 : Q 80 0xc00006025d00000000d86006c00c048006c09302448000000000000d8449024464000984c000001058000d80000041606c00d801b12bac4004800120244800000000030444464d91011d9100044081388e888800000000003611244464 := by decide +kernel
theorem a11 : Q 88 0x3204a934706036c025d64b12e0eb000465000465048451035000020600006000c05191451000d86030d84180900d4013024480000000000001b08920488c8000261300000000037240061000000001800361004c0000180000000440000180000000440 := by decide +kernel
theorem a12 : Q 96 0x6d9b08e0300364701891b0000098242288180d860300301b01a8025d41211440240000000180003ac224812a28a28803b000030000ba803002a205002230c8a2001809526880c801bc119722004650306190eb128c184510ef23918918d1a32301fe469309a32c8c3bc8e472391f2d149803012e08e000003204a934400db001200 := by decide +kernel
theorem a13 : Q 104 0x221bc09119001841606c00d802575800092001b0200d8900026980c00d80004800020244800186035000088951c34a048c48c48c48c087152606a00a05d716d81461de6c0d45445d40758ec59511d81461d92c5145c45175d40030c06a0001112a3869401861b66c2206006c8e031236000013048451 := by decide +kernel
theorem a14 : Q 112 0x30089222311000984c000001058000d8000006d301801b0030120000809120004d301801b0980120000809120006c30036004806a009a8244800013151d4012ea20d51124126b036213000361801b00350240350006c4800000002200003602248122311 := by decide +kernel
theorem a15 : Q 120 0x22000001309800000000dc9000000000300360130000000d8000000000000811c4444371114001144045100220044368809ea222884400361801b00301201a802604890000000000001b08920488c800134c06006c20024000101224 := by decide +kernel
theorem a16 : Q 128 0x13000004c260000000006e6800c200000000300004f40130000060000000880000000004c04c0000c0600414464220000012098001300000002613000001b8288c8444a000c809b22044003b82c642220b041240d88cc := by decide +kernel
theorem a17 : Q 136 0x30000000440000180000002206c2c142613498a25d149e09e442613c13098006a00140970350024c08f035013098440a310984c0c51498a28b3114581b145188a93498a130d8a2c0d8b0514097151498a28a126930986f181b1606c5025c594762caeb144a0581b1640d881b01b9224d2613c4581b160a0478b286c372bac59281606c59036206c06e4800000000c004c0 := by decide +kernel
theorem a18 : Q 144 0x361124088a320006c8e006c00036c00027c04c04d1440240006035000002293088000030000002611000030c06a0008809a2130484c000013098000000001b9200308000008288c80880000006e413003009a213000006000d804c0 := by decide +kernel
theorem a19 : Q 152 0x300000110350001051190000000006e4800c02600000000c004404c00001800000004c220000013e00000088188006d061801b0030126035004d412240000001800004c64510000361801b0030126035004d41224 := by decide +kernel
theorem a20 : Q 160 0x17f12611c18019000d70001bf2a4d1000c7000498035d90067ca93470600c712bac1288c1a32bac0004a3061144320017f2a4d1005b801b0dcaeb088c1a32bad10009460c2288180012601200a700049849800320132a4d1009009c4b12e18001194900123b08ca0908a23324b04802be549a200a71286f144763068caeb0004650c845100013098000000001b9200300980000000300361004c0 := by decide +kernel
theorem a21 : Q 168 0xff03100016e00088006000b823800001801ae0075e49a200c126000300024c0180031c0d82212600048000c06a000000024c1288000d40140175028035c003bc015102ea00002386440007b802a22ea00d71d80c8a88a03ac762ca88ec0a30ec9628a28ec5175d401de00000bf0350051ce001be06a0545109302bd1440c40d40039c0006381a815100016e126053a28805b := by decide +kernel
theorem a22 : Q 176 0x7b8a06020005d4020e884400001750083800778a060200884400350001fe06a001ce00c40d40a8814628a20620000838a00000188006f8000004c00006b80083802000020e280000001fe0019e00000007f800018e004c0005000000ff000bf000 := by decide +kernel
theorem a23 : Q 184 0x6000006006d000004c000000878000000a016c0036830c00d8001b026007600981224000000c00006191440000d86006c000d813003b004c0912000000000000761124088a320180d91c00d80006c00043c6191440240006035000000452609440 := by decide +kernel
theorem a24 : Q 192 0x25c000000000de9001804c0000030d80180036d03204c062009806c48000d8a00000000000180006c200980000000010f0000989f1004c0006000000011003600020a206c0000000ee6800c00440000000d82200440 := by decide +kernel
theorem a25 : Q 200 0x6006000ba00000009400000000001800000001022c888b31144000018000005b0001710880110000000060001b00980050000d8000975088000025000000006000d804c00000006c5000000000980b800000201240006c0 := by decide +kernel
theorem a26 : Q 208 0x3600444a88003ac3205471140b88440140a28acda39db6c9a55ebfb36a288a8844df43bda682735145106fabbd19a07cd02a21144d37de5da05cd1450004d94426026884cd365f655dcbcb9407ca68000000000440000000004440 := by decide +kernel
theorem a27 : Q 216 0x6030026800000000920004000000006000000002380911900000000000c001b08000130008ce00a05c441836006c514502922481b1060dc92480002d0688ce0d46278376088db000320260268a24b6c9b49371a3e3bb40445003200f7168341a8c4f0680000c808a200340ef16835189e0d := by decide +kernel
theorem a28 : Q 224 0x1191a32391a22c8c27230984e517091ca81d7647c2f84d2608fc805965948bcb2aec4a8cb2cb2ca4ca28c450000000000da28c000000022206db6db009849a07db6d84a2575edb4b2a071b6948be1b6128a2a2884c500228a288b68beca45c577e2a3f151f8b2a228145965128a28a28a28b05951144a2ca2bbf944a28a05145145145 := by decide +kernel
theorem a29 : R 232 4 0x11498a28b3114581b145188a93498a130d8a2c0d8b0502a2931451450934984c378c0d8b0362824e2ca3b165758a2502c0dc90362081b01b920000028005029228a88a6b16462a288a284cd49da13b426684c1784cd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (s a15) (A (s a16) (s a17))) (A (A (s a18) (s a19)) (A (s a20) (s a21)))) (A (A (A (s a22) (s a23)) (A (s a24) (s a25))) (A (A (s a26) (s a27)) (A (s a28) (s a29))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk B p11u2d4 p11u2d5 236 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem a0 : Q 0 0x4828a05140a8a290b1104809a428a28a9221121221108b21145108864222841192ca00e9228a46245448a200a886d144045181b4451090288122252d848a28a145145028a054921427884484d248a4e4628a28a28a2e90270362c14982e942728a131426284c03c594596500792c0dcce4a1b81b0dc0dc9249051436a5508a13c45242601e2a1544928512924b15434a86942a18542a14a149cb293092e12a292500782226145a2524821434a44920a288291cb28ee199c5036a49598a28528924950d28a29116925224a2912 := by decide +kernel
theorem a1 : Q 8 0x1031041598350dc00001301f10220081b99c943706b000bc9200dc65c8037206e00d80d86c00d80007c2154235404002846a8002b4a1508d50d5a8442a150a108861000ed99980036a28101081021584105044a281089442091272cb149405e28204d24925ab4128a25045128141140b6514526160892c945820928108a28a4998882114522400c300a2811030c021584105045228225141104940a0145798a13145028a28a05150b08a8a290b084d10480984c03d214514542c285170a28145145085450b0a20261300f145150b14 := by decide +kernel
theorem a2 : Q 16 0x1272cb252612a49609142912894821ab4a445a8a281291450488b51441449cb293092e12a292582226145a2524821434a45144a04145105050c8098028a2b228a28159142280ac8a8a213003e80a1314515322a850a21145028ec5028140a06140ac80884c00fc50550a145170a28a2c02815914508a02c142210140a28aa0aa1428828a1008c08844368a28a21101b80548c0123222a245145148008a28a21145046044208c02cb280ba404400006a00000482806a80140498a28145145 := by decide +kernel
theorem a3 : Q 24 0x41aca10000106a82d40090104104504122cc481212ca1264849809308908949208215115261262a29349a4c262922caa140049272ca2ca254a5522414a2cb2a4e596184a92c112492810a1a5212940a28a0414110530aa1454a13d28a8852394592ca00ea452c92ca2ca14b2596501712c4124e583f4993292a554396472849a26868b44aa1a48245bc542a861954345b588416ad6ad05ab1459628a496089249040b6920820a088288a2a0b21520b0449248218a5222d20a29120a2882 := by decide +kernel
theorem a4 : Q 32 0x106b281384000041aa085600104480804114104120510800020d650a0501204100ad250850884410a514114114514122cd451488b1000041aca10000106a82d40020919690104104504122cc4812820000835942810108106a82d42092814514122cc489280000423594281420910815a5142156208525028215145048b35145222c4000106b28502021020d505a84125045145048b31224a089396526125c2658a496091130a2d1295692086ad29145145025105000210144000005880004129196241232d0020014 := by decide +kernel
theorem a5 : Q 40 0x241209048a4c22c2090c8240240149048a0004814008a200048a281490000371ab1aca1002b048d40ad280402b1431042901088211141041145044515258a4c2c12649429458204ac945148030849335145044228a28a28939652612a2925822251292410a1a5228a08a28a041451040409802549a21272a52c944a2594160452c02cab3965952000d400c8d52610006a04235400480d4620b621543108da81782d8ac2409d94d149858224b25160824a0422822084514890400b284c4a0272ca9349a225004f2cb2800796552ca8ca04944aa5954465 := by decide +kernel
theorem a6 : Q 48 0x106b28400240106a821580041232d20208208a08245982750a2100000806a82004009000940000440dc0005002605005140a8a2a425451116088944a4a2082ad28a2914504514410514414000106b284000041aa0b50012208901008228208098424000041aca10000106a826400488224040208a08202610a2106ac0646b00641200646a13244019048d43ad1940643220fc06e06c06c320370371901b019002611035048d580c8d597ef4000c8d5965a4032050c42a110885903f04ea14284213048098a004c262ca1315101364515262a4d209c2131646000f84c08504e10130984c2601e904c4213108a13 := by decide +kernel
theorem a7 : Q 56 0xa4635c36184b235a8424723da46a4693d23da4723db0a048c546472304f49a4e472c1fc8e552c8c15e552304f49cab5a1b0d2a1a4924f335a8564a86b24a86920474b56b6d148a4d2c1164b2516082510422514843110884514890a2ca13522845d28a211728964ab0a0252ad44a28421142a29166221222d4114514db4522934b04592c945820944108a28a42188844228a44a472cba121cd2c5229258b4203592ad2a1a4925200d45228a28945124a289452396592e9948a4962852cb2a1a4925200d45128a24a401a8a45144a2894400020d65080048020d64cd04c8101220890100822820809d42884 := by decide +kernel
theorem a8 : Q 64 0x45148c505504ca088a451c122a242a8141500a603694220228a2a4947714470b044a14945920994945120a28a28821144cb29445448c08a2eb45144232e2289604884644404454118050004114521622009409c2828ba8910b11445140aa0006030010a132100300001b0088022414088940ccb0c60032026c841109984319330035a4990824820928426500190000000d801e60095901112ea04a0091cb07f23954b23067954b07e93956a924950d249e66b50ac950d44950d25434817d2d5a := by decide +kernel
theorem a9 : Q 72 0x4a284c372ca13e2509a50a482496ac289429254301255a49215a4825c249248a85150ca8815221142a20544228801144205a28d08cb2808a28a288a8ca82405098a13152688b2307f028b8a450aa1170a28d58b944a150ac85610250ad28b215840942b5942214095088542a150a23b452211e826956882c51da28d4706a28956856956856942a28525145145128a28a28a4b28a94a2a952852890494292412492852852481dd042b492528a130dcb2843807f09a50a4a2092d585928524a860240ee92481bc249248a450a8844228a288011171088475951091011940451451 := by decide +kernel
theorem a10 : Q 80 0x6c4bdb6d70af645ec43dae276da8ac9659203d429f124aaf1000106b28440000835416a004a0104104522cc4122cc48121b28a2930b044964a2c10494084514522cc44108a2912145140a0515448a4b2816080242c2e006006c00028a2a28a288a88442288aeb08845e68a28800544214044260228a288a28a0502e0024544b2812ac20090a1c00d80005145145c52285508b85146ac5ca2590ac204a15a50ac85610250ad650885025422150a854291828150a05445028a1b140a2a211e28140151088145140145145 := by decide +kernel
theorem a11 : Q 88 0xa54132dca19f2e4130c7128956592d5c0a05435164a185f3c20a151412088451289395d69395d6a54985fca2512ac756f9e943ab4b2081296d5a2d08502512b6ad040ee19543415e8124a5431450da950a16e132d8a13645c855124a1592482bd206f50ac9023a8532998596a14a150a8512a1840000000951000140440011037000a00a28145145140a0502a290b022090120054221451450da9542284f1149098a055122528512124b154308284430a85050a8543b65b6d96d861944b2cb2c104a28b2c10253cd6c035a10c42a02541aac09592db2db6cb6c30cb259608259659608129e6215812b0d5604ac52 := by decide +kernel
theorem a12 : Q 96 0xa296c2693098b881432284d2613c2e2d80c265b140a0509c49c098b8809f09306709e0996e10c321380917064260261309bcc51436a5428ec265b1426c8b90a928524a15924956904ba8a240bea14998596a250a85428950c2492592496f164964925164c2432517092c930eac562b64901b21bf0b24c30dac3203234a0320900321902e203219188c1d6091401883586652d864320b72bcd16416d1c51098a5b17117014622e462213145c45c1914622e15262e449088478251d45c132d803744128ea19141629a29ad4a850996c26b1c8e4884c6391c284d04f009e09e4984c48c5c281704c2618e00242602613098a296c2693098b896c35c0a19142619e9309e1716c06050284f24f04d2617e021c24c15c278265b85161909c20917064260261309bcd1c51c4549bac5c6145a22c288251251c51c45498b896c35d10ca2111431d262e44220945268807f09304f142dc5049228a6b := by decide +kernel
theorem a13 : Q 104 0x10601450220418042b0820a28a08a08a2422112502885145145492152485005145145245143691428a2a84542a89249249249215a85250a50a86150c28b000014442800010ac2082484422484422812145145492485485028a28a28a28aa492442c492ad25124924924a2514494522514828a1b48a152ac514542a89249249249215a50a85250a86150c2000028a04400021584104940844940844940a4 := by decide +kernel
theorem a14 : Q 112 0x10a8a01400021584101200c20a089290209281440064001b5140886c0840810ac20809006140a0894414812502885145140a024904d2404029228918028a28a28c09048809149809143609101201220149048a09009005000242288001228a051450da9542284c542884525449241944a4905086550c430a0a150c2a18543080e472a90951492c51444a4924a86945145145128944a2912428a28028092490a828050e70051451451451450da450aa114515122e512492256840692492250ad28542912b420350c29430a861 := by decide +kernel
theorem a15 : Q 120 0x3018001b50200320003b00000018003608844008a2a28a41624524ab4924924924944944945129186a40008060205028110008000001b0000013000000004030092088d80000918000c04b110000856108824844224844225140a244224244220228800500228408c14221b41192a48a2918a5594a82690c800964b2512810492492482483fd04060c618041ee85611030ac06301584105965a8c5123549015a02b483bd50c215a := by decide +kernel
theorem a16 : Q 128 0x28a28a00a2a89242a88541402e145000145185c28a28a28a28a1b48a154228a2a245c928524922564924912856942a14895a101a8614a185430c828028090b0221348014914548514514514d628aa28a0a2c42a4a14924964924928928928a2522905145005c28aa249242a0a0170a00028c2e1451451451450da450aa114515122e5128524922564924912856942a14895a101a8614a185430a28a8a293290589255a5164924945129125148434944a291451489148a1510114510114450111522040d888b291451451 := by decide +kernel
theorem a17 : Q 136 0x14548a145508a28a28a1b428a28a2a251000145028a20e28a28a28a30c30db6c2e846048c06c25e30db0b86030c00036000028240a2a452224e82695688a8a251c9449288942b4a14925142945128a401a912914928b2a43250a4a049241129649208949087a0964924851436a50988f8a85117098a8551249285249087a49077a8614a150a8528542a184514369142a845145448a20ea250a49250ac92492250ad285429430a50c2a1876cdedb43b11de01ec03d0e876daea48ae186145e86142a8a0aa4502805c28a85005c28a00028c2e145145145 := by decide +kernel
theorem a18 : Q 144 0x1450da942627e2a147613150a924a1492852492ad2483fd429430a50a8542942a150c228a28a0220249242a08902e005146170a28a28a2a2ab4606c582c0d8b91460a28ec514b62c245c1b12f928a28a8c251c1c81b81b90998379b81b0dc81b0dc0d86d150a2a5452ac5488448472292202202442244b28c8e451451451428a1b528aa1150a13385c28a2a142630b826300f7145117146170a28a28a28a28ed2213145150b92ad250a49249429242b4a1844dd429285429430a86142a150a2a645151205c28a0502e440005146170a28a28a28a296c5098a28a00a2a161142290b08442613452140b88a2a161428a28a28a6b := by decide +kernel
theorem a19 : Q 152 0x6180d80d85c00186106db6160c09180d80a00d800060481451455145051621724a1494492c924925125125144a452228a8a2905891c9255a4924924a24944a28928a2522905140a2a41348515202e140a28a28a28a28a28a28b05005005c92490a82805c00a30b85145145146c03020d80b86030d801b0b802401b612f006048d8000604814542a8a0aa4502826150a2802e151127140170a00a30b85145145140106014500a0418042b0820208a28a08a08920844940a2 := by decide +kernel
theorem a20 : Q 160 0x4828c28c90b022904c617242a145c28a28a28a008300a2811020c021584105145045044908844940a2186442200b91444ca408e028450460a8a52a2a2452288a28a00a0249242a0a0170028a2e145145145186106d361741832301841b6170c060360001b0000141205028a1b48a154228a2a645ca249244ac9429248942b4a150a50c20350c29430a861004180514088106010ac20828a28228225108844940a4028a28a28a05492490a851400281450e7145145145 := by decide +kernel
theorem a21 : Q 168 0x9208068002420008300900208908041125208a4018a2a90a8a490499245b490422c929104a44844228a25228a0000000442600068f40a38b41a882c5a0001b0101451c2834018800ac20828340181125201224a05048035128a2905145145028a9248517242a145186180a051451d8a13145140a48a28a858464858422904c2630b8550a150a2e14514514514548a145170aa1145145143685140b85145470c30c05140a28a1b48a145c28ed4228a2a8942942b24924b215a49286101a50a852661 := by decide +kernel
theorem a22 : Q 176 0x14542802e14017245429242a0a0170145185c28a28a2a22a16422c15122c29149429244a850b7a4924a149429285429430a8611450da445bd0aa114515122e8406956924912b42034a149242b8528542912b420350a50c2a1840000405d428300056104141804940a08828141200d44a28a40000022057c0006180020445002220c90175014146145800a8500544514f145005944a8a145142228e051450851451451515144451671322a446445151444515f1322a444514f88e1861804c228a2a2828abcca41453e24956965924925144925200d44944a4 := by decide +kernel
theorem a23 : Q 184 0x145449080a900904904484924094b2495a92851170166170145c05c30145028b68a68b684cd1449c5058a6ca804863d2840492ad20950d248224242ee9240943249242a228c384c517f445147628a28a13b426fff6da137ff09bff84c47c266a2884d11476051514511461c5145011472288a68a68bedb68b78e288b8a684c262fe8ca3b16512894596514772cb2e96534d5ea17756a05a10f468a1121250514015202a411244a9204a105152162400d2800002594236a357a85bd1a8168d := by decide +kernel
theorem a24 : Q 192 0x8a2a28a4164111c92c524908b24944845125108a290000360202ea141a00c40056104141a00c089290091050282401a4a28a4150a00029ac5140002228a10160140b03000010a20a281055050480004c5465171140a28ec5145149141a3d16801f0684cd068004203614502000085610400894500914112422900000428a141801084a20a0c024828220a05048035128a28a0a88a2a288a28a28a13b426fff6da137ff09bff84c4fc26680c802a228140c18140ec5028165443ac5028ec0a3b16db0bffaaed85ffe113784d := by decide +kernel
theorem a25 : Q 200 0x24e55206e5262925802633ea28512922421145228a28228a45108a288451448a213145c28a3b145145c88baa3110dcc2c1477058cc84c34d85ebe7b25de2ce1bb6db6986db6d86184c2081b04c909349f62ee4bbc59c35272cba06e52629258204c65d50e17af50a252448422a1cb548bb5148f9ea08a28845210d442292d6a280904880914980914360910120002920914004802800121144000914502a4e55212a29258228894920850d28a28a08a25020a288200000018000018010014001002ea028060888323000000100a00a0180405006000180140446191140 := by decide +kernel
theorem a26 : Q 208 0x4514606d4146de291444988b46b8645d249255a511311692912914494514522921bc0a9e628028888a34e28af3145028a88b6cb2ca88abb16535a164a94b2c8286c5154514146228b6824120924264c1af04a2486cd0482622c120024121304a234e012090484400090884e1017613098098cb80351a88250a04211ac2c3108082d421145148a24228220a4000104a140a02622c4200410ac280988b1044848a24228a292d0008441020202400104c810131162049082411202411452228c145c2c0d8a28b050d8b8588e0c5166160b050dc0dc84c34d87d96c9778b3868006d00006c00024c06004048809349f65b3271670d := by decide +kernel
theorem a27 : Q 216 0x140ac5005111146fc5145028a88b6cb2ca88abb52c42c1651451654a5964171145514505188a282412098090993071c128921b8cf048260240048242609446fc02412022000484427080bb0090984c04c67c0106a20942810844108082d4211451482290451211411052000082508080988b000410ac080988b0224041208808228a40040241028013042004132140480928224841228a445a8a445800002850280910801042b0a10481224a44909116a45045222c400084410281404884008264280988b1204848a24209145149330000000190130204c044d47d446dd15dca0b46d44d := by decide +kernel
theorem a28 : Q 224 0x8a23b488ed2228f3a29110a24aad168d6ab91749242144aad169235c28255a159ac0ad04ab02b50ac4d6956ab45a28a81b5051df8a08893116a24924ab4929105148220845148a44580008251d708080988b000410ac080988b0120209044029148f4e8a2a06d414d7141112622d449249568444c45a4a44145222c44108a28a290000014202024001042b02104812240412081012090411482000000009802044d47d4473d1b6505a26a26a28a81b5051cf8a08893116a24924ab4222622d25220a29044108a291488b000844102814048840082642809120494122890824514514933 := by decide +kernel
theorem a29 : Q 232 0x114540da8290fc50444988b51249255a42b88b4948828a41104228a45222d145144508928a20224a454290a92020449445442200a8a28a24802a2044451f714544542c44589f165452160a28a250a5828a90a2e228b0345125125135ca88a8c0c2249038f7a26b4454454451e744223be2ca2c4485c2236e88ecd624a2503af28a2c171358a6b35a28a1606d1522228e7c511450b036a222903c5111114404494454422004d14514490482440484c9841e094490d824404824122024270128923ee3de091012022000484426000484c260268a2a06d482903c51449249568444c45a4a441452088211452291164930983fe48fb8f7930984c245648ad164c92488b924 := by decide +kernel
theorem a30 : Q 240 0xc000000c8498005011351f511e746d4982d1b51adfd8649a2026130984c080d1e8b4013823f94d0680001291f84040480020856042090224041040a01048228a088a29181b511446f1414408917a29144508c4fa4544911473d2411251151088945451451251454891160a3b8222cc89f4a14911ba49122f88b4948828a41104228a45212c2288dd1088442244e8a243e8a28a211b3796548a211644b2a4516514590001d8003614011342000045e012000da011227080048002613088098008bd999801b502244e1004c28b048810410ac28a24a4422892 := by decide +kernel
theorem a31 : Q 248 0x241220261301320244048001309048b8000400024480004c8200c802b0c809840320902b00201904b28b0cb212019143640ad00c825910a84329900084410200000209900091202090488b08041000422081404a000082641299020494122124cd44a0884514000140a05640a2c10330582081b920efd86d86c05c361a0012800002847d446e8d56a05a351a0000000262044d47d4485d1b6505a26a26800001300002844d4487d1f51b4260b44d44d := by decide +kernel
theorem a32 : Q 256 0x301b2200186c00036c06c009750484412693e9369249eab02f559a0000000270226a3ea36a248f282d13513514545052478a088929249255a1112928828228220845148a46180000285012a024001042b04a8090224a0925dd48224a08a08a082400000000001b14088c029a2fa2da8e4c5598a68a68180d85000c00c06d80000ba8240a09349f49b49f6159b268000241282204180048250004184124bba500124cc4514104484114500021820009000882640020890104822020902814 := by decide +kernel
theorem a33 : Q 264 0x48204013000104c81012024041040801212b88a124c264cc90d930984c2612594593249222e4900000142020240019410ac064120448082081002410450400900994238008e328183009465000265944a4c0cd55daabb7560b559aab340640151146140c181701d8a0502ca3b446140a28ec5c40a0765b361f5576c26c207f09a03200670142009c056004032090120190c824201905b6432a16516194c8240a0500120902815e3c008a4c0818048a2814981db033607681b82de3cd819a001b40001b00009300008091012693ecb67b1670d := by decide +kernel
theorem a34 : Q 272 0x1b6db6170db61510886e6c051d814332424d25ebe7b291e2ce1bb6db6986db6d86184c2081b04c909349f62ee4bbc59c34018120908220418124bd782412120041a5a245d88a28208a0104843084514500000d65080809000d620990198090224041040a01048208a08001b40001b000093018090122024d27d96cc9c59c3400048204013000104c810120240410408012251488b11404824404c264cc4048000a4c140000a0004890000990400012408026000209900009010081201484ae14 := by decide +kernel
theorem a35 : Q 280 0x51648548a49041728522da4821168035129104a44a08845200c44a4514d2ec284c51512da4c26026134450984c0347a09bc2ec1b282c5a0001b1020893785068031ac36b0056104141a00c41125201221140a09266928a2911451ad144230224be8a26b45101108da8a26b44594508aec0ba846222802c1022c80a51116518a228ebb6db6da00f609e84cfb0cc90f6db6db6d827b025fdb6db0c36d804e10135d809e0484c2613db69948a496009c2b601acb24820a29006a28a09128220a088451249cb2c5229258204f401a852d5a4821168035128a04a44a08845200c44228008090484110061012090900208241145041048a01040844a2 := by decide +kernel
theorem a36 : Q 288 0x10128220418004825000418411280090450410412091210451401145144008928a28a21145144d69114224de111511422022ca16508a2a228a288a2c90a9149209328522da482116512910422912822114803112914511451ad144220224ee8a28808844945144594508aec0b02302288a00b04088080088a14451d76db69b6d3609e8c3d86276db6db6d827b0277db6d861b60138404d763604e0984f652652292580270a8b2c920828a45145048a25044141108a2400804124100d012012100041840900208841008240184a4114803000102088106048048400048c204a4004894100911620424514 := by decide +kernel
theorem a37 : Q 296 0x94001061002424008301120041140201048108208a0000242000184801212004104812804122804102100880000405d4283000561041418089281411050282401a4a28a4000009411240830009090020c048920208a0100824084514500000c30000c300201a8445000880475014c32220d2c000000186021000430006a12000ac2480510c90432400000030c06a004300040900b9602250c90432400c2e098a2ca280dca119286c000d1e8e58b41a9660d := by decide +kernel
theorem a38 : Q 304 0x5450b144541322a446445142c0da88a82651115b71147009800518268e4514540da8a4ca415b7144956945924928a28945128a24a25144a228a8a290581189255a4920a24924a4494414512900145020175145140a20175450143628a00a82229ac402b280a28b051751548a0a2ea28a001a80a0175185804035082d464008929141105222c4502909fc44914540da82e8a08893116a24924ab422d0069291051482208451451482291168a2a06d417448888e84fea24ab4b20845a00d28a44129149cb4108a401a5148a280001b010160fc21a00c4005610410d006044948141128a05044944a4 := by decide +kernel
theorem a39 : Q 312 0xd8014005d40500c00003600400adb014030000c00a02230c8a2000006c0500adb0a0d0062002b0820a0d006044948048828141200d25145200006c0405d42834018800ac20828340181125201220a050480349451488a2a06d4520b07f123ac61a892ad24925acb5a5125225144944945128a290000360202ea141a00c40056104141a00c089290091050282401a4a28a4150b00029438a02005251485888a251d708014914502c428a28a51e30c20da6c8e8c3181230c308369b23a0c0a1c60360001b0000c0908a3b4d3461e287d3601e989d24924911724 := by decide +kernel
theorem a40 : Q 320 0x542814014abc514502880529744514202c02a228e78405152160a28a2ea00035002800ba800001b01002b6c050000153802808a288030c20da6c8e8c3186246186106d36460c3157b6c60360001b00023812114400036028056d8100158410500ae14f81125201220a04945149b4d342b7c55edbd3601e9898649249222e4800ec0c18080ba8448c2b018d4576b082089185603005692d61031d524ab089185603492ad42b5d4000360202dcb850153c29f1001584100224a40244140928a29369a698a5c37007b00f4c2bd24924911724 := by decide +kernel
theorem a41 : Q 328 0x36020296385068031001584105068030224a402449402401a4a28a40008060028140032000201808144006d8006c880000001061028a00db020c02158000514504122404104084090020c02880640830810ac20028a2820912020820420480006a02005d40500c000036020056d80a018000600501118644500000360202b6c2834018800ac20828340181125201220a050480349451480001b0101750a0d0062002b0820a0d006044948048828141200d2514520000030000c0084040501400afc0140451140 := by decide +kernel
theorem a42 : Q 336 0x6c0405d42834618802ac2082834b581128a40244149cb0a09086928a29001000a01601060012100041804a09101008224228000190100b501400b7c0000180100480ba8030028088c32228000800ec202850699b0190125a805bf0060329290091050282461a4a28a4006a000016b8059e0000320163815100001b1006d14402d80060062a05000c80002df0300036a20016b8030006c1101300000b7d921801b51400b5c0d080c61021580005200c45044a00240840900006c04052cf0a0d0062002b09200570060429290091050282401a4a28a4 := by decide +kernel
theorem a43 : Q 344 0x542814014b9c514502844514202c02a228ef84050294b8a2a428a28a28ba80000d8014005d400000d808015b6028000280880982a74510061841b4d91d2d630c48c30c20da6c8c1862e76d8c30d82200d800060484510000d80a015b60400561040089290091050282429f4945149b4d342efc5cedbd007b00f4c2bd249249117240076060c0405d422461580c0ac576b082000ad25ac200ac5692558448c2b01a4b14ab5aea00011200c00000c00802005d40500c00a02230c88a000200d88104750a0d00620840ac20828340189042a28a410488450282401a4a28a4 := by decide +kernel
theorem a44 : Q 352 0xd80801750140300000d808015b6028060001801404461911400000d8080adb0a0d0062002b0820a0d006044948048828141200d25145200006c0405d42834018800ac20828340181125201220a0504803494514800000c00800840405014030000c00a02230c88a00000030000840405014030028088c32288000ec0c18080ba8448c2b018d4576b005605682089185603005692d61031d524ab0891856034962a15aea00ec0c18080ba8448c2b018158aed61040015a4b5840158ad24ab0891856034962956b5d400001800042020280a0180140446191440 := by decide +kernel
theorem a45 : Q 360 0x100b5014030080a6b006000030028088c32228000000180100108080175014030000c00a02230c88a0003b03060202ea11230ac0635005610411230ac0600ad25ac2063aa495611230ac0692c542b5d450c8145009029228a6b140a05d51428a2802a228f38150a28145505145145145140149145000a4a228a80b00a2a000a48a90145145175000000c0002101002ea02806000030028088c32228030c000b2c06020cb4018ca0c02c0010948000204848000360202ea141a00c40056104141a00c089290091050282401a4a28a4 := by decide +kernel
theorem a46 : Q 368 0x186d9b186db6471aed630c48c30d8d1c61b6d91358c3197b6c6180006c0002460908a200ec0c180956056d802b15d678410448c2b01802b496b0802b15a49561123562b2ff4962956b5d7633fdb63599be32f6dec03dae276daea48af5a1928b15e2ab0ab03b00c9c0405d422461580c42056a14ab5ac205621d4015a480158acc7d24ab0a0c2b01a4b14ab5aeb2ca62e0c3e46a46a86950c0492a180968d24925cb0912942924950d25ab49003b03060202b6c2241838acbfc0ac571de00ac0ad0410ac61580c015a4b5840158ad24ab09255a55ad75d9eff6d9578bddd7806038efd807806abc2bdb6a2b2456aba18ad17956ab000006000108080a02806000180140446191140 := by decide +kernel
theorem a47 : Q 376 0xd8102014014c30000475186006180451011186098a04b29af89646a46a8680492543012a1a492405612e584a250a49250a4b5692000000c06a00c00158080a02240c00a02230c88a001d8acd5c0a051d8143630ef3605738028175c5b6052461d9a381831511750d818ea2ca88ec0a48c3b7bf14517114362eba8007600c1a011a78099c3000008ea30c06a30c0228830f4461926280000004db010ac0c000001808ef006005011186445005171145440a00a65e28a6b140a05158a05251145080a2b02a228f384050297b8a2a428a28a28ba8007600d40095600ba8000ec018301002b6c044811de00c00a0221260c1d1440 := by decide +kernel
theorem a48 : Q 384 0xda6d8e1db7a6c66fa639f274921cbc921c7c1ff92004880014e1c0c4800cbc0a052461491801511602d716086fe6ee284491f71ef111820b0514f160b061868039a00c69a1b78c00134c06240d800048000202448001000d8080500500c00005d4018000c9c5006005440a004461914400041805100c810680310442b1598f8000ac0904514504106480820810812000029200c0002101002ea028060001801404461911400000d8080ba850680312002b0820a0d006044948048828141200d25145200001aa011b38099c30000c301a8c3008a2254461a5140 := by decide +kernel
theorem a49 : Q 392 0x36018c30c34018d34018d20c00134c062401b0000900004048900000000c00840405014030028088c3228800001b0056d81005584220a0d0bbc08945201221140a090add2514520a85140a28a28140a052e744514202c02a229038405029578a2a428a28b051751b01b2380c00d80000836db0830246d800060484511a00c6da00c64743af186803186c06c8e031200db19f8030246c00030242288034d140240201065800025001028a08208204204914549623a0b2248d6945945a1d3a4928a28a461a4a28a29186a2514514 := by decide +kernel
theorem a50 : Q 400 0x180108080a0280600501118645100000001400000001b01002c000030080446182200c30836db0c77e30c30836db230618e1db6301b00301b01a8036048451da6da6619dfe9b5af4cc32749230e49187083e4806c06c8e030036000020db6c20c091b6000181211446c031868031b6803191830d00630d801b2380c48036c68e00c091b0000c0908a28a2a4b14460b2248d692516878e924945148034925148c3512514500000029df80000001401800000003b7089206451451 := by decide +kernel
theorem a51 : Q 408 0x24623500502b236a03149181206a0502b230a0024544583122920b62846088e205991620a28a4922c0000d8080b2de141a00c40056104141a00c089290091050282401a4a28a40000d8080ba85068031001584105068030224a40244140a09006928a290000360202ea141a00c40056104141a00c089290091050282401a4a28a4000100006000180108080a028060050111864450000006c002b6c00000d808015b602800006088140088c3228800001b01082b6c28343d71005584220a0d2d6044a29009108a05048c349451482a140a00a79e28a28144029288a284058054451cf084029228a90b05145175 := by decide +kernel
theorem a52 : Q 416 0x1b0141750a0d600c40056104141a00c08929028244140a09006928a290000360202ea141a30c40156124141a5ac08929009105272c282421a4a28a445150372c511d0069182c0e2892ad28b401a4925145225144a29086928948c351451280001b0140281068031001584101068030124048828041200c2114520a85028029bf8a28a05100a4a228a00a88a42e10805245152160a28a29f3801901b0101750a03b786ee350056104141a00c0892900c754140a09006928a290542c029e78140a28140a00000a05029f3c088b88440a29ef8145145145005140b0500502ea28a28140a05d51405d4514014941114d60502ea85805145145175154145 := by decide +kernel
theorem a53 : Q 424 0xc360181b01b2206030d80620db6c8c181230c360001b0000c0908a2001a8080bae2db086803100158acd5c20a10868030224a40244140844944a40000d8080ba85068031a802b0820a0d006044948048828141200d2514520006a0202ea10d00635005610410d0060449480488281089289480083401812588064d6c3020c02158000104514504120c90020084090000030c0400218010802b08201443009008219200003510208ea10d0062006ce104108044941048845021210d251290000360202ea141a1e38800ac20856141a00c089290091250282401a4a28a4 := by decide +kernel
theorem a54 : Q 432 0x451524a3b89116088e99b4a149449240f880e924929125108a461889488a89144044fbd145d68a2022ca32e28a2119522110d88886d14513ff000c060006d40a001900007ee060006d408007de00c001b04404c00003f764863001b51400fbc0d080c61021580005200c45044a002408409003500000b606a00003206a05440ba800001b1006d144005b0048062a28016c0840810ac00028101200d28009021028800000060000026d80a0180000c02010432400020000030020021010140000c00a0221260afd1440 := by decide +kernel
theorem a55 : Q 440 0x190100b5014010dc0000180100480ba803002808a228000800ec20285068f7e032024b5010de00c06525201220a0494514800d4000042f0109c000041f00b1c54400006d14402d80060062a050001b000086e060006d440042f00600009e4404c00004376586006d450042f034203108810ac00029006a08940048908120000d8080a84e141a00c4005612400ae00c08525201220a0494514800ccbdf80d801b510083e00ae1018810ac20029006a089400489081245148c511522804089fba291440472454491510a82282e11946470451 := by decide +kernel
theorem a56 : Q 448 0x1a8002611bc0467035002231009bc00111881a896508814632ca0628cb28b314284d48135204c631272ca2c0da96409a91409846f8931517d149e09e4404f04c261272cb0372c8548a408df16ae1457495696ad04129006821225224a05044900356746036204114670a045f88ae3586d62102b0820a0d5c44f1230c42a288450282499a4a28a49980350000111c0d4000043f03503502a2001006d14402d80000315028000d800080001b5100111c0000c004c00009000da8a0088e0420408560000480350211288090210240064001b510087e0482042b08002401a810894404810812 := by decide +kernel
theorem a57 : Q 456 0xd8080ba85068031001584105068030224a40244140a09006928a2900003202016a028024b8000030020090175014030028088c32228000800ec202850699b0190125a85024bc0180ca4a40244140a09186928a29110b5091442290e1147f08a28a211dc222ca9108a28a28a2880020b80140a00280004970300036a05004521c0180036013442600091eca03801b51408a4381a1018c2042b0820a401889441409281440001b010151fc2834018800ac248280570060429290091050282401a4a28a40000d8080a8ee141a00c40056104141a00c089290091250282401a4a28a4 := by decide +kernel
theorem a58 : Q 464 0x36028054cf02002b0820a0d006044948048928048034945149b4d344c7c97e96fa6c03d313a401c9249117240076060c04054af0991856031a8aed610411230ac0600ad25ac2063aa4ab4ab03562b01a4b150ad750000d8080a94e141a00c40056104008929009125009006928a290000362041149f0a0d0063586d600ac208283401a4a40244a280493349451480001b0101750a0d0062002b0820a0d00604494804882812514520000640402d40500c00000c00802005d40500c00a02230c88a0002003b080a141a66c0640416a141a00c089290091050282421a4a28a4 := by decide +kernel
theorem a59 : Q 472 0x9eecccc00da8a009de06840630810ac000282250012042048000360202a73850680310015849002b8030224a402449402401a4a28a4000006180000006a0026f005028440a0122ca880250000001800060042020280a018014045263222802a140b00a97e28a2814402c4fa228a101601511473c2005245152160a28a2ea012091a80281464cf4b71a8095e05028142538093e2a22c09be31d45951009d45145c45175d40006a0050014b1c00000d80801533c0500006005011098c8a200c308369b23a26b8c33230c308369b2306192fd2dc60360001b6000013048451 := by decide +kernel
theorem a60 : Q 480 0x40076101400c8092d4050f803019494804882814123dfa4a28a4006a00002838059e00094e054400021f89420fa28805b000c000da8140032000143c0c000da8800a0e00c00d8220260000287b39b0036a280283802b84062042b0800a40188a08940048108120000c808049fe028027b80000227c0100480a58e00c00a02328c88a0002003b080a140cc89f01901249fe027bc0181125201224a01230d2514520013fc00004ef0139c0000b3715100001b9406d14402d8006200c540a002d00009ee060006d44004ef006002202600 := by decide +kernel
theorem a61 : Q 488 0x760762b557028140a1b18779b019005445d405771580c0645445d436063a8b2a23b02b230edefc51451d8a1b175d40240d400000ade02b380151c0019012bc0a880002d849852745100b60075818018a49842b0032000eb015dc0c0075a49a002b78030014fc6c110930000eb0aeec90c075a49a1580ade061580c602b15a9b800042bc0302b46b02b4b5600158ac202b09003b03060202ab38508c2b018d4576b00560569200562b01802b496b0818ea92558448d58ad47d24ab50ad750abe3b55703b0153c0405547085614fc56a6e057adac0ad4295600ad2400ac56a5e92558506ac56a2e9255a55a158af6603ac665efc3ac075a49a0149c0158ad47c602b15a8b842b02b00042bd580d2ac0ad2d5802115a4056120000c80805a80a00a1e00000802405d40180140446191440 := by decide +kernel
theorem a62 : Q 496 0xd40402d420167c00157c5030016dc0480ba8000a0221100003b15aab84058421a00c05bf0125a80b3f006525009105021125129000b6e00400587006a00ab5e005a7035002a78a003181a8151440a31451031006a005af002c781a80151c00c81a815100057f1006d14402d80000161d40a00190000b3e000b4ea2002c7800053f0004c0002cfb202cba8a00b1e04232158ad4dc00056140844a0020084090019002c3a88057f03185f3c0822158ad4bc00056048a042251010042048003b003200a00ba8029202bb8005602af8030005602405d40180140446191140 := by decide +kernel
theorem a63 : Q 504 0x61841b4d91d17bc61991861841b4d91830cbaeb9e301b0000d800060484510000d80a01579c0800ac248015c01810a4a40244140a09006928a29369a68bbf975d73f4d807a0ac986690c86488b92003b03060202ae38508c2b018d4576b09200562b01802b496b0818ea92ad2ac0d58ad47d24ab50ad750000d8080ba85068031001584100224a40244140a09006928a2900006a02005d40500c0002101002ea028060001801404461911400000d8080ba85068031001584105068030224a40244140a09006928a290000360202ea141a00c40056104141a00c089290091050282401a4a28a4 := by decide +kernel
theorem a64 : Q 512 0x1b0141585c060f80310015848a01d7336006d45201220a05049334945148030b80000181c04e702a2000c800075809886f45101d603c780000da1428401680183c0c0000768540060703608801100060f0dccc00076855080c0e1430063282110842b000092ac010c210842400000c00180108090a005ff0050111864450054281601575c5145028029288a28405840a88a43e10805645152160a28a2ea012091a80281465e75cf1a80b8e05445019d40d45445817dc63a8a1102842714515d628baea00035002800a59e000006c0400abce02800180140446191440 := by decide +kernel
theorem a65 : Q 520 0xd5801b86ef050dc0d801b8000de30581b018bc01d895d6000206c401b1006c480063f658dc00dcb031381a15df1840856008029131c45044a01048141024002400000bae00000012fc0a880280204489c048a29018482062f94268b1381981d73c60b1e126ade000254efc96e2230243a32a37802061f128951440000180100108080a02802ff80060050111864450000001800060040121401801404461911400012002400301a80159c0a050280c81a8012bc0a88a000000110000006c0400ac2e02803078000840480a59e00c00180140440a1e3d1140 := by decide +kernel
theorem a66 : Q 528 0xc40076e280001a0a206c01880000d882c0032780000036036356006e1bb88286e001b80001bc60b0360327803b12bac00040d88036200d890000018ca284595c00040300193e509a200c001b04404c00000c8014016a000000a1e008024056d8005022225086e8a204006a000179c00005070133c0a8800044712842f45100b600068000c0003018010a40003608849800000628509900400307800012a7b844002248005ae250003461006f19604f22c7f18dc06c42461860b3e126aee000040c8f0dde592c460821e7b6c4465800900941178451 := by decide +kernel
theorem a67 : Q 536 0x4800005ae06a0000003502a200188019bc412a28b33a28a2006d80000016c0d400002d81a815102ea0000b62505b451440c332fb0c0c319454406416c3ac02d80996c0004a5b0880c9288b88020c44a2545e68800edc50000041440d803100001b10580062f00000003000372c0195c00031f818001b962003138030000d822026000001996371800dcb108195c0d0af78c2042b00401489ae228225008240a0812000c00030000c06004290000d8221260000002e08e00000001b942688020000001dbec88030400 := by decide +kernel
theorem a68 : Q 544 0x1b4d343d7c79edbd3601e989d249249117240000d8080b2de141a00c40056104141a00c089290091050282401a4a28a40000d8080b2de141a00c40056104141a00c089290091050282401a4a28a4150a28142089482029e7a482099092237082089492492499dc00cee000040001a8000000d40a88149000c40a104590918914406408030b800001d6027f848000b5c000408448065f006a00031006a000c9e06a0003103502a20518a2881880350000187c05f70000190137c0a880311006d144066f := by decide +kernel
theorem a69 : Q 552 0x400067f00002018010a480002ff8006c1109300000003002001901014050067f000c00a02230c88a00003202016a02803238000030028002405d40076e888323000001a8014005d400000d808015b602800030028088c32288030c20da6c8e8c3186246186106d36460c31e7b6c60360001b0000c0908a200000c00180100488a0067f0050111864450060c0019080a141992180ca4998062c8092d4064786ee828428232434942a26590000d80a015b6040056104141a00c089290091050282401a4a28a4 := by decide +kernel
theorem a70 : Q 560 0x884c0068f423b8b41a882c5a8a45228808b43a28a2022ca288a119522110d888b28a28a28b4780060300036a0400640000ec0c000da814003438030006c1108800003b64863001b51401a1c0d080c61021580005200c45044a0024084090a5b442628b88a05028b88a2a331160a037040d86648cface8e1b0d80b86a28e2286c51711451452d8a2e22844222e2284c2605c440c514564d67d4676db2686c16cdbb6da6980bb6982205904131109349f672e5b1670d0032000da8a045902102042b0820a05045200c25105204940a2 := by decide +kernel
theorem a71 : Q 568 0x6976142628a896d261314261300d1e849f0bb06ca0b168000124100d000484001060224008224201040948229006000000884c0068f41638b41a882c5a8a2918a28a0a2099148a202454490505428826004a0228814228a9251dc488b0133250a4942909324932908a24a21140a091451151230228bad1440465c42288b2848800228a300aa000501002a290b001291f8400a2842c145828a04154000000088a00347a11fc5a0d44162d := by decide +kernel
theorem a72 : Q 576 0x1b010142834018800ac248283401811250091050282401a4a28a4000000a00000068b47a3460d40b068032200000000168347a3960d44160d000171000111c450049000206448cfacdb0d86c05c340011025007a13fc1a2d06a058b40000011098347a137c5a0d44162d00008802800d09ce3d168351058b40c000930016c2293000347a12bc5a0d44162d := by decide +kernel
theorem a73 : Q 584 0xc008000d80000022035f8344778b41a882c1a1d600c596b7098a5b4404cb611088b8800320260268a23b3551db63bb70668ec163bb456af14260502a21a9c0a6fa62f69a68439a884c4a8b578a88b230d3e69be987db27e0fe684c268b53a28ca3b165944b28ee5088b2cb28a3b96569794d357a976b46aabd03ba342688a6b09b4f8b28b286e512a32cad2f2812ca69abd5cb56a35037a36514261b96593f09a0942928804a149255a108592aaf49009209248215800901043b000240000009028a01204005011082004 := by decide +kernel
theorem a74 : Q 592 0xc06cdae111b0446d8001901301345124c64b6c9b49371b571dda00c001511400001d8003791140000001a0d1e8b41a282c1a032016c5445000c051d8c000284c90000281d814534d87d15db09b082e13400300930110190024c00685671e8b41a882c5a06003ac24c0180000646c1102800002d0683271683510583400016c26934400eb0022006c78934400c8140342af8345a0d44160d09b23223b0036784d26880eb088b88000098642288ed55cd34776e0cd1d82c76686c702a388a062016c0a88a062cb5b817108802881814566d64d54fae764d08fa8764d := by decide +kernel
theorem a75 : Q 600 0x4d114d613098b28b2cb2a32a38394096534d5eae5ab51a825d1b28a130dcb2ca134128524804a149255a10851255a4804900924828191806df151140d40c051d8c280059490000281d814534d85b9c576c26c20b84d0c8c0632a4d1019d5b5c4aeb1911d8465c400c8128c1845134d159ab8aed159aab058acd03101b7c0192600006200063168345738351a8706a4c5c8ca251650dcb2895112ca01a3d069e2d06a058adf000006003636128068f436c5a0d40b06800900000004801afc000909004802b01008240002b := by decide +kernel
theorem a76 : Q 608 0x28a1b48a154228a28245c92852d104a1c924108a25842812a420310a5b2654000011005001a0b3c7a2d06a20b1680000d9e02228003207a16fc5a0d06a0583400000c80006c7011800068f42db8b41a882c1a000000006bf400004080412000800640a28a016c0b8b2d6e00005c42200a0514566d67d5af6db2686c16cda9317232894501b12895112ca01a3d06ce2d06a058345140a0544220537d35fb4d3427cd := by decide +kernel
theorem a77 : Q 616 0x180180028a00000001a0d1e8b41a282c1a00a28a00005145004a5b0000050c81450ddb09b83f6136105c268000007628a00001a3d068b41a282c1a110000880185c1a3d168351058b40000140a01a17dc5a3d068a0b168019000a88a00000ec001bc88a0008800d068f45a0d14160d01900b62a228003ac0000b28ec0000a3b03b028a69b0fa2bb6136105c26800601268805b093000342e38f45a0d44162d := by decide +kernel
theorem a78 : Q 624 0xcc90c60036a28001a1018c2042b0000a40188a08900004204800c8c006d4500640d080c0810ac00029006108240184a0024010812000029e78a00100a48000b00a0581802014902842c1451456f71801b66d70001b0444c000c882484fa4b6e5b0d80b968000000111001a3d12de2d06a20b168000000111001a3d12de2d06a20b1680000016b80480000c80484880000036200d84406ef000000022200347a25bc5a0d44162d := by decide +kernel
theorem a79 : Q 632 0x88068f436c5a0d40b06800900000024000000909004810040209000410c200a9f0101710a0d080218dce108540a0d080920a08828428242034945145000000800002df00000600401202c0037f8080446180a0000012b6f800002d068f454f83502c1a0001b0141750a0d0062002b0820a0d006044940244140a09006928a291144263b160a4c140a28ec5988a1102c82098c8c9acfb3972d8b3868001200b80a041a0240242080830092020882804102114514 := by decide +kernel
theorem a80 : Q 640 0x1194228a328a1108ca2b8bca11451445b57a9c1d5aa1dd43ba8771452da95d6132d8a85c40a0549245b4108562a4292d584a865b45b49c3d08540ca10ac5284514b6a57584cb62a171028156ad24108516d68525ab2dcfb84a865b4e0e842b0650856294228aa42a4d148a24956964924928944a45222d2492512828aa42a29245224956924924948925224a24944a28a2828a850050122a149202b216150000b80a28b851451436917af42a845159170a2a55a4932b2494292256a90ad28513080d650a50c2b2854200002800106001210004180480820880804112114114 := by decide +kernel
theorem a81 : Q 648 0x14005d400000a0000088c3228a200c308369b23a30c6189180c20d91186180d80006c0003024228803b000405d4224602b082089180496a11231492ac22461580d1ad2c542b5d40000405d428300056104141804940a08828144a28a4d945229040138548964904145224a08a25044141108a048ca11451445088465942288b6af5387ab543ba87750efb6596cb612849d0d6c03490416ad6c92a18cb25b38f8d52d7015a19609144d6284de62a229ad1151960fe5170ed1151151976465d7232ca28ec7688a28ec571714b6696fdd5b8f96e7dcb60b34d := by decide +kernel
theorem a82 : Q 656 0x405d428300156104141804a28141105272c282421a894514800002602201a3d16872706a20b1680000a220018010014044419202ea1118516000001100000001101c9c0009145428a0128c514445c8a91104c45222688c470c0618045100000202b938506000ac20828301125028224a01200d44a28a4000000000405014030011186451140150140145028805080b00445247084029228a90b05145175 := by decide +kernel
theorem a83 : Q 664 0xa296c51451401450858604421610884c2610a05245140aca02882844c143600004900034001210004180480104404020812904500240048250001230801232000830c094b1c00822c0902b048249130420c09500240048250001230242000246181296380048cb2d58158246c1024604ad40240140a0004814000908ca48188048a28149819b0fb03b610a784d84d009001209400048c20048c8000918604a589200246596ac40c1210c4604ad40240140a0004814008ca00048a28149819b0fa2bb6159c26c268006100006000126000264109349f65b3971670d := by decide +kernel
theorem a84 : Q 672 0xa54132da09c9fa944a35613c96ae25ab0a02564a185f3d28421165221129028a4114003600080ac8c2e20408264640049323202b49130a2c6508ca15928400200000800808104901108900040000101750a0c001584105068024a05044140a09006928a2900240005270006c0024200024601200123241900918246b2412a1150a280120020004104c84104924a1422508a8502802b978a28a00805445000b00a28100a48080028a14145d461841b4d91d18630c48c06036c88c1cbc01b0000d80006048451 := by decide +kernel
theorem a85 : Q 680 0x451358b2315115115d1e462e44d62a22a22c8e468ea2b578a28b88a28a30e5b34b7edb696cd2d86b9a68a13798a13747c004f48c272309802e145358b0272ea8c0980984e535276cb6ca6ca6ca19f29a2a229ac59750222284dd1c2723151145099a133527684ed09c9f84c31c266c8e4611919ac591e91e918ba4629ada9e5498bfa4cd49fa93b6749da93352617e69a9395d6a549db3caa512849b9fadab4894b1410856ad6d5a4b579c7c25da35e4e6e862b042ee315888522884c54451da22e28a288b9117114069f451451c29a29a2fb6da285b8a68a684c272349a328ee0a11151029328ae2f2cad2e25965965c69abd4e6ead415e8d468c30c36db0b08c09180c06d85180180006c00005048145 := by decide +kernel
theorem a86 : Q 688 0x1200029248036048588000012000c906400104e9e2a1400120020004022404ca01249d3d02400d8002840a48c28c05610448c8900248902b405692261018c898516142b2508048b8a206d5b5c0240245440c0122a4d1c0014502b36b36e26b20bc4d64d000240166000d8025201afc1231203009480106480ac083048d64888560900122803002a2032cb5b82412284d178f000a28159b59b4766b20b1d9ac9a06186c280061b6c28036c0001b0281d814524d26d26d24d8416c9bb6db37b6db6da466bd833b6db6db6d23d813b6c30db091d0c24d76246e7e09c9318f := by decide +kernel
theorem a87 : Q 696 0x2028506000ac24828300920a08828141200d44a28a4db6cb65b609e192592cb0412594502096c03502c094227982544b6db4db69b04e6c19db6db6d827b0276db6186d804e10135d8d81382613451c45098a88a884450dca2a21104a38ca8922583f12e228a3b02e2c9acfbabb590df84d64d150a00090010002013202082490252508000013280c00000000000b80149145141205240a01230000a4e019036005140048c284c32012301453592091437b6d96d96c13c32c96582096592c104194f304ac13cc1292 := by decide +kernel
theorem a88 : Q 704 0x1b0141750a0d600c40056104141a00c089290091050282401a4a28a40000d8080ba850682002b0820a0c024a05044140a09006928a2900240005270006c0024200024601200123241900918246b2412a10001208101a0002089020c02400820400914422822800004920d06003a784104480124221105029095c2894400000000002005240c28180005c00a48b850000001000800008120201000824001000009200068200484001060120041101008204a4114 := by decide +kernel
theorem a89 : Q 712 0x2005240c28180005c05170a0001b010175c428340042105028340125028220a05048034945148000021450a0c008424828300920a08828141200d44a28a40000d8080a141a0800ac20828340224a01220a0504803494514500000505d428300056104141804905044140a09006a25145200200d88104428341042056104141a00c41145141048845028244945145052da213145c45028166228a2846622c1441036199233eb3a386c3602e1a00d59d180d881044281d7e3ab8d61b58840ac208283572d1230c4514504422814124cd2514514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (A (s a34) (s a35))) (A (s a36) (A (s a37) (s a38)))) (A (A (s a39) (A (s a40) (s a41))) (A (s a42) (A (s a43) (s a44))))))) (A (A (A (A (A (s a45) (s a46)) (A (s a47) (A (s a48) (s a49)))) (A (A (s a50) (A (s a51) (s a52))) (A (s a53) (A (s a54) (s a55))))) (A (A (A (s a56) (s a57)) (A (s a58) (A (s a59) (s a60)))) (A (A (s a61) (A (s a62) (s a63))) (A (s a64) (A (s a65) (s a66)))))) (A (A (A (A (s a67) (s a68)) (A (s a69) (A (s a70) (s a71)))) (A (A (s a72) (A (s a73) (s a74))) (A (s a75) (A (s a76) (s a77))))) (A (A (A (s a78) (A (s a79) (s a80))) (A (s a81) (A (s a82) (s a83)))) (A (A (s a84) (A (s a85) (s a86))) (A (s a87) (A (s a88) (s a89))))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk B p11u2d3 p11u2d4 720 10
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem a0 : Q 0 0x5861451098a29ac5159170a2a2884cd628a28ac8b8515188aa13545545829ac565e79b172b48a03f155145145175475151142613675c3d1c13013a22e388b88aca35c8a48a023391404d9a00d4911451914520bacc2c491ad24b55924928a461a8944948c35144a451414579a0455148a40dc910b2813e21651d8a4ca04716501f8bca492c500dd2017a8818ea4a435452007d28a29145148ea86b8587c9ad579aafb35bcf37080c09f0ab69fe55e5569f34abcabfb79f2f369f2d35795557daad3a6eaead2a805d554e67354e6aa6c550552a95552e2899408ea501fa845045955165165545e45555942613142788bcca2f32c14196595554e62932aa2caaaa017164aaab2ab2ab2c955d75d486fbb7fc018301808ce00de6b4b4e76ad20abfb69aa0ebcaa08cdd9d8348233198208208208208200f04111828a50aaea894490291aa2017a47955d45540a363e51488bca2a8bca2818ea050208cd02818ea04119a40a48104d40a06248104d40a041003a40828140809e1923b25e9e4ce007e480aa0c6d539ab7bf5555402ea8208268200f80801e02ec75d8ec764 := by decide +kernel
theorem a1 : Q 8 0x152492ca28a2481485b1c6c509e172045e426284c549640a48140ac0817d651405d40a49020a88140828140a2942a249235a8814923ca2aa46c7ca22f28aa9115151028104d4082a205240a05028149020815d02920520412dc32491d80b921b2660aaad2d50697cd2aaaa92d5a6020817c105c061a0815e3b1d8ec8ec763b1d8ec752145145028a28a28a0542cb0550516372c1655458a8955162a28a2a21114260268844514d628a282c5159154154a1395540b954a6a86555622822caa8bcca2caa8bccaa8b8cb6309c6c5e651658d8bccaa8bccaacaacaa8b2aa2ab2aa2ab2aaabee556555505caaaafb1524928a249205442d8e362a045e426284c509922e49240a05028151405d40a4902b28814083a0f40820b40828a50a89248151240a88f28aa91b1f28a051418a88bca2aa8814082a205240a041d07a48140a05028148140a04119a05020a2942a251240a89205447145540a363e5140a28315117945551028104e6810786a205031d40823348140a04105a89033a68140a05029028140a050281 := by decide +kernel
theorem a2 : Q 16 0x28aca0455248a40dccda8859415f250538b2827c565415994549204ba8818ea88169023d4807f4a28a28928a291d523aa291d5232cb2f981aac82bd95536c90c76caa9be556554db34aacaa835795537cd3cf223540eeaaa9b5696aaaabed539aa73398aa0aa552829d4a09f4ccaa8baca8504595514555595517955f728b284e5179960a0caa8baca2f32aa2caaaa077164aacaaca2caacaacaac7655557dcaacaac7655554528557544a24812e902882d247955d45540a363e5117945028a0c545031d40a88104469028188140a40a041037a40a05240a05020924930180c047c04464924824eec464f2482482082230446088c111820820822304460819c1041043c32403fc923a1b05c80aaaaaa81dd58ea0ed3eaab01037c05d8e82d380819e3b1d8ec764763aea428a28a28a28a28a28a2a16582ca5b162a2a828b1b960b2aa2c5451451454426896d114261309a228a68a2b228a2b22a82a9427296d432aa8172a94d508a08b2aa2e32aa2f328b2aa2f32d8c265b17909c6c5e651658d8bccaaab4b1559559559551655455655553655554dcaacaaaa9b := by decide +kernel
theorem a3 : Q 24 0xc88208011104084088106a84dc2a010a8046a884506114182402084bc02082d440a061a010416e010424e010416a205031030d00820bf40a05020105668140a0411180596648ec05c91d90d9335423ea83536536aaaad4d556a6a88c108b820b80c341087c763b1d8ebab38ec763aedb9e3a00104100494114100008c4017902f215502a010420e0101280189b50451400820b5045048ea8228a00191000088820011020c2a000420d108a0c04185402083fd400a80100804105a40020189b00a04020100a05020107bd0c1df6bf88b06020e780df80cdd88d51182a83bb41aa8306baa0833cd05d0401e0ba082dc1067820c704104105f8206704104b70c91d90d93392405504b6235696a88d5555a5aa0830d0416f0180bb1d763b23b1d8ec7432c8000a0564664862800320502b230a040a8542a2827c2a2b31d199218aa85401511591850484c10e05646440a6b188c710c88208a08a4746803504004800a141900040c20a0c800945048035045028220a0824 := by decide +kernel
theorem a4 : Q 32 0xc880001510ca110150485410d38d554da302a8ab1d0a8563a09544601042a354422830106090a8551940542a150acaa8542a159554550aa2a2291551ae5428ed422a06a8510514554790982a8aaa2a8551e51e51e45498b110422a8e5141856554455d45556a6154550acaa8aaab53160555a9a2ac745551543220000546b284406412010a85410cf8d554d8563a0956f7e00546a13055459019048542a8ca02a150a8565542a150acaaa2a85596432f8315aa18f64161878556793590bfaa17741ab536536ab2ad4d911a0c2aec82d5ddaa83a9f26a0c1aea81dd505aafb56a6a9aa805d54dab4b000008820882001100008d4021068845060321500834a40020104d0080502010088811002085bc020859c0281408075d4180bb01615f80c0602a82b3d5a7cabc855d5c55041041093821070419e0ba082c17410a7acd660833c16082082000440200444100088010a80010834422c80c855440880100c34020d29000804020831c02810080402814080526942abaa25102a20a3a4802a24d06abb2aa81950293dda4e5b1eee51bb955408213f4083c300c75020803d028140c08100a0402081bd020140805020801d0281 := by decide +kernel
theorem a5 : Q 40 0x41882021bf1ac65a82282091d04c458024106b28404048020d5042b00560910480b4a01048688228208228a08cb32492419c9982ac759b4fba0b5555431eaaaac74169bb75780c05d80839e3b1d8ec75d59c99cce4764743220044523a2282090d0000cc76040404cb9b80191aa0990190488224041041141041145040984c940caa40dc0dc5209036a5575f0982e59651d84d99430f280dcb7bf415f50a414751031d0a0881be2403fa8247548e88a08a400fa8a091d523aa28191041048e8d65ad4114868264cc00041ac824919048020d504c84c82441124228228a282459a8a292d7e20000808cc40140cc6180391c802f205e4322aa190080404a28015002a08a282405a8228228228a127326f7f0d2517266ec74999c74999924c264cc9b9b86c964984c2612590bf9324924ce490000401b7008d504020c40082011aa208455042ee02a090080520400402010082b300829b51022004031d00821af00a04020100a050201 := by decide +kernel
theorem a6 : Q 48 0x355466203440224810a00835466150830a80458d0610440041340208cd020b4c028104660140805020a041b4029028100a80a4810814000011041104088800350a8046a8847519100100a4811810f7a0402202e880bab028100a88140c7460566010524080526942a28a20520544802a24e36ac2e555032aa93ddcab24f094132e40c7502b027340822311020187340823340c40ac087bd02082c4408061a810439eb204159805004111a04028140a04b70c91d91d80b921b266a879d55696a834b2dd2aaaa92d5a63a0821df04170186821d78ec75d59c76475db73c763b1d8ec7526912a248151029200a893265254a93ddcaaa498946ee555031d4082234082a204031d40823340a0502810802810439e8140a04140a00a0432c80191a84c22032090032354422c80c82440a8663a35653688ec2a8aa150cab5304aa731a881a2930190c807b804384c160d6190684c04e8b20b60110320871c6b196a08998e88198e8265efc32c80191a84c9080641200646ac82d40998197019968f048d440d20190c8a188542210c8854299108024103281080820020640219442383020609008052020801123a010536a204400891d0083c3114104114504 := by decide +kernel
theorem a7 : Q 56 0x1147144e24b47158a2a558a28cc51651252293c51488a88c51d5444ac715100dc031d40e2334962a10a0050388cd240df40140a047a008ac46811a88202431a00c0222808cc4501198800c46014502331186016a104141148a089282209281452354391e5a46a47fb54391fee4775f91fed24d48f7ee991e91eb2391ebac8e469391c8ff7a991eba991fef5323075323fdeb635647fb91f323fdc8c1918323fdc8de693b1c8f991fed27bb91a0e460c8ff7fb103a4f77230527bbb1ebadaf521ea03d75fd87ff969eb8ebad2d39deb4ead3d79d79d7f74eb4f2d3b4ff353d5a7cfef969ead3c507cfec3efbb06ba0f111f28a55a24a25149342f2854315aa24f2234794794527ca22a2883ca4c9449179c45551e472a88d1079198a9317947908805104549841a23768306ba208bc8a0117945265449240a4902a22ca2aa46c7ca29115117945551028105020d29205029028140a48148140a04111a40822340ebaeb0180c0467319aaa0abfb69aa0ebcaa082082082082082330419e08223075d4190c61830119c8602aeaabcda6a83af2a823319cec10410410411980c104104106382088c1 := by decide +kernel
theorem a8 : Q 64 0xd54d10087d910b880449021083c041aa685420d06fb0a80458d061044204134028105020b4c028104660148141020a48108148a59585a8944902a2892472b0b47205191f28a051418a88a8a071cd640a05205405028140a04159a05248140a04148924180ca9c30180c26a64824aa4aa4824820d4c108382082082082088c4609cd373b041041db4d33b366cc066d8e7b1cf53ae276c0820b2c119e773a73c0b820ffc0e05d041608cc4608235d46d4863012391a3a8440c30123d42211036a43195a4021591fee46aa208d51c42b23c323aea8b23546468ea354423234983dc224a235035640604295956aabec2c40c30d46a048f5082216196a6b4c8d4020140a056a08cc44080525a88504903bc2256a700e3b807006338ee01ed34d187b1d3601e989d248c392488b926baeafb8c30650e633554157f6d3541d467caa08208ce30c1046608208cc1198208208cc107382088c1 := by decide +kernel
theorem a9 : Q 72 0x14bc32491d9b39242e4cc1555147aa0c2f905aaaaa6aafb8a830b56960ab21608ce3b1d8ec8ec763b1d8ec751495491143a48140b512354441441955044be8a051418a0a22aa8aa8148140a05029028140a89028140a05029028140a05028141396256356396c6a5b1a09d8d549ca8828a32391849d8e555109f36395549306c693ddd8c271bb1caad8d27fb16c6138da563064763965163918bcc8ec6b3b1a22c68349a28391a06c76313fd8d0b1a0ec681b1d8ec763452ad1c477b358a284ef631378bca058a3b429a8568f3c899d1c5157912fa22f28a0c5445e5141d8f954e68f22f25b39a283e4162f2a9a8a0f1698b6312b8bca283155545e51418bcd8c49f63dda36341a2831791791791794528557544a248151091d205447955d45540a363e5140a2831511794554082734083c340c75020b4d205028140c40a05028140a40a05028140a071864923b01724364cc155539aa09cf1a5555525ab4c05d04e6088e030e60b4e3b1d8ec8ec763b1d8ec7514847ea88dd44a24815108bd248f2ac2d155028d8f945028a0c5445450209cd028140823348140a05020a40a050281492050281052071c4180c05d9b3113c0602aeece6a8273c6941aacaa08209cc1a4104104660ba0ba084fc104105d041608cc4608233 := by decide +kernel
theorem a10 : Q 80 0x11863aa228a2aa947685551645428ed332ab1d4551550446e8b2adcdc5563a8b2a885d14637284c55518d8a0a22aa8b2284d515545914104555154556556555195545515515515515551b8a02ec5229036a48a40da28a32451481b14371481b50a42774a205a48d50a8945202d486a8a28a251451451445285585a8944944b9511e5575155028d8f945028a0c1058a88a8a063a8140c7502082d440823348140a04105a9120502810566814920502a4481140aa8a28a91452028b0215222a22a2284a04844e942944806e9249240a492414749209025d205a40a40a56a402f481481451c5028c40c0da8a46548ca229f4544651dc43b45915114768b2848e908bd02d5a841e942a265451451451251451451408310404d1a00c0222044501101b44006acb0c600372c5040c81a1998c2042b0000a49988a08940048108121454ea117150a282685e56150ddac8828aa13e551338aa8b81858bcf3485455412a9a2f2ad288288213e55398a08b81398bce2230a8a08255258bc8233145170a83088251418b827820d104a38722f22f22f2886e3aa229150ca85554228a7d0aaa865563a8aa2aa0c2d141ab7371558ea28355f68828d8f9445551418a88bca2831426a8aaa283155045551545565565551955455155155155155 := by decide +kernel
theorem a11 : Q 88 0x5a45a4531ce4533b34018064d94514d858c8892c945820920845145210c44108a2912cb65b2db6db2c105b6db6db0c36db6db09182527fbdb53b6a58d7604edb6776c2cf1aec0949821591fed27fbddd8d27b5bbf6db1cf02d9ccec73d8e7a9d713b667926a78b4f53858e7315fea157c4e2ca6e360bc5a6238d96c0840002a350984591910350350151a8bb5440088a882322a8e42a15d5668f211d790ab8c8845509c6d1055746d691cf21309a248076d34cecd9b3019b639ec73c23d713b604106a608cc115be0702e82b3046623041152492ca205446b49216471b142785c81179098a1315259028148140ac08abd640a04159a05248140a0414da041481485471451442288151153a28a28800547145155228ab6395140844162a2053422aa213c45445c40a0b4453423a8a8844501191a4c0451451451454451525485542850a0a42aa1322a21b45145228009429211f84ab4a10843e920524810814a2481081482402480492 := by decide +kernel
theorem a12 : Q 96 0x4544522aa35ca851da845441aa1441451551e4260aa1547947947915262aa8a0c22a8e51418565542aaacd1555a98551542b2aa1556a68aaa8b5c555154550552a955528ed132a02df508a08b2aa2ca48b2aa2f2282aca13098a13c45e40a20a0cb2932aaa9cc5242a2855516b8b02aacaaca22aecaacaacaae30c9247602e486c9982aaa7354139e34aaaaa4b56980827304470187305a71d8ec764763b1d8ec763b8c20c0602ee24366330155539aa09cf1a5555556904104e60d20820823305d05d0433e082082e82fb569a4104662a49251440a8956902a216c71b1426a8aaa045e426284e362aa9205028140a0520502a02ea88140a05205028104e6818ea063a8104668105368140a0414debaea4380306030119cc66b4ab482afeda6a83af2a82e83482331982e8233041046608cc10410410b382088c1db6db6db0c36db6db6186db6db6db3bb6a433b0276d82209475db6c431ae1832282d1d491450190c80041a8b194000c80c8d42611646440094408ccc2d4231104656682be102320a23582c16818e8ccc2c622b490201 := by decide +kernel
theorem a13 : Q 104 0x2502b128a0230494552ca28b2a22caa8a284c515116555214596595112ca187028b2ca0a7951955965554b2594172cb2811d145952c9655650a8b28ee5111445688a1188848a228445088a884422a8a114454451d8440a2595114d611c1a22aa11565945447600b7c54550150240000c865108b2090032032194422c82400c865115180165d459188d46a88ec22a8888ec132827e505a3076e8559a5ca6ca03f45954960b71d451543488088ec2288a0221108aa88a8221108a2111c8442225950b022830b5965965451418111455020241209048241289552a0904aa4b189018048002241228048c09009080c480900208808402610bf88908a100017380236354100682401a8e40a080082106390002150282a800aae8042a010080420410bb80080402810080402814080408000151aca11644289a090080a8e450554551c80351ca22a2a8e51418e42a1545515545556a6154550acaacaaa2aaa9b0aab4b95595545554961555f68a50a8944902a2401511e557515510414527ca2b228308825155031d40ac09cd02088c4408063a810466902b204440140acb005005600a050281 := by decide +kernel
theorem a14 : Q 112 0x145c61451098a2e22ec4060518b268b85c45c7175188aa13545545c63a2ec4e61915518aa4b17461a2884f1145c45c05188b85145c2921104a3a8b8265b0ca2094750c8a0b14d14d78c3b3c7154b6a9cf105b30b26c36b57154e78aa73c6957154978d2a96cb673c446af2c9cf169ab4ab4b56a6aaa2355a6aa6d505aa6aafb154154aa55502e52da959525354228b2aa2caa8bcca2ab2aa2e32aa2f3284c271b179945e6582832c6c5e6556556554595556a62c95515595595554172c55d95556972aaa9b2ab2aaa92e5563a04000a21000010a000000a8083450a08459146211540e400884404422ca200a281591416c514024514d623604020d508a024000423594561182b089a090042156920a10ab1045029032e141145141202d451484b1005400020c08650115608115402400004400004000002d0420503402085680482886ad20094a0108004a1164628d0c1223602a02a3955f62aaaa2000a8d5569a22a300288e42a1555668aa115550c78888455955462ae85557d8261965551542b1d000004aa808ab04089a00540a002400100000820104ca01209940b69004a41b := by decide +kernel
theorem a15 : Q 120 0xc8000675b586510316486190190ca21164628aa3164e600643288a8b2314551886420d1e4228318a2a875a23b941631641729a0b68aa15c43c03cd3c03d4eb5c36b7dc26e01ed9bdb686d79a78ed6bd0e276daea48ae18490bfc30c38e20e231f0462e5b39e20b67164dc6d60eef44e5b39e22307912fb273c5a60ab4b04e6a88c154139aad3069045fe085dc104460b4c14d820b04d06d3e935ab49e2b5693493dda4d27bb5821bb59265bddd2d278a4d5dde89d2693c93c1260949e49e2d9cd27b1a42a93e412c9cd27b1a526aaa93c93ddbac162c625704a0cd49fed27927bbdd8bdc20d26094188d27fb083b182ec66a4ff65b8766ebd5bac61e5b45aa5b183e0e141c2a8bff76ad2cb74aa5b56965bdd88cb74abbb17baa24f41eec3eea8bbd5a553988d5a9aaa9cd539aaabef58587aeba9b0dad579ababae155a7aaad3d6955a7aabaead3d6957f7ceb4aa8355a6d354d56955a6abed5a5aaaaa0b171161441464b0582e209cc5d36620b0632162e803171151465145c41218b83228c45cab4d1442788a2e176243028259258b85145c2921104a3a8ba5c1944128e0c8a0b14d14d62a49251440a05a48d510b2aa2caa8aaa045e6554595515549028140a05240a05405d51028140a40a050209cd031d40c745555a5020a6d028140829b := by decide +kernel
theorem a16 : Q 128 0xb0c28a21314b62e22e028c45c8e288b85c05048b91551c426a8a5b172a731762730c8b88255258bb1698a93170a4844128ea2e0996c3288251d432282c534535e273c66cf125cc66cf1cde38c2dc36efc416c8c9f164dc7373570dbbf145b2ab66ddf8dae00e6ce065e425c61c65c05c3630d6389cd1c52b2ead625b39a3a1018551c462a9cd1d880d1471471c524d628e088c51cb14b2c1025649644e20b084ee0964d5aacb56056812b510340b46a358a5b14b70ecc278a4f56132daa7317628b09aa2c20b6c9cc5d0dac52d8a5b09a4c265b54265b170c18a0b62e098c5d2613c2e028245c1349a4f0b88137825261ff09e0996cb63070c84c12cdafc26f30c84c16133426f3c71b77e38bacb6ce2cdae1b5e273c5539e349ce76ae2ae2aeed539e349ce76cf2ce2d3569569673197aa18f5555554daafb86d68b5557dac4585622c2951714a8b08c59345171451428b89243028c45d8b4d629658204ac92c890812b55916c32812b50ca05a351ac065919386401830c864585945918864064332845918b2734590480190ca228ed15462cd2d164623063072861c54550aa23b0eb9415f282d154769b0ab34b94d9409e8b2ad2c16d57dac4585628e2a154e62c2a154e62e84062154e62e840628b8a450ab1170b0b231172c52cb0409592591210256ab28442812a10ca8542a1 := by decide +kernel
theorem a17 : Q 136 0x1b10c6c031869369a30c61061861a00c69069a0830036da61800360001201a801b101224171161441464b0582e209cc5d11620b0630e62e803171151051945171170645188b9144278e231f145c2e02e714122e1451722484450e09475174b806dd104a3832282c5345358a942a24920502d448d505e55745552213e45408bc8aaaa28ac8aaa0502818ea050209cd020f0d031d40823349028151205028140a05205028140a0503aeba8ce00c18f3808cf5c66b4ab482abcda6a8233d79541a411982e83482331982e8233041046608208208cc10d782088c1c619248ec05c90d93354e6aaa7354139e34aaaaa4b56980827304470187305a71d8ec764763b1d8ec763bb69a6766cd980cdb1cf639ea75549569db1cf5208208233cee7410d3e0702e820b569a410526942a248148150200a8932daaecaaa4c106549eee5592784a09972063a8158139ac0d22204030e6b034a06259030161020186a05658159805004111ac0140a05025b8766ebd5bac67e5b45ab0dbbf070a0e15776ad2cb74ab4b2daa5b56965bdd88cb74aa5b39aa27f41eec40ead2e99daaeaa33755d54e62356a6aaa7354e6aaafb := by decide +kernel
theorem a18 : Q 144 0xc30d80d85c00186186d86173219180d80b80030db6c2e55a630c46d80000a09028b8c20c5602ee24366331860aaa9cd504e78d2739daaaaad356904104e60d20820823305d05d0438e082082e820b803018208cd22a115422e428845c91428b88b83228c45c928965a10588813096b24b224204ad565832812b06542a150e38830180bb366cc0630c157767354139e34a0d565504104e60d2739d82082cb04660ba0ba73c0b821bf04104174105c0180c104662e38a2884c5028645c8a213c45170bb1218140a8c45509bac5545d1d1762430c8aa8645cab4c5145c8ec4861108ea2e09ec4861944221915e62ec28a6b58c8a4824824d1868a28c92c1033324b14a2d016104928a4018504514526cc44108a4d928190190191a50c86412006456327019199058158460ac06456682400c8640b880c8646230d412001882433296c321905b95e68b20b630c30db0c2e3586461b01b0b86000d80000836db0830246d80006048145 := by decide +kernel
theorem a19 : Q 152 0xa902a251240a49022ea811554884f9150a28a811755102818ea05031d40827349020a48140823bf490290281046681052041b5020a2942abaa251240a4407481447fe8f2aba8aa8146c7ca29115140a28340c750281047ee8140c750208cd205240c40a0411dba48148140836c740829020a04145205449240a490288fbd028aa91b1f28a44545028a0d440a0502a205248148140c75240a40a0411bfa0414810468e81047ce2b04670060c06023df83d780d2ad20aa3cf1e3aa0a0f9541741a4119827305d04660820823bf0411db820823970411b3823af8648ec9248e86c74e0aa0c6d55551cfab1d8d88c1060301763a08e5e3aec923aec75d8ebb6ff1c7c32491d92474377c70555470ea83caaac779a602083018e8237f923b23aec8ebb1d746ef0c92491d0dc0d82aaa36f55556733980c0603011b3c764923b1d763aee05c6bf0c9241abc9206c15551a7aa0f2aab3980820c0602347923b24763aec75d := by decide +kernel
theorem a20 : Q 160 0x9a92a95550caa84c372aaa5529213d2836309f2aca13942729213d2aa138dcb2c60d8c272d8e526c63cf95595595595594954472e569964aaaa4bf955964a4c765cad32aaacb2aaacaaaa4b78495fc929d524faa497247921e1544647f23baa46fe55e55e5511f34aa4678df2af2a88f91e3aaa917d51cfaaa88d5a48ae44f55f636f5553469eabedf62a49240a505223a48117542caa8a2f20ca2a045e5249028149028149451029028104668105204151028104c68104521fa82a85141342f28542922e44115509f2a90dc5545e55c838aa8bcc745dcd28a213e45179045145e45dcd228a28a2a22928a0c509c6c271b4452427b9a45e79145e79179e4550552a95552a9485ea1955149141165545945179565545e650984c5945960a0caa8bccb2caa8b2aaa8e7c592ab292a88e555596592ab2aaacaaab2aaabec50da82a454a85550a85245c8828ab2ab1d1551550484e2aa2ab1d172b4a2884f9145145e55155172b48a28a28a88a4a2a8b2caaa22932e5691555451555455551483ea0aa14504d0bca150a48b910515427caa4171551411791551554414427c8a28bc8a2aa2f31d1451451511494506284c271b4452427b9a45e79145e79179e454924814a2892045d50b638d8a85408bc84c5408baa48105240a05251405d40a40a04119a04148105440a041207a041 := by decide +kernel
theorem a21 : Q 168 0x28dc8a48a024ef9149148ecd0068a28c8a29058a239244a74924a2c925128a445a8928945200d48948a4273aae492481bbe382aaa4975672eaaace603017603011efc8ec7648ec76475d8ebaa3722064524523b2291d9a10c5164524905505d18692247a4925164924945125128a461a912914828a5b408aa29206e29036859490f10b28b290bc5e541494924880ea2063aa21eba4a251451484b522523aa29148a4618a4df16488c90590371d16482c145864460b0362c82c81b8ea2884c8fe28a28a2c245d0514588c2511f7c9037213306ef8f0361b90361b81b0de21e01e19e01e7710c377c77710c364bc03d89af987b60ddf1f30c37a67b623bed713b6d75247ffae2474fb10da292511267a481492051c8820caa8246f45222828a051c0d29249028140a88140a05440a063a810498e9205205606940829020a0414436a229152a15542a149474aac75154505154588aa2931d472b4a208363e51151151149470b28a88a88a4a2a8b2caaa22932e569155545155545555 := by decide +kernel
theorem a22 : Q 176 0x154154a1394aaea195552a95514a9e2822caa8bcca2ca2caa8bccb6309c6c5e4262ca2caa8bccaaaa51715596556554595595554a8f2aaacaaaa6caaaa9b154154aa529fa865554aa5545c2822caa8b28aaca2ab292088c5e6509ca08a084c594594917995554a2e2c965955165265cad32832ab2ab2822f3cd32aaacb2aaacaaaa2a49251440a49022e42d8e362a045550a1315022e4920520502088d02a289205205606940a8a20502094dd020a4082810514815124914bd440a49028aa91b1f288bca2aa44545440a041a5028151029205020f0d205205020943d0292052041293c32491d924743651f05554a2ea83caaac779a602083018e8250f923b23aecee3aec8ebb1d745861451098a2939c51451491722884c96e28a28a28a48b9188aa1354554582c6c52178aa8a4c745c50727f8a28a28a88a4a23e71426131d7a229213c38f218a6b1bb8a29a35f14d66b40a31431d16284127b8b14162863a2e8031618522854ab1452d8a8917424d74943095e928544895a101a49248942b4942912b420350c29430a8614523224a440a5268c348a88f32f31222a2a23924925102a205440a881523a81078692894520cd48948a4 := by decide +kernel
theorem a23 : Q 184 0x28a00a00a900992112904d24111451426684fd099a93b4263af0982c26684cd0191041598198190012094422116408232cb4458206649206c490481b9243477edb6c3602e1b0d1450da9426c8a4a845098a855122512924894ab4924a150c294269aafbbbb551cfaa0b54d54d14514515248542a480145b45f45b45b42771f146ee29a2dc7c5143691428a28a2a84551249249242b49250a50a4a1b6d57d8ddaadc7d51b7aa6ab71f485145145145145150b2c16529f8b1542cb0550514abe28a2a21344a4e884c5098b6c71451453451591451da0455149148a027381b42ca5579294fc5e50b28aa0b9251031d4925114bd45125128a461a91d5145206c377c75225229053459223241640dc61c0dc745920b0516191182c0d8ba00e06c590588a2132a78a2e170a28a2c145c28ec51623306ca3f3490372321b := by decide +kernel
theorem a24 : Q 192 0x603248220014044d47d44d46d44a4e1335105a268188820a1b83103100618265b00002081b99c940024924103220819103621b83f6db61b0d80b86801b0016c642a842204030c8203015a50a08250a84286134d57de6d54a2ea9aa82d53461841a4186843180026174000d8000480002024410afe49a4fb2d86c05c340644004033200640a05029230028b015be411999c9036241206e49243477edb6c3602e1b0d00001050614003508283200452209282499a812504c4dc7d06d04d040be0da09a0083010a8a0140830085610414114112522092814109bcfa095dc1b4134105826803166663001b510056f03420318408560001480311411280090210280d379f412b3836826820b04d := by decide +kernel
theorem a25 : Q 200 0xb7f0c85b7923b248e86ef8eedbfc15552d7aa0f2aab1de6976dff0104104104a6eec91d91d8ebb3b8ec8ebb1d7454944945144928a21658d8b2bae2a8594550555240822340a04149206290aeea24a2514523aa47548a45148e8cb2211100a886f228a21181bc8cc11828a2a08c8120940ca441a3d059f168341a8160d45228581145145108a229211145902465056f091468bea2cbab51a880e816ad451514174ca02624956965820925140844a401a810894514469a83f41b413412d3820b04d45151416290589255a4924924a24928925128adb637e836826823f706e3e09a8a28c3145036a08a14956944104a24a250211042248d3507e82bb04d06d041609a2a4a248b3ea20522cba5052c782587408b638d8a13418aaa14262a82f2098d205020aed029204148105020959d02920528a02ea04139a80ba810502a02ea041 := by decide +kernel
theorem a26 : Q 208 0x51701451455124b0b82c2a88542e02e186028a0514d14d17d16d099a290fc5058a68a286d2285170b94228a2a4a14b2c92492c856924b4203592854293309a6abec6ed54d5486ea82d5345143691428b8542815250a4b2412490ac209428210a511a6abea0ed54d5720ea82d536400514002a42c089202690a2a529b2fa13b65365217ca0b94d94d145514162828b1250a4b24924944925124a2515b6abe8368371f0484e0dc7c1340030000c00180c0085240503608814d17d14d14b7e8da29a282c53401a00c2164220006812508400ec22e384105084942142a5aa9befb0b6f0d80b86803b199218c0171d2285605030ac063015841042bc0319285041255a55842b469bcfbc96bf9b6366f20be4d := by decide +kernel
theorem a27 : Q 216 0x8542a145508170aa1145146028470c30c05140a8bfe29abd56a35123d02d1a28af3142600a28a2802a16102a290b0845901309a290a2a161529b2fa13b65365243ca0b94d94d48a44bee8262e47255a22a294590ad24a250a8a14925200d44a2894869b1bb41b41341237820b04d945956c928525124b259249249429259245d7411a6d8fdb197bec76d8cdb1919ec60bb19a28a1b5284cbce2a14bbe1314262a89250a49248bae92ad250c2034a18528614a1469aafb6daa82d535522faa68a2e22e145c28a05c85c284858722904c16e0db0aa2410140a28347a2d068347b282c1b06c28bb61521661b2413485428b29b2fa13b6536529fca6ca0b94d42a8a6584c2a914170b80a05170170c30140a2973c5345f45b653452238a0b14d := by decide +kernel
theorem a28 : Q 224 0x21545328261548a0ab0b80a28a897df0c05c05c30140a2da29a2fa2db29a2933c5058a68a286d4a133078a851d84c5098a924a14a1492492ad255a4a14a184069430a50c29428d355f6db5505aa6aa4bf54d145170151c124b0b82c90ab0c30145028a68be8a68b684cd1496e282c535155a30362e81b160a8a30517324b170a3b145798b25170a3b1451519836439a40dc0dc8c86e18cd361b61b095f0170d45428a972c05c8a558a91452c11470c1171d238612ca11568a6af55a8d44a740b46a1450da94545bc2e15422a1451455827b0a1309ed91c2ec28a5df140a133426684fdb6d099a1324f84c16133450c8098a30a00a2e150b0e1521610982de482613154285428b29b2fa13b653652abca6ca0b94d1451da442628a2e1454ab49250a49242b4a1494292861303a852855b6ab71f8ddaadc7d524bab71f54d := by decide +kernel
theorem a29 : Q 232 0x1450da950a133138a850c8a4a8924842894b5696ac284428950c214219509a6abea0ed540eea9aa9aa9a8a2a2908a3b8a088a4924b56824a40a25028220a1b507e8261f06d06f2e0de5c1bcba4e594770cce281b5141026a14a2496ad04948940a088281434d41fa0f2c1b410378268268a2a8a0b85c8502a4a14b2c140925140825200d40844a28228a234d57d06d04d04c2e082c13451545059941458928525928924944925124a2515b6ab71f06d06e3e093dc1b8f826a28a8a0b3290589255a4924924a25125125144a2b6d8ddc7c1b41b8f824ef06d04d145028a904d0a16428a80a0514516d16e3e2da2da13b8f8a4e716e3e29a28a924a022351405292442ca5ff92930942ca2a82f2920502924a2054857f5125128a291d523aa4525aa291d := by decide +kernel
theorem a30 : Q 240 0xc0601040080018000018003608844000d068f4191c5a0d44160d1525124936d2045323a82e2098fd022d8e362a14271b15022f2a0b88273481481408290281408292041e5a40a05450175020a0414da88105020da00240000000000145803204020140004089212292345f518bd5a8d40b46a340199218c006d4403206840630810ac000290062282250012042048d379f4131b836826820b04d2490622c180c317c0447186088c924464824f2482e934820d20c2c104660834d20820a6c105d05d04104e608cc1741198a28a00a48a024904d2404089452628028a28141a3d068b4021c1a13341a28a4c81382c14902924ca13945098a133138a059451dc9606e66250d89491206e66206e48206e4cc40dc37df6db601fe1b0d868241220245809149933048809048005805243600005000242288001228a050d9a1b3607ec0ed0d82c36686cd := by decide +kernel
theorem a31 : Q 248 0x6002200180000180826088004140490019128068f4193c5a0d06a05834002032788020b50a0c0d2010390a8e4202850606900823300800a48104004140805405d1017504082a080ba92054408228a5b14262800524514542c200a8a42c2004c266274804c5142161021153329b2fa13b65365057ca6ca6ca68a09028005150a05150b0a202613313a1611458a0a89145665365f4276ca6ca0a794d94d94d9001491401514858004d2005142161020a9994d97d09db29b2827e53653653401021600480040920090022420020842a1014b55b60779796cf979797979797818ae4b67c9244d86e405541a6d58daa0f3158082082e82088d370c3f249247626d368a8918111510da28a202331028a1220211230288d17d4db56a35025d1a8d := by decide +kernel
theorem a32 : Q 256 0x40d5703b87c65830d6f014dc053703357f29b4ddb3d54d83cf2af29b5414df2234dda0aec13538233057608208266704d3e09a0ba0da0a6d3768004149800cc800904a2280090208ca2d11400332439240c8820d0872090d1dfb6db0d8b386c351358b050dcd0862cd60b20a8a3051706c59a8a286c5828b8588e1459249206e42643436696fd96cc4bc59c34000404a088000101280009094000914504104121a1d20a066a0fd06d06d056609a09a8a289309521520b0444c28b44a4904314a28a20828a2099359f4134b836820b04d04d91cb2c0da90372e8a496255c268f4a285649649486874a44a25228a28a28a2511a6eefd04cfe0da0e25c1598269ac761b0d86c861b9330d86c37099de184870c3580e18619be4b5c924ce499c34da5fa6675dbb8977566e9acb32476492625e1ac997c15416536aaaad4d58eb22304180c0712eee25e1a0995e3b23aec8ebb1d8ec75d := by decide +kernel
theorem a33 : Q 264 0x11454848b21520b048a2252ad2410c529116a28a091452209441464d67d04e0e09bbc105826826c0d560dc3e32c186ff80a6e029b819bdc14daa9b079e55e536a829be4469bb415d826ef04660aec14d8cc14d82231982082099fc137382682e836829b4d824122026132660904c45824004814982804804814000912012081b86df64d67d8bb80b86c345171911828a4e3036286d11da228a28a2b22922dabc5145889b1e328c0db2e06e492481b81b88b921a1bf4d6ebb80b86c361a4924930923b2622c9855705776790c6622e49219dcd35376cf4dfa11f05f0cd4d9a8a28c514848b048a149288908629481241496b114114866f64d67d05760845c136b826826a28a24c24590a90582444c28b44a55a48218a5145204a20a326b3e826cf04d4e082c134134003b66660900368226c70a004c28b0486457767082085614512522892869bcfa09afc15d820b04d04d := by decide +kernel
theorem a34 : Q 272 0x6400828101080104132124908a249283b379f41e5836820b04d04d4523d3aa79f5128923cba480289e3c13c3a3caa77f45540a29115117944028a0c1bdfa0502920410814082e805040140a041b5020db1ceeeab0668c1876f3b3c0602e9d7ceae74f3a38369f541e636ac6ce7ea82ef22339bdefc1041e58cc104135f829b1983cb04104139782e836f2c1b639c9ed8e88aa146288845144546d5e8a288088a2c089c5c464230516044d8e2408c464a14a88891a2fa8dfead40b46a351a4930984dabc988b26128b8ab86185164c864376788b251724868f34d4dfa9bb426e0bb9b9a9b351454514848b04492511210c525228a4458414482904504521a1d9359f41b410978271f04d04d000ed99982400da089c5c2009851609102082158514494884512469bcfa09c3c1b4105826826a28a31452122c1228524a224218a4a04905045045219bd9359f415d8212706d04d04d := by decide +kernel
theorem a35 : Q 280 0x40d98cc6436c86ed1ecc64fbf2185990c863324ce4ce4933f4d36db5d05ba6ba6815801b8cb1040dc1006c010b22046062003b102211c1892181b924b4d3557ecd1c05c361b8550a2911911510da28a21108ca2a31046232ca9248d17d476f56a05a351a8d0303eb824610394220907c701908844227bf129ede54654603e7a20d8f2c951951461a6fbe9e5cecf6da147059a69a68b5786e66090001da089f1c20a284409208561250c42150a48d3553bff3eab6aa0b54d54d24984c24364c26131570c30a2c990c86445c921a6a6fd4ddae82dd35d340c1881b368f0481834113df840122b45824322bbb384105434ab49330a02b5ab490acd379f7939ff36eec17c9bc9a9395451484ca7b78224928890850d25145120a25028a2822869a83f41b4109f827af04d04d := by decide +kernel
theorem a36 : Q 288 0x1147144a24a95d6b1445442289c516895434904a14ab0cac562484162b5682c59359f593fba0ed6417bb3593400088040084100088010a8002211640042aa204400804148004020831c028000826805020140b2cc96cf880792491370ffe0aa0b3cabc9fdd58eaa2305d741041809c1c10b3aee187e490d3f7c763b1d87e704824404c80990122024010402e20002000122400360132090d0d9aabf65b0170d8680040c000120000900900428221049a20509344d47d44d44eee8da9305a26a26800320065008fae1002d5e00025440112089c5c2020951a8fa8f4e8d56a05a351a206191042c8b006c584322c01b048240140a0581810331962c460a1b105822288a0503b147628a2c26dabfd84db6d841709b09a0761b9986400c841108b2145080ab491f5c20926620ca85243bf553cf9a6ab6aa0b54d54d := by decide +kernel
theorem a37 : Q 296 0x145510aa0a48b044920842920828904228229108ec9aafa0da0acc1b4134135147148a45428922a21158a494289096248416290588850ac32b52507ec9acfacda830abb36eecd64d0000c82504506e1000120941042b0208928108a28a248d379f41b41417820b04d04d000010506140035082832004522092812504c4dc7d06d07260853c1b41340001209411020c002412800091841222d2800824337a8a08224229033507e83682827056609a09bb4db4c81fd3640be989d219be401c92499c90d37df6db501f930b7accd36516131162c860b0502c2a544c1542920924820eb4942142a1414b553457ecb67c05c361a8a2a12a422c112492810c525028a281050441466d66f2e0a01c1b41b41bcb83797 := by decide +kernel
theorem a38 : Q 304 0x515442a82932c1124895112908525145020a25028a2822983355f41b410cf83e826826928672436486c92492d936afbd392c938e23bc1b24da3c361b643768f9998ed1e6db6865c1733366668a296d4a292484c502aa1a49428985961258a85130a2c20a14a10a10ca6432a1850bf83355f7776aa18f54d54d54d04824120914986d7e090c8240240149245000240a00451000245140a4b285764d67d15dac82cd35934516d5faf4e8e442628a4e145b57a23b44514514564526d5ecb1451513df8aca22bb57b2c546d5e1331384c26c84e114276af1591610d9a1bf6db430e0b0d9a1b34366924c2509f4324764c271a1c15dd9e128b90c66128b924459a6a6ed4dda17705f0cd4d9a0904880990132024404802009c08800044000912120004c824b60668afd96c05c361b94451c28a88428a2a210b0594288a283712246415140f848d09faad415f56a351a8d := by decide +kernel
theorem a39 : Q 312 0x24404a1200001012800090901008a282082089050de7d06d86c05c361a00048a1b000028030028001211440818048a28140a486cd0d9b03f607686c161bb43668a2e91182c176451145028a28b578a28a1124221b0886c1304103719921a1bf4576c05c361b0d048244048b0122c048809048100a05b57800014081804c0d09e1109810300914502c0ed819b03f607686dc176af360668a886d1d8644516222321125181b45114044008c2884c2085345318be8b6ca0b14d14d14d45151452122c112489511210c525145020a24108a08a326b3e836821a7050de09a09a092596001498050090092400281700001436012cda3c2288001228a0525931b26b26355dac82e1359345145db0c2a228a2dabc502b20524516d5e28a28029228005558a28428429a298c5f45b4260b14d14d14d := by decide +kernel
theorem a40 : Q 320 0x191002229112e2282000092040132e6e0008264080901202082040090d114888f114659923aec81b8cb33361a0d5659b57b3ca15d98eb22304180c04dbf136088e4921a8878ec750fe8778ec4dacb6586170d920b05205120b60a43330a111041244fa4da09a082c134134134546516044988a2a04510114118180886d1098820b68a68be8b6ca0b14d14d14d44550a314442288a8a28a21194581138bc44516044f9e8c911952491a2faad56a05a351a8d000ed999824480368221004824322141042b0a28a08a08a28a08a08a248d379f41b41b41058268268a2dabe4460a2c0f18286d1445145145b578aab16d5e2ca2c44f9f110dc0dc924924921a1bf6db602e1b0d86c0e06c9f7c370361b0dc0db30c55c30c2cb86492465c99c90d36e6fedb6ba0b74d74d := by decide +kernel
theorem a41 : Q 328 0x16e192499c76490961bbe382aab4b5412dd2aab1d2dd301e1820c061cc119c75d91d91d8ebb1d91d763b1d00024404a08e000048809402ac025568670a20201145041041120a066f3e836836820b04d04d145510a4a82932c1124898a22632c210a4a28a04144a050450453066abe836821c70514e09a09a9395450952132c1124944484286929145222c20a25028228229113e69a83f41b410df836826826924c26121b26130984c24b2cb26492465c9232ed1e6da3cc76dae82dd35d3769b686b6719b10f415930c843924924ce484b3497edb6ba6bab374d04824404880900014924500002800122400026410426225d9359f65b0170d8692492486c90d930924984984966d7e4c924933924911768f36a7edb6ba0b74d74d := by decide +kernel
theorem a42 : Q 336 0x4082832204206a105064040a44128a09086a0494131371f415d826821df0520e09a8a28e98590a91482c5a101ac95691ad24929006a28a28948925144a284d2dfa0a3fc146b826820b04d49cb2e30cce69606d48a047bc5a101aca155ecd2d5a0825200d4514514084814112469a83f4147782bb04d041609a4924dfbe22c111c06239e0223251be488c476cf2446488c9049e4904464d223b4111d38af04460aec146b823305760828af0536082e82e88e760820a33c1341741b40020260033200241288a002408222280066487208191041a10e4121a3bf6db61b1670d8680008094110000202500012128001228a0820824b5a4140cd41fa0da0da0acc1341376d32936d14116cc34a2cb2082525ad28844a45045045044912693e828c706d072ce0acc1376db10f4ccec8bfd887a1ac98622de492499c9096692fd457aeddcb3bab374d := by decide +kernel
theorem a43 : Q 344 0x480201800c8000403205164a19009420011164a11ee2442044046295246a3ea493ab51a8168d46ed3401e999d300f00f455930c01e90c8767230e22e4869a23f447688cd8582ea668000810506440840d420a0c808128821141210d409282626e3e82bb04d043de0da09a8a2a4c2c8548a41628b255a46b4924a401a8a45145144a44925144a284d2dfa0a4bc148b826820b04d24906fdf116088e03124f01119291f0446488c91192093c92088c9a44768223a411182bb0522e08cc15d834d20828c70536082e82e88c104139823305d0467b6d26d3401ec3421edb6da6c2e836db6c30d341041302649121e49a4fb1770d80b8680c8803220199183019088442248c19088b023de122333381981b04c81b458903724921a3bf51cebb86c05c361bb6d007a1d83d007a155c55ece00f48643222fe22e4869a23b6788fd119a1e705f4cd := by decide +kernel
theorem a44 : Q 352 0x120004a088048c2004848000948010450810804c28b1121142480c766abea0ed54d5566a9aa9a93965d090e281b5036a00dc50a5124a3a0825144a2525d9c2112884491a6fbe83cb06d04d056609a000208202105012240020c2a00a054182540488010125003121ea00441148a47448ea4a08245148ea91d5208c92613090d931164c262ae18614593248cb88b88b924999a6a6fd4ddae82dd35d3765149b69941125965960825145148030a04a401a9086228228228228912693e8368268293f056609a0010410408282282001061501108a0c2aa024400880849400c49780608229148e891d5128209145148ea90e600000013000000025000ec012847ba211410940111a8fa926ead46a05a351a8a4a20544924dd205451124111a051479455488a88bca2aa8892088d028104669204148140828ef40828140a04150175405d40a40a0502a2041408223 := by decide +kernel
theorem a45 : Q 360 0x36d329b45045b10d2912c8209496b422112910502822489349f414bb83683967056609a00030ca2031000c321580001044a00205200c4504084091a6f3e8368296f04d041609b96c1309a28cc13da549849cb30d259b4a2812c945c6052a89401b001a3d095f168341a9660d9704f695262509a5925104960a259240258a090ad040000d1e84ab8b47a0db1acc1a304f69526026134b24220960b25924025104128e00068f4253c5a32ce0db1acc1bb29b4ca6506892cb2c82094512902094803514504514422489349f41b414b382682b304d000812be201105a8506046601012ae15094f0ac68850604c60100800823349020800828107960140822310175020a0428202ea4815102080c80040d04590892308124112301124128e891944a119130a2c64a150a84766abedb6aa6aab354d54d := by decide +kernel
theorem a46 : Q 368 0x54944902936d2045c4139a0454ff829f7408b638d8a85098a8117104e681179053de9029204148105020a79d240a40a04185a05020a77d029020a6bd020a041c1fe388301809ce275e02ee29cf39a71c1577673541c506a82ee349ccc608208208208cce608209cbc105d05d39cec14d820da7315251240a8926da5054df829b7408b638d8a811794284c5505e4131a40a05029028105204140a05240a51405d40a05205020a6bd0208a928924934ea235a8811750533e81151e45428bc8aa8bc8aaa045d4169a40a48104668104668140822349020a65d028107968140a04119a0414c7a05028140a04924188b06030570111c6182488c91192093c92088c9a4174104e60820aec1a6904111829b0417417410417411982e82e80006c62328801d8100158c85600004803094004814814014102469bcfa0aec14c3826820b04d1525124902a2a1a505d4119a045479150a81179145505d4169a40a481408298740829020a04140a51405d4902a20502a02ea80ba81076536994ca08a25965904128a2502094803504504504422489349f41b414bf82682b304d := by decide +kernel
theorem a47 : Q 376 0x1525124902a235a408ba8233408a8c6c542a045e4515022ea0da7d205020a04148105240a04155fa052050208cd240a0502814082ea0414520544a248148d69028ea08cd028aa8146c7ca29115140a3a82d340a05020b6d028104e68104e69028105020a408292052050208cd029028104d40822a40a89248d6a205450524155ba045551e45428bc8aaa0455502292088d028140a05020a04149020f2d028140a8a02ea05028140a05028105020de3c00aaf5554e20100412a7c2042a5c15478e5554385402072101420420c131804153f8050281001490208041750408408041bc7a48140a0417400088011004136c20429dc15378042a010a8e420284084182a6700805020140823300805028140823300a0810810082734902814082e8a9289249b694149044681154be0a95d022a3c8a8514550524111a045e41527a40a48105204140823349029020ba9205440a05020a0411980040088011105a85060690080830a8418550442830348040208cc020104669204100105020140805020140805020ba920544082a4715833460c0628fdb7017546ea2f513a87c169aa8350baa0f3caa0bbcd2a0f5038208cc1041198cc104e63304104e1e0820830b05d046633 := by decide +kernel
theorem a48 : Q 384 0x5bb8800ac0d18028175029237348e41c0785472835b78545e79e58545e41118dcd23903902aa08a05e46e6901062a22ebc81cf22d8d1e40a48dcd228a2e22f22eba8aa1152ad141342ad9d0ab5f42b155149e4462f3cda7c5479145145e79155179e4c68a3c8a28bcaa28a0aa33141159e454458d8a2f31b39f8a08aaa24f22309c6c26282138d84d0613545c79179e5a616ae20004200a05d40a48caad3c2a0b4c2a150568e151410a8aa82e8cad215039028179e455465690151511555405551422a8149195a451455455455551525124936d28292088d022acfc159ba045479150a28a2f2088d205240829020a041d1a4814a280ba814082b2f4902a205028105020b4c2c9c0ac2c7c0ac0158028175029237348e4169854728358b854504722f2151c8380f0a8e506b0f0a8a08e45e42a2f2088c0418a88baf2020f91423c81491b9a45145c45e45d755838ac19a3060315fedb8088d5eeaef573ab7c1c07aa8356baa0f3caa083a304105a7977041533e5dc104139b82088c1a541ea0704104e6098c169b4c00200011105a85060690080830010aa08850606900829204100105040850606940a0502010082ea4815102080159e20044008416a1023034841aaac70a8042a1061044204606940805020f2c028105d181a4020a05028104020105005021023034a48140a041 := by decide +kernel
theorem a49 : Q 392 0xc7715833460c058df18cedb80e7bd541aedd5079e550447cd2ae756f820e8c10416daec1054dfa304104e9e08223069513a87c104139829b70533edb62fb15d89e03a586c4761fb0d86edb617d34d2bafa467488d69f4d23319aadd51e331988ce8f498fcb0e00040ac02184e020b5081181a42a08e795d38405e4204606900805028140820100820100a05028100804160fa081081181a5240a05020860b8800108028175029232b485416078545042a2aa0f2c2a2920ba32b485411c8140a052465690151511555405551422a8149195a45145545545555005600ac20c301c20c2ffec611d42248c83a46bcb4c0e7944221124641d2106107ab4c020141e8d1b1a3af2016f5479094f4791ca24f22319074a20d8d7ee8f20144905d19074d8ec763ddd8d5475d57de2b5f3f22bd1a0d7bf1b5ebaf3db62be446bc75dfaedd75fcb4d74f80fe637cf3cf223e69587defd0683d1c6f9e5a769fe7939b4f95cff273fe7911a0e95cbae3e371b8d9ce366f2d36985c38800108028175029232b48541698545042a2821514905d195a42a073c8a05029232b480a8a88aaaa02aa8a11540a48cad228a2aa2aa2aaa8a92892481156fe9e69022ea08cd022a31b145541145408bc8369f48149028140829020a48140a052050208cd240a0502814082ea04131a041 := by decide +kernel
theorem a50 : Q 400 0x6ab88011ac61a0445016a788a02e8d0860001b101411d4283461880301c20828343181125201221140a09086928a290549448580a79a5053582c8f408b638d8a85408bc82d47098aa0bc8369f48148140a04169fa04148105240a04169ba0528a02ea40a04139a88140a80ba8105a5e810420c400880111405b62280b49c68430000d802c0453585068c3180f017ae104141a18c089290091050282461a4a28a4145c516c5d1a450a2e23f1505643b19d86e8d62a2bcf150a2ad9c5d455af8bca8292aff31a46b491ade6953e8140b47da2e9935a4926e76f3b3ad5028151451fde3d36d165d028149d751626b4d0f683b3fc722080aec410167b888111405d1a00c000360202e23f15068c7f1001584105068630224a40244140a09086928a290549449258a1596e088d022a3c8a8514550524111a045e41677a40a4810520414083a3490294501750281059ce9205440a05020a041e5866f81580468e30c0220acd70599e20adb663b6c40cbf02b008d1cd180441411056db19db620acb70446301e02f1c0a05029232bdd5de068c5445d576029df462844ebe0524651ba8bc5145c454df8baeb8878078678079dc4335b2bc66ca7c43643b6c97807993f992f989f807a9cc335b23f30d90edb61bb6f31ff6cbbfdae276daea4aa5f5c49d5f6258f := by decide +kernel
theorem a51 : Q 408 0xdff55bee201004137bc204379c16ef8e556eb85402072101420420c16e7804153fa0502002920410082ea08109205028105d4526e3aadbf5128920526dba40a2daf05b4e8f2ac2d155028d8f945222a2814506098d0209cd028104e6814083c348149020a04135240a40a041bc7a052041b401aaadb10080209b3e1405b05b2e355796150081c84050810c834b0083cb00a05028104c6e002920410082ea08108110175021028102b1581a300502ea0524665fb27c6a02fbc0a05029232c7cc6011a35746106151410d8f156be1514905d19b0ed7f03515117535818ea2844eee0524652390c5145c45345d7502b05aee201582d6f1102221582d6711420ba30ac060562b03460202eb8b6c224615b25c6a00ac56be7080ad4211230ac0606a92d61031d504ab0891856034962a15aea00900416a5b6d85060589e010011c8e4202850605a60029204100104020140a050208cc020105abe820428202334902a20410831002220445016d88a02e8d00600900405d42834018158840ac20828340188228a29041220a05048034945148001040505a85060691a80830106394110a0c0d20020e8c020107469204100105040850405d4080502015017460694902a2041 := by decide +kernel
theorem a52 : Q 416 0x1e3eabc5c4020082787840878382eff1caaef70a8040e4202840841837bf40a04005240820105d49020020de3d240a05020da00100220044413bbc28303480404185420c2a82214181a4020104660100828ef49020800828100a0402a02e8041bc7a05028100804175240a88105dce2b0668c180c76fbb5e02ebb3dd8eebf75b82d35506eaf541e79541779a5d4f7bf04174f82083cb198209cc6608209c3c106f1ee979d820827305d06de5801d1eaba1c4020082d420460691caae7f0a8040e42028408c0d28100a04174005240820020a081081181a5240a050208a928924815136d2045358233408b638d8a85408bc84c5408bc8369f48148140a05020a40829205028148140823348140827340a05028105d40828a4e7755cdea251240a4e6748145cbe0b95d1e55727a2aa051b1f28a44545028a0c131a041723a050209cd205240829020a4814814083c340a40a041e1a04100083567462004209c7e1021c6e0b8bc20d571381aa0da6150830822102376098c020a3bc028204108100827300823300a050280281081008273490281408273006aae8c402008270f850385c17078d556985402072101420420c1703804131b804119805028100141020a0810a080ba9205028105d := by decide +kernel
theorem a53 : Q 424 0x109715c23e10e6dbfc1907f0603077906f833c41d30277f7ab482f975776f6754141f2a82effa5d6e0d208cc172b820b8bc1041d6faec10413c38208220be05620ae05600ac0140b04f02f237348d416985472837af854504722f21514905d083e4c63505a6011ca0dd5e0114147917900841f3481a8a88baf2063a8a11e40a48dcd228a2f22f22eba8823c81f88001080281606e055440bd5813854177b8545051542a072054450106098c0418a88aaaa1556162845502aa1556f1e28a2aa2aa2aaadb01f1583301e0c06405e01f017600efff7fbbfbc169aa837f3aa0f3cabc98dfbe630556982a83cbb4faa09cda608209dfc105d05d6ebde3c10418582e836f2c3f5e3f3c4000840140ba8149195a42a0bf1c2a2821515505d0a81c8140a055465690151511555405551422a8149195a45145545545555003efd57db8803ebc0413e9c2043e7c17cb8d556985473cbd5c202f2102106098c020b4c028140800a48100105f1e8204204020d2d240a05020ba00ac3e1c76f7f02b005600a057bb81790f6fe5ece39e5ebe391cf2f57028140bc841f37bf1ca0dd5e3916368f2020c5445e79083e6962d8d1e40bc8ddf2f4f145179179179e696007a3aaf3f10080209e6e1021e5e0bc9c72aaa1c02072101400417538050281001490208041703a0810810082dcf49028140834b := by decide +kernel
theorem a54 : Q 432 0x8ab8ec17dbc15bdfe023b8602e8ef36f3fbdf82ac53c15415624edb5614f0878a3c4fc157460aa0b6d76a826e8c10413cf820ba0badf7bc782082dbf05d06d6d89cc4dc4101897888111405d0000d8080b88f0a0d0062002b0820a0d006044948048828141200d251452041810168b80d81105010a00dc9980346ce8c06c040588785042fe42dc0ae1c078840ac208283570c624d188a2882814125e3d2514525a2a1624e28a284828378a2c05c5428a0508231a4edf4924904085123cb8410578f49249289447c0246b1176d8c47824443c041410af84fc19c413e06f00f1a87d380f77080a15a1979bdefc3c3dddeed71aa6da73380e3f4902220e0d70f9a820ad11bdf78f4936dd5aa1ff0f78778002abc0100081012a7c000429c080080201427c0408100700001e5e03b3c0a880280e17444a1bce8a2016c1a056218e690c0221cf2672821388c37c186b88215e6da208678158863c23e10e340180442fe42de504271104410af837c19c41a05efff183e7c24dede00025783e7638c89ac397d195c6e002daec4a0f1e1144010a75554e0401021427c0e557fb85402072101420420c1793804175f8050281001490208041707a0810810082ddf4902814082d97 := by decide +kernel
theorem a55 : Q 440 0x1b000085404214210010ac000240041042b355e5f3eab6aa6abeb54d0032005101008400856000104800820b066f3e83cb06d04d07d609a036000c84050a01024024821105021124837eaabb04d04d041609a09a3102082e30080018882c019007605c40004c440200d8921ac9acfb1770d80b8680045dc00008678105f00000c60415c05400a8080a020408bf80ee702a200a016d1093178f4510190008006401401622e00aa8108f0208e0000006301e3e12000202412a7c00a9701011042f1e901045dc0ec0234734601110222d624edb11120ba218f0a7843882b8e43efc07c384050a119e8e630088b782d170080502815ab31db60110c78b3c57c0d525a9ac0c75411e9c26466ffde3d24dc750ad7502b903f1000a803b028140aa8655bdf854178b85450515406401511622e0423c154780c8a88aaaa1554d1422a81550aab78f14515515515556d := by decide +kernel
theorem a56 : Q 448 0x228a33116182c18c58c33348b6962820948034109128920a089264d67d06d8e0e8c134105826a28e472388b084c5c51151471c632e88a5b445c5108846547ba21118a38cb8a32ca05c40ec514564d67d66d8ee3f6db26c20b66dc710dc67c372678c0db3197c61d9c30dbbe18ab66193386492671972434da9fae27d1ba6ba0b74d00665863001b9620190342c318408560001496b1141128041204248c7848d379f4155f836836c7056609a006400a2020108102158000502112404010091a6f3e82db06d04d041609a8a50ab0b5128920528902a23cab0b45540a363e51488a8a05155030e68140827340a063a8104669028105280a04149029028140a4082814083187000048405020c040120208300909105008224228cfaa9a0da09a082c13413406c0004ac80004c840049010240041042bf556d82683682683eb04d := by decide +kernel
theorem a57 : Q 456 0xc800000471c0004b1bf002328011a8faa36e9ccead46a05ab4003b66663001b51011c7034203108810ac00029006328214a100481081234de7d05c9e0da09a082c134018b3331800da8808df81a1018c2042b0000a40188a089400481081234de7d05c8e0da09a082c13514a155d5128920528dba40a31af0634e8f2aba8aa8146c7ca29115140a28304c6818ea05020ba8140823348149020a0411dba48148140836c740a4082810630e06000006000c00030100112000640d82211000347a0d0acf1683502c1a9349cba161cca40da91401b8b420359450ad5a0825200d6514522844504814112469a83f41563836826820b04d1459618a29140cc50a4916d04128a24a28108a05044160cd41fa0f2c1b41341058268b8e319f1452da213145c4502815430ccd25084218943124a14908505086524cfaadb1d9d1aa6aa6aa0b54d := by decide +kernel
theorem a58 : Q 464 0x45148c51415413288a4510122a248282a814150006951151468bea355a8d423f51e746a28a9251dc48a88e16250a4942a2c924932a28924a28a24a28a43e9a683682682237063be09a8a89181146ebe8a202329ac2328012222311468bea6dab51a845ea3aead4528f3ab1df5128924a3ae902a23cab0b45540a363e51488a88bca2aa04139a05028107868105d48148140828140a48148140a40a04140a045504145140a2a14508a42c82594f6e90a2a42c8282508844684fd56a35089d473d1a8dc7106030191cf80c2e30c1577673541c506ab24b56904104111820827306904104f5e082e82e820dc7c139a6c17411980060190006d4400640005abc00060200224800c802e211088001a3d06873b8b41a8160d000ee1998c2095d6000066486190214900c8524cc650329420090210242bf4d341737836826820b04d := by decide +kernel
theorem a59 : Q 472 0xeb18b37a718075a49a0240e061580c6108af6600011ac0ad2d580056c842b02b091a6f3ef2eafe6d419bc82f935272cb8c3339a581b522823ff168406b28557b34b5682094502120504491a6a0fd05d3e0aec1341058268c30834830d08630004c2e8001b00009300008091248fb92693ecb61b0170d019100100cc8019028140a48c03228b047be411999c90360372093192490d1dfb6db0d80b86c34018b3331800da8808f781a1018c2042b0000a089400481081234de7d054fe0da09a082c134003018018a8800c8000c00030100112400640170442200068f41a1d1e2d06a0583401a1018c2095d60000664863010a4806429086328225001204204857e9a682e8706d04d041609a00ccb0c60036a2003606840630810ac000290063282250012042048d379f4173f836826820b04d := by decide +kernel
theorem a60 : Q 480 0xc43220871162388b006c3219186005c4000080372662c460b040c882cb88000140ec0a2b26b3eb26db6b26c20b64d03b0dccc32006404d90000a0640c5240487c250801981064243bf5578b9a6ab6aa6aa0b54dc598c86ef4ecc659664322790c85966499c66332499c92ecfe9a6db6ba6ba0b74d18801b9331050dc03180010e220b00c401d895d60002084401b124b4d3457ecd1c3602e1a006400000c800000514080081138b8091452468bea76fab51a8168d46818487c61863284d10241e016c24e40e000113584658ff802090b8944a8a269befaf0f76bdb69a6891c176da2d5e1b998c0003b42a0241e14108810ac0002508021810842469aabbdf9f55b5535505aa6ed34d333a6c03d0564c3200e43219222e4869a23f4476ba6ba0b74d := by decide +kernel
theorem a61 : Q 488 0x1d6332430048bd4a80640158c21085610010ac202b4b100464040561234de7de797cda8337905f2680480000300060c000500014044f7e10440105345f455b38b6a268a0b16d14d000240001200001205140140111091085345f455af8b6a268a0b14d14d006000000180c00852400640180006c11088001a0d1e85ab8b41a882c1a00cc90c60036a2019034203184085600014803114112800902102469bcfa0ad1c1b4134105826e590b284e04c272a4c24c012a32cb8c96547ba944a25128941a3d0eef168341a8162d000c40006000180c008520004424c000d1e8343b9c5a0d44160d00064018a1500243e00b57800044002248011ef128001a3d0f1f068b41a8160d := by decide +kernel
theorem a62 : Q 496 0x2514261b965937893384d28525104950c2c942924ab01292fa49292b801234db1fb635cfd8edb1c93ec66d8c49f6334018080003018010a400006000d82211000341a3d0b8716835105834003018041000b6001800032060001b04422001247068f42dfc5a0d44160d00664863001b510006840630810ac000290062282250010042048d379f4191f836826820b04d000c00000806030021490019006000d82211000341a3d0b7716835105834091b800644000000012bac0122f0000001683418c7a3460d40b0680332430006d4403204230810ac0002810894004802102469bcfa0e03c1b413410582680eb199218c03ad4a80640c2b018c21085600010af00c646b02b4b5600659080ac2469bcfbcadbf9b5066f20be4d := by decide +kernel
theorem a63 : Q 504 0x180c02004b3c0030000030024fe360889400258e0d1e85eb8b41a8160d03500900000064018300002b019028a00a00d5844f7e02451485345f455e78b6a268a0b14d14d019d2bf0eb1861884c52da204a9c065d72770000ca4e40e11088b880190c809809a288ecd1dfaf776d8eedc19a3b058eed12b775cabc601d603ad24d012a7085780605695605620af6610ac0ac0012d5800570202b091a6f2f5fe7de6d419bc82f937621edb4399d807b00f00d915938ec03d45648ad984945c30c269a23f447688cd13382ea668ceb018c0561d604a7d24d00eb08570063235815a8856156056244b560001015848d3795d3f36f36a0cde417c9b297947bae16e50f0b6ab93fe0e4ee5b9b31580d562b90dbbe432492ecf2434d7abe03fa76f4cd12f82fa66a4e575a4e575a4f1956ad26a518cab1d5dbbd2dab01a0825b5603410c594b5792508525f02b491a6a0fd41aed07a3419a25705a0cd := by decide +kernel
theorem a64 : Q 512 0x24e59606e5c6291418c58c3334a4296ad04129006945021225224a0504491a6a0fd05760e8c134105826ca284c372cb3071284d28524124a86144a1492558092ad2490ad252ff002469b63f6c6bf7b1db6397bd8cdb189fec668006012600c002d8180c00d5a400036088498001a3d0685f78b41a882c1a0762b9778c1d62b9738440758199218c04b7e549a2033acafc4aebc431911d81da32bac00cb22518308a22b319a68ad7ce2bb4566aac162b3400c81801884d268801d60095b8000ac094b8171088006ad24d0019093000347a1f0e0d168351058340edd72af1806432eb947800009b21bbd38c88ec320621349a203ac222e2006590130c84511dfa3b7bf9a68eedc19a3b058ecd0ebc6dde06d580c4a1375a2062c8025be3622549a206203ac0004aeb0882e389460c2288aed34d15fa2bd18acd13b82c566a49875a293c70c1272bad049896b849a4f24f649a4d0a0b7927b0a932da4f6d234526289338068347a17be2d0689bc160d := by decide +kernel
theorem a65 : Q 520 0x1881327028b88a06300c402d8145140c5998b805b02e25b9438003205c42200a20605159b59359f5f5fa364d14382d9340030010020000000127f0200263e0d1e8c078b41a8160d030800c5998bc1600eb01365d72770001296c2220b880032209243477ebe9db72d86c05cb40180000c00180c0085200064018003608844000d068f4305c5a0d44160d00664863001b5100c81a1018c24210ac000290062282250012042048d379f41607836826820b04d0032005100c8108c3042b0000a0412004010802c19bcfa0f2c1b4134105826a01158e18232e284a261e12785d82728ba5d8501b976d2a328a2500d068f4301c5a0d40b06a08cb8e180b036135220131024f4bb0a134282de176152613db04d144501300d068f42ffc5a0d94160d := by decide +kernel
theorem a66 : Q 528 0xc3003b012285605020850af00c64c884042b0857104904121da55842b469bcccff9f79b6366f20be4d16af0dccc60001da15013370a1803194108810ac0002508021810842469aaaa1f9f55b5535505aa68006030031510019000180c0085240064018003608844000d068f43f5c5a0d44160d00664863001b5100c802b840630810ac000290062282250012042048d379f417e7836826820b04d00664863001b5100c81a1018c2042b0000a40188a089400481081234de7d05f8e0da09a082c13400301808006d4400800180000640c000253e06c1102a200005a0d1e86138b41a882c1a000002da1500200000252e02200993a4800c8140068f43efc1a2d06a0583406c60026cbae51e0003b0990a00265e920204a100401064243bf557db9a6ab6aa6aa0b54d := by decide +kernel
theorem a67 : Q 536 0x76ab998100a886c50077005596c002a22805b028ec0a0772bac0000140ec0a2c369a6c380f15fb09b082e13400d8000003205140000005002ac227c701228a429a2c05c5f45b51345058a68a689b38c061816c262a202720f08dd7c075849cd1c00022296c01089af809809a289a6c0de01fefb6da69a29f05db689abbae69e300eb01d6926809a384ab02b1057b3000096ac002b810ac0ac2469bcbf9f9f79b5066f20be4d1b01b0a00036000020d807b6c205582443b0000c09028a49a4fa49a4da49a29705b268034910100020cb0000480014584108821084094349f41b61b0d80b8680c88008066400c8145146229231005145133790421b99c1036241206e49243477edb6c3602e1b0ddaf4fb6d0e67601e64564e3b00f515922b66165928b86184d3447e88ed119a28f05d4cd := by decide +kernel
theorem a68 : Q 544 0x180006000d8220011200014000d1e882b8345a0d44160d00600018000075809395380000880c80939038000140068f4413c7a2d06a20b1681b01b0a00186c03106db6c20c09180d80006c00030240a292692693e9369268a9c16c9a006c00016e0b001367005b57844000055a48013370022000688238347a2d06a20b0689b781d881561b160a1b1600d80d80d8c056201dc333160b858210c8840166ae00005140000a2d5e051436686cdf7db6d0d9a1b0586cd81b93301b9006c000b705804d9c00d895d600020a5b0006c36200d89240fcd3457ecb61b0170d9b78ee06e6ef0370361b0dc8619a786e0ee18606e06e06e4933921a6fbedb6ba6ba0b74d026de00006c110000156900004c000d101f1e8345a0d44160d := by decide +kernel
theorem a69 : Q 552 0x1880c8145c45006219028a2805b02e200005c42200a0514566d64d67d887b6d934360b66d019104220c60b009af80c809b20002590b8444171804124868efd883b6e5b0d80b968020c062a202010810215800050209400401081286f3e82bb86c3602e1a00c59218c006d4404e1c0d080c61021580005200c45044a0024084091a6f3e82cf706d04d041609a000c81800259c38440000006000d8408800d068f4623c5a0d44160d026fe00000c06004002ad20001b0440028001a0d105f1e8b41a882c1a04dfc01d8180c0015114000603000595b800003002b004292000005c40000068f41a3d168345058344dbc0ec401b14770cabc06c403b1080d8c1900b62a2280041051d86ef4e308190c88284c0000a07605161f4d361f4576c26c20b84d := by decide +kernel
theorem a70 : Q 560 0x902000000000041181811116416d14d17d174689a282c534534010000001b0000000c814502044f9e02451491a2fa9a3ead46a05a351a00d890c06c62036a201902155ccc61085ab0000a49988a089440481081234d41fa0b45c1b41341058268c0693a71b0440c061b695f8030246c111b60006404c04d14493193e92db26d24dc4163bb44d9c018412bac000290f84041124128401040824857ec45db609a0da09a082c1b409cf812ce5c22000001800361004c0138f068f4623c5a0d44162d184c200004900160000900042104946d92693ecb61b0172d180800db0000582096000890004082489f496d836826826820b06d := by decide +kernel
theorem a71 : Q 568 0x199218c006d4403206840630810ac000290062282250010042048d379f419eb836826820b04d0000d8d88d54406204030ac06321580001200c44a20240a40188a081081234de7d06d05a7e09a082c1340199218c006e5880640d0b0c61021580005210c45044a002448493cf091a6f3e82d3706d04d056609a00d886301944600061860b0000104504504104480002102449a4fa0cf1c1b413410582680211800da8880c81a161810296780005210c211280080201234df7d05b60da09a082c134010ab0b1008020790a010104ab0b04898f812c7080a1021060191f700a05028184b00833bf00149488100a08108100a4810502810676e006c0000000642400002006211f5c049242fa2c49c5345b51345058a68a680c80190280000000000036112409119059d78a68be8b6a268a0b14d14d := by decide +kernel
theorem a72 : Q 576 0x188027be040d8800c400c8191000000c4049cb7c0000318b41a3d1a306a20b068030140000828a006400ab0000a1088920031005a0d1e8d18341a882c1a31036243105c600cc00b60017100013102882c01902064492d67d67470d86c05c340003624214406206200ac21580001200c250012052042042048d379f41b41d1826820b04d9404f0bb4a854b24a24964304a1485680012c9248200d1e834355c5a0db182c1a8a28e848732908b24504596496282094524cd48035145045128104141124c9acfa09a0da09a082c1352693961994c659140cc50a512987a0825145125021140a089234df7d05a9e0da09a082c1340199218c006d4403206866630810ac2005614843114112800902102469bc98c16a3836826820b04d := by decide +kernel
theorem a73 : Q 584 0x1db2431800da8809cf81a1018c2042b0000a40188a089400481081234de7d0626e0da09a082c134018b2431800da8809cb81a1018c2042b0000a40188a089400481081234de7d0625e0da09a082c13401d802e2110000268000000000dc9001820009f38347a0d16835105834013e755d1008020a71e02a5c154782551182402072101420420c131804111805028100834800a481040209a8204204020de3d240a05020da4920c0603275edb84c57c4713f04924464824f2482e93488cc60820820820d2230410536082e82e88e76082088c1741b446008308315100c81081026400028104a00208104943477e82db96c3602e1a3102082e300019105806200ec0b8800098880412496b26b3ec6dc3602e1a00c8800000002514000002d068f41a3460d44160d := by decide +kernel
theorem a74 : Q 592 0x603148a004000ec000081b088140490019001a3d116f168341a8160d00120000064000000320514080081138b8091452468bea663ab51a8168d46818418418c1601337019013640004b1ef08882e200819104921a3bf553edb96c3602e5a0018018a15002002d5e00000b884400224800c814000d1e85578345a0d40b068136f000005c42200004213400013000f4455c1a0d1683510583416cb73771816c002e2000163244e32844294280912404010558499f598a7b369a6b26c6c16c9bb6d887a1cce9a1866334864921f7e484bf4976a2cd259b0b059a681d86e6630019013640002664cc65032062920204a100481064243bf555539a6ab6aa6aa0b54d := by decide +kernel
theorem a75 : Q 600 0x180032200180102400000068b47a0d1a306a20b06801b006c421501881881a00c25080218045585ab0000a1084210842469aada83f55d1aa6aa0b54d0001800000301804009ff803000058208000d13f71e86c78b41a882c1a0562b0332431809efa4501a818560318042b865de0015884082215c0188a082089000040561234de7de67dfcda8337905f268019180c544033ace9c0846102158ae5ce0002b0a0502500120084091a6f3e82d7706d04d041609a00cc90c6003682680640d080c610842b0000a40188a089400481081234de7d05ade0da09a082c13400c8c062a2019021184210ac0002814094004802102469bcfa0b59c1b41341058268137f000006030020031098a00005c4220014003d0688bb8345a0d44160d := by decide +kernel
theorem a76 : Q 608 0x9a75cab572bad16e57584c372bad040959278a4c278e3284c04c1213d8d3296d27bb9624c175e45d2789098b1a4ff6eb94b72bac20e5e412c88e5d8d32c95d6eba1b841cb0131d974a420e5976955955c71b77e38db3dd65b2d9cf167164478daf139e25bc5078b223c693998cb7bbc8b96ce673c59e71699ccb6eba17a0cfefcb223c6965371b2dda7ce71ba9c6e81e04205b3c011b12845918a3c82420c041800505068aa394188c00aaa1115104023941808f21141f27f700a2a82658dca8821d609d65565551563a150467b494b926ce4926d8e7b6d74d3674e608208ce9921fbe49284f241525125124a28a288596362a165154155505552501492062062ed25128a28a28948a4a0fa91d1525125128a24a288596362a1652d8aaca2a82aa9280a40a0520503125208d45128a29136a28a29148ed05e192d9f2476461c01c80aaad03d507955a6ad2aab0104105d0466083187923aedb9e3b1d91d763b1d8e80000202105012240032001428094082400148810080a05045044941048a28a47549407 := by decide +kernel
theorem a77 : Q 616 0xa902a251240a49022ea08cd022aa9109f22a14515022ea08cd440a063a8140827349020a4810477e92052050208cd0290209a810454944944928a28a21658d8a85945408aaa82aa9280a48140a0503125128a28a28a29136a29148ea8a47454a15616a251240a4902a0b8aa731554884f9150a28a8115540c39a05031d49020a49020a48148140a05204140a041e18a902a251240a50a892045552213e45428bc8aa8a2a88140c7544083c349020a050290292041a5028148104468140a045c71451c42628b88a05048b91442788a28a05048b9188e2ad2c26eb155160b8864554131d172ad315262e24508a3ae2284c3288251c20628bb0ac8b417c719297249230c155d6735662738dab1580c74139820823339c87388079244dc83339c8eac6440c8a439c8a439c82411cd00628aa62a282c90499258a4821164948825224221141129145310f00e0cf00e3b887186ee01c7700f69807b461e61e3b3d36b5e989d2492490fff24 := by decide +kernel
theorem a78 : Q 624 0x52bc441529c204527c00830106154110811c800100a481081008041a4b8050408408041bc7a05028148140a04111d23c560c0603290edb80bb47fa3b82aa0e8dea83cf2a82ef348208208233041741398208282f041741768cf3b04660827305d0466331459215148a4914294893cd24929006944a44929125128a251435d7e8345f991786c05c35144d69152d0c535a291d45456baa49246b4929080d2d61492ad4d52543491ad2a2ba58a2d9a5bf4b7437ddda5b0596cd34d1a81b5018413a1a3ae0880351b5092d4203508208205c74a869d6112b1b71371f71b67eacdc41669a28af309cb4342a8454f314262aa1a5a86034924b6a034a1c9250e494293cde744745b4b569d66bafdddd13dd7917759aeb059a6a289ad22a5a18a6b4523a8a8ad4d6cb4a8692496840696b0a4956b6a92a1bce88e92a1fa58a2d9a5bf4b742fddda5b0596cd34d4422504422124120920a1083ac2485a0d1e8b6783402d1a0d := by decide +kernel
theorem a79 : Q 632 0x45152582e99404c492ad2cb04124a281411290d0ea0424a63a514511a6c6fd06d06d8e0d2fc1598268a9249240a88d69022ea8546362a15022f228a8117549020a05205029205020d2fd029028104668148140a04119a05020ba8105147008e092585c16082c0618044500d1e8345a0d148f14160d011180a05170ab2290b0580371202c48504a141a3d1683452bc1a8160d0004400000800884200c808a0dc042c145491a8faad46aa43a05a351a0618002a385000240a0000015164010132d2dc0000a28b02acd81faabb5566d29db6ab05aaed4511da4524c5c8e4882514ab4b2c10492c85610252c2b01ac1015a46b50a15a34d41fa83b5066a0e8df1b05a0cd00001b1944052dc0030c8560000411280081410210280d379f41b41a4b826820b04d := by decide +kernel
theorem a80 : Q 640 0x1b65b6d96d961964b2c104b2cb2c11af04355082561aaa18256489349f49b49a73926eec58e69bb66f6d8d789dad7b10f6b89db6ba80c0648af5a1934dfd8aacd34e7e9ceda6bde7ce62bf34d45151452122c1124944484314a40a051208452531c4521a1d9359f41b4115b8368268268048800806240048140a0123002a2032208490e081b00912412486b3eb36cb63c59c361bb10f6da1c4ed6bcce0193b6d752456cc24d33f43092cd25fa73b497e9cd6669a01200080a0123080121010901200411010804c34cf11211423b355f5076ab6c75566a9aa9a493098486c90d930984c24c34cf2649231f24ce490d37df6db5d59ba6ba68000082830a001a8414190022910494121a1d409282626e3e836826822af06d04d := by decide +kernel
theorem a81 : Q 648 0x145798a00a28a28028a85840a8a42c21164009a428acc1412a414542c2a5365f4276ca6cb4ff941729b29a5b874dfcead5855a596e9ff0aa232ddf1d5e55a5f2ad2f957955de6956371be55e5577919aaad2d5a9aaa88d576973b5536aaafba5aa2355d048240000149c001b024120994f7048a5b048263a31348009028149818246005140048c280c8048c0514d6482455461841a4184180026174000d80004800020244929ee49a4fb2d86c05c340244009100c480090884402460484650036cc65c410901c04c0d810368b124124868efd15db0d80b86c3769a00f4c4e9a00f4c4e92491871172434d11fa23b5d35dc97ba6ed96db65b6586512cb2cb04128a2cb046bc12d806b42188a104a8355812b2449a4fa4da4d3bc937762cf34d186186db644d630246030c364700060001b01801282422893692693e936926e20b34d := by decide +kernel
theorem a82 : Q 656 0x1030000ab20502b20904bcc40c081800526062aa09000145160045e41200b6af02a0ed5e85710554132ca2c0eb06c0c55455606231558e8aac0c4609000a05048048800140a3b00760015101900914081804c0d09e05140a3bb4766c0ed1d9a2e7058ecd1d9a002400000c8000000640a2c019009020800111091491a2faaa1ead46a05a351bb4d34cce9b00f415930cd2190c91172434d11fa23b5d35d05ba6924931160c06543e02e9350724462324911920f3caa0ba4d223041a4104119820d34820829b04174174473b04104e60ba0ba08cc00d8000a100c82440024024042210484042195086cd57de6d5566a9aa9aa9a040000a894238310a2a8240202a02a050554551c800222a2a8e51547202a8aa11555a985515412a88e556545555361504ab2ab2aa1555d45181b166166a2c151460a2e645159145798b0514514515198364392681b91990990c6eb361b61b34df0170d := by decide +kernel
theorem a83 : Q 664 0x9000240a4814000924960527121804b200145030048a13470005140ac98d931b36e26b20bc4d64d0061805100c81a1018c021580001045200c450448010042048d379f41a93836826820b04d186186d860c8c06036176000d80006c0000504814526a3e49a4fa4da49b882cd340010099011206000000010122f0064422484622ad14d5eab51a8168d468000013202640c0000000000502920582aa8b8a6af55a8d40b46a340240240405c0001428015804809010804a0156012ab4338482819bcdbcdbc9b1b05f26f268048002028048c2004848424048010440420130dafc44845092431d9aafa83b5535559aa6aa68048000a05006100242006240480022000261b5f8482c1424063b355f6076aa6aa0b54d54d := by decide +kernel
theorem a84 : Q 672 0xa2a492572505240a2cc85471145271028545d52496281080281494503282a81093cf11154bd1af1318550200004006048c0024208024601200b62088284082242290d57d81db0d80b86c34925924924925ba4966e7e4924301924924b27124963b259749a49271c59923b223269c491dda3c965d25d64b9ec88cb63364963ba98048240028009003205048a0120014501901914236af000a2882b373f67d66d1d9ac82c766b26924831160c06330111c61822324911920e3caa0ba4d20834830b04119820d34820829b04174174104111823305d0466a28a0aa0985120a20170184180160152f068f45a0d1ea058346180c305900061841965941812300b0400480c048dc2048489349b49f49b49371059a6824911880120002938003600824124d47c122d45c12098e8c4d200240a4e200246269005140048c284c3201230145359209179 := by decide +kernel
theorem a85 : Q 680 0x6d34cabc4ed74c0392492492434d11db3c47688cdd1382d366924a2c92491193bb26064f22326b0e488c476cf2712792791193488ed269a49c77744fe506bb269a71ddd57f94d924d34a0cbdfc88c9b4ff223c6d1457984e461314d6f3abf84c5c1314275779184f0b9e603098a131427a4782723ab3c8c53584e4de13c1379c36b09c21384265b09c2130984cb6130984cbceeb35d7edb6bacd759aeb1879a6a26b44d62c8eebe29ae1b5a22eaca22c28a26b44d62c8c535bceafe88a88a5b445ab7c8c5c88baa22a32346468ea2c99c5aab8a28a5df2d9a5b34b7edb696f0be5b1839a6a9504de72d5de5c82756f52cb2acb25438950d28a2c9430e0dd2852514522892869bbbb41b41a9f826822ff04d91cb75f91cb75f52c8eacf2a95272a35d0f06e943434b25aa496a1dad2d754a14b50d254379d11d292faaa7a48bae69bbbf77755fdddbbbce7eec5ee69a28a1b52a16aae8509bcc50996c5ca249244ac9553d2a1fa525744aca14a14ca26145a85286150a861019a6abedb6aa6aa2ef54d54d2dc3b375ead52de17d52de0e1419a5baa3ab53fddab4b2daa5b54965ba55dde73f765b05ab24f4192f774ab4d2aab5355569d2aaa0b569a55a5ab537 := by decide +kernel
theorem a86 : Q 688 0x135a724b648ec9249c7167595fb2492c76ebc6f4fae2496de6c96d9663b6d659a32705dbbcd659a001b6d91000836106c03d36106048db60002ded800004c1211449349349b49b4937105e0cd186d3644d630830c069b2201236c0005bdb60c8d4123101304845126d24d26d26d24dc417833700f6c4335e27661ed8d789acbedb5d4994fca1d9799284fd897dc97692cdb6d259a31f059a6edb69b62184cd7b09b6db6da04f0276d848c24cb7b60281404eade09c13099269269369369268c5c1783346c031841b4184180036c8ec06d80024ffb6000128242289359f24d26d26d24dc41669a0900124d65c024503120122a203af0727710624060122a2016c4189ac78b2a23b020828a20b19359b59b5566b20b559ac9a30c20db4018c89ac6000db2206276c0005bdb0000941211449349349b49b49371058acd := by decide +kernel
theorem a87 : Q 696 0x6c43186d9b088036d911d8c09186db2201236035025be2460908a2498c9b49349b49371059a680c8019082232248c20410448cc80c049096ba246ad9b77a50a84644c28b1942942a11d9aafb6daa9aa82d5355375d737aeaf335c3ae3aeb6bd6121eb6b87587586866bd40788ae1861af3c30c260734d39fa73b69669cc65e69a0000018000000000014900514555df14d5eab51a8168d4680c8000a05185246102089089180490967a24649130dafc22464a150a84766abedb6aa6aa0b54d54d186180b80030db0c19180d85cc8c46c0000504814524c64d73c9349b49371059a682412090482412abbe0900900014924018969824200024601200123241900918246b24d04aaeb924d73c924924b6730192c924dac864d67c9c498192c88c9a49271c59963b223269c5d68342bbad911935c764bfe5b36b7ec92eb6f5af := by decide +kernel
theorem a88 : Q 704 0x924180c06330125c618249273241c6941aac92c9a41041044608209cc1a41041437820ba0ba082088c460ba08cc06400c8411191246102082246640490987a246ad9b77a50a84644c28b1942942a11d9aafb6daa9aa82d5355340240048241209949c001b02402494400091812091002884c0048c8e209083048259118c4d28c95d610620263a3135f712cbfb24128aa4924c0447019038088c9af79223a4924464824f2482e934d20d348208345f0415d834d20829770536082e82ed2082088c11982e8368a2bcc2723098a6b098b826284e4613c2e7980c26f31426284c509c91c098a6b918a6b09cc1c27826f384309c09c2132d84e04c26132d84c2613307bacd75fb6daeb35d66bac67e69a28a1b52a14768509bcc50996c5c9285249225649569515d297fa8a285285226145a89430a8a1840669aafb6daa9aa8cdd535534b70ecdd7ab561b77aa5bc1c28334b77c75776ad2cb6aba5b54b6aba5ba552d9cf765b05ab2f74192f774ab4d2aab5355511aaed2aaa0b569a55a5aaeed9bd887b1af135a7db00f5c1bea48ae5cfb00f5d4915eb43250cfb1559a688ed11da2334e60b34d := by decide +kernel
theorem a89 : Q 712 0x1209080a000120201004806402505000104cfacda09a09a082c1341340004048081c00130249049359f080818008c02404c7c023134880158a044160f00c74625a680418048c12359209408048240028031200249acb8140a3b009000a880cb331710122846d5e0014502b36b3eb368acd64163b359340186102c80030c045b563c0019020d006a28a0820890004210558489349f49b49b4937105b268004030080188000006000004c05000b078347a3d1683502c1a0984b100000149c001b026581c1228209101209823189a41248240a00048c00a88009185015009180a2aa482455461841a41841800261740061b000090000404892581c9349f65b0d80b86a28a8a0ba6504492ad2cb04124a28104a401a810894514469a83f41b41341aff820b04d := by decide +kernel
theorem a90 : Q 720 0x124c92474470925860324926b7e4e24c0c984c04106030119c9110f24924b0f8a2a49280a5212a132442a35b788516062922c0c5505e5249028148151029292c4ea2910fe945145128a4b0fa91db0bc32491d909700724cc1555ad7aa0f2a88d5a5511ab0104104460cefe033b7923aedb9e3b1d750ef23b1d91d00900904935a7080b80002c501359d380480901350094160024133eb36b36e26b20bc4d64d0488202231040446220441a00c00004058c8d18fe002420008343180900244040209086108a292d000c20ca20200041960000940008a28208208108128693e836c361b0170d00910004c031200640a05029230028b04e1e411999c103624824924921a3bf6db61b0170d868c461006e6326634803600c20b00849005c4000490084080362486b26b3ecb61b0170d := by decide +kernel
theorem a91 : Q 728 0xcc90c60036a2019030c2042b0000208a40188a0890020084091a6f3e8363706d04d041609a01209048000a492001890012050480098e8c0904824122e209103048c4d200a28009185019009180a29ac9048a831454925014a12a42606e2151aefc428b03145818a4a8298d249205440a88149488974a28a289451452291d5148e84188011041148ea834018000124988d0600575c208919120049411088290d114888f0a2894049209000a4e20024624004814000918404824122c0486412312d3005140048c280c8048c0514d648245b0b824404c85882925b11882c048263a31203049200029380640d8004935cf0282440c0246240600a28009185019009180a29ac9048b0824120120002938003604824124d8bc122e20910304800902824004c740145001230a03201230145359209179db0ce00f401e808ce63353a9d4ed4e0713b3ba904660d20ba0ceff604119820838111e041 := by decide +kernel
theorem a92 : Q 736 0x608580420018248084009d6000142108421084a5aa9a2bf61b0d80b8680002420280004808040120201105000904cfaada09a09a0e99c134135269397424399481b522822d080d65142b568209480351450451450450450282248d3507e8365706d04d041609b8e21bb2786e4cf181b67187670c36ef862ad9864ce49249338cb921a6d4fdb23e8dd35d05ba68c349b48308300349a0000d840048042006c4048925a49a498e5b0d80b8680332431a801b5100c81a1018c2042b0000a40188a089440481081234de7d06c7e0da09a082c137621edb4389dad799d49db6ba922b66126d7fa18496692fd39da4b34e6b334d24984cc4361b64984cc61259b5f932493cf926724968f36d1fedb6bab374d74d := by decide +kernel
theorem a93 : Q 744 0xc8000a050292300190820891804909ffa8224a1089112854508ecd57db6d54d5416a9aa9a4938272492492d9cc964964464b0c9249a592ad2c954955d269249c71567eec88c9a55555a9aaa88c97555557dd2d525aae80332431800da88067503420318042b000840822900622822400802102469bcfa0d9dc1b41341058268a2a8a0ba6428892852cb04124a28104a401a810894514469aafa0da09a0d9bc105826e30831580e20366330b84305554e6a838d24b5555496d35690410411182082730690410514e082e82e820dc7c11188c17411980332431800da880034203184085600014803114104112800802102469bcfa0d99c1b41341058268c00d80b800300361701880360191b0000141205149319269382726d24d841709a8a2a282e99404c492ad2cb04124a28104a401a810894514469a83f41b41341b2f820b04d := by decide +kernel
theorem a94 : R 752 1 0x49200029200048c00240b80009181209048245c5b741219048c4b4c0145001230a130c8048c05176048b67f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (A (s a24) (s a25))) (A (s a26) (A (s a27) (s a28)))) (A (A (s a29) (A (s a30) (s a31))) (A (s a32) (A (s a33) (s a34))))) (A (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40)))) (A (A (s a41) (A (s a42) (s a43))) (A (s a44) (A (s a45) (s a46))))))) (A (A (A (A (A (s a47) (A (s a48) (s a49))) (A (s a50) (A (s a51) (s a52)))) (A (A (s a53) (A (s a54) (s a55))) (A (s a56) (A (s a57) (s a58))))) (A (A (A (s a59) (A (s a60) (s a61))) (A (s a62) (A (s a63) (s a64)))) (A (A (s a65) (A (s a66) (s a67))) (A (s a68) (A (s a69) (s a70)))))) (A (A (A (A (s a71) (A (s a72) (s a73))) (A (s a74) (A (s a75) (s a76)))) (A (A (s a77) (A (s a78) (s a79))) (A (s a80) (A (s a81) (s a82))))) (A (A (A (s a83) (A (s a84) (s a85))) (A (s a86) (A (s a87) (s a88)))) (A (A (s a89) (A (s a90) (s a91))) (A (s a92) (A (s a93) (s a94))))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk B p11u2d2 p11u2d3 753 10
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem a0 : Q 0 0x18e38d2c139e20a8c12d9ec185b20b388f046789ef13de38e7dcf7896cf78f8ef1f8b27bc6f3ea329e27b2d9ee562275194f13d96d465b3de3e33d82d951b27b71eafcb67b51e23d460e751a0f11f8d6d9c5a8c16a302796eb621f69885cd19883eb633ad8ceb62071987fc3ef79fbefde7cc75bbcf87bc3cf79fadde7c3bf79fadf6eb77dfad873cd0eb9b5b00bd6eb75b0e7d6c38e7b0dfd6eb619f06fd6cf609f03be0d504104a71d04a70160c04a736609b1d51c4c577ff8e315daf06e389c4d577ff899ed56cb89cac129ab8ef5186dd50582a304a6a30d794c34e09aa30cf825329e6fc12994d66094ca6094ca78e704a653be7825304a6094ca788704a65359825304a6094ca77bf04a653ed865c31e1870bf94c2ee16f05859dd29857c2ae6ba14f0a384feffeb37182c26e12fc0f849dc781f35c78c708f845c21e0b29841ca60ff07b83bcd073837ca60972982ca793729acca6694c00e53c7394c1ae0cf4de2c18e537417ee94f10f86f05f0ddc5e2effe0b77182bdc653c43b8efbf81f7194dc65305394f10f8b05e2df1609f29825ca653c4394ee6532994fb653b994ee773047aa0820c06171d04a70160c04d8ea8e2713043c89e0be1ed46b3bc782e2713899b133182aa8e56ae3bd4607f54160a8c1354607704a653037825304a6094c12982094c1298253299a094ca788704a6094ca7887033aa0820c04a70160c04d8e82539b351c4e2605f8a359de3c171389c4cd8998e277ff899ec1554605754160a8c1354604f04a6a3023825304a6094c104a6094c1298253046653ed825304a65305825319f6c07efbad80dc66e8cfb6c3199aee01c05eed6f01f9ef013b0eb780fcf7e6ff01e6300fe03ca6fbadd6eb66d6c02e530078cc6633edf6cd19f6ca60071994ee77329dcca7887 := by decide +kernel
theorem a1 : Q 8 0x655a9b2c8ad515b8d9058ed51d9aa9cc777ff64e6cb22b71b22b45de7d66cb8e26cb27b71defc5783c1b8d9c58eef1e3b71b27b1d94d93d8ad162b45aaf03e2b55b2d93daaeffec94c7781f8982d93db8c171334572b55dffc5653c766a9cf1c7155d6a96cf7882d955931aad3c4f789edd67b29dcf13d96cf72b59c4ca789ef1c5d67bc4b67bc4f67b05de3f164f6e3bdf96cb65b3de3e36626c9ef1bcf96cf6eb95c4dc6eb15caf1bcfb2e38982e26632de03cb65b2d82a305472b0616a329830b418283c4782332d96f3ef2b2da8e565b3da8e565b3de43cb7839596f01ea35196cf623befa0d468395a6cd2dd6d472b51e23d46535194e577351847d4683c4796eb68371a8c0fe8329a8c63e5bad9ec62ea335475b1879ccf70bc47c2e57738582c60e2ffc839ccf67b17b8bbcf72b599ec162e73db8cf72bc47b8c46ee31179ec39f2bb9e23ee62df5986dc22f88fc839edc788716b82cf61cf05815e578e389ec17550616a82a9ec185aa0ab4b046789ee13de38bacf7896cf78f8ef1f8b27bc6f3ea94f13daa5351e3bd53db8cd55465b3d88efbeca8d53de35b3d871d53dab4b5421eaab4b55f6ae2d505aa6ab5b6590410602e380b0602539b304d87365989b8e20dc6ce2e26c825364f63b71b27b05541b8d9c5a8ca653e5c6c9ec129825304a60825304a6094c129825304a6094ca788704a653b9825304a6094ca77304a653ed8b3f9163d2c57f7304e6a30456ea305462af04162a714f82a334114be15c51e28713fc4cf6a313bc4c4de26789a8d6785705de3e2778f36266351897ca625751cad4624f95891d460bc7782d46694cd5188fcf601751a8f1dea311ba8c16a32994d466a8c37ea305a8d66a3083a8d466a8ef9ea3053a8c16a3354600f659041e9830171ce98301e9c3982539b365915b8d915b8d9c5e15d91db8d93d825364f60a0d06e34d88bd5a9f2a364f6e3d5f82e307a6083bc107a609ec12982530716e082d53dd4c1609a0cac1298253 := by decide +kernel
theorem a2 : Q 16 0xc71c71c4a7891de26096cf7882d905934119e27b3dc4cf67b1f7e25b3de3e3898d5f164f78de7cb6a32d9ef1f1b2a313bb27bc6b65b29a8e565b3dcad678f8cf7b4764a6a3237b27b29dcf1ad9ec8ce5b3da8f11ea30a3a8d07e3c6b6ce2d460b519a5bade3b354e78e38ab1354b67b5416caac9aab4e267b29917f13d96cf72b22be3e33de71e2653c4f6c9eca773c6f3e7b31e27b3de7dcf7896cf78f8ef1f8b27bc6f3e5b8996cf78f8d989b27bc6f3e5b3dc4d671309fc4e27e3c6f3ece2e260b899a5bc07bad585eaf7713c17ab4b89e0bdd7b389e0bdd60b15aa2b3557dc4cf79f7759ecf71301bae5713758ad16ebc93c4e56eb95c4ca79f7227e7dc5eeeb05c4c4de2b373ee1ef8980e5787f8980f05eb315dffe2782f15a2efff7bf8980cf77cf8980ca77389e0bf05e44715dffe265315a2efff7bf89e7bca7db15dffe260b899b13cf790fce64373d90bf05e42795907c82e0b207901c7fe69cc7ee7b1f79ee56b33d82c69e7b719a7b31cac7cf2b1779ec16e3133b8cd3d879e5787fc178f7effe127c17dffef7e7b1ebb8c16e08705817cd95809cb6a96c18982a39596d66a32996c79e2b0456682332d96e272b2d96cf72bbefc4cb62b95de7cd2de03d46a351cacb67b51cacb67b41a8c572b2dd6d46035180d46535194c577ff518aefee5bad8adc6a3598aca6a31e396f01e7b31a8cd51d6f11dfe2ee389cf1c5d65b2d9ef105b38b26e2d3c4f789edd67bc178edf13dde3c75f89ed93db8cdc71759ef12d9ee577dfbc7e2c9ef1bcf9ecc65b2d96cf78f8d9c2bb27bc6f3e5b3dbae578371baf072bc6f3ecb8ef1e0bbc79a5bc078e9d51cfde3c72f13562638f1c382c6fea8ddc6deaecc6ce6aa35f898d5ef1f131a7de3e26b3bc782ef1e7bbffc4cdbc798e2790fc878b9ef1e0b89de3e2653bc78d1f0ae6de3c3bf13bcfc4d671309bc4e277ff19f849e265389e2e277cf8982be260b8994d6788789e0bc160b899b1300fc4cdbff9b1319b94fb78ecd539e38e2abad52d9ef105b2ab26aad3c4f789edd67b298cbf13d96cf72b193e27b3de71d93d94ee78de7cf663c71759ef12d9ef13dde3cf77ff64f78de7cb65b2d9ef1f1b31364f78de7cb67b75cae2612f75c4c978de7d971c4c171334b780f := by decide +kernel
theorem a3 : Q 24 0x18e38c2cf60c04f73660e41e030b833c7104a789ef567b85b3de3e3bc7e2c9ef1bcf82a96cf6ad2c151827bc6b6094d595820329dcd5a59ef68e094d5c77827b29dcd57d9ef2ee080c101821870414582030716082c1341ade32b87304a71d06172b253c01bb91f04a70e60c2ca77380339883f1c71859ec180925e6cd980c2e11ff1577642f54185e20b1cbaac9aabec104185830b8582c10456e0c2fa6682330690616085fc1044608cc1063820b04d0406e49f399ec92f0b85f4f67d3c6bbb8073d9ef05e41f3d94ee67bbefdcc1638f3db8cf653a594ee67b05dcc16e3157b8cf620729dcca773b9acca61772994ca653c4394c16ee01f23e5329f6f195c7413dc7614e3b0a71d90be99b8e324936623b9cc642f1c679ef26f8aaeb20baa5b59e20b1c3e2c9b898e020c2c185c0642c119c85c85c0b7c90b833986f80b86c61b2c923c1c83b20c07a730df1d8583d39b365915903e0ad66c82c6fec8ec6dec9ec766b263055418c1d5a9822a714f82536711fd3b983d3643fe0f4c1b58216704129825307a60a2c105f820b04a7c3c438253e9dcc134101783d329dcc18594fb789ee1ce1ee1ce3a53b9c763a53b9c99bb91f8e94ee7266ee01f1864926cf1c57c7617367319e0aaa901d506fcf882d555525aa6380822ff04170186821f78ec763b23b1d8ec763b1d6590410603d369e35e74c1936633c1bb2c8ac7ff056b3641636764766b2631ddffd93d82aa0f20ead4c15183d36711e094d93d83d307a60855c107a60c2c12982530786082e42fa60b04d0616094c129b4cd6198c666b0c41eef6d878077700fdb74d61e01c90f6b1991fd86c37700f8cfc9becf19e3369bec7eed319b4c6bed3746633199cc52eebae853dd75d := by decide +kernel
theorem a4 : Q 32 0xc7f0c90c6f0072476480aaad2ad2a98bd50506aaa0d20f0e0208301923b23ae9a6fbedb694cb3e5334a60b299a4321df9c06e90dd313987e674d34cee97dd22321bb4985cc1ee981dd75dbf7baeba69b7bff6db6f7e681bc1669a5ff86485f788b8ec9240555446a88c18daaaaa5ef5411183c304180c05d8ebb21a6fbedb694c9be530594cd299a5e7864924923a1b05554bbeaaaaaaace602083c380c063b23b24b6df7db6d29e09ca64cf299a53c13975d504106025cf8e825380c04a70b8ea389c4cb7f2265b7997f51de3e271304a778f3182aa8cb5eae3bd46a82a304a6a32d3825329967c129820825304129825329df3c12994c12994cd04a653c43965cb1e5872bf94dd2995dcade56774a7732af955ca9e54729f94df2fe52f293947ca2e53bdf943cc653c77941c9fe5327b94ee64ef27394ca65326f94ca77bf29f6c9af7cf29f6c99e53299a4c729f6fb7892bf678e2eb2d96c93f882d9c59371243e38bac87f896efcf882c74f8b24bc4c7894f1c17baf05e5b9596efce53b9e20b9582d91b7e397f64977ff37125f9ef26e5b2d96c61f882d9167b26e221f2ddf9dd77e7c1865dd78325e37e76419e08f05819cd2d80ff13de27354e653b9c2eaa739592de101bb91f54a709cd53994ee7080ce663c495fb3c7154b65b39e20b6491f0b26e36bc7154e70b21be2a9cf1a4e60b5473f8aa4ba99b8d2a96cb673c446cf2c9cf169ab4ab4b5431eaaa2355a6aa6d505aa6aafb := by decide +kernel
theorem a5 : Q 40 0x550552a97068995552a94d4ea11411655459491799451795650984c9179098b28b2c14194954462932cb2aa2caaaa5ef164aaab2c95534d89fb98fb6266c4ca3f1305c4cd899a286d41522a542e585550a91051565563a2aa2aa0d2c5cad22aa09a7c55514427c8a2f2ad22e145179545145c2aa28a2a32e54868e16595544555534d89fb78ff6276c4cd89945e260b899a2a49259451440a490b638d8a13c2e408aaa14262a48107a6902902b034aca289205205451028104d3731fea8ed519aa32d7a8ed5182d466eda699d803061336d4ed4ea41c4ed81069041327e773a0e0447811982e82e8265f04134d95fb2bb7c66caed9582cd34d2e2b5590f07f807803061a3c180f0e4339a707f3b5690558d9a1d5079e550786ecec1a41041041041041e1820f0c134df7dc7799fedb71de6e3bc178ef3454924b551029451242d8e36284f515542a045e4262a48140a04149020985d02928a02ea052041510269b98ff5476a8cd51941d4607f51daa334548151289285440a49022aa9109f228bc8aaa14515440a063a810786818ea05240834a05020a48104c1e8149029020aa6de3fd54ceea3b5535527faa0b54d4528557544a248cdea2052333a47955d45540a363e51179455488a8a063a81408265f4083c3408265740a40a041327a05240c408260740a48148104d36f1fea8cc8ea3b5466a8c9eea305a8cd := by decide +kernel
theorem a6 : Q 48 0x515e6811545206d4903710b29bde4b8384a1651653538bca48950a49199d440c754861f5125128a29148ea809befb6da09a0959c105826826a29251139fa4b288149220832aa09bbd117034a39222828a4b20524815102b034a041e1a0502a205606959240a408269b13f5476a8ed519aa32a7a8c16a33510da88a454a85cb0aaa154aac751545c0d28e5691414551622aa208363e51172385445445945c8aa2a22a32e569470b2caaa22aaa9a6c4cc778ff6276c4cd89951e260b899a1352552aaa19550986e5cb4aaa954a0d8c27cab2e09e9427284e554271b9658c1b1e09c6ec61396c72e569972b4caacaacaacaacb95a65d1d964aaaa737955964aaaa69b13f6db6266c4cd8994fe260b899a72f84e4fc9c7d538b9c3efcf080d53839bfcdef0aa6efe55a79a55e55e55373c6e9e4d0f1be55e55a4c5f3b56955536faa5ef5554d977cd37df6db4d34b7e53704382cd34550552a94daeb4a6cf50caaa950a08b2aa28bcab4ca2ab28aaca1309e179941141098b28b2e569174aaaa62f164b2caa8b2832ab2ab2832aaa9a6c4fdcc7db1336265b789fb1305c4cd152492d5440a505363a485955165545545e4194549028149028149020bed02928a2052041510269b13f5476a8cd5194bd46b351faa334535fa82a85141342e585e50a910455427caa6b715517955f62e56917954d5e2aa8a213e45179569170bc8228a28a2e17914515109e41d28e14271b09c6d1159e4d36f1e63bc7fb78fb731e6de3ca4f78f05de3cd := by decide +kernel
theorem a7 : Q 56 0x161851442628b85c29d3c5145451099cbc5170b8514515188aa13545545c6cfbf38b95a4582c6c53538aa8a28b8534b8a28a884f18fc868e1426132ffa22b25e734df7d34db6d34d2eb965c11e0b34d40a31431d1628413b38ba00d4209d7c58a0b0586148a145cc92c5c95628af315250c393a5a6cd64a15124b215a492d090d649429330aa6334d57d8ddaa9aa963d505aa6a29191250101a8a440a48a88f32f305d324454525902924a20548ea041e1a8815102a4bf3a892894809b78ff547682682682587041609aa372292280d33401a809d5e4524451464505d3290589238fa596492494521a3d28945200d44944a406d34df7d06d04d04afe082c1345159408aa40dc01a922910b29c3e4a6d79a53678bca1651525942a2063a924a431ba8a28928948ea8a28a404df7db6d04d04b9e09a082c137625c01e9a06c070364bdb5f9f6bf3ea75d83d347752c39deb0c337c763b242fbc8ec7612e3b222cd45fb6da8b35166c2c1669a74f55c9248c3901555383aaaab397555602083c380bb018ec91d8ec8ecb6dc13e09edb4a78272995dca7827299aa3722064524523b3401a91d9051645206e00e692415246ff4b2c924928a249290c4ea24a25243a3c37df41b61b0adf0170d := by decide +kernel
theorem a8 : Q 64 0x1452da04551492291984b42ca7ef88594fce2ca7df1715052524a148f8ea2063aa23d7a4a43c7a5145145228a47548ea91d04df7db6d04d0417e09a09a09ba9c03d4e01e7700c36ee61b2ee21e21edb60dbb9925edb10f3389db6ba927bf6712787d886c96692cd25fb6da4b37660b34dc61d9e38aa5b5713f7c2a9cf121aa73c55c55c5525e34abbb2de22357954978d2aaaa9dfd55446abed54d977cd35c7eb8edbff9ae305b9a6b8cd154154aa5529f9d4a7df50caa8a48a08b2aa2ca28aaab2aa2b2ad4e50984c5e65179960a0caa8a4cb2caa8b2aaa9dfc592ab2932aaacb2555539caac765555a99a6c4fdcc7db1336260af899b1336266924830187d70643011192092093bb1193c92092082083c3041041044608277704106db717ee2cf9f8bb720f89fc4fe27f1789f4528557544a24923e3a40a27bf47955d45540a363e51488bca2814506818ea05028107869029028188140a48104ede90281408269b78ff5467b751daa335460a7519aa3376c33803d007a030f5f353a9d4ed4e0713b3ba9046608cc17413d3ed48233041741070223c08269a7bf4f679f3ddbe334f60b34d3cbc32490f1f248e86cf0e0aa0c6d55553bfab1d8da6c104eef013b7c05d8e82238ebb23b1d8e9a6fbedb694c12e5334a6694cd := by decide +kernel
theorem a9 : Q 72 0xbe3b2c968b750de86765bb7efbe388d0be23a588d369b4ddfbc46857427ba84775d75d4079a6e39fd41faec1ee0b34dc739a5b864883788b8ec92441782aaa4b5446096c46aaaad2d50504e0a07c106030140bba80f8ec763b23ae9a6dfffdb6d29a01ca6b3299a5337621c01e998734c43db5f9f53afcfb5c4e8eea66d6187ff8ec763b1d84b8ec909724459a8bf6db5166a2cd8582cd3402402040480809000482412101402461012024041068ea8220a41044845013557ea0ed04d04d041609a09bb491d8039249368eea75381c4e99d04180bb1d8ec763b1d8ec91d921a69efd3dda5334a6694c16533401957440203ff88920201957460080830aa4d060000031d00ea5031d19020100c74029020091020108020a469b857f5467f751daa335466a8c16a3345861451098a28a28a3117624345109e228a28a28245c8c45509aa2aa2c17114fbe2aa098e8bb1218a28a2922a209470a13099e5d10484f0ac979d9359f59359b7066b20cf34d64d58c8a48819149048ecd0068a28c8a282c111c92c524908b249487d74a08a401a4a211452036b26b3e836826820c704d04d := by decide +kernel
theorem a10 : Q 80 0x81c3331daad58186e10dde5e165ab035537cabcf29b4daa9be536ca0d5e5577911abca6d5555755a5aaaaa9b4ddfbd574d3716fee2ded09b82f2fe6e2dcdc5b9a4df1c965924924aa4dedc954926a6488d54df9223249549e5369b65364aaaaaaaa4a6d555556f2e6de5fdbcbfb6da12f05e2dcdbcb9b7c765a6dc968b4d7a69d33ecb4ddf1c4699711d2c469b4da5dd27f83f467a6c477ef3bf97bd374bbf79a6e39fdb6d09382cd371ce6e38830180bb131e98780c055071052ff888d95594bbaa09cce608208288704104105d052de0ba0a59d2be95734df7db6d08f845edb4d34d371c41be3c4583129e0a51e43018088d51182a838a0d56527ea82e83c305d0503e09cce608208287f04eee08209a6fbea4dd25f6da10f059a69a6c0d572492476249e40550795558eaa9b5707ea820828bf7602ec91d8ec91d8e9a6e5ffdb6d2982ca6694cd299a91f15a45d21e90747fc458311ee0c477a39e031062346fa35d511835354141f2af28cf54146383c30410517ee820a11c13b78208269befa8b7457db6841c1669a69a4924df1e22c125c4583114f0111c24462344f92230446488c127927911920a25c140f82e8288f0510e0a1fc174142382237410410502e69b8bf716877c5da0ff059a6e2cd := by decide +kernel
theorem a11 : Q 88 0x24464a2e08c945c527baa4725171d25164924921b99ba1b2612493893032594d393249221be49147ea3734df7db6d0b782cd34d36f6f7b7c57c517a89e06c369f7d9c0da7bc769df0da71c377b70dde5ef6e9b0da67ef6e9878623bd1cf1d50fa85d41ea0788a7433c3c7c8ec7648ec74d37df6db42ce0b34d34d34d24464b2e27fc945c74945924c26121b4fbece130984c24c2cb26492465c923a69a6e0ffdb6d7416e9ae9a49cc965c25928b8e928b8e92cb24984c24369ef259be3bb0984c0c966f8e4c92497c7924417de5cdbcb9b797f6db42be0b34dbcb9a4920920ba4a79c12477158488c46092aa6c954469b4cb9208208353041118297f04e60ba0a6c1741118208209a6e2fdc5db8bb428e0bc0f9b8b349be3928b2492495494ef92a92aa75c911aae92235446edfbc911922311aa4f24f2232555555552446aaaaaa69b8b31e2fdc5da13f059a6e2cdc610603882ee37c70dc5602a96c46735555696a8208297f04460820834b04104105d06a60ba092f0de6dfffdb6dbffacefffe9a6dffcd26f8e4a2c92539e4925b2538e4b2492232447ce0fc911b2234ddfbc91192496c4673e4964464e38f28364911c6e36c96c4669ae331b8fdc5dae3059a6b8cd := by decide +kernel
theorem a12 : Q 96 0x2190efce03767643755aeacf21d2ac7a699dd2fba4464376774aafd56eeaabdd7550eedfbdd75d34dbdffaaa75ddefcd0d382cd3596648a9f88b92490860aaa92d511825b5555496a82a9704460830180aa3dd543c763b24761a6dfffdb6d29e9bca6b3299a5335e70c924ce30e00e3b2405555f6aaafb56905e74aaac078608cc119820c063aecee3b1d764764763b1d869b82ff6db4a6694d4fe535994cd2596cb2492d937b725924927126064b37c724974911e2e927366f2e4a6d94d9273c7181a47d926f8e7972ffb25bbcb9b797f6f2e6db6865c1669b79734953b928b854de4a2e174965b2cb76fde4b2c965b2c924b64dedf15e4b24924c24a73e19992cb2e669b7271c5562b64965c30b30de5cc779736f2fedb6863c1783f36f2e6924922325c2628be480931d25360923b24764b24106030125c74139c7414dc741be3c9232cd65fb6dacb3430e0b34d659a488c945c533928b8e928b8e928b24924464b84a89c984924c255648ad164c894f911ef222e4913769a6a6fd4dda17f059a6a6cd2d96e40dccdd92405504b71d2da6dd52faaaaa9af5410528f1d0446edfbe0301764764763b1d8ec75d52b9a6fbedb694c2ee5334a6694cd := by decide +kernel
theorem a13 : Q 104 0x2440088247413116a4744123a34018000809924020c00241280009184112004122b5d41048908a4597c3507e836c3602e1b0d451c5028a9036a426291984b48a23b81b488a88a3b4491476892a28524961ea2063aa257fc567a8a29148ea91d5128a28a291d523a09b0fb6da09a082c13413413710f00e0cf00e10dd9de21c7700e3b887b4d886ee99925e9b10f4c4e92492421cbe3c9096692cd25fb6da4b37660b34d24926f8f1160c06430111c2446235939223049049e49e446482e822305d04460820829b0446088c1041078669b8bf7177cfc5db8ef05e2dcdc59a8a4902a24a289005448a38a2aa45028921118a2aa05028104200a041577a0502a02ea80ba8105200a044408063a810563ec9acfacdac9aa30dbb36a8cd64d1520544a205440a4802a2045254a132d8aaa140a0b62aa818ea04111a88100c750208cd028140821005020ab9d028140828140140aa6e0fd5562ea3b5535505aa6aa6801955d1008011104b0f0811012aba090080830aa08845061500c7402088d02810080414da4818810082aaf40804020a052050269b857f546b0751daa335460b519aa3376c43803d7e7803d4c062bfe6a6957bea753a9d4e0713b52ecef5208cc11982e827a7d4bba9055de0ab9c1741557820aa3c1118208269be3f7c6adff1dbe33435e0b34d := by decide +kernel
theorem a14 : Q 112 0x1b29965b2d969505b65c3eda9da3bb0076136db6db6d848c6db6db0944a15da5ca8574b2926926327d26d26f9e49b1359c4cdd987b6bf3e21ec435713b5e9f67de7daaf3a49d867a9d887abcc95b3e7dd33bceaa3355f64acff52ab4f124bcaaa8b3517edb6a2fd459b82f599a6ecc3db5f9f00f621ab89d9a7b3ef52abcc9d9a7a9d96ffabcc95afaab47d4aaeaa492f2aaa2cd45fb6da8bd37a2cdc17accd340800241201328440246008048241211098c482412012884c010645504825559f884bb292a854025525892ca24aa92fb559aabf6076aaef9eab3626b3559aab376d33b007a03099b619ea734f0389db0cc660834820e770cddc03823305d05d056ee0e0552f8104d34f7e9eed3ddb88f34f6b334d49a5957544a25b7a894484493cabb2e40ca935b3caaa4d6bf28b1895020ad5d03a940c75640a05028148107861090020acdd028104029234df7d51ad3d476a8ef9ea33546b3519acb3249339230e425c2182aaab475418daaaaab3f56980f0c10602b378e834c764763b1d76fdf1d91d8ec74d37df6db4a6694d665334a66927325170964a2e3a4a2e3a4a2c92613090d92ca2c984c261259be39324924ce49266e9b79736f2fedb6ba0b74d74d := by decide +kernel
theorem a15 : Q 120 0xcb31bdf2492491bceaf4d556a6a83caaac7558e82083247648ec921a6e07fd5daeca6694c165334a66b77f96ebb73db8edbf05b6ea305b5ea305460b69db3e0a8cd6cbb63db0ed7fc2bb5ddaded6789b57d46d5789e43da9f1351e15ef1f13519b85731b51cc6a369fb4dda5ea3693a8da3ea368ba8d46d0f51a8d47eb5da8cd6839aa351a8d16ea3519aa3c4bb3ff12ea351a8d9eea335476b3bed673b37d9aeccfd1b31d97ecb7657b29db6c9f64bdcd91ec8763fb1dd8df917633b17d8aec4f623b0fd86ec2f6139ac1f31b05cc6c0f603e8d7febf75f7b6d76be75ef9ba35c7ad3d60e8af3fbaf5ef7ebcfedaf1f12e7b7323aefd76ebaf3574f6b6f10f00e0cf00e3b8871dcc38ee01edb67706ddccedb10f3389d2492484397c79212cd259a4bf617692cd8582cd376c33803d007a03357353a9da9d4e0713b3ba905d04660ba0f0f3b811982082b97041a41118208269a7bf4f6b9f3ddbe334f60b34d0032aba201004102228032aba150081c841021062800c74028140a063a0107860029204020ae5d488105021240804d36f1fea8d71ea3b5466a8c16a33546696e19248c38039240555696aab4ab483caaac063a0f0c106031d76771d923aec8ec763b0d36fffedb694cd299a530594cdda69886c3980736dafcfa9d7e7dabcc9d1dd4cc43d618b6f8ec61bb8078ec7612e3b2454fc91166a2fdb6d459a8b3616b334d := by decide +kernel
theorem a16 : Q 128 0x3a3d574388156ce0fc402248109cfe020d573b8547283c1f854022c68308221020b9bc02810786014083c348141020a481081469b857f546e6751b45d476a8cd5182d466a29655d51289205448448e55d47205149f28a05154221140c75640a05020842408028028100a05234dbc7faa3607a8ed519aa335460b519a9349cbea2c5b7da88151029210a49eed572bcaaa4f46e99720655527bb9424c4ab034ac0d201408041727a0503a959028140820140804108100a48d3721fea8ef9ea3603a8ed519aa305a8cdc71c64ce1723c05c7f018cb8de627339b8bd52dd2d52d9cd5079655069557cec104104e6e8209cdd04104107860a6c104134d71fae35db43f46e3371de0b719a00d551988040104088a01aaa330a8040e42081083140041bd380502810014082a028204020b89d021240804d36f1fea8d7fea3b5466a8c46ea3b54668001106acbec40224810990010a841a0df615008b1a0c2088008348041e1a04028105c3e014082d300a04119805205020a04149021028d370afea8dc2ea35fba8ed519aa305a8cd0012ab83c410401050440880956a6090085472101790aa042a018e805028110028140a0810517e2204028140a050269b78ff546bef51daa335460b519aa335966381e492491d8836ffab155696ac662a0b7dc104180c06492434dbfffbeb6d94ed299a53f594cd := by decide +kernel
theorem a17 : Q 136 0x158647786f04802b00502bddc0af6f02b04f2231c8579e981c814041f23924460916368f20322a22f2a8a0aae804508f21141f28cf008bc8a2822f269b78ff6f1ec37bc7db85736f1e0bbc79b78f343d9c400664863010ca9101901504e632b48541a585655417af8551042a31419cc60a849a0c00107ccaae218c8aa154655400aaa250a845134d89fb857f626c2f89db1336260b899a934a155d5128815102a241eae92795765c819527bb95549eee55424c4a8106940a05028104e6814082aaf08030028100a04028100a05234dc87faa369ba8ed519aa335460b519af4f15bd1de7ef37797c01831e4e0c063c7de2f1074bc3de0ead20d2d5ddbbfd50507caa0de9c1e1820bbdc10416fbba0820a23c104134df7d69fb4bedb4d344be0b34d2190efce037486ebbbddcf33a69a6774bee91190dda6777a769baedf75d76fdeebae9a6deffdb6dbdf9a257059a6801daeabb3c41997d880449010808355d8e15190748c0109341800040805020d28100a40800104200848d370afea8ef9ea3693a8ed519aa305a8cd45275faaeb7512892481513abd23caa3345540a363e5148a051418a8a041bd3a05020f0d2052050281408292050281490281409a6de3fd51b47d476a8cd51893d46ea7519a6b35830180c05d8c374fc055fdde9d50790467cd31b541041046608cc1a410410417417414638208265705d04cbe69b2bf6576e23cd95891e56e9734d := by decide +kernel
theorem a18 : Q 144 0xca80c4008d5804425d2404032b48c1505268341bf5c0039081d48c8100a05020100880a050201008040210042469b857f546c6f51daa3b5466a8c16a334b62b847c21e025b83fab0183be0e0df1585ab4ab4b85bf3d50506af4d5069608208209cc104174104106a608209a6dfffd6abe45efff6dffcd13b82effe688338800cce6c6021952203206069195a6554182f85402150a830570a8c83a460a8293418000955d48c8aa154655400aaa250a845134d8998f0afec4d8cf13b6266c4c17133526b5693ceb01ac935ab49eed413d27bb49c11ec683ad24f6ee949e49aa8385a4d268341849849a4f77a949a0f5293ddea5260ea6c7fbb1c6d27ca4f765b39a4c14983bb81f8b185551ca4d6be1069341806c7037083498363b19a6e43fdc87b17f21f6e43cdc879a26f05e43cd8178ae04f01f21c05f2de2b01a0f5700fddc01f97ffbfddfde2b41d2fe77efa0e941d2dfaefcf41f283e507bb77fd33b41d3cde9d06687e776fc7e507cd2ea7cbefd068cf41f3c9a6fbeb53d8af6da69a267059a687db8800cc90c6021952203206069195a42a0d2c2a010a8042a320e9182a12683418004aaea464550aa32aa00555128542289a6c4fdc2bfb13627c4ed899b1305c4cd006aab0c4020082043ebd0ec06551985402072115411400417d80502814082330082fa700149020150141020140849020134dbc7faa3623a8ed519aa359a8fd519a1f3e2002b199cd8c03e5d2691019010683a4656908305f1e1549a0f76f870a841f2f7f0a8e50748c1061268308aa0809341ea464791ca293e400cf22c61061144d370ae63c2bfb85761fe15edc879b85705e15cd := by decide +kernel
theorem a19 : Q 152 0x196634f233f1978c7c8c3b317f81b8cc4de1decc837b2eb7f7b23b6476cbd5de2f0babdcff2171bc663b22ef24921a6fbeb67db76da69a29f05db684188202731a00c4062de2280c59c4408800c59618c006d440457f51a1998c2042b0000a49988a089400481081204d34de7d0593e0da09a082c134455c0ac453dd71471844fc0ac0d5a4d22044dc041a0e90aab0b08349a0f76fe70830a8418e420d2683d48c8f2390a834b00a4d07bb77f804021063900a2932d80106a849841845134dc2bfb8576bbe15fdc2bdb90f370ae0bc2b9ba25fafef887887b6dce676a753a9a5fbfa96467cd2488f139ea753a9a677a96467cb4c911e273db5419283671223dcf269ae3f5c7ef8ed719a28f05b8cd893c47e22f10f840710715ab0c3fd5855861ef0ef855787baf0741d2a8cd0783f561683ddc39d06aa0f941ab1ba5aa8355bffd3555551beaaaa9a6b5bdacfefb6da69a287059a6c37efef0d701bac375870cf99d34d30c7a4670bf119cdda466fba9c2ddd75d46bbaeba69befb6da69a27f059a68857c8538800cce6c602195220322554184f8551042a10683a42a1268300012aba9191542a8caa8015544a1508a269b1331e15fd89b57e276c4cd8982e266e2180e77807b6db2b89da97677a95467a9d4ed4e5773b6555255571223caaa69a7b319efd3ddbe334f60b34d := by decide +kernel
theorem a20 : Q 160 0x655f62080a48086b8c3819586b8c0100108349a0c0002065f9c640805204012205020100880ba0108021234dc2bfaa366ba8ed519aa335460b519a3762080d23401a06440882032571001a1618c202a2019034203186ac42b560001480311411450410481081206d34d41fa0b33c1b4134105826eace61b8038d7cec370373381b924f743724791fc8de991786e06e06e37f17f0deae1ff0eae01f0c7cb8ae18f27921a3e488f7925b69a6fbeb6bf4669a2b7059a6a4d2cabaa252580a42249e55d97256549eee549eed268309312a063ab2063a81d4a05029020b8fd02810644e1090200a00a04028148d3721fea8d98ea3b5466a8cd5182d466a90fc8a032179a00d033193340c820320f9126939742439940dcb015006e2d0b0d6512827a0825210d45144a04240a089204d34df7d0597e0da09a082c13514a15466a25124602a247955d45540a363e5148a051418320715140c7502814083c340c75020c7fd2052050281063eea4490281063de81490281409a6de3fd51b2dd476a8cd518abd466a8cd1bb104063ce3401804440882031df1001ac2c31800da88c04320685863083b84fff0000a477788a0894004810812063ae69befa0b2bc1b413410582681a82639e4b11c706b11bf010115fd4330f786782460c07fb84057bb86457b7841878fc7738253a7d42032929102018dbc6bd04b0f477a39c4408051f1d199d028134df7d6d3b29edb4d3454e0b34d34d := by decide +kernel
theorem a21 : Q 168 0x2b158d2c7218c0491d2693440640d1578978c0b612702f0000344fc8632b48044bfd597ba4f7693540225de1ede1549bd3f10c644d60d2e8a4f10032c849848f845134df7d34d6efb39edb4d3459e0b34d02b41cb9c680302b065be2215832d711022015832cf100ac563324318091fa49a019d634e0615dfdc602b0857ab8138005605610af10c646b02b4b10032c8405612e4c669bcfbcb37f9b5066f20be4d12c70c8937b2430a891bc322f4acb0a54422473e33e19114f893c47c6113f083108f09380f80004f4785e7e3275f8558044afc18d7a05028100892b795780528401204122e1234df7d6ebb73cd36db4d3458e0b34dc43c43cfbd4b0f3b88708cf561924bc587887a9db10f6b99d8679874cef3b8670bba8cc925e273db5d49953b399487e861259a4bf4966db692cda582cd35d714788bc43d9cdca7d95610ecbae02ecaac8ed955e6eebcbd97daaeb76707ea96e52eac6d58dc73e33ecaa5b723aacaae076f7aaaaa90755557df5b8edbf34db6d34d15f82cd34864301e6c0796f21b0f3786f21bedf728f7486337d92f07eebec66fb707ca1dd75d47fbaebb9a7f4d36db6e66dcc1669a220e4fe2280c9dc4408800937b2430036a20232e06840630810ac00029006228225001204204819339a6f3e82db706d04d041609b8074cef00e00dd9de01c19e01ed34d3471e31fa6c03d313a49249222e482392f9a688fd11da2334e60b34d := by decide +kernel
theorem a22 : Q 176 0x48820881104100120080009180048400048c0250488080411211406d64d67d06d04d041609a09a0910022082282091d1a00c0000920020c002420008300909101008224229260f0d67d06d86c05c361a0320100012450130960064002815904a8090005228018e80a05045044941141148ea91d04d87de6d04d041609a09a09a091041048e88a080000212410600121000418048488080411211486c379f41b61b0170d86824410410450410400400202004c740048400048c024244040208908a4361acfa0db0d80b86c375380729c038ee01c7700e3b887b619e9a62497b6c43d313a49246f3c9124f24259a4b3497edb692cdd982cd34925164924925b25925525924324464aa4aa4aa23269249c71e697535555707e4aa232695555496abecd35c7eb8edc59ae305e07cd719a49309924923a490c12491192092a930104180bb24764763b24763a69ae3f5c7694cd2982ca6694cd := by decide +kernel
theorem a23 : Q 184 0x1aeb6bd487a80f5d673ef335f2d3d71d75a5a73bd69d5a7af3af3af34eb4f353419a1f9fdce5f94da6f141f2f39c796d27e83c447c9a69efd3dccdcf769a69ec1669a2a558a4a251538709a17942a18ad45279118bca3ca213e45145141e45245245545e402aba283c8cc5498bce21100a208a130834416d0693f44117914022f269b78ff6f1f32fbc7db90f36f1e0bbc79b78f34548151289205248151022aa9109f22a14515022aaa20502088d240829028140a48148140a05028104468154dbc7faacddd476aa6aa0b54d54d6599249248ec2182aab53541e55563aad30104180b87e3a0d324764763b23b1d8e9a6e07fdb6d299a530594cd299a00d5519880110089204203554661500854015061014204119805020140822349020a0920420546cdc2bfaa39bfa8e6dea3b5466a8c16a3371c713d827354185aa0aa7b0550553d8233c4f709ef1c5d67bc4b78de3f154f78de7d585e27b566eea39b7aaa32d9ec46ca8f1ad9ec38eaaaaa4dd554f6abed5c5aaabecf66aa6ab3679af9ccf70bbebc2e170b9abc2fa734f719a739a39ecf733f99b9ee567b9979edc7733d98e1788f95dcf38e7b71b85cf63175dc2e16b17497e23dc7733df6dc67cf33bc2cd993cc7cd98bcc3c1248000a00048c00240a00048c2024120916024320904c746248600a88659140818048c28a0914d6c9acfac9acda3b359058ecd64d := by decide +kernel
theorem a24 : Q 192 0x1a88820444ab0008d81a8550408e5100004028105020020d01c028204020cffd021028140a40828b34dcc7faa3b5466a8e7eea316ba8ed519b3ef55830193e761c018327bf3d780abbb9e7ab1ba55a41e506a820834827a70410446082ecf1e760ba0820a5bc104660ba0a6c134df7db6d34d9dfcedc63e0b34d1aea30c06a2a22ea05030c00ba8140a06046632b48046aab0c579a2a8a08d45c42a2e185641a5c591a3ae440a28b88149171371f713719afe3696cdc41669bb6d48cf407501924b9867a9db10f0389d8678674cef3b8660ba08cc174139ec0820820e06f8f810496692fd259a7bb49669ec1669baeb006339dc303718603866baeaad2338606e3ef5575d61a1ce7e19ace1e1924347c9129f21f5e42edc179befb0bbebc2cd8582cd375d418c3063ee190c05505579b4d507519f2a820820f0c1041198233041041198294704111834bb4f789f3dcd5cf76d2f13e7bb713f89f1a8820348d00601114046622808cc4004180d54500b21106016a10414114112522092814409b09b8fa0cd3c1b41341058268a9e62e5826a861379a3584de628ec26f341342ed691748f5918baea131426284f9d48baea4260e7450752135458d84f991fec260c8c1fdcebe46f3c93b184f909bcc265b09a0c26084de6f39d384cb6130427bb09bacd75faeb99fe7ded759aeb35d60b34d := by decide +kernel
theorem a25 : Q 200 0x35100220808cc44088a02e8d006000020a0c2cc401a84141900148820a09086a0494101371371f41b4134117f83682681a80351a8d46b2308aa32206a06baa211546440d46a0100c8de791089ac6a8aa6b698dabed1c46a88323fda2a82e8dad13d1c40293b1a248dde26e3ee36e26e26e7dc5ef8da69baeb93fd75d7579ea6b7deb447c75d6f4fa9af535bef5a71d75d794da6f1e4d7fb35b4f5a1fde9e86f8a5df52dc6f125c6e79e69b2bf65769a6cac5df2bb4d3596418ac07505d64878c05555f6a83aaaa82082082082082e82e8cf00e0a5fc104105d06977f73657ecaedbfb9b2b59caed34dc43c03d807b6dce276a753a9a677a9d467a926a7a9d4ed4ed46789db6ba9283d71223d8f269a7b319efd3ddbe334f60b34d15422a4504d0aaa2454315a8b88a8e228a28aa8a48a0e28a22f38814022822a22aa8938d05c3228c594bb8a084c260109c6c2a8a0c02aba8ea4d2c9acfacdac9b90f173b36e63cd64dd75066b0180bb1878c055d6f4ea83a8233d5a78aa08208cc660820820d0bc104105d067fe69b2bf6576e23ef9f2b16fcaed34d2190c66c36190dd61d09c863369bee83e4319b4e82e43198cc663375c4eebaed03dd75d34df7db6db9df3ee6b334d := by decide +kernel
theorem a26 : Q 208 0x1b6803d2184cd4d33bdb6a73389c0e05dda9c082082e3f070cc111e041259a4bf4977cff1da4b36960b34d00904924b048240242021209268be090012104402465012a02413096313482624042cb8dc023134a04a840061118c900502a9a3bf55be7a0ed54d5416a9aa9a43218cc06ecec863361d17c874d34cee919de9c474d3457a4663375caee2f75dc03bab2775d74d36f7fedb6dccdb982cd3492648ec92484b84304926a64824aa4aa232698e8208301727bb1d069767723b1d8ec75dbf7c7648ec74d3703fedb694cd2982ca6694cddb4d3530184cd4d3457db6a70389c0e05dc08208208233044608209a6b8fd71df3fc76b8cdc17e8ddc668d75000140ac8c28006a0502b230a002151a8545046a2b20ba36b48b88540475c28140ac8da90d1c40a28a489f7e26e3ee26e36e2696c61f8da69ba9c0394e01c7700e0cf30e3b807b6774c6b01e276da88fb5c4e92461c9244c7c921769a6fbec2ed859b0b059a68a2e2b115228550524598a151c4542ac4524514622ea928490a0050388cd2514c684e930e80281480281112ae7bf3d700c750248cd9359f59b59350630766d34d64d := by decide +kernel
theorem a27 : Q 216 0x1b10c6c031865b64a8c091861801b2c80020cb4018ca0c02c00189480840842048489b49349f49f49b4935505aa68d88636018c30c32c30646186000585ca8030cb4a338c8d6300b0006252000081212268de49a4fa4fa4da49b882cd376d33b087a03899b53a9d4ea7038911ed8104106979dd4823304660ba09cc1c0d4f0209a69efd3dda7bb7c669ec177ff3486036980dd21bb4672590e9a699dd2fba4474bb4de9da6ebd7dd75dbf7baeba69b7bff6db6f7e68cbc1669a6b84180c04d60ba6b2196e02aaafb541e690467cd2aaa0820823304660d20820820ba0ba0a6fc104134f82e834b34d95fb2bb705e6cac64f2bf4d3710f00e0cf00e3b8871dc038ee01ed9dd9dd313b6c43d313a4924925f1e484b3496692fd85da4b36160b34d2dc32461c01c92499c0555695695696a82835558e827a780ba0831d063aecee3b1d8ec91d764869b7fff6db4a6694cd2982ca66edb10f621c3886492f621ea76c43cce27619ea73b866cbb866492f10f6d7525cbece26f8fa18496692fd259b6da4b36960b34d := by decide +kernel
theorem a28 : Q 224 0x1541522a542aa2922a18a645045455145855141551445145545240a011411511554490a8a1556962832ca0195555f61545554460155d45526964d67d66d64d89acd9f61359343209021000140a012302472392446091551c8540e40b0aa37200a28009083142639009e44630a28c45e4d36f1e63bc7fb78fb70ae6de3c1778f36f1e6ed887007a00f40652be6a69a53ea7534ed4e05064aba97677a9046608cc17413d3ed482082e820e04478104d37c7ef8e93fe3b7c668d1c1669b0386663b55ab030dc21bbcbc2cb5606aa6f9579e5369b6506af2aa6f911abca6d5555a4bab4b5554d9a6e2dfdc5bda33f05e5fcdc5b9b8b7340800000a051d8245541201015000a0aa00028a2c008aa824015502aaad25c415504cb2855525c26c3ededed84d89ace136136134550552a97068995552a0eb508a08b2aa2ca48bccaa8a282aca1309922f213140a1517994954462932ca485450aab4b155955955955942aa92cd3627ee43ed899b13a47c4c171336266bce1a43f343561c33df9e101aafb79d1fe157955f7cab4f34aafbe55e558dc6e9e4671be55e55a5f73b55d5557dab4b555a9aaeaa7354d3705fedb6e0bcdc17d1df05e0b34dd807867b60de2700f10f539dd4e7710c36ee7d924bc43db10f3399db6ba92f6767137c7d886c96692cd25fb6da4b37660b34d := by decide +kernel
theorem a29 : Q 232 0x2a84552a14956540b68362c6c5955165165545655a98aaab284c262f32aa292a88c0a20a0cb2caaca4ab4cf0a8a155535e2c96554495555f615955115765555a59a6c4fdcc7db13362638f899b133626682412090482412895698e0904aa23189018048000a4aa28048c09009080c4809002088081804c0d34e224094f381d2fe066c0fd81db033470e0b34d819a28a3bc6fee296c5451945149c45645671258aab1511d8a28a2b23b14762b23ba9a288a28a2bddc5545418eea62c1695e2a2286c515544914761b4cf8b253f3cb2ab2aa2c968fe2b23b258b15761361f6db61346fe0b84d84d84d00763bbfb8000028048ec9615600ec002923b000145159048aa82476230050d814761bbcb824554132ca28ec3ac5542b09b0fb7b7b61346ee0b84d84d84d2492592c924924b64b24924924b27124764924e38b2f6f65d26925cef1247779724762325d3ef9a9d974b6fb659acbf6db59668dbc1669acb3753807a9c03c4376778070bb806cbb887887b6d8379925edb10f3389db6ba922b6712cbd0c24b3496692fdb6d259bb305d4cd249049a5b832364aac955920938f20f3d3049a4460920aa0ab4d4c126911d29c10414d82088d3699704104104d37176e2edc59a35705e93cdc59a49386f2492495491d923b25924324464abcb3488c9271e55e5511934aaaaa9b56954469bbf7934aaaaa4b55f669b8bf7176e2cd1a782f03e6e2cd := by decide +kernel
theorem a30 : Q 240 0x3221021000140ba81491872391cab530c8dcd200e40aaaa28c2f230028a28418a48418a134790893c88c6145e45c45e4d36f1e63bc7fb78fb70ae6de3c1778f36f1e6b2ce1bf9a73aacab4df1de6d91d92d921abcab53655e556695446cd2ab31be55e5efeabbcd2aaaae0fd5544783fbf7aaeaaa9abd57557d9a6e07fdb6dc0f9a3af05e07cdc0f9b887807b00f6db9c4ed4ea79a9ea753b9a5a7cedb5d4941eaf32447b1e4d34f6633dfa7bb65669ec1669a0927360002814024624860900902819904824120915511b03b19921824764b189a40145001230a040c026077c718514122bcc7668efd1d9b03b47668e9c163b34766934d72661bc984c2496493098491ddfdc91d92efee4c26155c22b849924ce425ccd36f249290fc3319a6db6f0cd1cf82f866f0cd009049200a052d8048c09009049353048140c4802a20083024122aa8f2150c88aba312731401d8048ec9620a2882f2ab3557ec0ed559aab36f1e0b559aab3412488c120904a8d8252a0904aa231890180482490101402460480484062404a70e00ac1221203402ac025568b1121150f9b6066f3ef36f268e5c17c9bc9a0904824129504a54120954963120300900124a088048c2004840424048010440910804c37c71121142a9a3b355f5076aa6aa0b54d54d := by decide +kernel
theorem a31 : Q 248 0x601d33bdb601e840633d0ec43cdedb635e269ffb6c0301e5bf4386fdb6ba922b8612539fa184466334d1198c47688cd3982cd346d50f1b00c6196d97230246186030d964001065b00c614e7180582d00480d407cb840909136926926327d26d24dc41669a36bd38d80636a4618658611b186c03180c02c2ec00832da9de30a6f8c02c16d40480002048489a83926926327d26d24dc41669a0904804934ff048005031209048249258245d4779b048259258c4d200240a4e228048c4d200a280c824626f4e284d14e38048c28a3114d6c9ac98d9f59b6066b20b34d64d1b10c6c031861865b5232e461860300b2031220cb6218c19180582d004800020484893493493193e936926e20be4ddb0ce67630f4061336a753a9d4e0713b6041a4105f1f9dd4823304660ba0d3dc1c088f0209a69efd3dda7bb7c669ec1669b887807b00f6db9c4ed4ea79a9ea76d4ee694df3b6d752507abcc911ec7934d3d98cf7e9eed959a7b059a690c0796f6980e921bee9de4b21d34d33ba5f7488e9a69bd3b4c46f8769bec477efa4e66b734dbdffb6db7bf3476e0b34d := by decide +kernel
theorem a32 : Q 256 0xa28ed16c548a1541591dd49c583b42a23b145271145188aca492c56210ec02811dbed251441b41540a4014a88b06018ea54b77e784d87dc1db09a2b59c3ec26c26b2cb0f5d55655d557db2431db2ade9f5e6969aacaba9af955f7ad2af2aaafb55a6abed5a5aaaaaa92d5a5dfdcd95fb2bb6fee6cad672bf4d376c33803d007a03319a9d4ea76a703a92ae775208cc11982e82fa7da90466082e820e04478104d34f7e9eea3e7bb7c669ec1669a000007988820416d0002a02a1515505154000100a48100a00105f60141020140840a0502902088d566aafd51daa33547ea8d66a3f546696e106031d6c384306a2f8380aaad2d55695690795446a82083482fa704104105da5cec1741041a98208cc17414d8269b7fff6db6ffe6dfffd1e382effe68d80606d9b0361460061b6c43183230c36a461b6d85e46048c06c05cc81b00001412051493493192693e936926e20b34dd88603db635e0193b10f10e99de7753a9c4335bbaf4e492f10f6c43c6bccedb5d497cfb2f326f8fb135f92cd259a4bf6db49668efc1669a30c36036140030db6218c19180d80b990061b6d85e46048db00001412051493493193e926936926e20b34d := by decide +kernel
theorem a33 : Q 264 0x1887807b00f6db9c4ed6f4fa926a7a9d4d3ae276daea4a0f5fd9223d8f269a7b319efd3ddbe334f60b34dd807887807b6a77ef13b534cef53a9a6affb5c4ed6f4fa926a7a9d4d3afee72e4eedf8fafeeaae488f6ecdce69be3f7c7577f1dbe3347ce0b34d79c2c3fdd0f0cf56f79dad579d59d579bae156abffb55f6f3a557dbcd579feda6f3a55fdd55ff6f39c7aafbf56a9ead2abedf6ad2d555536f9a6e0bfdb6dc17d51f05e6e0bc7be69bb00f6d8861bc4ec43d4e77539dc4365dcfb2497887b621e6713b6d7525f6ece26f8fb10d92cd259a4bf6db4966ecc1669bb699d803d0184cda9d4ea7534e0713b6a4104106979dd4823304660ba09cc1c088f0209a69efd3dda7bb7c669ec177ff3492649249212e10c124911920f2aab4aa2326980820c063a0d324763b1d76fdf1d923b1d34dc5fb8bb4a6694c165334a668644201102a22544000005841175185000d42daa0024b5110414116212448a8be353fc4dc7dc6dc4d2dacf1f4d3753807a9c03cee019ac67986cd4df10f10f6db1ac6799a93edb10f338864edb5d497d7b389be3ec4d8e4ba9792cd25fb6da4b3479e0b34d := by decide +kernel
theorem a34 : Q 272 0xc03a677807a9c0335de9f00c9a9e01ed5ffd490f635e27601ed713b6d759cf93ab807eb432517b138f88ed34d11fa23b446690bc1669b88788603cb7e69e01bcdf7ad6cd7df00f10f10f6c43a5e78925ed59fcce276da9ac9803b2f3ab3937c7c5b38b92cd259a4bf6db4966909c1669a6b35e4ff935e19de66bb5becb66be6f4fcabcaafbe697dced5e55fdbcf969aafbe697dcecb7caaaaad355f6fbaf7aa9af55554e0ea9cd5a59a6cafd95db82f365641f959a69ba9c03d4e01ea75aebcf5dfc03dabafb6c6bb5bef1dab2fb5c4edb5d497ffeaf32534ef3c4dff5cfae39a6fbedb69a6905c1669a4924b25d6fc945924924b2de2c90c964d63c91d923b2592593492e764938e2cbfddfdec92c9a4973b1dbac7699fc18ec464becfde6f764e65b7db2cd65fb6dacb3481e0b34d659ba9c03d4e01e21d33bc0385f7807b10f6d8d7992192f561f3389db6ba922b66125970c3092cd259a4bf6db4966901c17533756df00f6cd3c43db9c4ed4d2ade9f52488f53b53aea4a0e97a9d4aafbd5a6488cb67355524479554d34f7e9eed3ddbe334f60bbff9ad301b4eb5f5a7a6b3f7a7acbd63eb0f4d357fbd3b4c46fd77e7d34ceef4ed311d2da755f11a65e9399bbcd36db6db4d347de0b34d := by decide +kernel
theorem a35 : Q 280 0x621e01e19e01e21bb3bc430dbb986cbb807887b6c437706f124bdb621e6713b6d4764c11d9c4326f8f8361b259a4b3497edb692cdd982cd356d96d96d4ed806b6a76cc30aedb6d96d96d827b0cb25b0412cb28a0410d5604ac22798254489b1792693e936926926bac1669bb6d7e7d4cb5edce276a753b534eba828385ea7534ed4d33b05505505a79a6088f52082088f0209a69eed3dda7b37c669ec17907376c43803d3530184cd4d33bd4ea69da9c0e276a5d9dea4119ea417753a977020cebc10607e0e5bf8223c08269be3f7c7627f1dbe33489e0b34d79c2c3fdd0f0cf61f79b0d58727eabcdd70abfb55f6f3a557dbcd575e6abcff63379d2abcef4ffb79ce9d581baafba676abaad85d57557dbed55696aaaa9cdcd3705fedb6e0bec1f82f3705e44734dc4321edb10cd789dab6f99c4ecd3d4ea710d97debd3924bc43db5d49817b2f326f8fb139792cd25fa4b36db496690fc1669a03b03e6d879bc3790ed75ffd990f27f5d725d6fc860301e4fed68b813b0d864b4db80f66727cd398cd36db734e690dc1669bb5af5243db9c4a2f669ecd3d4b4e77ae276daea4a0f53887abef569924b2d9cf5fd924bd8f28b34f7e9eed3d9a8b34f60b34d := by decide +kernel
theorem a36 : Q 288 0x249258240241200140c482612c12296c122c0482612c6269049209028140246005440641231348a114ef8048c28a1515564d64c6cfacdb03359059a6b268d88636018c30c32da9192a30c30002c80c4ad08630830830d1600009000040909126926926327d26d24d5416a9b887807b6db2b89cade9f524bba9d4d3a9cae276caaa4aaae24479554d34f6633dfa7bb7c669ec1669a4301b4c06e90ddb2792c874e0de9a6774bee911d2ed37a769bb05f75d76fdeebae9a6deffdb6dbdf9a45f059a6eba830180c05d8c32dc055d6f4ea83cd208cf5a71541041046608cc1a410410417417414eb820820ba0d91cd3657ecaedc479b2b22bcaec7e69a09100000140a01230263a091410a8cad201241205006048c00a880a8246140540255118c28a09155819b0331c0fd81db0336260b899b033492649249212e10c9e9924d4c9079555a5511934c04106030578e834c91d91d76fdf1d923b1d34dc0ffb6da5334a60b299a533710f10c079a78070bef00d9b1be01ec43db00f3cf13b5af3389db6a6b2609ecc393f26f8fa18496692cd25fb6da4b36960b34d := by decide +kernel
theorem a37 : Q 296 0x135220c2099d1a10d4d488811000041944042468b6ac380012120008a282082081081204d24d27d06d06d04d041609b8e3890e10c180c06cbece2be6349ce94ead20aa5b39aa0f2c9cea6a834827a704e6ecec1a411983c304104105d0410414d8208269ae3f5c7edb6b8cd23782dc668d80606036c88c091b6218c35181230c30c36db0546048c36d80006c0003024228926926324d27d26d24dc41669bb00f601ec1bc432497b10f53867a9cee21b2ee7d924bc43db10f6b89db6ba9306767137c7d886c96692cd25fb6da4b37660b34d80376778070678071dc03db69a6276d807a627492492445c90466334d11fa23b44669cc1669a30c360364401b6218c35181230db6000030db6c15181236c0003024228926926327d24d26d24dc41669ab621ed806b6cb6c95d82bb6db6cb6d961968435845845948b2082482082c0949126926926327d26d24d5416a9a36a46c031861865860a8c36218c000b23b00b4b278c20c20c3658000240001024244d95c93493193e936926aa0b54d := by decide +kernel
theorem a38 : Q 304 0xc824411c70ccb47826401b0c82441a88099006c00c8140a48c29230028b208afc823368782121b4fb89209240dc90370d868efdb6d86c05c361bb4d18f843d36d36d34d887a627492487392491d3496692fdb6d74d7416eda4924b967f2612c984924924b24764e24b24c271866b0925c936724924659acbf6db5966c2c170b359668d80186c43d91000db6d5b7000240c36a46ce8da9db6008c091b60002dedb0646a09188c0908a249a4fa49a4da4da49b882f0668c30c36da2208c091060301b3bb2201206db6ad780012360002dedb0646a09188c0908a24da49a4fa4da4da49b882f066ea700f538079dc03358cf30c97710f10f619ed8d789b37edb10efcf5a7cce2696fb6d752612f07f67129e7d89cfc97692cd25fb6da4b348ee0b34d1841b5230da91b30d6102a20000832c8cc00d96d59700024240010775141a8820b2f8409091367724d27d26d26d24dc41669a01209020249b378080848249049358f080aab00918048098383780462691012b150882338af00c74626cce821d8048c90052ac9acfacdacda8335905aacd64d := by decide +kernel
theorem a39 : Q 312 0x864361ca3c06e90d86c325da1e9a699dd2fbbd3d4c86ed23319bb1af75d7540eebae9a6deffdb6db99b73059a68c20d006a4b4b88a0800184194404800832c000120008a282082081081286c349f41b61b0d80b86ed200e0ce10e49a59fe6d1dd4ea70389d3020c062df1dd4c74119c74139c913ff2434d3dfa7bb4f66f8cd3d82cd346c431a68431a41861868039a00c69060009a0189036000120000809124b4fc349349f65b0d80b86ea710e5a5f00e3b807b4d34cc90c973621e989d2492491972474d259a4bf6db5d35d05ba690c86c301ba43758768f21d34d33ba467488c86ed23319bb16775d76fdeebae9a6deffdb6db99b73059a68c20822918622820036910120020cb000048001450410410210250d8693e836c361b0170d1b10c6c031869369061a00c61861a00c69a00c6906006d34036a06c0002403500362024492d8692693ecb61b0170d := by decide +kernel
theorem a40 : Q 320 0x4dbde42c1c47c85c85c85cb77c85924c9247447092719f0bc9b924935cf27126064c85926380820c0642c119c9147f242e0ce4833859b2172dcf6dfb6bc2e170b85c2ee78ff85f4f67b3c03e0decef657b17d71f6753fa83d2fe8dfd3b9db3cc70ba5e23e973078ebf4cdc47db1e170b597a8de17d3b9c2fb7d33a3c2cdb5ff4ee76b7b57936a724925925b2476492c924925a2eb7e48ec9a7fe37f725925b2c9249c716758d3b2492c764e38af27124b6f364b6cb31b2fdb6d659a48f05dfdcd659a4920924b25170b6496c9649049c5504d718704921a2c124154155d7d824bec978070410545e0820820820a6fdb6d4d9a9b3720e0b34d4d9a0904880914b6311068e3c63c0244800a06d40048140a0123002a2a80cc6fe2fe09109018a1151381041451058cdac9acfacda2b359059a6b26804824925824425160901010904824120904840500918404a2da8441256f2af1012b15088246de2ee098ea0943e0023240140b26b3eb36b36a0cd641669ac9bb621bef00f00798643803d0184cd4ea753a9d4e0720f6775208cc11982e827a7ceea4119823305d0635e0e0542f8104d37c7ef8edf1dbe33711e0b34d24925c45930998b27325924924b247648ec96496490e125b8646de2ef24507c8ec7648ec75966b2fdb6d659bd3059a6b2cd := by decide +kernel
theorem a41 : Q 328 0x2190c66c36190dd6192c863369beee1e4319b4e99e4374663319bb1ef75d76e0eebae9a6fbedb6dccdb9accd34b70c92461c21c0dc25c0555696aab4ab483caaac06520c7fc106031d76771d923b23b1d8ec34dbfffb6da5334a6694c1653346c031865860c8c061860161760005801801865861a8c0919200008121226dee49a4fa4fa4da49b882cd376d007867187a03099a9da9d4ea70389db02080c1073ba9046608cc1741b7f838111e04134d3dfa7bb4f76f8cd3d82cd3432200441041a00c00009241a623002bce10448448c024845044148a4f0a089451496ef86fbe836c3602e1b0d65992492324384b6486aaaad77d55636ad31d95446cd30104180c77e3a0d32475d523c8ec764763b1d34df7db6d299a530594cd299a30c30db0c19186c30d85cc8180d80000836db0d46048db0000c09028a4db7c9349f49349b49371059a68d88636018c36d18630b8d6031806c61b10c6186d860c8c36036173231006dabae00c091b0000c09028a498c9b6b92693e936926e20b34d := by decide +kernel
theorem a42 : Q 336 0x6c03c43c43db539e789d867b10f10d9c4eceea710e99de21b2ee69924bd4eda9ac990fb388649cf16e364b3497e92cdb6d259b2b059a6ed25306708724926d1dd4e69e0713a619820c063b8671d04671d04e72425c911669efd3dda7b351669ec1669acb3247649200e12e10c1555b1baa0c6d555525ab4c041060320f8e8372f76e4f23b1d8ec75dbf7c763b23b1d34df7db6d299a530594cd299a29ac768a213145cc8a2a2884cd628a28ac8b8d6431454622a84f0ce2aa2c171ada62b31d171ac86296c5545145175159471ac862a2284c564278d6430996d11453a78b88a5b2d9a5bf4b6696ed759a5b24f96cd34d46b91491033461a92228a324b11d0589235a4945a5c7d249291f6a29006944945230d449451406d2d9a5bf41b4134124b82682690c0633b8fba437719e4b21d34d33ba4674d4e9769198cc4720775d754beebae9a6defcc76db7336e60b34ddb0ce00f3b007a03099a9d4ea753a9c0e276775208cc11982e831ffceea4119823305d063ee0e04478104d34f7e9eed3ddbe334f60b34d2190c66037486eb0c9733a69a67748cda623a5da4663376e2eebaedfbdd75d34dbdffb6db7336e60b34d := by decide +kernel
theorem a43 : Q 344 0x9265cde492480384b84324926a64824aa4aa2326980820c064aeec741a5d9dc91d91d8ec91d8e9a6e07fdb6d299a530594cd299a30db6c89ac6048c361b6c88000d80000c36db0830246d80d409238c0908a24da49a4fa49a4da49b882cd346c431b00c6c031b6803191830830d88636db226b181230d86db2201200db57fc01812360350247e3024228926326d24d27d26d24dc41669a30da6888230820c369b2306106186186d800069a08208269a0820244181211449b49349f49b49349371059a6ed34d36d34d34da9d313a4918725cfe48239208edf19a23f446688cd8582cd37692697379b4d887a6274d0180cd0180c90972425da4bf49769ecd259a7bdb79a6ed8870079d9a03099a9d4eda9c0e276775208cf520bba9cee04119820c89c1c088f0209a69efd3dda7bb7c669ec1669bb491870872491d9b6a753a97814192ac77533020c063aecee3b1d8ec91d76488b3517edb694cd299a530594cd := by decide +kernel
theorem a44 : Q 352 0x4301b0c06e90dd6192c874d34cee919d223a5da46633765aeebaedfbdd75d34dbdffb6db7336e60b34d35c20c56026b0182e9ac865b80aaabed5079a46608cf9a4673b55504104119823306904104105d05d054de08209d7c1741bb39a6cafd95db82f36564b795dd7cd3596649206e320384b6486aaaad4d5079559a5511b34c04106032cf8e83757923b23aedfbe3b1d91d8e9a6e07fdb6d299a530594cd299bb621e8733b6d8d78925edb6cf33ae9e492f6daea48ad9c4b2f43092cc64b34966db692cd25782ea668032afb10405240455d030c000462132d800010028197e719400a40081028100804405d08021254dc1faa9aa3b5535535505aa6e38e243c1fe01e10c1973f06023b6666fb98d2ad20aa5b39aa0f2caa0d209e9c139bb3b06905d07860820820ba0820829b04104d35c7eb8cdb6d719b8ef05b8cd359ac180c0600c17630cb70157f77a7541e4119f34c6d50410411980c1198348ce760820820ba0ba33c0382a6704104eae0ba0dd1cd3657ecaedc479b2b253caed34d048820881106803004802006048c00242080246012804924f1048034140208908a036b26b3e836826820b04d04d := by decide +kernel
theorem a45 : R 360 6 0xc30d861b2200186db61a8c091861b00001b3bb6c15181236c06a04bfc604845124d26d27d24d26d24dc41669b887807b6a76cae276a7539dd4aa33d492eea753b5395c4ed9555864ab2f7571223caaa69be3b7c7ef8edf19b82f059a68c30d80d85c00186186d860c8c06c05c00186db6171ac66311b6000028240a29269378727d24d26d24dc41669b887987b5d3f6d8d6d3d8ed4ea753a9d4ea63777fd4edaf4f8d79bd1bdb6ba932efd5e649cde78c6cd365777795fb6db2b36560b34dc43c43db6d95cc90f6a7539dd4e21bb3bd4aaeea76c43cae6487b65552555552536aaaa92cd259a4bf6db4966e5fc16e3376d807867887a0389b53cda9d4ea7534d81f0389a6bed8119820832dfceea4119823305d06ede0e054ef8104d34f7e9eed3ddbe334f60b34d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27)))) (A (A (s a28) (A (s a29) (s a30))) (A (s a31) (A (s a32) (s a33))))) (A (A (A (s a34) (A (s a35) (s a36))) (A (s a37) (A (s a38) (s a39)))) (A (A (s a40) (A (s a41) (s a42))) (A (s a43) (A (s a44) (s a45)))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk B p11u2d1 p11u2d2 366 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem a0 : Q 0 0xcdb4c663319ba33198cfb6333e785bb5bb87b5ed3b0eb770e33edb8ef1cf6e319beeb6fb19f6eb67be533d719f6fb653daf1994ca653b994cf3cd37e7fdb6dcc73731c1798e69a6de7bec0633019e3bb3b01bb7de3319a2ddad9df80cedd8778e033af61d6fb5ce9ef3eb673efbbc719bef57eb6fb299cb94ce3c07db19f6fb6533370194ca669befb6db98f76f98e6e63accd34964b4588ca774ee9c394cdfcdddd29dcc966dfe3f1a2ee9c97a8f7bf2bc592d9774e4bbc729dd3b8cd9cd7cd5ca669e53b9f8cd1ee9ccfca7b5e5333729f6ee9ca65329dcca665e69bd0fedb6f439a05e0b34de8734c9cc7cc5cc3cc1cbfcbdcbbf33cb9cb7cb5cb3cb1cafcadf33cabf51ca9ca7ca5ca3f33ca1c9fc81c4bf33c9dcd37df6db409c1669a69b79f4d6e901937bb3b01ba3319933bb5bd0f01e33b0ef1c078cec3ade87f8e565325f7dde394df75bad94c95c67db01f6c660329f6ee9ca65334de5ff6db731cdcc73731c1669a49e733d92394dd29ecc8fdd29dcf6646e7b3de0b9179ee567b2273d94ee67bbc729cae567b21f2990b94ee67b20f2994ca640e5329dcca7db29e378939a6fbedb6f1f9bc7e03e69bc7e68ff8fb8f78f394dd1df1d776fbca639e38e37ee8db8d78d38cfeb38cbe33eb3e8f8c78c38bf8bb94f35c5bc59f35c57c55c53ca628e53c6713f13729f6ca6532989794ca78de24e69befb6da69a23e22e02e0b34d10f1070ff0f7cc7b9e6387787382c37c35c33cdb986385f85b857853f9b84facc25c1611e10e0fe683b98f31fcfc1bc19c17c160ae09e08e681f81be6382f31d6605e04f98fc7e6e63ddbf1f80f80b82c03cdcc7007 := by decide +kernel
theorem a1 : Q 8 0xf4f5379f79778ff1bc3bbfbbbbb7d4dd9dd7ea6eafe374ff1f8dd1dc6e7ee6ee3bc7ba7f1b8d95d7df01d1ff16b0fe372f3d9d3e2caffc78bba77272aff1f6c89c5fdc7ee6e2ee1e69befb6da69a11e0b34d34d21b83d33b21d370edff2b21dfbb7b92c872b6efb874c795de3e33b7390ef1efddb7ee1f47e5770f2bbc721dfbdc3b8ef1ee9e5643bf7b873da3bb8ef3c9656f2b3d8bb9a6ee7fbb9fedb6ee79a10e0b34dbcfa407480c6603ed8cdb5c663345bb5bbf701e33cac07db95de3d6efdfc72badb4ff6eb6fb29a1b8cc6653ba7298cfb633ed94ee6536cf2994cd3797fdb6dcc73731cdcc7059a690e921b63d33badd2fb6bf19bec66d6e4321de3de3b5790ef1e57a1f2bbc721d6efddc6437df6c8778ee36a721de3d6da7fb75badb8d0bd09df6fbd5f719b3bee579ae69bb9feee7ddbdb6ee79be7e0b34d697b8fad8ceb633ad8ceb7db19b47b43b3fd6efdd9dd9befdeb77ef5b667bf765f657bf7add6eb7abf97f2b41fadd6eb7dbadf6d93d91cd7ca9eb72b15795dcd8fd8dcd37df6db4d341bc19edb4d358bda75b62719df7bec66c3efb19bed85c674b60fadde3dc3e8fd6ee1d81d7fee1eb770ebef70efbedd6ef1d7bd79d77c57df75badeafe5f9ed05df6fb35729fad9ec87c53cd37df575d73edb4d3417c1669ab8e233dadf94dd95adbad7ad394ee6b3eb2e7b3df8d63cf72b3de039eca6b0e7bbc729b8e567b40f4073ff2994ca652e5329dcca7db2994ca77329f6cd37df6db4d3415c1669a69aafeaeeadeaceabeaaea9ea8ea7ea6ea5ea4ea3ea2ea1ea0e9fe9ee9de9ce9be9ae99e98e97e96e95e94e93e92e91e90e8fe8ee8de8cf8ce8be8af78e89e88e87e2be86e85e84e83e82e81e80e7fe7ae72e69e51e4ae42e28e69befa7ee7df6da69a09e0b34d := by decide +kernel
theorem a2 : Q 16 0x21de390e773ef3df3cea8eeceff6e75c873b77b733bef2190e73e71dd21b0f2de6fe6de6be5fe4de9712e43cdbefd4c86e90d9fd83d69d3ddd75d2ef75d74d34d37df6db4d3435c1669b34f4d6e9adf6e67e65f05c675b98f98797fb87c67c67c1788f8ef88795d6ee1fc6e9f2badcaeb75b3da5fa5bd6fb72bbc7adb33d6f57cf6b0f2b977add6fc65bf5b3d8db9a6fbedb6db69a685f82cd365be59e995f957a6e1e9d0f94fbf794793f937d0f92fc67927b87bc7bf791fb87d1f91790fb874c7b87c67c67d0f87fb87bf7b87f1dc3dfbe87dfbdc39ed2bee1ceffc65afa1e7b1af34d3198fdf6db4d342dc1669b79f4e0f80e901e33bee41c078cf79f1ffbaf1ee8ba5e0bc77e87caef1f19ed7a1fe39580f19e5778e03ede87c73b3bb03f8d29ed7b4e033af45dd380f19ed7dbdd78df45dd380f19f05c69cd3797fdb6de5f3797cd0af059a6c6bcee33e31e2ff19e2de2be29e27e25e23e21e1fe0ddebdd1ef1f19e1dd9bd7fd63d27f69e1bee9cabf19c8bc67cd37df6db4d3429c1669a43867a67643a5874b0c86c37d92c872b85f21de3b0fb643bc771c2b90ef1e5770f2bbc7c67cddc3b8c872b21dfbdc39ed25d86c325ea3b0cf7ace69bb9feee7fb6dbb9e6f9b82cd3736fbad8ced633adc27d6fb79b84783fcdd6efded706f9bbf7d1fda773fbf7add6eb75badb33d6e0be5691f5badd6fb75beddef967d6e5631f2bb9c13c0f9a6fbedb69a684facfdf4d3605e03e9bef807a5ffee1dfdf43ee3efddfbdf9df7ee1df5ee1f47f43df3f19df1ee1ef1defdedee1f47ee1ee1f43debee1efdf47f69dcdee1efdefdefdee1cf690f70fdaf2b2c7d0f3d8c39a698cc7efb6da69a12e0b34d := by decide +kernel
theorem a3 : Q 24 0xa6d1c072bf4cefb767e039dbeecdc077df53b2f01cec8764faaed3aefa590ee3e91c9745e43a69a67783f19f4bee97ffa9bcfd34d371ed311abbb4df64b31fa4e63ef74e6334dba7f6db6e9cd107059a6de7b4eb9eb7eb5c063319b0d1744f39f5bb8701f6ee1ef1c0718ec3addc3bcbdc380eb75b7d9ed4fc07db7deaf8cfb6fbd5f3ddcec7ec5c66034598bd6cf63de69befb6da69a69a1fe0b34da6f1c072bf4f6c073b19d8780efbec1ebfc06a8f5ef5df5cf5bf5af4b0ea7d8743f38f4d34c5fd2337f778f6ffa69198cd87d6fd4dd4bc663311987d248e3cf6da69befb6da69a1ee0b34dbcfa580e961cefb63319a2ddc17d0f01e33b0c078cf2bbc7b5e87f8e56037db5f80fb75bacfadbeca6a4e330194ee9c0633ed8cfb653b980eb1ca65334de5ff6db731cdcc73731c1669a43abf21cec6756e439dbbdb21ceddaaf21cec864319b0d873bed8cd864b218ce53df720e4319dc7bc390c6633198cdd51f75dbef74e1dd75db99a69befb6db7336e60b34daa7b8f19d4f8cc66c3befedc2d875bbf7dd78af61d6efdc67dbbf7bc7edd4bbbfdfb8cdf75b7db0b8cfb75ba8fedd43cad45c663319f6c67dbedd3f94cc1c6653298e794ee653a7734df7db6dcc73731c3bf31cd34da6fbc761df78ce99d877de33edb0e774bf4aec3befa4fa4761b0c66c361df7f6f6796f31f28f1ef14efb84f7ef7776f7198cc66335b750f198ccdfcbfc67b31c7a3fa3734df7db6d34d0e7059a692c9745e8ba27a1f4592e17b39bf9b79af98793f45c4f92e0fdf9ddbc96cb75f25de3a2dadda1e96b5ea0e9fecbb9d0bd07d03cffc2d166ee5ee4cecbb9a2fb647e37fd3b9c2fb669befb6da69a1be0b34d34d := by decide +kernel
theorem a4 : R 32 1 0x43b27d57bcfaf7bcf21d53d2792c8734f2af79f1ae43cdc03bd390ef3fb76df6cf79f8ce43d1fcdf6ed7ed5c96ebe43b4fbcf21b4bb17ae3abfe6ef3c9664f79e49e3fe69befa69b6da69a21e0b34d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk B p11u2d0 p11u2d1 33 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem a0 : R 0 1 0x20e3fc7b8ef1ce37c6b8cf18e2fc5b8af14e27c4b88f10e1fc3b86f0ce17c2b84f08e0fc1b82f04e07c0b80f34df7db6d34d00e0b34d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [7, 16]⟩, ⟨.not, [14]⟩, ⟨.or, [18, 17]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12157898859776573371 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩
theorem lower14 (s : ℕ) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12157898859776573371 : ℕ).testBit (tableIndex x)) s) : 14 ≤ s := by
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h9 : b ≤ 9
  · apply ExactFront.close9u4
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 4; omega,run⟩
  ·
    by_cases h10 : b ≤ 10
    · apply ExactFront.close10u3
      exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
    ·
      apply ExactFront.close11u2
      exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩

end PEqualNP.Outside.V_meta_127669__k14

theorem PEqualNP.Outside.V_meta_127669__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12157898859776573371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12157898859776573371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127669__k14.upper14, PEqualNP.Outside.V_meta_127669__k14.lower14⟩
