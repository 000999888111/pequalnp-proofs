import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_128906__k13_aux

def readPacked : List Nat → Nat
  | [] => 0
  | w :: ws => w + (readPacked ws <<< 60)

namespace Step128906Sens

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
def full : Nat := 18446744073709551615
def target : Nat := 17361517305112413189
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
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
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
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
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
def rows (w : Nat) := grid 128 * clip w
def diagonal (w : Nat) := (grid 127 * clip w) &&& grid 128
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 128 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/128
  let p:=j % 128
  have hp : p<128 := Nat.mod_lt _ (by decide)
  have pos : 128*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 128 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 128 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 128*q+0 = 127*q+q := by omega
      rw [align,tileBit 127 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 128 (fun _=>clip w) 64 := by simp [rows,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 128 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<128) :
    (rows w).testBit (128*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 128 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (128*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 128 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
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
  let q:=j/128
  let p:=j % 128
  have hp0 : p<128 := Nat.mod_lt _ (by decide)
  have eq : 128*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 128 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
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
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 128 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (128*q+r)=v.testBit r ∧ (cols v).testBit (128*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 128 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 128 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (128*q+r) = true ∧ (except w (difTable ws)).testBit (128*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (128*q+r) <;> cases b : (except w (difTable ws)).testBit (128*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (128*q+r) = true := by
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
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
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
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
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
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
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
  let nd := decide ws.Nodup
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2) then none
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
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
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
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def edges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 1024
    let tail := s >>> 10
    if code < 768 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-768]?.getD 0) && edges book next width ts tail
theorem edges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact later _ _ (of_decide_eq_true found)
      · exact ih rest _ tail
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact packedHint_sound cut
      · exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next width (Fused.children s) data
theorem rowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next width s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact edges_sound past steps t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 256-1]?.getD 0 :: extras dictionary k (v/256)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ extras dict 5 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      rowOK book next width s (bits % (2^n)) && chunk book bank next width (start+1) len (bits >>> n)
theorem chunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next width start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ rowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : i<n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private theorem rootCert : Matrix.binateClique roots [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446744069414584320] 8 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446744069414584320] (rootState 8 u).bin = true := rootCert
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [8, 10, 11]) run (by decide)
    have drops : successiveDrops target 0 [8, 10, 11] = 2 := by decide
    rw [drops] at bound
    by_contra! small
    have power : (2 : Nat)^u ≤ 2^(1 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
end MorningSuffix
end Step128906Sens
namespace Step128906Sens.B10
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0xb7,0x137,0x157,0x167,0x16b,0x73cb28,0xb28800,0xc38608,0xc71440,0x1960800,0x2a28800]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 12 1 8 #[0xfe]
def book1 : Codebook := ⟨[], #[0x17,0x1f,0x27,0x2b,0x2f,0x33,0x37,0x3b,0x47,0x4b,0x53,0x57,0x63,0x67,0x6b,0x73,0x87,0x97,0x9b,0x9f,0xa3,0xa7,0xaf,0xb3,0xb7,0xbb,0xc3,0xc5,0xcb,0xdb,0xe1,0x107,0x10f,0x117,0x11b,0x123,0x127,0x12b,0x12f,0x133,0x13b,0x143,0x147,0x153,0x163,0x16b,0x185,0x1a1,0x207,0x20b,0x213,0x223,0x22b,0x243,0x24b,0x253,0x263,0x283,0x28b,0x2c3,0x341,0x73cb28,0xb28800,0xb28808,0xb28840,0xc38608,0xc71440,0xc71648,0xd3cb28,0x1575960,0x1775960,0x1960800,0x1960808,0x24d1440,0x273cb28,0x2a28800,0x2a28808,0x2e38400,0x2e38608,0x3860800]⟩
def words1 : Array Nat := #[0xff00ff00ff00ff,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaaaaaa00000000,0xcc00cc00cc00cc00,0xcccccccc00000000,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xfafafafafafafafa,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffff000000000000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xffffff00ffffff00,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000]
def page1 := pageBank words1 11 25 13 #[(readPacked [0xfe27f0ff85fc1fd,0xc8fe3ff1bd8dfc5,0xbfccfe5ff2bf93f,0x7ff3bf9]),(readPacked [0xfea7f4bfa3fd0fe,0x13f6c7f5ffadfd5])]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x3b,0x43,0x47,0x4b,0x4f,0x51,0x53,0x57,0x5b,0x61,0x63,0x65,0x67,0x6b,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa1,0xa3,0xa5,0xab,0xaf,0xb3,0xc1,0xc3,0xc5,0xc7,0xcb,0xe1,0x103,0x107,0x10b,0x10f,0x113,0x117,0x11b,0x121,0x123,0x125,0x127,0x12b,0x133,0x141,0x143,0x145,0x147,0x149,0x14b,0x153,0x163,0x181,0x183,0x185,0x189,0x191,0x193,0x1a1,0x1c1,0x1c9,0x203,0x207,0x20b,0x213,0x223,0x241,0x243,0x281,0x283,0x289,0x2c1,0x301,0x305,0x309,0x311,0x341,0x381,0x403,0x601,0x628800,0x628840,0x638b28,0x63aa28,0x73cb28,0x73d960,0x73db68,0x73ea28,0x828608,0x82a208,0x861440,0x863040,0xb28400,0xb28800,0xb28808,0xb28840,0xb28848,0xb2a000,0xc38308,0xc38608,0xc38628,0xc38648,0xc39648,0xc3a208,0xc71140,0xc71440,0xc71448,0xc71648,0xc79648,0xd38608,0xd3c308,0xd3cb28,0xd75140,0x1460800,0x1575960,0x173cb28,0x1775960,0x177db68,0x1960800,0x1960808,0x1b68800,0x2228800,0x24d1440,0x24d3040,0x26d9648,0x273cb28,0x27bea28,0x2a28400,0x2a28800,0x2a28808,0x2a28840,0x2a2a000,0x2a68800,0x2e28800,0x2e38400,0x2e38608,0x2e38628,0x2e38b28,0x2e3aa28,0x2e3cb28,0x3860800,0x3860808,0x3a68800]⟩
def words2 : Array Nat := #[0xff00ff,0x55555555,0xff000000ff,0xf000f000f000f,0x55005500550055,0xf000f000f000f0,0xff00ff00000000,0xff00ff00ff00ff,0x8800880088008800,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaaaaaa00000000,0xaaaaaaaaaa00aa00,0xaaffaaffaaffaaff,0xcc00cc0000000000,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xcccccc00cccccc00,0xcccccccc00000000,0xcccccccccc00cc00,0xccffccffccffccff,0xeeeeeeeeaaaaaaaa,0xf000f00000000000,0xf000f000f000f000,0xf0a0f0a0f0a0f0a0,0xf0f00000f0f00000,0xf0f0a0a0f0f0a0a0,0xf0f0f000f0f0f000,0xf0f0f0f000000000,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0f000f000,0xf0fff0fff0fff0ff,0xfa00fa00fa00fa00,0xfaaafaaafaaafaaa,0xfafafafa00000000,0xfafafafaaaaaaaaa,0xfafafafafafafafa,0xfcf0fcf0fcf0fcf0,0xff00cc00ff00cc00,0xff00ff0000000000,0xff00ff00aa00aa00,0xff00ff00f000f000,0xff00ff00ff000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff00000fff00000,0xfff0fff000000000,0xfff0fff0f0f0f0f0,0xfff0fff0ff00ff00,0xfff0fff0fff0fff0,0xfffafffafffafffa,0xffff000000000000,0xffff0000ff000000,0xffff00ffffff00ff,0xffffaaaa00000000,0xffffaaaaffffaaaa,0xffffcc00ffffcc00,0xffffccccffffcccc,0xffffff0000000000,0xffffff00ff00ff00,0xffffff00ffff0000,0xffffff00ffffff00,0xffffffff00ff00ff,0xffffffffaaaaaaaa,0xffffffffcc00cc00,0xfffffffff000f000,0xfffffffff0f0f0f0,0xfffffffffafafafa,0xffffffffff00ff00,0xffffffffffaaffaa,0xfffffffffff0fff0,0xffffffffffff0000,0xffffffffffffaaaa]
def page2 := pageBank words2 10 179 23 #[(readPacked [0x0bf6400fe8001fd,0xe8003fd8605fa00,0x00bfa0013f5a827,0x3f4403fe8806fd0,0x8c08fd1611fa282,0x11fa3423f46046e,0x1e]),(readPacked [0x23f4a847e9108f5,0xe9c08fd3411ba68,0xe11fa8823f4f847,0x3f5a847eaa08fd4,0xc208fd7611fadc2,0x11fb1823f61847e,0x90]),(readPacked [0x23d4b847acb08fd,0xf110af62213ecf4,0x615f49c2bea4057,0xff8f85ff110bf68,0x430bfa4e17f5202,0x19fcd433f88867b,0x90]),(readPacked [0x33e93867d480cde,0xd480dfe221bed0c,0x01ffb203bf9386f,0x7d80087f1110f60,0x4611fe4e23fc544,0x23ec6847da408ef,0x38]),(readPacked [0x47d9388fb1f11f6,0xb3511f65423eca0,0x623ecec47d9b88f,0x7da308fb4411f68,0x4811d69623ed204,0x29ecd44fd80097b]),(readPacked [0x5bd9a8aff2715fe,0xf0018fe902dec00,0xe35fc7c6bf800cf,0xbfa18d7f371afe4,0x2f1ade8c35fd146,0x35bcd46b7980d6f,0x82]),(readPacked [0x6ff9a8d77481ade,0xf001dfe76397c00,0xe3ffc9c7ff800f7,0xdfa18fbf351ffe5,0x4320fe0041fd187,0x49fc9c8ff8010ff]),(readPacked [0x9ff80137f2725fe,0xf3027fe5e4ffca8,0x64ffd049ff9b93f,0xbfa593ff4827fe8,0x462afe6a55fccca,0x57fd20ab7a4153f]),(readPacked [0xbbf8016ff462cfe,0xf462ffe865ffc00,0xa637d18c3fa1987,0x7f801a7f3532fe6,0x4335fe766bfcdcd,0x6efc00dbfa59aff,0x86]),(readPacked [0xe7f641c5f0038be,0xf483bfe0075fc00,0x081fc00fff801f7,0xbf6320ff4341fe0,0x4743fe8c87fc010,0x8dfd250ffa421ff,0x90]),(readPacked [0x33f80257f0047fe,0xf003fde9086fc01,0xa396cf46bda420e,0xbd8014fb3d27f67,0x3d37b67a6becf4a,0x7bed0cf7d801e7b,0x8c]),0x10cefe9d93fd483df6]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x43,0x45,0x47,0x4b,0x4f,0x51,0x53,0x61,0x63,0x65,0x83,0x85,0x87,0x8b,0x8d,0x8f,0x93,0x97,0x9b,0xa1,0xa3,0xab,0xc1,0xc3,0xc5,0xc9,0xe1,0x103,0x105,0x107,0x10b,0x113,0x121,0x123,0x141,0x143,0x145,0x149,0x181,0x183,0x185,0x189,0x1a1,0x1c1,0x203,0x241,0x281,0x301,0x73c900,0x73cb28,0x73eb28,0xb28800,0xb28808,0xb28840,0xb28848,0xb38c00,0xc38308,0xc38608,0xc38b28,0xc39648,0xc3a208,0xc3aa28,0xc71140,0xc71348,0xc71440,0xc71648,0xc79648,0xd3c308,0xd3cb28,0xd3d348,0xd3db68,0xd75148,0xd75348,0xd79648,0xd7db68,0x134b860,0x1575960,0x15f3860,0x1671960,0x1673860,0x1675960,0x173cb28,0x173db68,0x1774908,0x1775960,0x177db28,0x177db68,0x17f3860,0x1960800,0x1960808,0x1b28808,0x1b68800,0x1b68808,0x1b68848,0x24d3040,0x25d5140,0x26d9648,0x26db248,0x273cb28,0x27bcb28,0x27bea28,0x27bea68,0x27beb28,0x2a28800,0x2a28808,0x2a28840,0x2a28848,0x2a68800,0x2a68808,0x2a68848,0x2b28800,0x2e28800,0x2e28808,0x2e38108,0x2e38308,0x2e38400,0x2e38608,0x2e38628,0x2e38648,0x2e38b28,0x2e38c08,0x2e39648,0x2e3aa28,0x2e3cb28,0x2e78400,0x2e79648,0x3860808,0x3960800,0x3a68808,0x3a68848]⟩
def words3 : Array Nat := #[0x5555,0xf000f,0x550055,0xff00ff,0x5050505,0x50505050,0x55005500,0x55555555,0xff000000ff,0xff00ff00ff,0x5000500050005,0xf000f000f000f,0xf000f00ff00ff,0x55005500550055,0x55005555555555,0xf000f000f000f0,0xff00ff00000000,0xff00ff00ff00ff,0xff00ff55ff55ff,0x8800880088008800,0x8888888888888888,0x88ff88ff88ff88ff,0xa0a0a0a0a0a0a0a0,0xa0f0a0f0a0f0a0f0,0xa0ffa0ffa0ffa0ff,0xaa00aa00aa00aa00,0xaaaaaaaa00000000,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaffaaff,0xaaaaaaaaffffffff,0xaaaaaaffaaaaaaff,0xaaafaaafaaafaaaf,0xaafaaafaaafaaafa,0xaaffaaff00000000,0xaaffaaff00ff00ff,0xaaffaaffaaffaaff,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xcccccc00cc00cc00,0xcccccc00cccccc00,0xcccccccc00000000,0xcccccccccc00cc00,0xccccccccccffccff,0xcccfcccfcccfcccf,0xccffccff00ff00ff,0xccffccffccffccff,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0a0a0f0f0a0a0,0xf0f0f000f0f0f000,0xf0f0f0f000000000,0xf0f0f0f000f000f0,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0f000f000,0xf0f0f0f0f5f5f5f5,0xf0fff0ff00ff00ff,0xf0fff0fff0fff0ff,0xfa00fa00fa00fa00,0xfafafafa00000000,0xfafafafafafafafa,0xff00cc00ff00cc00,0xff00ff0000000000,0xff00ff00aa00aa00,0xff00ff00f000f000,0xff0fff0fff0fff0f,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff00000fff00000,0xfff0fff000000000,0xfff0fff0ff00ff00,0xfff0fff0fff0fff0,0xffff000000000000,0xffff0000ff000000,0xffff0000ffff00ff,0xffff000fffff000f,0xffff00ffffff00ff,0xffff8800ffff8800,0xffffaaaa00000000,0xffffaaaaffffaaaa,0xffffaaffffffaaff,0xffffcc00cc00cc00,0xffffcc00ffffcc00,0xffffccccffffcccc,0xfffff000f000f000,0xffffff00ff00ff00,0xffffff00ffffff00,0xffffffff000000ff,0xffffffff000f000f,0xffffffff00550055,0xffffffff00f000f0,0xffffffff00ff00ff,0xffffffffaaaaaaaa,0xffffffffaaffaaff,0xfffffffff000f000,0xfffffffff0f0f0f0,0xfffffffffafafafa,0xffffffffff00ff00,0xffffffffffaaffaa,0xffffffffffff0000,0xffffffffffff00ff]
def page3 := pageBank words3 9 304 31 #[(readPacked [0x000017e800001fd,0x02a09fa01740ff4,0x0d027e801704fd0,0x3409ba006813740,0xe027e801b04fdc4,0xa09ea007413f400,0x827ae22504d5004,0x09fa00c01374015,0x7a]),(readPacked [0x025025e803f047d,0x0ba09fa014013f4,0x2e023e806004fd0,0xba08fa017411f40,0x6027a804b04bdc4,0x00bfa015013d401,0x037e805d05fd000,0xffa00201ff4004]),(readPacked [0x00a847c805d07fd,0x03411f2005c23e4,0x18047e802508f50,0x6c11fa00d021f40,0xe847e803808fd00,0x811fa010c23f401,0x843e804808fd008,0x11fa015c23f4024,0xc0]),(readPacked [0x031047e806108fd,0x4ba10fa018c23f4,0x2a047a8062087dc,0xa011f2007823e40,0xe84fe803009dd00,0x013fa017427f401,0x056e80000afd00c,0x19fa00002ff402b,0x34]),(readPacked [0x013867a80250cf5,0x06019da00a833f4,0x1f867e80340cfd0,0x8c19fa011432f40,0x8067e80490cfd00,0xa19fa016433f402,0x065e80640cfd00b,0x19da01083374026,0x74]),(readPacked [0x02a067a802d0cf5,0x0601dba000037f4,0x1e877e80340efd0,0xc01dfa01743bf40,0x9086e80000ffd00,0x421fac0484334d0,0x087e802410fdba2,0x22fa00bc43d402e,0xba24]),(readPacked [0xe8a897c802411fd,0x82e25fb74544be5,0x0c097edd1712f96,0x3425ba94684b540,0xd096ae21a12dd90,0x425b2f4684be578,0x096cdd1a12f97a3,0x25fa00844bf6e8d,0x44]),(readPacked [0xe92897ab02512d5,0x04a25eb74944bd5,0x18096ee22512d5c,0x6025baf4c04b75a,0x8096e803012dd92,0x025bb7cc04b76e9,0x895ec83012cdc06,0x25fa00c84bf6818,0x7a68]),(readPacked [0x01a897edd34127d,0xa6c25fa00d84bf4,0x9e097ebd3b12ddb,0x7a25fb24f44bf5e,0x0896e804012ddba,0x224fb75204bf702,0x897e804a12bdba9,0x25fa016c4bf4027,0xc0ba]),(readPacked [0x030897ee15d12fd,0x0ac25bb897449f4,0x97897ab02f12d50,0x5e25eb74bc4bd5e,0x8895ad43012d5c0,0xc25ab50f44bd6a1,0x097ad44912b5007,0x25f381504bd6eaa,0x42]),(readPacked [0xe92097cbd2412f9,0xaa025f340f44be6,0x928a79000013fdb,0xba2af4f49457c9e,0x28bf9000016fdc4,0xa2ef574d05de9e9,0x0cfe802418fdc4b,0x35e401706b74000,0x7a4a]),(readPacked [0xea40d7d623d1ada,0x4ba34b5897469ea,0x2e8e3d3d251bf2c,0xc43bfa000077f71,0x0107e80001ffd00,0x047fa00908bf400,0x126e802524f5000,0x49fa00c493f4018,0x68]),(readPacked [0x024127e803d24fd,0x00049fa012493f4,0x30127e805d24fd0,0x5e49ea018893f40,0x892db005424f500,0x84aec00c897da81,0x92eb003625f6c06,0x4b6d752097db11e,0x94]),(readPacked [0x03092fb005c25f5,0x09c4b6d897495d8,0x2512cb004725d60,0xc04bac0158975b1,0xe92ab006225d6c4,0xc51ac00f49bdb12,0x14fb003d29f600a,0x57ec0188a758030,0x7a]),(readPacked [0x000177ee25d2b76,0xa6861dd74d0c1f8,0x26986ee034306e7,0x9a637a0170c3740,0xe99f7006232fe00,0x86bfa0180cfb801,0x9bbf625d367e00b,0x73fa00f4dfb802e]),(readPacked [0x02e1efe804d3dfd,0xa9290fc01751df8,0x2e247e805948fdb,0x9a937a013122f40,0xea51f005d4a3e00,0x09bfa017537f712,0x2aff000051fd00c,0xb1fa017559f8000]),(readPacked [0x0002d7e800059fd,0x0bab9fa000173f4,0x2f2efe80605cfd0,0xc4c3fc00017bf40,0x12e3e800065fd00,0x2bafd898175f803,0x25de80004bbdc4c,0xacbc000132f4031,0xba]),(readPacked [0x02e17fae25d575e,0x4a861ad5124c2d8,0x2998db003e31b6c,0x927b6c00f8f7d80,0xa1efb00533df6a8,0xa7dec0124fadb12,0x1f6b00603ef600b,0x916c0188fb58024,0xa892]),(readPacked [0x029a4db5d5448f6,0x000a5ed755124d8,0x2e2a7a806053f60,0xa6a16d897551d80,0xe927c806253d600,0xa4be4017493e401,0x9efd005d32faa07,0xa0f58940f7e8027,0xc4ba])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x15,0x17,0x19,0x1b,0x23,0x25,0x27,0x2b,0x31,0x33,0x43,0x45,0x4b,0x4f,0x61,0x63,0x65,0x83,0x85,0x87,0x89,0x8b,0x91,0x93,0xa1,0xa3,0xa5,0xc1,0xc5,0x103,0x105,0x109,0x141,0x181,0x301,0xb28808,0xb28848,0xb38c00,0xc38608,0xc79648,0xd3cb28,0xd75348,0xd79648,0xd7d348,0xd7db68,0x15f3860,0x1774908,0x1775960,0x177db28,0x177db68,0x17f3860,0x1960808,0x1b28808,0x1b68808,0x1b68848,0x27bea68,0x27beb28,0x2a28808,0x2a28848,0x2a68800,0x2a68848,0x2b28800,0x2b28840,0x2cf3860,0x2dbea68,0x2e38608,0x2e38628,0x2e39648,0x2e79648,0x2e79668,0x3860848,0x3a68808]⟩
def words4 : Array Nat := #[0xff00ff,0x5050505,0x50505050,0x55505550,0x55555555,0xff00ff00ff,0xf000f000f000f,0xf000f00ff00ff,0xf000f000f000f0,0xff00ff00000000,0xff00ff00ff00ff,0x8888888888888888,0x88888888cccccccc,0x88ff88ff88ff88ff,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0ffa0ff,0xa0a0a0a0f0f0f0f0,0xa0a0a0a0f5f5f5f5,0xa0f0a0f0a0f0a0f0,0xa0ffa0ffa0ffa0ff,0xaa00aa00aa00aa00,0xaa00aa00aaffaaff,0xaa00aa00ff00ff00,0xaa0faa0faa0faa0f,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaffaaff,0xaaaaaaaafafafafa,0xaaaaaaaaffaaffaa,0xaaaaaaaaffffffff,0xaaaaaaffaaaaaaff,0xaaaaaaffaaffaaff,0xaaafaaafaaafaaaf,0xaafaaafaaafaaafa,0xaaffaaff00000000,0xaaffaaffaaffaaff,0xcc00cc00cc00cc00,0xcc0fcc0fcc0fcc0f,0xccc0ccc0ccc0ccc0,0xcccccccccc00cc00,0xccccccccccffccff,0xcccfcccf000f000f,0xcccfcccfcccfcccf,0xccffccffccffccff,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0a0a0f0f0a0a0,0xf0f0f0f000000000,0xf0f0f0f000f000f0,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0f000f000,0xf0f0f0f0f5f0f5f0,0xf0f0f0f0f5f5f5f5,0xf0fff0ff000f000f,0xfa00fa00fa00fa00,0xfafafafafafafafa,0xff00cc00ff00cc00,0xff00ff00ff50ff50,0xff0fff0f000f000f,0xff0fff0fff0fff0f,0xfff00000fff00000,0xfff0fff0ff00ff00,0xfff0fff0fff0fff0,0xffff000000000000,0xffff0000ff000000,0xffff0000ffff0055,0xffff0000ffff00ff,0xffff000f000f000f,0xffff000fffff000f,0xffff00ffffff00ff,0xffff8800ffff8800,0xffffaaaaffffaaaa,0xffffaaffffffaaff,0xffffcc00ffffcc00,0xffffccccffffcccc,0xfffff000f000f000,0xffffff00ff00ff00,0xffffff00ffffff00,0xffffffff000000ff,0xffffffff00050005,0xffffffff000f000f,0xffffffff00f000f0,0xffffffff00ff00ff,0xffffffff55005500,0xffffffffaaaaaaaa,0xffffffffaaafaaaf,0xffffffffaafaaafa,0xfffffffff0f0f0f0,0xfffffffffafafafa,0xffffffffff00ff00]
def page4 := pageBank words4 8 222 39 #[(readPacked [0x780bc80540c0179,0xa010854067402a0,0x1501d900502a03a,0x6402a0a80bc8037,0x83202f365505405,0xca805424017500a,0x509005540201200,0x1fd00a84e02eb65,0x2a1880be80002e0,0x03fa01510004f40,0xb0]),(readPacked [0xa00be805754017d,0xa01510804f402c2,0x2c01d500a85002e,0x540251b80fa804a,0x89402ea0000e007,0xfc80541a017900a,0x511c05e40239b80,0x2fd00004805ea01,0x2caa013e8000590,0x9fa0164140df40]),(readPacked [0x602bc80000705fc,0x200003417c402c8,0x0f0579005e1e0af,0xe40000882fc8059,0x22a0af200f85417,0xfc805915055900b,0x005c17640000b82,0x5f500b2320af200,0x2c9202ba803e240,0x0aea01649015540,0xb24e]),(readPacked [0x882be802f2c057d,0xa0000c815f402c9,0x3905fd00b2680af,0xf40001e82be8000,0x0800a7a00fcf815,0xbe805940053d000,0x014c15f40002602,0x57d00b2ae0afa00,0x002602ae8059580,0x0bda01653415740,0x66]),(readPacked [0xf02fa80003805f5,0xa0128fc14d40251,0x1b05f900b2940ae,0xe40000e02fc8000,0x05c0bf201647415,0x3e8059470579000,0x513019740002a03,0x7f500a82a0ff201,0x2a1f83be8054240,0x0f6a0000e01f540,0x947e]),(readPacked [0xa043e80544a07f5,0xb50542c27640002,0x2b09c500562a13a,0xe402a1584fa802c,0x84614f201508c27,0xfcd42f0f0b7900a,0x44542f7402a0985,0xbd100422a17b201,0x1f0a85ecb724150,0x17a36550542d66a,0x6e562a]),(readPacked [0x205cad42b150bd1,0xb6550902d540201,0x2c0bcda85e5816b,0xf402a20059eb72f,0x09617ba0001582f,0xca80544c0b5d000,0xe0b42e5651f9605,0xbb500706e17aa00,0x1f9c05caca3f370,0x17aa0150e02f540,0xae70]),(readPacked [0x085fcd44a3f0b35,0x20158842fe402a1,0x370ef900a85c17f,0xf40002a077c8000,0x00025f200000043,0x7c80002b13f5000,0x014057f40002a0a,0x5d900b2842b3a00,0x00000b7e8052371,0x31fa0001645b740]),(readPacked [0x00d5e8059241ad5,0xa0001307f740002,0x3f20fd00004841e,0xd400025107a8000,0x24847aa0000ac87,0xfe80004023bd00b,0x01308f740002891,0x3d500945a476a00,0x251f91da8000382,0x49ea01510090d80,0xa0]),(readPacked [0x9122ad954402416,0xa016508925402ca,0x5026f50000004be,0x740000014fe8000,0x09c59ba0114fcb2,0xde8000422c9d000,0x0000d7f40002416,0x7bd008a7e6f7a00,0x00001d7e8000423,0x7e7a000140f2f40,0xa88a]),(readPacked [0x027fe80000043fd,0xa00000143f40000,0x0055fd0000b0a5f,0xf40002a273e8000,0x0a8a0fa00015d39,0x5e80005441bd000,0x015d0af40002a21,0x4bd00b2a8847a00,0x002a225e8000504,0x773a000140ef740,0x88]),(readPacked [0x8157a80004c459d,0xa0000ecab540002,0x512bf500006057e,0xd800024975b0000,0x2706fac00fce0de,0x4b00543f383600b,0x50f8e35801f9f1c,0xe360000a471aa01,0x0028257ad44a3f3,0x35f20000dc6be40,0xa8]),(readPacked [0xa0efc8059541a79,0x20000dc7be40001,0x5420f90000a83df,0xe40001190fc8000,0x05643e200014887,0xf88054232279000,0x50908fc401b9211,0x3d9006e5847b201,0x2a1791bc80542c2,0x47f200dcd88f640,0x7e6e]),(readPacked [0xf91bc80003723f9,0x20001508fe402a1,0x5423790000b047f,0xc401b9591f88059,0x46e47e20150ac8f,0x5900544a23f1009,0x6550b9e80231b92,0x8f90000906ff201,0x24a39bd90000544])]
def book5 : Codebook := ⟨[], #[0x7,0xb,0xd,0x13,0x15,0x23,0x25,0x2b,0x33,0x43,0x45,0x47,0x49,0x51,0x53,0x55,0x61,0x65,0x83,0x85,0xa1,0xc1,0x181,0x2a68848,0x2dbea68]⟩
def words5 : Array Nat := #[0xff00ff,0x55055505,0x55555555,0xf000f000f000f,0xf000f000f000f0,0xff00ff00af00af,0xff00ff00ff00ff,0x88888888cccccccc,0xa0a0a0a0f0f0f0f0,0xa0a0a0a0f5f5f5f5,0xa0f0a0f0a0f0a0f0,0xaa00aa00aa00aa00,0xaa00aa00aaffaaff,0xaa00aa00ff00ff00,0xaa0faa0faa0faa0f,0xaaaaaaaaaaffaaff,0xaaaaaaaafafafafa,0xaaaaaaaaffffffff,0xaaaaaaffaaffaaff,0xaaafaaafaaafaaaf,0xaafaaafaaafaaafa,0xaaffaaffaaffaaff,0xcc00cc00cc00cc00,0xcc0fcc0fcc0fcc0f,0xccffccffccffccff,0xf0f00000f0f00000,0xf0f0a0a0f0f0a0a0,0xf0f0a0a0f5f5f5f5,0xf0f0f0f0f500f500,0xf0f0f0f0f5f5f5f5,0xfafafafafafafafa,0xff00cc00ff00cc00,0xff0fcc0fff0fcc0f,0xfff0fff0fff0fff0,0xffff000000000000,0xffff0000ff000000,0xffff0000ffff00ff,0xffff000f000f000f,0xffff00ffffff00ff,0xffffccccffffcccc,0xffffff00ff00ff00,0xffffffff000f000f,0xffffffff00f000f0,0xffffffffaaaaaaaa,0xffffffffaafaaafa,0xffffffffff00ff00]
def page5 := pageBank words5 7 75 38 #[(readPacked [0x7c0756c24170115,0xf002c1b01790080,0x50702f800001c0b,0x3f40030100fe001,0x08c100df0017040,0x80ff00280403f40,0x402e08037100001,0x0e035900b8240de,0x1500905c0cd402e,0x740df6e241703]),(readPacked [0x800cd40002a037c,0xd40222003d5008c,0xe110379a08c880c,0x3790000500fe002,0x08c80125402e1b0,0xc10d402c2004d50,0x6c190c05d1b0a08,0x17071500b4301f6,0x158c807c1e56c24,0x7823c6c232007]),(readPacked [0x642fc40002e0a79,0x4402b190cd500b0,0xc2a0c7900645433,0xd59b8b094306402,0x000783be402e2c0,0x03fe40001e0ed90,0x40241710950000b,0x2314b5000080535,0x9500905c5a54028,0x8c805a540201a16]),(readPacked [0x945c5402c2a1775,0xf40002c18f5b8b0,0xc29271d0000b099,0x0160000b467d402,0x000a88356c23222,0x09ad402c2a28750,0x40000021d50000a,0x241039b8b05c414,0x5900b87849e402c,0xb05c53c402c2913]),(readPacked [0xa053c402c231479,0xc402c1915f100b0,0xc17165100b46457,0x65900b09058e6e2,0x08c7c5ac402c291,0xc58c402c2016d1a,0x1cf9b0a08])]
def book6 : Codebook := ⟨[], #[0x7,0xb,0x13,0x15,0x23,0x29,0x43,0x45,0x61]⟩
def words6 : Array Nat := #[0x55055505,0x55555555,0xf000f000f000f,0xff00ff00ff00ff,0x88888888cccccccc,0xaa00aa00aa00aa00,0xaa00aa00ff00ff00,0xaa0faa0faa0faa0f,0xaaafaaafaaafaaaf,0xaafaaafaaafaaafa,0xaaffaaffaaffaaff,0xcc00cc00cc00cc00,0xcc0fcc0fcc0fcc0f,0xccffccffccffccff,0xf0f0a0a0f5f5f5f5,0xf0f0f0f0f5f5f5f5,0xff00cc00ff00cc00,0xff0fcc0fff0fcc0f,0xfff0fff0fff0fff0,0xffff000000000000,0xffff000f000f000f,0xffffccccffffcccc,0xffffffff000f000f,0xffffffffaaaaaaaa,0xffffffffaafaaafa,0xffffffffff00ff00]
def page6 := pageBank words6 6 27 37 #[(readPacked [0x1c03e80060401d8,0x6a00382807c0000,0x140302340088181,0x00be002e0c04f16,0x400b86013a00002,0x02a04f80000d02f,0x13a504c44085400,0x00c0902f000b8b0,0x240bc00281204f0,0xc0a08818a8058]),(readPacked [0x1c0da201a100571,0xca8068401d64032,0x1817115500a0884,0x04a540302c2a6a0,0x10000c096a80005,0x822162381614093,0x683de702])]
def book7 : Codebook := ⟨[], #[0xd,0x45]⟩
def words7 : Array Nat := #[0x55055505,0x55555555,0xf000f000f000f,0xaa00aa00aa00aa00,0xaaafaaafaaafaaaf,0xccffccffccffccff,0xff00cc00ff00cc00,0xff0fcc0fff0fcc0f,0xffff000000000000,0xffff000f000f000f,0xffffccccffffcccc,0xffffffff000f000f,0xffffffffaaaaaaaa]
def page7 := pageBank words7 5 7 36 #[(readPacked [0x0302140060401d0,0x23400c070254907,0x0000802d400b0a0,0x090815b09050230,0xd])]
def book8 : Codebook := ⟨[], #[]⟩
def words8 : Array Nat := #[0x55555555,0xff0fcc0fff0fcc0f,0xffff000000000000]
def page8 := pageBank words8 4 1 26 #[0x3020114]
end Step128906Sens.B10
namespace Step128906Sens.B10
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book8 page8 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer8
end Step128906Sens.B10
namespace Step128906Sens.B10
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book7 page7 page8 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x00c0400c000f000,0xc0005000c04050]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 1 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer8.safe c0) (chunkSafe Layer8.safe c6))
end Layer7
end Step128906Sens.B10
namespace Step128906Sens.B10
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book6 page6 page7 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x130503e00000000,0x4030140ac020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x058380a0018380a,0x400a0070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x501b70701b8380a,0xc2006c0c0105170,0x60983014]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x02c0c0560183014,0x180046c20030290,0x18000d806018260,0xc03000180405]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 3 (readPacked [0x02c000f60602814,0x60983014c07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer7.safe c0) (chunkSafe Layer7.safe c6)) (appendSafe (chunkSafe Layer7.safe c12) (appendSafe (chunkSafe Layer7.safe c18) (chunkSafe Layer7.safe c24))))
end Layer6
end Step128906Sens.B10
namespace Step128906Sens.B10
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x82e0b82e0b8788c,0x81e0782e0b8ae0b,0x12c481960780e07,0x018281ec0712c03,0xac5406715017806,0x6260280c07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x10e260381006028,0x303810cc4c09034,0x0808cc5405402c0,0x80e0b81e0b87606,0x81e1184e0780607,0x01c4b05c0c19607,0xc27]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x0960b82e1d8288c,0x80e0b8060781e0a,0x05c143760b80e0f,0x13c1705c2705c17,0x0b8286ec1703c0f,0x0384e0781e0b82e,0x270903d8560b82e,0xae2b8ae2a12b09c,0xc0c465e200380b8,0xc0f03c1703c0f03,0xc0f05c0701c000a,0x303]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x9560180e240182c,0x8c0c0ac0f030101,0x01b61380e258282,0x32dc4f160380cc3,0x2184e1382e240d0,0x030105b00c00131,0x0709c0301c4700c,0xfc0301c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x0a6020be080185a,0x0405980e038001e,0x0f8805fc0415060,0xe0b82e1e1e22000,0xe0782e0782e0b82,0xc030603d81e0781,0x301]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x81e0381e060c882,0x82e0380e0780e07,0x0dc17050f180e07,0x01c2703c2703c07,0x0b8188cc1410c27,0x0780e0b81e0b876,0x0781e1184e0780e,0x0de201700c000a6,0x8e258962580e06]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x03c0c2860002814,0x03c0f15c0f01c07,0x0780e03896061bb,0x0181e0581e0780e,0x0f12c2b00c1411e,0xc0300c0300c2b01,0xc0300c0300c0012,0x1806200301e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x806018160180078,0x82e0782e1f81e07,0x00c0300c482ae01,0xc07cf00c1312c07,0x0302c03000dd804,0x0f05c3f03c0f00c,0x062581e0619300c,0x2e0181e01806018,0x1c0300c03060f18,0x1c0c19c0f05c070,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x03c0c2d60003814,0x03c0f15c0f01c07,0x1f806200401ec03,0xc0703c0c2d54090,0xc0f03c5703c0f01,0x1800220081e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x8b81f8c62f8b836,0x0c0300053000c95,0x8c0300c0300c030,0x037601808280582,0x300c4700c0300c0,0x0f0c0015c0300c0,0xe01896178062589,0x617806038960185,0x6018902f8060180,0x6000b6018060180,0xc0f01c0712c0c3c,0xc0f03c3f02c0f01,0x300]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x87e0780e0b81882,0x81e0380e0b81e0b,0x12c0c1006580607,0x0384e061bb09c48,0x078160781e0380e,0x03100300f60181e,0x07028c62806819c,0x6000c608]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x02051806018001e,0x2581878c0300044,0x0581e0381e0380e,0x0c4160181e0787e,0x0f05c3f03c0705c,0x0303c0f01c0705c,0x0e0380e138186ec,0x060781e0581e078,0xc1b000298]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 3 (readPacked [0x80e0781e0780078,0x8061381e0380833,0x03c0701c0c41603,0x0106701c0703c03,0x0b82878c0301c07,0x1384e0786e0382e,0x60a0d61381e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c0) (appendSafe (chunkSafe Layer6.safe c6) (chunkSafe Layer6.safe c12))) (appendSafe (chunkSafe Layer6.safe c18) (appendSafe (chunkSafe Layer6.safe c24) (chunkSafe Layer6.safe c30)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c36) (appendSafe (chunkSafe Layer6.safe c42) (chunkSafe Layer6.safe c48))) (appendSafe (appendSafe (chunkSafe Layer6.safe c54) (chunkSafe Layer6.safe c60)) (appendSafe (chunkSafe Layer6.safe c66) (chunkSafe Layer6.safe c72)))))
end Layer5
end Step128906Sens.B10
namespace Step128906Sens.B10
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8061387e13848d2,0x8061784e0185e09,0x8260984e1380613,0x091a58060984e13,0x04c030fc2709c27,0x09c030bc2700c2f,0x09c1304c2709c03,0x1f87e1e2fb00c27,0x4d87e4d87e1f826,0x1f84e0184e0384e,0x3c5f61387e6587e,0x9b04c3f04c3f0fc,0x0309c270fc9b0fc,0x270fcdf0fc3f09c,0x36019360393096c,0x06018064d826019,0x61e1806018062d8,0x9c9b09c2709c270,0x9c030bc2704c030,0x4c1309c2700c9b0,0xc0309c2700c270]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x84e8d84e1213136,0x84e419061384e13,0x8260984e098484b,0x84e0185e1384e09,0x84e0185e1393641,0x09c27091b980613,0x0bc1300c270fc27,0x00c2700c2f09c03,0x09c2704c1309c27,0x13846138490ec03,0x09806139361384e,0x01936138061784e,0x0184e098261384e,0xe58060184e13806,0x070bc3304c3c2a2,0x9b04c0721c3f01c,0x0706c3301c070fc,0x0701c0708c1309c,0x2400c0706c3301c,0x0701c0701c070fc,0x4e138487657b01c,0x064184e1384e8d8,0x26138261218e139,0x4e1382603836098,0x4e4d90613806178,0x061784e13848018,0x9c2709c247d6038,0xbc1300c270fc270,0x0c2700c2f09c030,0x0c2704c1309c270,0xc0300c270]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x87e0980e4591064,0x1e6020164580601,0x00c0300c3f09c24,0x9184e13848784db,0x1f9361384e1384e,0x13806178260184e,0x0984e1f84e1e006,0x138260384e09826,0x5b16c582d60180e,0x0701c0316c0300c,0x061387e018003cc,0x0c3f00c00146038,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x9361384e13848dc,0x84e1f9960984e13,0x8260987e1387e6f,0x736138061380613,0x09c2726c2709c24,0x0fc2f09c3f37c13,0x04c1309c270fc27,0xc8c2700c2700c27,0x318060180603848,0x038c6038060180e,0x018060180603806,0x0322c882de0380e,0x8b01c8b01c0301c,0x1c6304c271c349c,0x1c0f08c2401c130,0x8c4b01c0709c070,0x1c1304c1301c0f0,0x6c0701c1b01c330,0x1c2704c1b01c0f0,0x8c0701c1b01c070,0x984e098210ec070,0x182601836038060,0x98261380e098260,0x180609836098260,0x180609806018260]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x84e4d93613848d2,0x87e6f84e1f85e09,0x8260984e1387e13,0x2208d84e1384e13,0x00c1322c8b00c8b,0x0d80e0184e083c3,0x038260980609806,0x0584e098260984e,0x098060980609830,0x0700c3f0f191826,0x0700c3f0fc3f0fc,0x3f09c2701c030fc,0x005ac8b09c3f09c,0x7e1f80e01916458,0x2c8b200a187e1f8,0xc3f0fc3f09c8b2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x806459162e0a046,0x00c8b011698b62d,0x00c0700c0706c07,0x01c0700c0701c07,0x4d930cbc0700c03,0x4d9364d9364c0ae,0x419300c02e4d936,0x4793e4193020046,0x384e1384e12373e,0x387e3d84e1f8f61,0x3806138260987e1,0x584e138a62d84e1,0x30fc3c1fc27092e,0x70ec1309c1309c1,0x308c2704c271dc2,0xb04c1309c1309c1,0x309c2704c1308c1,0xb04c130402b09c5,0xe2d8b6422ab04c3,0x60984e018260187,0xe13926138b62d8b,0x62d87]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x84e1384e12100e6,0x84e1f8f61387e3d,0x8060184e098261f,0x84e138a62d84e13,0x0bc270fc270e1a5,0x09c130fc270fc07,0x11c2704c2700c07,0x0a11b0f02f01c5b,0x138be1384e01910,0x2709c2709c246e6,0x5f09c3f1ec270fc,0x0309c2704c130fc,0x7b09c2714c8f09c,0x7e1f87e1f8f63c5,0xf6459164587e3d8,0xe61f84e1f84e1f8,0x4e1f84e3987e138,0x7e3d84e1f84e1f8,0xc6138f6138be218,0x909f09c270ec248,0x9c070cc270fc070,0x1c2704c1301c670,0xcc3f09c2704c030,0x309c0709c240]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x87e0980e1f80972,0x8ce09808518261d,0x84e0980e0380e1f,0x80e0380e0384609,0x826120660383617,0x80e0388e0380e03,0x09c27091a580e19,0x1ec270fc7b09c27,0x09c1304c3f09c3f,0x09c2714c5b09c03,0x1380e019100c143,0x270920984e2f84e,0x070fc3309c2709c,0x3f17c270fc7b09c,0x0700c2709c1304c,0x270903723c2700c,0x7e1f87e3d8f168c,0x16459161f8f61f8,0x7e1387e4587e3d9,0x7e138e61f84e398,0x4e1f8661387e138,0x76138be2187e3d8,0x9c2709c24786120,0xec270fc7b01c270,0x9c1304c3f09c3f1,0x4c5b09c0301c030,0x309c271]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x1e61f8b62d84828,0x16c5b0fc8b22c24,0x018062d8b62c2ab,0x4791e2d8b62d8b6,0x4587e1f87e4784e,0x8b22c27090f42d6,0x485ac580fc3f0fc,0x4e1380e0180e000,0x9c27091cd8062f8,0x4c270fc5309c270,0x9c0300c3f09c3f1,0x4c2704c1316c270,0x309c271]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x84e2f84e1203846,0x0fc53142f984827,0x16c3f14c3f0fc3f,0x0fc270fc5316c5b,0x09c3f14c270fc27,0x0fc270fc8f0f037,0x0fc270ec3f09c3b,0x22c2709c7b0fc3f,0x0384e1384e13849,0x138781d84e1f8f6,0x1f84e138260987e,0x1384e1f8a61380e,0x458b62f84e1f8a6,0x3f09c2709c27092,0x7b09c270fc7b09c,0x1304c3f17c270fc,0x2700c0309c2709c,0x2309c2714c8f09c,0x0e1384e1384e123,0x261f84e1387e3d8,0x7e1380603806098,0x9c8b2208d84e138,0x309c3f0fc270]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x87e1391645a1046,0x0fc7b1e2f984e1f,0x22c3f1ec3f0fc3f,0x0fc270fc7b22c8b,0x1cc3f09c730fc27,0x0fc270fc270fc27,0x0fc7b09c3f1ec27,0xf0c271ec2717c43,0x098261384e13848,0x3d84e1f8f60384e,0x1384e039161387e,0x1384e3d84e13916,0x0700c2709c98876,0x1309c2701c8b09c,0x0700c3f09c2701c,0x0304c030fc1304c,0x215ec2709c3f09c,0x0e0182603916098,0x260384e11806098,0x0e0182606096098,0x0e018260984e038,0x263982613826018,0x80d38260808e098,0x4c0304c0700c880,0x13c130404b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x87e1f84e1d87172,0x82613826138761f,0x8460d8482784e1d,0x8a61384e0984609,0x84e09826098e613,0x8261f8261387609,0x04c130424582023,0x09c1309c7301c13,0x04c0704c2701c13,0x00c0700c1304c73,0x0ec1304c3b0fc13,0x0387e1241304c13,0x1f80e1784e03806,0x1f84e038061f80e,0x138061382603806,0xcd878298b613826,0x8309c270ec07091,0x270fc3301c0709c,0x1300c1304c0709c,0xc309c270fc2700c,0x48161ee13848143,0x4e1f8f613878198,0x7e0184e098261f8,0x4e138a62d84e138,0xfc270fc3c4a1918,0x4c271dc270fc3f0,0x9c2716c2700c130,0xc3c16c5b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x84e0984e39820f0,0x84e098261380e09,0x82601826098e02d,0x8261d826098761f,0x09c2709c248c609,0x0bc2704c0309c9b,0x09c030bc2709c03,0x04c1309c2700c9b,0x00c2709c0309c27,0x8d84e138487c5a3,0x4b92e1384e1384e,0x0984e098486984e,0x1384e0185e13826,0x139364b84e0185e,0x1384e0984e0185e,0x13040a40508d806,0xf80c16b01c8024c,0x0e0190061820641,0x3c104001c20e038,0x6704c943]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x8c631826441599a,0x8c6341d64591603,0x80e3180e4580e03,0x9160980e078d625,0x80e0380e3580e09,0x80e440c6098086f,0x8082f80e0380e03,0x01c0300c042c1ff,0x00c0439c0301c03,0x01c0f01c070fc07,0x01c0417c0701c03,0x441020376701c03,0x7000643806301c0,0xe13848dcc0701c0,0xe098061387e1384,0x6138061784e0185,0xe138260984e1380,0xc0310c001be0184,0x3c8b22187bc041a,0x1c8b22c0722c882,0x2c8b04c8b22c8b0,0x6b22c0722c682]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x8060180e458d136,0x80601806038c635,0x8c6018060980601,0x826038060180601,0x806018060180601,0x00068420c980601,0x01c07010d720c27,0x138060f82050c07,0x244b60380e27906,0x1304c270fc2709c,0x1304c270fc2709c,0x4e8d90050c0709c,0xd62f84e01806338,0x1c0300c0021c102,0xc8301c3f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x8060184e0011037,0x782645916443877,0x184e01806459104,0x580601916019160,0x780601916078b64,0x018264580e44233,0x2d8060180609806,0x030005180601806,0x3613848f0c0700c,0x160984e1384e13a,0x260982613826139,0x5e4d84e1380e138,0x2c884b60184e018,0x2c131ac8b22c8b2,0x2c8b16c8b22c072,0xc5b2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x8483584e13848b4,0x84e1387e0982609,0x80e098261387e1f,0x0cc130f0b4b962d,0x01c870fc0701c2f,0x06c0701c3f26c13,0x01c2304c2704c07,0x04c0706c0701c07,0x01c0701c3f09073,0x1222122c0701c07,0x0984e1384e1384e,0x098261382613916,0x1380e1382603836,0x138483993613806,0x1f0207980e0185e,0x1028c3f00c0300d,0x9114a061f806378,0x9c2709d2309c270,0xbc2709c9b04c270,0x9c3c1cc2709c030,0x4c1309c130fc9b0,0x0c2709c1300c270,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x800361ae2601878,0x80e0380e019061f,0x00c0747c247d601,0x01c0700c071fc03,0x00c0300c0301c03,0x09c0300c0301c03,0x122312cc0300c07,0x1384e13a361384e,0x121a6138b60984e,0x1380e0982613826,0x0185e4d84e13806,0x246960184e0984e,0x0300c0300c0301c,0x2b01c0301c1300c,0x2700c0700c0301d,0x261e17168c0300c,0x26138760980e0d8,0x66459160980e318,0x0e1987e0380e0d8,0x26038360380e038,0x0e038660387e138,0x2c7c89e0380e038,0x1c0f22c2722c8b2,0x1c8b22c8b04c8b0,0x8c0722c8b22c070,0x6c8b16c0301c8b0,0x1dc071]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x80e0180e0023855,0x217972ee9380e03,0x20ee0980e938261,0x384e0380e078461,0x988e0980e0780e0,0x384603866038260,0x80f60980e0780e0,0x580e0380e0384e0,0x304c0704c104829,0x309c0701c1301c1,0x309c1304c2701c0,0x701c0f04c101ec1,0x701c0701c5b04c0,0x62c39b04c0708c0,0x60180e018060380,0x60381e0380e0380,0xe0380e138b60980,0x124a060380e1180,0xc1340c0704c1304,0xc273cc1300c1b04,0xc0304c2701c1301,0xc1304c1301c1349,0xc1304c0704c101e,0x80600216081e300,0x80e0380e019061f,0x180e03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x8003621e2602078,0x80e0380e019061f,0x00cab01d1828603,0x442833dc3f10c03,0x3187e0387e1f87e,0x459164591645806,0x13041a58b62d87e,0x1300c1b04c0709c,0x0704c2701c0709c,0x5b01c1304c1309c,0x4e0184e1232300c,0x0e019161387e018,0x0e0987e13806138,0x92f982613806098,0x9c130fc3f09c3b0,0x9c3b04c270bc130,0x4c2309c1309c5f0,0x4c1304c3f04c270,0x1c2709c1309c330,0xec1304c1020c3f2,0xc130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x80613916458c0fa,0x84e458064591645,0x806458c61f84e45,0x84e018064580e09,0x01c270414180043,0x09c0701c2704c13,0x16c1304c1320c13,0x01910498003cc03,0x8309c245561384e,0x9709c2704c0304c,0x9b09c0309c13090,0xb62d8b064c2709c,0xb62d8b62d8b62d8,0x9c2706c24876018,0x0c9b0fc0309c030,0xfc2701c0309c070,0x9c0300c1301c130,0xc0309c1309c1b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x9161384e13830c8,0x1361384e0982641,0x8060184e0382612,0x06c887861382e13,0x09c0309c0309c8b,0x00c8b09c0322c8b,0x22c0704c030fc8b,0x003c3200a709c03,0x099160190613806,0x0d826121de0980e,0x098260184e0184e,0x0984e121564d84e,0x030fc0326c27002,0x3c2ac2704c0304c,0x1301c1304c3f09c,0x0309c13090f309c,0x2e13800c8c2709c,0x060980e098b6019,0x4e4d84e13826098,0xa613806098487d8,0x9c0322c2700c005,0x0c130fc2700c030,0x0c27000ff22c8b0,0x32]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x92e458064591043,0x609806443120059,0x60180e138260180,0x64415e458260191,0x021d66098008391,0x2c8b22c8b00c8b0,0x0c8b2208f00c8b2,0x2c8b0fc2709c8b0,0x210b22c0304c072,0x3806003c3090d72,0x980609916019061,0x184e0d826122260,0xd84e098260184e0,0x7001cd84e1216e4,0x304c030fc0326c2,0x30fc270f0b709c1,0x445c2704c0304c1,0xe660cb09c0304c2,0x61f8062787]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x8b60192e13800c8,0x826098060980609,0x8488d84e4d84e13,0x04c106e61380609,0x0fc030bc0322c07,0x00c8b09c1304c03,0x00c1309c242ec27,0x139163e5cb09c27,0x13826079160981e,0x0984e4584e0981e,0x5d826138263584e,0x138209182609848,0x0984e2d84e0981e,0x1c7360817e09826,0x1304c1300c27001,0x1309c0301c0709c,0x2704c102fc1300c,0xf8d2c1300c07041,0xe64d9fe13a5e139,0x261206e139fe120,0x0e0390609826098,0x0c0300191826098,0x0c0315c03000c30,0x0c0300c0309c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x9fe13a5e139f8d2,0x0061207613a2641,0x8260380e0982612,0x002818060989e09,0x04c0300c2722c27,0x00c0300c0303c07,0x00c0300c2700c1b,0x00c2700c0300c03,0x06c1b00c1b00c03,0x13906138012cc03,0x0181e0382601806,0x138206380601806,0x018060180601806,0x0d8064380613806,0x8b22c00b9601836,0x6322c0300c0322c,0x0f18c0300c1b00c,0x0300c0f01c8b00c,0xcb00c6300c0300c,0x5700c0300c03220,0x00aac0300c0300c,0x060180627806018,0x06018060184e018,0x016980601806018,0x0c0300c0306c270,0x0c0300c0300c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x806018fe018208c,0x8060180601a5601,0x09c003260180613,0x00c0300c0300c03,0x1387e004b300c03,0x0187e458060187e,0x018063180e13806,0x138063180601806,0x01806018060187e,0x13040f180601806,0x2700c0322c2722c,0x00aac0304c2709c,0x060180601806138,0x060180601806018,0x005180601806418,0xd2725c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x8060191613910be,0x9160d8064591645,0x916018064591601,0x00c030017d8062d,0x00c0300c0309c03,0x00c0300c0300c03,0x002d300c0300c03,0x018062780601806,0x018060184e01806,0x558060180601806,0x0709c1304c13041,0x0704c1034c2701c,0xeb04c1301c1349c,0x060180073806003,0x06018060780e458,0x360180601806018,0x060019e01806018,0x0c0300c00556018,0x0c2700c0300c4f0,0x0c0300c0300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x8062780601800a0,0x806018061380601,0x1e6018060180601,0x00c0300c2716c58,0x01806018060020b,0x018060180601806,0x1304c105a601806,0x1301c0701c2704c,0x0300c5b04c1309c,0x06001e304c0306c,0x06018b601806018,0x019180601836018,0x90c024c4f13c801,0x9c2716c0438c370,0x0c1b00c4f16c130,0xc130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0x84e0982609820c8,0x826138260380e03,0x806018b60180609,0x04c106460180601,0x01c0701c2704c13,0x00c0304c1309c13,0x00c0300c0300c5b,0x01806018060025b,0x0d80601806138b6,0x107860180601806,0x2431c130909704c,0x0304c0701c2704c,0x3b26c1304c2704c,0xab00c1306c1304c,0x060189e01806002,0x060180613806018,0x460180601806018,0x1c2704c1304c106,0x4c1309c1301c070,0x0c0300c5b00c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x806018060180082,0x806018060180627,0x22c8b002a980601,0x22c6300c0300c8b,0x00c6318c0318c03,0x00c0300c6301c8b,0x00c8b13c0300c03,0x00c0300c0300c03,0x1392e138015ec03,0x0181e0382601806,0x0184e0180601806,0x0d8064380601836,0x0184e081a601836,0x018060180601806,0x4f00c0300155806,0x0309c0300c0300c,0x0300c0300c0300c,0x16459160055300c,0x06458c601806019,0x16018c631806318,0x0601806018c6039,0x060191627806018,0x060180601806018,0x9c0300c27221b98,0x0c0300c0300c8b0,0x0c0300c0300c7b0,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0x8060180600110dc,0x806018060180601,0x80601806018486b,0x7d6018060180601,0x0fceb0fceb0fd30,0x0fceb0fcbf22cdb,0x04c2709c2701c0f,0x04c1304c0709c5b,0x63a0e83a085ac5b,0xb5806019de820ee,0xa33fcb73ecfb3e0,0x268237300c0001c,0x203d8268ba0e838,0x0e0382023826838,0x0e098006d80e038,0xbd07411a580e038,0xbc0417c0736c073,0xfc0300c073bc073,0x00db00c0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0x9483196e519f06e,0x806018006c09651,0x00c1300c13162e5,0x00c1b00c0701c03,0x00c1301c0300c0f,0x03c0300c0303c03,0x00c0f04c0303c03,0x00c0f00c0303c03,0x79a06801bb00c0f,0x0380827966800ce,0x0300c006e6021b6,0x03000e300c0037c,0x0300c0304c0300c,0x0300c0303c0300c,0x5e1f84e1e28300c,0x164587e0387e458,0xb61f91645916019,0x4c1301c270417d8,0x9c1301c0701c270,0x6c1309c1b04c130,0x300c031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0x826138e641820dc,0x80e0384e0984877,0x8260984e0982609,0x87609826081e64d,0x0fc3f0bc3f0f07c,0x000a30fc3f09c3b,0x09c2704c770f09f,0x04c5b09c3f01c5b,0x13878a0c3c3dc5b,0x4587e1f84e0d87e,0x019164591601916,0x1304c105a62d87e,0x1301c0701c2704c,0x1309c1b04c1309c,0x002a32300c0316c,0x0e121fe09826099,0x064190609808838,0x06158b6099160c2,0xfc0322c3f001558,0x2c8b22c8b22c030,0xfc0313c8b00c8b2,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0x80601806698b0be,0x87e018060180601,0x806018060180601,0x22c8b002a980601,0x2208f00c0300c8b,0x00c6300c0318c63,0x00c0300c6301c8b,0x00c9843c0300c03,0x00c0300c0300c03,0x0987e1384882c03,0x0984e1f84e13826,0x270f16980e13826,0x0700c3f22c630fc,0x8b22c8b00c8b0fc,0x20e6c8316c3f22c,0x0e0384e0980e138,0x26138260984e098,0x261383609826082,0x10a1806018b6018,0x2c8b22c8b22c8b0,0xc5b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0x87e098260180878,0x8061387e1381613,0x0bc2709c245562d,0x04c2709c070fc03,0x04c2709c1304c0b,0x459160380846c03,0x8b000738b645916,0x0f1411f25c8b22c,0x01c3f22c2f0fc27,0x22c8b00c8b22c3f,0x13820c8c5b0fc8b,0x1380e138260980e,0x03826082361380e,0x018260980e0824e,0x6]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0x8260980e13820be,0x84e0984e0380e13,0x8b60984e0d82609,0x01c270912d80601,0x09c5b16c5b16c27,0x16c0309c8b0bc13,0x0984e399060839b,0x0380e1382612226,0x0984e1d82609826,0x098260822e4d826,0x8b18c8b09c885a6,0x8b22c8b22c0322c,0x9b22c8b22c0322c,0x261210e0837316c,0x4e0380e13826138,0x36098261384e098,0x06018b601826138,0x9c8b06c270419f8,0x2c8b00c8b09c070,0x2c7f22c2722c8b2,0x47c5b09c8b2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 6 (readPacked [0x8060980e03820fa,0x826038089180e09,0x80e0224e0382603,0x8062d80e0981e03,0x38c3f3815580e01,0x2ec8b34c3f3ec3f,0x04c2704c3f38c3f,0x85a16561bb16c13,0x098b0040b6879ee,0x8b22c885061384e,0x8b0fc3f22c8b22c,0x5b16c3f22c3f0ec,0x26018260232309c,0x0e0380e13846098,0xb60380e0380e098,0xe1e180e03846038,0xec8b35c273ec273,0x9c2739c2730c273,0x4c2700c2703c130,0xc1316c0704c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6)) (appendSafe (chunkSafe Layer5.safe c12) (chunkSafe Layer5.safe c18))) (appendSafe (appendSafe (chunkSafe Layer5.safe c24) (chunkSafe Layer5.safe c30)) (appendSafe (chunkSafe Layer5.safe c36) (appendSafe (chunkSafe Layer5.safe c42) (chunkSafe Layer5.safe c48))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c54) (chunkSafe Layer5.safe c60)) (appendSafe (chunkSafe Layer5.safe c66) (chunkSafe Layer5.safe c72))) (appendSafe (appendSafe (chunkSafe Layer5.safe c78) (chunkSafe Layer5.safe c84)) (appendSafe (chunkSafe Layer5.safe c90) (appendSafe (chunkSafe Layer5.safe c96) (chunkSafe Layer5.safe c102)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c108) (chunkSafe Layer5.safe c114)) (appendSafe (chunkSafe Layer5.safe c120) (chunkSafe Layer5.safe c126))) (appendSafe (appendSafe (chunkSafe Layer5.safe c132) (chunkSafe Layer5.safe c138)) (appendSafe (chunkSafe Layer5.safe c144) (appendSafe (chunkSafe Layer5.safe c150) (chunkSafe Layer5.safe c156))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c162) (chunkSafe Layer5.safe c168)) (appendSafe (chunkSafe Layer5.safe c174) (appendSafe (chunkSafe Layer5.safe c180) (chunkSafe Layer5.safe c186)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c192) (chunkSafe Layer5.safe c198)) (appendSafe (chunkSafe Layer5.safe c204) (appendSafe (chunkSafe Layer5.safe c210) (chunkSafe Layer5.safe c216)))))))
end Layer4
end Step128906Sens.B10
namespace Step128906Sens.B10
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x80e1186e2b84a26,0x80e5586e0381e13,0x80e0386e2f81e13,0x86e0381e1380e09,0x84e0380e0384e03,0x80e0b86e0f80e09,0x80e0380e2180e03,0x80e1b83e0382613,0x80e0380e0380e03,0x09ce73848980e13,0x09c0708caf1ec0f,0x01cab2bce701c0f,0x2acaf01c0739ce7,0x01caf01ce701c07,0x04caf1ec072bc07,0x2bc0f39c0f09c07,0x01c0701c0701c07,0x01ce723c04a2caf,0x01c0701c0701c07,0x0383e0e5f9c2c07,0x1b91e0f83e0f83f,0x0f8061181e0183e,0x0f81e0e5461b83e,0x0781e0f9660781e,0x0f8260f83e1b83e,0x0380e5180e0381e,0xe980e038060f846,0x3703c270dc372e3,0x370dc372ec370dc,0x3701c5f39c070dc,0x030fc0707c033cc,0x5f0dc030fc030dc,0x0f07c3707c372ec,0x3709c1f00c3707c,0x1f07c3400c3701c,0x6e1a3b1e0c0300c,0x761b86e1b81e138,0xce1b80e1b86e1b9,0x0e0f8067986e2f9,0x061f8061b8061f8,0x6e0f86e5d8be1b8,0x3e0186e0f81e0f8,0x680386e0386e138,0xd1f4fa6018060f8,0xec3703c270dc370,0x9c3701c370dc372,0x7c033cc3701cf33,0x0c3f0dc070dc270,0x7c372ec5f3cc370,0x0c3707c0f07c370,0xdc070dc2707c030,0x0c030dc1f0d0170,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x8be278be219f230,0x806038b80780e21,0x9e679806018061f,0x806000260187e01,0x846038680580601,0x806118060180601,0x86e4387e0180601,0x87eb58061f8061f,0x806018060180611,0x0d1f8dc60180601,0x81c3703c270dc37,0x33ccf0dc370dc37,0x0dc1f0d1ef33c37,0x0dc1f0dcbb07c1f,0x0dc2707c3406c37,0x0dc030fc3700c07,0x0dc030fc373cccf,0x1b86e1b86e5c66b,0x1b80e1b86e1b976,0x019e61b80e2f9ce,0x0186e0187e0383e,0x1b9762f86e0187e,0x1b83e0783e1b83e,0x018060f86e0f806,0x270dc370dcb8f56,0x370dc372ec3703c,0x3701c5f39c3701c,0x030fc0707c033cc,0x3700c3f00c070dc,0x1f0dc1f0dcbb17c,0x2707c030dc1f03c,0x1f0d01f0dc070dc,0x6e07849c2c0300c,0x6e0386e1b86e5d8,0x6e7980e799e6738,0xbe1f80e2f80e0f8,0x762f86e2fb0e1b8,0x3e0783e1b83e1b9,0x3e1a0c60f86e1b8,0x6e1b86e0386e118,0x1c0f09c372e4ed8,0xac3701c0708c278,0x1c373cc0f36c072,0x1c2701c1308c070,0x1cdb01cdb0dc3f0,0x3c2701c1309c7b0,0x1c0701c1703c1f0,0x8c0709c0709c070,0x1c370702301c130,0x8c0709c0701c070,0x301c0701c230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xc0e0784e1a40244,0x92e1b80e0384613,0x80e1b99e0793603,0x84e038261249603,0x80e0382e0783e07,0x80e098492380e03,0x80e0380e1b83815,0x87e0384e0380e03,0x84e039b6039361b,0x4060384e1204e03,0x09c7b03c270dcb9,0x01cab0dc0701c23,0x01c070dcf303c43,0x0dc3f01c0704c23,0x01c0709c3f61c07,0x01c1309c7b01cdb,0x01c1703c1f03c27,0x01c0709c0701c07,0x0dc1c0bc0704c23,0x08c0701c0701c07,0x608c301c0701c23,0x039566dc16078be,0x039ae6d8be0381e,0x0387e038be1f86e,0x038be7981e03956,0x0780e559b13180e,0x1180e020a60786e,0x4387e0380e0380e,0x0380e2f86e1f80e,0x0380e0380e1f80e,0x5f39cf0be42580e,0xe33cc5f39cf381c,0x133cc3717ce73cc,0x0717c0f36ce701c,0xf3000130dc0301c,0x2701cf33cc0361c,0x5f39cf09cc073cc,0x033bc070105419c,0x030103f3ccf328c,0x061180e1a78300c,0x060780e01806038,0x261386601806018,0x060180601846038,0x060382611806018,0x060180611806018,0x260180607806118,0x060180601806018,0x9c3481501806018,0x9c0708c2786c0f0,0x0c0735c3701c0f0,0x8c0701c373cc0f1,0x1c370fc0701c130,0x6c0701c27100270,0x7c0704c271ec073,0x1c0701c0705c0f0,0x1c1309c0701c270,0x1c0701c370703b0,0x1c0708c2701c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x83e0f9660f839e0,0x81e000ce1b9ce0f,0x9661b83e0184601,0x81e0f86e0f81e0f,0x84e0783e5983e1b,0x0660386e0383e07,0x81e018060f84602,0x80e018060783835,0x07c1f072fd1d60f,0x23c1f07c1f07e07,0x00c2303c0307c37,0xa9c3707c0308c1f,0x07c0f03c1f03c1c,0x0dc1f07c3703c1f,0x07c0307c1f0d043,0x03c2703c0704c1f,0x01c040fc0701c1f,0xe0c0701c0301c23,0x0380603c0e03941,0x01806038060393e,0x5580e03806c3806,0x0380e0380e01809,0x0380e0380821806,0x218060382603806,0x0380e1a07e0381e,0x0380e0380e1380e,0x0700c2301c35046,0x0300c0f01c0300c,0x0301c1302c0300c,0x230fd6300c030fc,0x0308c030fc0300c,0x0300c1300c0303c,0x2300c0308c0300c,0x0300c0300c0300c,0xdb00c0300c2308c,0x682786e2b868309,0xa6798680186e1b8,0x6e0f868039e679b,0x7eb583e0f85e118,0x461fb260f8680b8,0x382586e1f9e61a0,0xbe1b8383586e2b8,0x3eb586e0f86e0e0,0x3e1b8ae0f8460f8,0x46118381a08e1b8,0x73010960f83e0f8,0x7c1f07e0707c1f0,0x7cb307ccf33c1f0,0xd02b07c3406c0f0,0x7c0f072af0dc1f0,0x3c0704c1f03c0f0,0xd01f07c1f01c1f0,0x3c1f0d02f07c1f0,0x7c1f0703b07cf33,0xc0707c270]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x8f60784e1b97258,0x80e0784e0384613,0x9e6079b6039561b,0x80e0984e0380e1b,0x886c380e1a01603,0x83e039b60380e13,0x80e0380e0382e07,0x80e098460380e13,0x80e0380e1b83825,0x80e0384e1180e03,0x03c270dcb92c603,0x03cdb01cab0dc07,0x04c2701c070dcf3,0x61c070d00f01c07,0x01cdb01c0709c43,0x03c2701c1309c7b,0x01c0701c1703c1f,0x04c2301c0709c07,0x01c070dc1c13c07,0x01c2708c0701c07,0x0b83e58a5301c07,0x2b81e1380e5581e,0x1180e0381609838,0x0b8e6020a60383e,0x0781e0782e03816,0x0380e0b80e1380e,0x0782e038160b8e6,0x2d80e0380e0f80e,0x038160980e0b828,0x0380e0383e060be,0x0382e0380e09826,0xc33049d80e0b80e,0x5f17c2717c2317c,0x5f17cc330c5f30c,0xe72ac5f17c5f30c,0xe717cc339ce709c,0x3704ce739c5c1bc,0xbb17c372ec5f09c,0x5f39c5f0dc5f0dc,0x5f30c370ddd330c,0x7317c870dc5f0dc,0x6e805f30dc37170,0x6e1b86e0f83e1b8,0x1e1b86e0fa061b8,0x3e1bba60f83e0f8,0x461a0ee2f86e078,0x861b8be1b83e1b8,0x6e1b8be5186e2f8,0x7c5f17c5c442d18,0x0c5f03c070dc371,0x1c3434c5f17c5f1,0x1c3707c5f17c0f0,0xdc5f0fc370dc0f0,0xeca317c1f0dc5f0,0xc5c1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x86e1b86e1a2299a,0x1fe1b81e0386e1b,0x86e0799e1b99e1a,0x86e0187e0f80611,0x81e0386e0f8be1b,0x80e0f8687583e0f,0x86e1b8be1b80e0f,0x01c230dcbb0944d,0x09c7b0dc0703c27,0x0dce703c2701cab,0x01c370fc1f01c07,0x04c0730c0701c27,0x05c0f07c0f09c07,0x01c0701c0701c07,0x01c3707c0704c27,0x01c0709c0701c07,0x0f83e8066b01c07,0x4783f0183e0f83e,0x0f83e018460f83e,0xe981e0783e0786e,0x0f86e0f81e0783e,0x0380e0783e0983e,0x0180e1183e0391e,0x3715c551360380e,0x5f30c3715c3708c,0x3707c3715c5f17c,0x1f0dc5707c3707c,0x3707c372fc3715c,0x3707c2f0dc1f0bc,0x2f08c1f07c3707c,0x1f0bc3715c1f07c,0x1c21c3724c370dc,0xba1cc1f15c1f07c,0x6e1b86e1b8ae2a3,0x3e2f8be6186e2b8,0x6e2b83e1b83e1b8,0x3e1b97e1b8ae0f8,0x3e1786e0f85e1b8,0x460f83e2f83e1b8,0x6e2b87e0f83e178,0x262e11e1b86e0f8,0xd60f8ae0f83e0e1,0xdc370dc3715c551,0x7c5f17cc30dc570,0x7c130dc1f0dc571,0x6c3715c1f0dc3f0,0xdc1f0bc3707c342,0x7c3707c3707c2f0,0x7c5707c2f08c1f0,0x4c370dc1f0dc570,0x7c1f2e09c28c372,0xc1f15c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x86e1186e2b8aa76,0xbee1b8ae1b86e13,0x86e2b8be2fa0e2f,0x86e1383e0986e2f,0x8261a1661b8ae0f,0x86e0f85e1b84e0f,0x83e1b83e1b83e17,0x87e0f83e178460f,0x86e1b83e2b86e2b,0x83e5c1685d86e49,0x0d3e983e2b83e0f,0x0dc570dc0700c37,0x15c1f01c3709c37,0x01ce70dc1f0dc37,0x0dc0717cc300c37,0x00c370dc370dc37,0x0dc3707c1f07c07,0x0dc570dc0307c03,0x0dc37300c30dc1f,0x2f8be4992212c37,0x3b8ce2f9262f8be,0x1b8be4387e1b8be,0x47946519463b8be,0x1b8be1b8be1b940,0x6b8be4986e2f926,0x2f868619de2f868,0x2f86e2b8be1b8ae,0x1b8be1b8be4986e,0x0700c5f1738586e,0x5707c5f17cc317c,0x4317c3707c5f0dc,0x0700c5f17c0717c,0x032fc3707c5f17c,0x5f0dc1f0dc3701c,0xa324c1f17c0f0dc,0x83170c728c370dc,0xbe2f8be2f8b9827,0x3e2f8be2f8be218,0x6e2b83e2f86e2b8,0x7e2f8be6786e2f8,0xbe1b86e0f8ae0f9,0x6e519260f86e1b8,0x461b8be0186e018,0xb86786e519260f9,0x7c5f17c5f4035d8,0xdc5f17c5f30c5f1,0x7c4317c1f04c5f0,0x7ce70dc3707c5f1,0xdc5f0dc1f2fc5f1,0x0c3700c1f07c370,0x7ca321c3728c5f0,0x317ca70]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x83e038060f839cc,0x8060f8260f80e73,0x86e0f83e1b8ae0f,0x83e1b84e0183e09,0x86e5f83e1b8ae0f,0x83e0f81e0780e01,0x83e1b83e0181e01,0xcd60f83e018460f,0x39c1f01c0307c1c,0x07c1f01c0307c07,0x09c0307c130dc1f,0x07c3715c1f01c37,0x03c0f01c030dc1f,0x07c0303c0307c1f,0xfac1f07c1f07c37,0x038065f97e76101,0x5f80e7397e6f97e,0x1b8685813603806,0x039983f8060f826,0x2b83e5f86e2b97e,0x83906038065f86e,0x518060f91e2b838,0x2b91e539de73806,0xc571549db60f9d6,0xc3715c370dc370d,0xc1f0dc5717c5f17,0xc3715c1f0dc1f0d,0xc230d0db0dc5707,0xc370fc1f0bc1f0b,0xc3724c370dc1f0b,0xc1307c1f2e0e43d,0x10b0dc1f0bc3707,0xc3707c3707c2f15,0x83e0e78307c8707,0x83e039ce0f80e01,0x8061b83e0f80e01,0x8260f83e0781e03,0x83e0386e138060f,0x86e2b83e0f86e2b,0x806078062f83e0f,0x83e0f8387d86e0f,0x0d34983e0f8ae0f,0x0dc870dc0700c37,0x0dc0700c3701c37,0x00c1f07c0700c37,0x3bc3717c3700c1f,0x17c4307c1f0bc34,0x07c370dc570dc07,0xc1f07c1f23c37]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x86e1b86e1ba015e,0x86e1b86e1b90e1b,0x86e0f86e1b91e0f,0x86e0183e0183e0f,0x86e2f8861a1e62f,0x83e0f83e4786e0f,0x07c0700c1f07475,0x00c1f04c1f01df3,0x0dcbb07c372ec07,0x03c0f01c030dc1f,0x07c3707c0f07c1f,0x07c1f0d0ef0dc1f,0x09c0307c1307c1f,0x07c3715c1f01c37,0x17c8f07c3715c1f,0x0e66b07c1f15c1f,0x039460f80e0183e,0x5d83e0183e0983e,0x038061b83e0f86e,0x0f81e0783e0781e,0x0f86e1383e0f86e,0x2f91e0f86e2b83e,0xecfa60f83e2b83e,0xf307c1f07c1f07d,0x1f03c1f2cc1f74d,0x1f0dcbb07c372ec,0x1f03c0f07c0f0dc,0xbb070c43cc3707c,0x1f0bc1f07c1f07c,0x5f07c1f0dc1f03c,0x1f15c1f07c1f15c,0x6e1bbd88ca0307c,0xf0678684386e1b8,0x761b83e1a126520,0x805183e1b84e0f9,0x6e601760f8684f9,0x6e0f86e6194e1a1,0x6e0e21e1b838918,0x460f8387d86e0f8,0x5e1f83e1b84e0f8,0x96318685f83e1a1,0x38718a86f83e521,0xdcbb07c2f0b5298,0x2c1f0bc370dc270,0x7c2f03c1f05c0f0,0x3c0b0bda3071070,0x3c1f03c1707c170,0x3c0b03c0f07c570,0x3c1f0bc0f07c170,0x5c130310303c370,0x7c1f0bc2303c0f0,0x3c0f0310f07c570,0xbc0f03c2f0b10b0,0xc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x8a84586e1b86a30,0x83e2f8b98386e2b,0x86e0f86e0f8b84b,0x83e1a14e201560f,0x86e0f86e5f86e2b,0x86e0f85e1b83e17,0x85e1183e0f86e0f,0x86e0f86e2b89e0f,0x83e0e2361b9261b,0x07c1d1d60f8ae0f,0x03c1f03c370dcbb,0x07c8307c2f03c1f,0x03c1707c2f03c2f,0x03c0f07c5703c1f,0x15c0f07c2f03c2f,0x13c0f0d11f03c1f,0x07c0f03c1704c0f,0x03c0c48c1f15c1f,0x0bc2f03c0f0bc0f,0x0581e2f981fec0f,0x2f80e0780e5595f,0x038be1b80e5595e,0x2f9ce0780e5580e,0x1b80e5595e0380e,0x0580e0380e5781e,0x078092f80e0380e,0x038160380e2f86e,0x9980e0380e0380e,0xe738c5f39ce4c23,0xe739ce339c5f39c,0xe701c1339c3717c,0x0301c0717c0f09c,0x2701ce739ce70dc,0xe739ce739c0739c,0x5f23c0328c0701c,0x19e0ccf01ca339c,0x3e0fc0e0f83e0e6,0x060f83e4783e0f8,0x1e0f86e0f83e078,0x394b8060f81e078,0x8e1b83e0783e078,0x1e038260f83e0fb,0x460380e0f81e138,0x260380e0380e039,0x1c0301c9f01ca0d,0x0c0301c0301c9f0,0x1c0700c0701c070,0x1c0700c04a6c030,0x9c0301c1301c070,0x1c070dca301c0f0,0x1c0701c0709c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x8f60784e1b972c6,0x80e0784e0384613,0x9e6079b6039561b,0x80e098160380e1b,0x80e1386e1f80e13,0x80e6d80e1387ec3,0x84e038261380e6d,0x80e0382e0783e07,0x8161380e1380e03,0x24e0784e0382603,0x80e0380e0386e0e,0x80e0380e1180e13,0x81c0f09c3482579,0x01c0f09c0708c27,0x3bc0f32c0731c37,0x04c24b0c0701c37,0x05c0f07c0f09c07,0x01c2701c0701c07,0x0fd8701c270dc3f,0x01cdb01ccb01c27,0x01c2702c2b01c27,0x0712b03c2701c13,0x01c0701c0701c37,0x4ec0708c0709c07,0x1195e3d9ce7195a,0x559ce0381e1380e,0x0380e739ce03956,0x7395e0380e5595e,0x0395e0380e5780e,0x0784e03826578f6,0x0380e0395e079ce,0x138094380e0380e,0x0380e039ce4781e,0x2180e0380e0380e,0x0f09ce739ce47f3,0x070dc3739cbb0dc,0xe739c0707c0339c,0x5f39c0739ce739c,0xe70dc1f39cbb00c,0xe72bc347ace703c,0x1a3accc4bce701c,0x565649e0784e724,0x0e559567380e039,0x565780e039ce738,0x565780e7380e039,0x4e03826578f6039,0x0e0395e079ce078,0x7e0395e0380e038,0x0e722660784e024,0x0e039360380e038,0x9ce73848980e038,0x1c072acaf1ec0f0,0x9ce701cab2ace70,0x1c072acaf01c073,0xbc0701caf01ce70,0x1c132bc7b01cab2,0x1caf03ce703c270,0x4c0701c0701c070,0x1ce723c0f09c049,0x1c0701c0701c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x806024ae039c968,0x846739ce0381e13,0x80e018060380603,0x80e0380e0180e03,0x80e0180e1180603,0x80e038060380e03,0x00cab01c5ceb603,0x2acaf0cc0300c07,0x2bc0300c0300c07,0x2ac0300c0301cab,0x00c0303c032ac03,0x00c0300c0300cab,0x00c0300c0f01c03,0x00c0300c0300c03,0x03846039995ec03,0x73806024d603806,0x678060380e039ce,0x0380e0380e0180e,0x0380e0180e1180e,0x0399e038060380e,0x0704c073929580e,0x049dc0300c0700c,0x0701c0739ce700c,0x0301c0700c0701c,0x0701c0700c0704c,0x1301c0701c0301c,0x5e3d81e139ce709,0xce0381e1380e119,0x0e739ce03956579,0xce0380e5595e038,0x5e5780e0395e039,0xce03956578f6039,0x0e0380e0395e079,0x1e138093d80e038,0x0e0380e039ce478,0xf2f980e0380e038,0x1c0700c0704c072,0x1c0701c0301c030,0x1ce739c030128b0,0x4c0701c0701c070,0x1c0701c0700c070,0x1cbf01c0f09c030,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x8060382602421cc,0x80e0180e0180603,0x84e018094180603,0x81e519ce6980e07,0x80e0380e0380e57,0x80e0980e0380e65,0x80e038089f80e01,0xcd6038089b80e01,0x07c1f39cb307ce4,0x39ce739ce703c03,0x07c0f39cb300c37,0x39cb339ce728ce7,0x39c0707c0f09c0f,0x39c0739ce738c07,0x5ec8f01c5307c53,0x038060258e03919,0x03806025760180e,0x03806025660380e,0x0391e0381e1380e,0x0380e039ce0380e,0xfd80e0380e0380e,0x1f23c8cc4ccc203,0x0323c1f07c8f81c,0x304bd0323c8f03c,0x1f03c8cadc030d1,0x1f14c8ca714314c,0x904dccf33ca303c,0x0707c0f09c53012,0x0723c0726ca301c,0x0e505cb01c0701c,0x060180e0180e098,0x260180e03806038,0x060380e03806038,0x06038260380e038,0x0e7380e0381e138,0x360380e0380e038,0xbc7b03c2739ce11,0x9c0703c2701c232,0x1ce739c072acab3,0x1c072acacafc070,0xbc0701caf01ce70,0x1caf03ce701cab2,0xcc0701c0701c070,0x1ce723c0f09c04a,0x1c0701c0701c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x9596581e739c212,0x8167380e0780e55,0x80e039ce7380e09,0x80e5780e7395e03,0x9565657e0395e57,0x80e5781e7381e03,0x5760380e0380e03,0x80e039ce4781e02,0x80e0380e0380e03,0x01c032ac0739399,0x00c0300c0300c03,0x00c0300c0708c0b,0x2ac032acab00cab,0x00cab00c0303c03,0x01c0300c0300c03,0x00c0300c0300c0f,0x26c0300c0300c03,0x7380e0784e739c2,0x039ce7380e55956,0x0380e559596580e,0x5780e0395e039ce,0x03826578f603956,0x0395e079ce0784e,0x6380e0380e0380e,0x039ce4781e13809,0x0380e0380e0380e,0x0f05ce4854d980e,0xaf39ce701cab2ac,0xaf01ce701c072ac,0x0702caf1cc072ac,0xaf01c0f39c0f05c,0x0b2bc7301c0701c,0x0739c0703c1701c,0xaf2b13b01c072bc,0x4303c17012f701c,0x0701c0701c07391,0x7294c0701c044fc,0x46138f60784e1b9,0x561b80e0784e038,0x0e1b9e607886039,0x7e0380e09846038,0x0e1387ec380e1b8,0x26138f6039b6038,0x2e0783e0784e038,0x0e1380e0380e038,0x8e0784e03826038,0x0e0380e0386e0e2,0xa60380e03846038,0xacaf82c5f30cacf,0xacaf17c0703c072,0x1c0717c3f0dc072,0x1c5f39c0f01cab0,0x3c3703c072ac070,0x1c0701c0701caf0,0x7c3703c0721c070,0x1c0701c0701c071,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x806038461b80968,0x81e138060396603,0x8060380e1b83e03,0x80e038060180603,0x80e038060380e03,0x80e1b80e0180e03,0x38ce739340d7603,0x0dcbb39c5f39ce7,0x07c1339c3717ce7,0x01c0717c0f10ce7,0x39ce739c030dc03,0x17ce707ce72bc07,0x17ca301c0739ce7,0x0e691d6c0728ce7,0x0f83e0f83f0383e,0x1181e0183e1b81e,0x0f81e1b83e0f806,0x0f81e0f9660781e,0x0983e0f86e0f86e,0x0383e0784e0783e,0x0f8460380e5180e,0xa3012e580e03806,0x0700c0700c0727c,0x0701c0700c0300c,0x0701c0301c0700c,0x0f10c0301c7701c,0x0701c070dca301c,0x8b01c0701c072ec,0x4e1b8461b8ae2a9,0x3e2786e2b86e1b8,0x3e1b8ae2f8be218,0x3e1b84e0f8261b8,0xce1b8ae0f86e2b8,0x5e1b84e0f8261b9,0x3e1b83e1786e0f8,0x4e0f85e0f83e1b8,0x6e0f86e2b83e1b8,0x3e0f83e5d86e1b8,0xdce739cf8c6e0f8,0x1ce73916f39ce73,0x1c0339cab07ce70,0x0ce703ce73914f0,0x1c0339ce703c370,0x116b39c1f39ce70,0x2ce703ce72cca30,0x5]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x8065580e7396208,0x950a980e0195603,0x856018060380655,0x806559560795e59,0x83e018060180601,0x956018060180655,0x83e078060180601,0x806018060180633,0x5f6018060180601,0x18c0055c1c561c4,0x33cf30dc036114b,0x03c0f03c070319b,0x1b9ce72629aec0f,0x7380e1b86e73976,0x579ce739ce039ce,0x739ce739ce039ce,0x73956739ce73b06,0x7380e7386e0f806,0x022b61a44e739ce,0x04c63359ce679e6,0x0700c0704c0728c,0x8701ca301c0301c,0x0301c6701c0701d,0x0301c0701c0700c,0x0701c0701c9b01c,0x0701c0701c0739c,0x598e93b01c0701c,0xce0381e139c90d9,0x565780e039ce739,0x5e7229e0395e039,0x58a980e5780e579,0x1e1380e0980e559,0x0e0380e5781e738,0xa60395e0395e038,0x0e722ae0784e025,0xf6039360380e038,0x3c34dc60380e039,0x1c370dc370d15f0,0x7c370dc370dc378,0xdc1f0ddc70dcf30,0x1c430dc3701c430,0xdc1f0dc5f3cc370,0x0c2301c3707c1f0,0x1c030fc370dc1f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x9761b86e1b97172,0x9ce1b80e1b86e1b,0x83e1b8be039e61b,0x8be1b86e0f83e03,0x2be0f80e0f86e0f,0x86e038061183e1a,0x39ce47430d8061b,0x39c5f39ce77ec5f,0x39c0739ce739ce7,0x00d7739ce700cab,0x39ce739ce739ce7,0x28c0339ce739c5f,0x00ccf28ca339c5f,0x0383e0f838ea733,0x0fb2e0783e0f83f,0x1183e0f8061183e,0x0f81e1b8c60f806,0x2b81e0183e0781e,0xe386e0783e0f86e,0x0f81e0f8060f83e,0x4f8060f9460780e,0x070dc1f81c07331,0x0300c0744c1f0dc,0xdc58c0729c030dc,0x07e0707c1f071e4,0x07d0303c1f07c1f,0x00c2307c1f00c23,0x03c1f03c3718c1f,0x0dc5703c0307c0f,0x07dcc58c1f03c1f,0x28c1f03c1f00c1f,0x7386e5c8c300c1f,0x579ce739ce0795e,0x739c8f186e739ce,0x7380e5586e038be,0x039ce579ce739ce,0x739ce7386e7387e,0x7395e739ce01b0e,0x7381e0f8be7380e,0x038be518067380e,0x180667808b386e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x8be278be279824e,0x87e2f8ae6180e21,0x8060187e0187e01,0x8061f806579ce1b,0x86e0180601800b9,0x8060187e018462f,0x806018060184601,0x8461f9160386e43,0x806018460187e01,0x806018060180601,0x39c0f39ce7392e5,0x39c0739c5f39c07,0x01ce72bce739ce7,0x39ce700c3f0dc03,0x00ce70fc3739c0f,0x5dce701ce72bca3,0x1b86e1a7ab00ca0,0x1b86f0386e0784e,0x0399e0f86e0386e,0x0783e1b83e6786e,0x1386e0f86e5d83e,0x0f868bd86e0386e,0x0180e1b84e1b80e,0x799461b8061f86e,0xc11d61b8061f86e,0x5f13c5f30c5f30c,0xc317c5f30c5f10c,0xe72bce453c3717c,0x3717ce45fc5f30c,0x4f0dcbb17c3739c,0x5f0dcbb17c3717c,0x8b17c3721c5f0dc,0x8317cc30dc2730c,0x5f28c5f0dc5f0d1,0xce726817cc370dc,0xce738be739ceff9,0xce0795e739ce739,0xce739ce002e6739,0xbe739ce039ce579,0xbe51806739ce738,0x560199e519ce738,0x1ce45fce72bcf8f,0x0ce739c032ac030,0xcce700c0300cab0,0xac0739c0300ce72,0x0c0300cab00c032,0x1ca07cc0300c030,0x0c0300cab00cab0,0x0c0300c6700c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x83f0383e0e691b8,0x83e8181e0f83e0f,0x868bb83e018460f,0x8060f81e0783e07,0x83e0f83e1b8ae07,0x83e0183e0e2f61b,0x84e5183e0784e07,0x09cf90960183e03,0x08c0301c3460c37,0x00c230014b07c03,0x00c1301c1f00c03,0x00c0300c0304c03,0x00c2301c4307c77,0x0fc0300c0300c23,0x07cb300c2300c03,0x00c6700c0301c43,0x7262a62c0300c03,0x1b9767381e579ce,0x724367381e579ce,0x1b80e7380e2f9ce,0x739ce739ce739ce,0x739c8b780e7395e,0x1b9ce1f80e7395e,0x739ce73806c39ce,0x0383e079ce2f9ce,0xe38be51806739ce,0x3980667868cd9c8,0x270dc372ec370d4,0x370dc3709c3703c,0x3701c370dc3781c,0x370dc073ccf307c,0x030fc070dc2700c,0xa70dc030fc370dc,0x1f01c1f0dc1f17c,0x3707c0f09c030dc,0x0303c3f0dc1f0dc,0x5f0581e2f98244c,0x56578be0380e559,0x4e2f87e1b846039,0x56039560387e038,0x0e0395e2f9ce079,0x5e0786e0780e558,0x0e2180e1180e039,0x6e0780e4380e038,0x7e0384e0380e2f8,0xb60380e0380e038,0x9e0717ce739324e,0x9c3739ce739ce73,0x9c0f2bce701c133,0x9c005cce701c073,0x9c0739caf39ce73,0x9ce739ce701ce70,0x7ca339ce701c073,0xc0333c0728ce71]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0xc0e0f83e0e6521c,0x83e8381e0f83e0f,0x86ec383e018460f,0x83e0f81e0783e07,0x83e0783e1b8ae07,0x8060f838c586e0f,0x81e1381e038260f,0x84e039460380e0f,0x80e0180e1183e03,0x01e0701ca0c8603,0x01c0301c0700c03,0x01c0701c0700c07,0x00c0701c0701c03,0x01c0f2bc0301c13,0x01c6b01c070dca3,0x01c0701c0709c07,0x1381e138690e963,0x0392e1b80e03846,0x0380e1b99e07936,0x0783e0784e03826,0x2380e0380e0382e,0xc581e1380e09849,0x0380e0380e1b838,0x1381e138860380e,0x6d80e3586e1f80e,0x13848c380e1380e,0x0301e0b2d34980e,0x0300c0300c0301c,0x5f0dc0f00c072ec,0x3f00c0702c0701c,0x0064c0f00c0301c,0x0301c0700c0301c,0x1f00c0301c0863c,0xce7265990c0701e,0xce739ce739cf059,0x06019ce01956019,0x0e559ce2f9ce738,0xce7380e0381e738,0x0e039ce01806739,0x40c9806019ce518,0x0c0782c34e66039,0x0c0300c0300c070,0x3c0301cab00c030,0x1caf03c1f0dcbb0,0x2c070119f01c070,0x125b01c0700c070,0x0c0301c0469c030,0x1c0700c030dc030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x95f0581e2f98244,0x95e2f80e0780e55,0x8be1f86e1180e55,0x80e5580e1f80e05,0x80e038be7381e55,0x95e0786e0780e55,0x80e0580e1180e03,0x86e0780e4380e03,0x87e038160380e2f,0xf560380e0380e03,0x0dc3782c370d330,0x00c2300c1f07c37,0x0dc0307c0300c37,0x07c0300c1f07c1f,0x00c3708c3703c5f,0x07c0721c3463c03,0x00c3708c0701c0f,0x01c0728c0301c3f,0x0180f058697cc07,0x038061b8060180e,0x0180e0380601806,0x1f80e1b80603976,0x038ce0380e0380e,0x0380e2f86e07806,0xa0a560380e0380e,0x0300c0700c0782c,0x0303c0300c0300c,0x0300c0700c0301c,0x0719c0701e1f00c,0x0701c5f28c0f00c,0x56038b9ccc0701c,0x56578060180e019,0x560180601806039,0x56018060181e559,0x560180607806019,0x560180601806019,0x06018060780e019,0x060180601806018,0xde070dc34c86018,0xdc1f0dc1f0dc370,0x0c3739ce739c1f0,0x0c370dc0361c370,0xdc1f0d26739ce70,0x0c370fc3701c070,0x1c030dc1f0dc1f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x9ce73c0e2f9ca30,0x81e139ce0f9662f,0x80e1b9ce0f85e2f,0x9ce739ce899ce1b,0x806c39ce019ce73,0x8061f80e7384e73,0x9ce739ce739ae1b,0x9ce0f80e0f9ce2f,0x86e0239e2f94601,0x81ccc50601b7e51,0x01c0333ce717ce7,0x0119300cf300c03,0x1b8699a6e307c07,0x1b86e1b86f0386e,0x0f81e1b86e2b83e,0x0187e1a2c6e999e,0xe386e0187e1b86e,0x0e31e538060f86e,0x0186e1b83e0f86e,0xfd8061b83e1b83e,0x0700c04b3c07393,0x0703caf00c0704c,0x070fc0701c3739c,0x0739c070dc0700c,0x0701caf01c0761c,0x0730c0701c070fc,0x0701c0701c0301c,0x0701c0700c0301c,0x0e727fb01c0701c,0x0e5980e0180f038,0x6e0f80e0784e018,0x0e07a260180e038,0x06c380e0180e038,0x061f80e0384e038,0x060380e038de038,0x060380e0380e038,0x0e0380e0380e018,0x7c0f81c8c5f6018,0x0c1f00c0344c1f0,0x1c0371c3717c630,0xc0301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x9cf059ce7267186,0x9ce738be739ce73,0x806738065580673,0x9ce038267380601,0x9ce739ce0380e73,0x9ce5180e0380601,0x3311980e5180601,0x01c0339c5f39e07,0x01c0700cf300c03,0x0380702678bec37,0x2f9ce0380e01806,0x019de039ce739ce,0x0723169800d84de,0x1f18c0300d0303e,0x0717ca333c1f17c,0x4a58c0328c1f28c,0x060380e1380e1b8,0x06018060780e018,0x061180e0984e018,0x061f806058061f8,0x0e038061f806058,0x060180609806018,0x260181601846018,0x06018060387e038,0x161185601806018,0x060180601846018,0x1c0300c0782ca0a,0x0c0300c0300c030,0x0c0300c0700c070,0x1c1300c0301c070,0x1c070dca303c030,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0xb08bb86f03900c8,0x9e60f83e0fa0601,0x80e0380e0183e67,0x07344ff60380e03,0x07c1f07e0707c1f,0x08c1f07dd303c1f,0x07c0308c1f07c03,0x07c3715c0f0ddc7,0x071a30dc0f03c0f,0x07c0f0727f00c1f,0x08c1f03c1c70c0f,0x00c1f07c0f00c1f,0x0784e1a44294c07,0x0784e0384613c36,0x079b6039ae1b80e,0x0384e0380e1b9e6,0x2030e0384e1b87e,0x039b6039b60384e,0x0783e0784e03826,0x1380e0380e0382e,0x1380e0980e0580e,0x0380e1b838cb81e,0x038460384e0380e,0x0707c1cff60380e,0x2340c0f07c1f07e,0x1f00c2307c0307e,0x1f03c1f03c3718c,0x0f09c0f07cb300c,0x070dc0f07c7707c,0x1f01c270dc070dc,0x0f01c1f00c1f08c,0x1f00c1f03c1f07c,0x06025a602449fec,0x08b580e03806038,0x060380e0380ec38,0x86018060380e038,0x0e039360380e078,0x5e0180e0980e038,0x0e03868cd80e079,0x460380e3580e038,0x416980e0380e038,0x0dc30dc0300e071,0x0c0f00c0701c070,0xc0728c1f0ec1f4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x86e01807038a096,0x8062f80e1b8a6e3,0xd33e983e1da0607,0x28ca381c3728ca0,0x28ca328ca328c37,0x00d8728ca300c67,0x28c3728ca328ca3,0x28c34a3c0328ca3,0x17c0704c036fc1f,0x1ac0701ca303caf,0x01ca301c2717c07,0x0f83e0e6a1eac07,0x0783e0f83e0fc0e,0x0f868bd83e0f99e,0x1b99e0f868c583e,0x0f83e0781e0f81e,0x1383e0f81e03826,0x1b83e1b8ae0f80e,0x0f838cb9e60f83e,0x348a5b580e0f84e,0x0708c2781c0f09c,0x0731c3701c0f09c,0x0701c373bc0f32c,0x0f09c0704c24b0c,0x0701c0705c0f07c,0x0709c0f09c1701c,0x3f22c0709c370fc,0x0736c072bc0709c,0x0709c0b0ac0709c,0x1c68c0f09c0704c,0x0701c0701c070dc,0x3b01c2301c2701c,0xbe0381e578be609,0x861b97603956578,0x56038860384e2f9,0xce0795e542a6039,0x0e5580e5780e2f9,0x0e5781e1b81e578,0x0e038860384e038,0x6e079b60390e038,0x860384e0380e2f8,0xb60380e0380e038,0x9ce739ce739354e,0x9c0704ce70dce73,0x9c0701ce703caf3,0x9ce761ce73917f3,0x9c0739caf39ce73,0x9ce739ce701ce70,0xcca339ce701c073,0xce733c0728ce73]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x83e0f83e0e6b21c,0x868c183e0e2ae07,0x86e7d83e1b8460f,0x83e0f81e0783e07,0x83e0783e1bc0e07,0x83e0f83ee386e1b,0x81e1381e038260f,0x84e039460380e0f,0x80e0f80e1383e03,0x01c0301ca0cd603,0x01c0701d8728c07,0x01c0701c0700c07,0x01c0701c0701c03,0x03caf00c0704c07,0x1ac0701c3728c07,0x01c0701c2701c07,0x5781e1b9723ac07,0x1b8460f82603956,0x1b9ce0795603956,0x0981e0f81e03956,0x0395e0380e0580e,0x0381e0395657c16,0x0380e5780e0586e,0x1b83e0780e3b80e,0x0380e0384603816,0xd980e03808d380e,0x0704c0f09c348b4,0xab03c1f0bc0f09c,0x2739ce703caf01c,0x0b01c270dc3f01c,0x0f01caf01caf01c,0x0703c2701c1309e,0xab01c2701c070dc,0x2701c1301c27091,0x0709c070dc1f03c,0x0708c0709c0701c,0xce726ba2dc0701c,0x167383e739ce1b9,0xce7381e579ce038,0x5e739ce73806559,0xce039ce0b80e739,0xce0b80e739ce1b9,0xce73c0e019ce039,0xce0380e739ce739,0xce1b946739c8d79,0x7cd9806df80e519,0x5995f0b85e5c461,0x0b82e398fe5c35e,0x1782e3995e57976,0x3f848d582e17966,0xdd85e0a5de0b82e,0x0b82e0b848df970,0x60a36e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0xc4e0782e0e46a76,0x82e0e36607b4603,0x34e03b1e0f84603,0x8860782e0381602,0x82e0384e0381e07,0x8160bc560381603,0x80e0f80e0782e03,0x82e0a36e0382e03,0x3860782e0381603,0x80e0b80e0383e06,0xd84ed80e0380e09,0x03d0301c0f03c0c,0x07cfb03c0304c0f,0x00c0f07c0703c07,0x03c0f03c0703e07,0x07c2f01c0f031bb,0x03dc707c0f03c0f,0x03c0f031c300c0f,0x03c0f05c0701c0b,0x04c0f01c1701ca3,0x03c0705c0700c07,0x0180e507d301c07,0x0180e038060380e,0x03c0e0180e0380e,0x0237e0380e03806,0x0380e0380e0180e,0x0180e0580e03806,0x3583e5180e0795e,0x0380e0382e0380e,0x1580e0380e0382e,0xacc7c0f2bce4c55,0xe701c0f2bc072ac,0xe739c0f2bc072ac,0xe45bc072bc0701c,0x072bcaf61c072bc,0x072ac072bc072bc,0x072bc0f39c0f10c,0x0b01caf01c0701c,0xcb03cdb0131b01c,0x9b01c0701c073c1,0x6b01c0701cfb01c,0xce739ce739c9aa6,0x1e579ce7386e739,0xce559ce7395e738,0xce739cec39ce739,0xce7380e7395e739,0x46739ce739ce739,0xb67399e519e6799,0x3c1f07c1f07358e,0x7c1f0dc205915b0,0x3c3718c1f0dd870,0x3c1f07c0f03c1f0,0xdc1f0dc1f0d15f0,0x3c1f07c1f07dc70,0x7c3709c1f03c270,0xc1f07c0709ca30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x9ce1b9ce73c09b8,0x806c39ce739ce73,0x9ce739ce739ce73,0x9ce079ce739ce1b,0x9ce1b9ce726de01,0x9ce079ce179ce73,0x9461b946019ce55,0x03e04fa711806df,0x04c0f40c0703c0f,0x03c0707c3b03c03,0x0337300c0f07c07,0x04c0c73c1f03c07,0x03c1f0bc0700c0f,0x03c0303c0f71c1f,0x03ca303c0703c0f,0x03c0f1dc0f03c03,0x1186e1386e2a93b,0x1f86e0381e1380e,0x0386e2f81e8180e,0x0f8ae0784e1f80e,0x0380e0384e0386e,0x0783e0784e03826,0x0380e0380e0382e,0x0784e1f80e0980e,0x0380e0380e1b83e,0x0380e0380e1384e,0x9b17d9b17d987d6,0x5739d8717dd717d,0x6700c3717d9b17d,0x1f0dc3707c1f0d3,0x362fb3104ca307c,0xee2fbae2fb362fb,0x6e2fb362faa673a,0x3e1b8060186e1b8,0xa65183e0f86e0f8,0x3e3307d1b07e30a,0x708707d3707dc73,0x3c1f1dc0f070030,0x1c0707c0f07c770,0xdc0f03c0f01c0f0,0x303c0f03c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0x8f61b8ae1b9728a,0x9761b8ae1b8465d,0x9ce8183e0986e1b,0x8861b83e1b9c8e9,0x83e1b87e0f86e2b,0x9867386e5d87ec3,0x83e1b84e0f9661b,0x86e0f86e0f9661b,0x86e2b83e0983e0f,0x86e0f8ee1b838eb,0x83e0f83e0f86e51,0x41c5f47c5f411a5,0x43ce75bc5f75c5f,0x07c370dc5f41c5f,0xf641328c1f0dc1f,0xf78bef78be8d8be,0x478be9a2c67f8be,0x1b86e0780e0f8b8,0x0786e0f81e3181e,0x1f46c1f7b2a983e,0x1f4dc1f73ccf7bc,0x7703c1c01c1c24c,0x1f03c1f1dc0f07c,0x0f07c0f03c0701c,0x0f03c0f0bc3703c,0x6e1b9ce726297cc,0xce739762f9ce1b8,0xce279ce738061f9,0xce739ce739ce1b9,0xce1b83e019ce559,0x1e1b91e019ce2f9,0xdcb9276018be519,0xdc570dc230dc570,0x9d0307cab0dc370,0x0c3707c3739e133,0x7c370fc1f0dc571,0xcc3730ce70dcbb0,0xcc3707c3709c1f2,0x7c1f39c1f0dc1f2,0x71e70dc5707c130,0x7ccf28c3707c370,0xc1f07c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x86e1b86e43869f4,0x86e503e61b90e51,0x83e1b83e3b86e0f,0x86e0f86e0f8ee1b,0x83e3b86e4383e43,0x83e1b9461b83e1b,0x90e1b90e0f90e0f,0x83e1b83e1b8460f,0x17dd47860f83e51,0x17dd717dd717e2f,0x17d0717d3339173,0x07c1f00c030dc37,0xe83eb28c1f0dc37,0xe99cee99ce8b9ce,0x099ce819ce979ce,0x519465194651998,0x518064794651946,0x2c5dd0346dd0416,0x8f03c0c26d034d1,0x360fba154c0303c,0x6e0e2f667ba60fa,0x1e0e02e0e13e0fa,0x1e0783e3b81e078,0x1e0781e0380e0f9,0x1e0785e6781e078,0xed1b2edd0dc6078,0xe0a32ed3738dd32,0x8c1f1dc1c06d6b2,0x3c6b07c0f07c772,0x7c0f07c0f1ac1f0,0x3c0f28ca307c0f0,0x3c8f14c1f1dc0f0,0x303c0f03c770]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0xa0e2fa8e2fa08dc,0xa1e73b0e2fbae2f,0x86e1b86e2fa0e2f,0xa565183e0f83e1b,0x33dd307d1b07dd0,0x070af07d3707dc7,0x07c7703c0f0701f,0x01c1f03c1f1dc0f,0x0bc3703c0f03c07,0x1b86a44c0f03c0f,0x725f61b8ae1b846,0x0f9ce8183e0986e,0x0986e2783e0986e,0x5d83e1b8ae2783e,0x1b83e1b9867386e,0x0f9661b84e0f966,0x7f83e0f86e0f86e,0x1b8ae0f8261b839,0x0f83e1b9461b83e,0xcf07c00e160f83e,0xbb00c3700ccf00c,0x3707c3480c1f0dc,0x1cc0c1f03c0703c,0x1f07c0307c1303c,0x570dc0307c1307c,0x1f0dcbb07c1f0dc,0x1f0720707cf328c,0xae1b8461b86a3ac,0x3e0986e726161b8,0x3e0986e0f86e5d8,0x3e1b8ae0f8261b8,0x661b9867386e5d8,0x6e1383e5986e0f9,0x3e1b83e1b83e598,0x3e0986e0e61e0f8,0x6e5186e0f86e2b8,0x945d83e0f83e0f8,0x8ce715ce708ce73,0x9c5739c1339ce73,0x8ce739cab39ce73,0x920f39ce715ce70,0xcce739ce730ce73,0x9ce485ce708ce72,0x331339ce739ce73,0x8ce715ca0a4ce72,0x8ce733ccf28ce72,0x2132]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0x86e1b86e1b9714a,0x86e7399e1b86e1b,0x86e0f83e0f8be0f,0x86e0f8be1b86e0f,0x83e1a6460f86e0f,0x2e4ed80e0f80e11,0x08c370dc3715c37,0x0dce788c3715c37,0x0dc1f39d0307c13,0x0dc5713c3713c1f,0x39c372ec4361c1f,0x07cb30dc1f0dcc3,0x07c3707cb30dc23,0x07c7707c1f2ec37,0x07c3715c1f04c37,0x07c2707c3728c37,0x1b86e108c307c1f,0x7264e1b8ae1b846,0x739ce8383e0986e,0x2786e2783e0986e,0x0f86e619ce1b8ae,0x5986e1183e5986e,0x5d83e1b83e1b83e,0x0f8261b8399583e,0x1b9461b83e1b8ae,0xe983e0f83e0e43e,0xbb17c5f2ac5f173,0x4f0dcab17c4f0dc,0x5f3932f17c3717c,0x5f0dce72ac372ac,0xbb17c372ec5f0dc,0xe70dc5f0dc5f0dc,0x5f0dc8717c34ccc,0xb728c5f0dc5f0dc,0x661b801ccc370dc,0x3e0f9661b83e0f9,0x3e0f9660386e138,0xbe0187e019ce1b8,0x3e1b86e0781e018,0x3e1a4ce1b9ce1b8,0x3e1b83e1a45e018,0x6e0f86e0183e1b8,0x7cb30dc00c361b8,0x5c0307c130dc1f0,0x0ccf0dc1f0dc371,0x3c0f00c5f00c3f0,0x7cb70dc1f0dc370,0xd3370dc1f07c030,0xce707c3700c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0x86e2f9ce739c9ae,0x8262f9cee99ce73,0x83e2f9cee99ce0f,0x81e7381e579ce1b,0x9ce5d9ce739ce2f,0x9ce2f9ce739ce0f,0x8be519ce4783e0f,0x39ce7002bd83e51,0x39ce739c0339c03,0x00ce72ac5f39ce7,0x2ec1f39ce774c37,0x07ce700ce739c37,0x2fc0320c1f39cbb,0x9f83e006e307ca3,0x0f81e078061b801,0x1b81e0f9661b83e,0x0186e1181e0f966,0x1b9ce1b81e0f966,0x0181e0f83e0e456,0x0e68e0f81e0e46e,0x6183e0f83e0181e,0x3715c3708c370d4,0x0307c130dce4d0c,0x4f07c130dc1f39d,0xbb07c3715c4f0dc,0x3707c3730ce70dc,0x1f2cc3708c1f2cc,0x4b07c1f0dc1f0dc,0x3715c1f04c37073,0x1f07c3728c3707c,0x3e0f839ccc1f07c,0x1e1b81e0f91e0f8,0x3e0f81e0f81e138,0x1e0f81e0f81e1b8,0x3e1b8ae0783e1b8,0x1e0f8260f83e1b8,0x461b83e0f86e2b8,0x3e0383e1383e739,0x0ca30dc00b960f8,0x8c3703c0f00c370,0x0c5328c0328ca32,0x7ca0d3ce707c370,0x9d0300c1f04c371,0x7cbb28c3707c373,0xc1f07ca30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0x99e0199e0f801b8,0x43e0f86e5d86e01,0x81e0181e1b83e1a,0x83e0981e0e6a60f,0x83e0983e0f83e01,0x83e0f86e2b86e01,0x83e799460f86e5d,0x2ec351d60f83911,0xd5c372ec3708c37,0x391e307c130dce4,0x0dcc307c1339c1f,0x0dcbb30c372ecc3,0x2cc3707c3730ce7,0x0dc1f2cc3708c1f,0x0735b07c1f0dc1f,0x07c3781c1f04c37,0x07c1f07c3728c37,0x0583e726ba3ac1f,0x1781e059ce8181e,0x5d9ce0f85e1783e,0x0981e5783e0783e,0x0781e0e45e0783e,0x0f85e078160f81e,0x599611981e7381e,0x078160f819b181e,0x0781e0f9460f85e,0x0981e078191b81e,0x3766c3766c37752,0x3777c3761c5f66c,0x0f09c1f03c3766c,0x0f07c0300c3703c,0x362fba972c0307c,0x0e2fa0e2fa0e2fb,0x2e2fa0e2fa1e73b,0x6e0f8060f86e078,0xae5183e0186e1b8,0x3e078060783e1a5,0x51699460f83e018,0x1c0741c074ac1f7,0x1c0743c075cc074,0xc0f00c0300c074]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0xa0e03b362fba92c,0xa7603b0e03a0e03,0x8060f81e03a0e03,0x806018060180601,0x806018060180601,0x39e2f39dd4a0601,0x39d3b39dd739dd7,0x07ca333d8739d07,0x00ca328c0300ca3,0x28c0328ca328c03,0xea25b23c0300c8f,0x83a7099b0e83a8e,0x0181e4781e06166,0x4777ddce6601806,0x0f0918736d0f09d,0xcf07c0309d0f09d,0x1f00c1300c0307c,0x0b01c0f00c0325c,0x0304c0300c0300c,0x0300c1f0323b00c,0x0300c0304c0300c,0x3e5183e0093b00c,0x3e4380609806018,0x0e0780643806c38,0x260180601806058,0x260f81e01826018,0x212380601806018,0x060180609806098,0x060983e2b806098,0x068380609806118,0x260182601826098,0xdd470ddd48c6018,0xdd3b28d870dd070,0x7c1f0d06f0dd070,0x8c0f07c0f03c1f0,0x0c0300c0300c032,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0xbae0fc5e0fba97c,0x16e0fa760e31667,0x81e0781e0e0460e,0x80e0f91e0783e3b,0x81e0181e0781e03,0x81e064766781e0f,0x15dd4e660181e09,0x2ed8766d9b15d9b,0x07c2f15d9b15d3b,0x07c3707c34d9c1f,0x07c0f07ca307c0f,0x03c3703c1f03c17,0x03c1707c0f05c0f,0x03c0f1dc1f07c1f,0xa38aeea6e303c0f,0x9d84ec39b68384e,0x1b83e0184e8384e,0x0183e018060183e,0x018060580e07806,0x178060980601806,0x01806018060f81e,0x218060180601826,0x9b43c2751ddf773,0x2409c2743c2743c,0x0300c1f23c1f00c,0x0300c0302c0703c,0x0300c1f0324300c,0x0304c0300c0300c,0xa9b8c0300c5b07c,0x7665a0e13a8e43b,0x0613a0e13b0e13a,0x1e018060f8be0f8,0x060180601816038,0x26018060183e018,0x060183e0789e018,0x060980601806018,0x1d9b39dd4966018,0x1d0701d0f01d070,0x8c0301d8701d070,0x7ca300c0300c032,0x0c0300c0300c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 6 (readPacked [0xa0e13a8e5dba99a,0xb0e13a0e13a764d,0x8060f9460f80613,0x806018160381e01,0x8060f81e3b80601,0x806018060180601,0x80609806018060f,0x75cbb8bcbb75385,0x64cb82ecbb4edd7,0x1dca307c770702b,0x07c0f1ac1f28c1f,0x03c1f03c1f03c6b,0x03c0f03ca328c1f,0x90c0f23c5307c77,0xea4b303c1303c0c,0xeb8beeb8bf178be,0x838be9d9ce7d8be,0x018061b83e1b8be,0x0f83e018061b86e,0x718060f86e01806,0xcb41c2751c87753,0x2741c2761c274ec,0x0300c1f17c1f00c,0x0300c0302c0703c,0x0300c0307c0300c,0x0307c0f13c0304c,0x1300c0300c0300c,0x5e2fba936c0300c,0xce2fbae2fbae2fc,0x6e2fa0e2fa6e73a,0x6e1b8060186e0f8,0x060183e0f806018,0x521d9460183e1b8,0x9c0741c0766c377,0x1c0741c0742c075,0x0c0300c0300c074,0x0c0300c0307c1f0,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c222 : R 222 6 (readPacked [0xa0e13a8e5dba9b8,0xace13a0e13a6e4d,0x8060f9460f80613,0x806018160381e01,0x8060f81e3b80601,0x806018060180601,0x80601806098060f,0x17dd49660182601,0x17dd717dd717e2f,0x17d0717d3b39d87,0x0dc0300c3707c37,0x00c1f07c0300c37,0xea5cb00c1f0dc03,0xe399eeb83f1783e,0x178385f83e9d83e,0x0783e3b81e07838,0x0380e0f81e0f8ee,0x1b81e0f81e0181e,0x0181e0981e0785e,0x5700c230dc01406,0x2300c2308c7b0dc,0x1300c030dce700c,0x3715c0300c3f00c,0x3f00c230fd8700c,0x1f00cc300c0308c,0x0304c0300c1301c,0x0308c0300c0308c,0x0300c130dc1f00c,0x0300c0308c0304c,0x0b00c0300c2300c,0x1ee9ba6e9a36e82,0x1e0f86e1a1869a3,0x4dd346dd03260f8,0x7c3740d3464dd37,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c228 : R 228 6 (readPacked [0xa0603a4e1bba0e6,0xb5e03c3e03a0603,0x8060180603a0603,0x8060f8060180601,0x00c3707c3700425,0x07c0300c3739c03,0x00cab00c032ac07,0x2ec032ac0300c23,0x00cab2ae0b01c1f,0x2ac0308c032ac03,0x00c3707c032ac03,0x00c0300c0304c03,0x00c0321c0096c03,0x1b90e0f86e007fb,0x0186e5180611806,0x018063b80e0f806,0x0f8060180601826,0x118065d8060186e,0x438060180601806,0x33806018ce1b806,0x438063380611806,0x010960180643806,0x0304c0707c2f0dc,0x0300c0339ce700c,0x0304c0308c030dc,0x6700cab00c030fc,0x0304c2383c07072,0x2308c0300c2300c,0x0300c030dc1f00c,0x0308c0300c0308c,0xa0b4c0300c2300c,0x0685b7e81a068db,0x01b583e5180819a,0x761b8be1b8061b8,0x7dd317d1b17dd08,0x7d3739d6717dd31,0xdc3707c3717d031,0x7c0307c1f00c370,0xca307c371]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c234 : R 234 6 (readPacked [0xa0603a361bba0e6,0xa0603a1603ace03,0x8060180603a0603,0x8060183e0180601,0x07c0300c1f282d1,0x08c0300c0361ca3,0x00c0300c8700c03,0x00c0300c0300c03,0x00c0317c0300c03,0x00c0300c0300c13,0xe9ba68dba096c03,0x518181a18e9bb8e,0x458061b86e0f946,0x5f74c5f46c5f742,0x5f4dcf371c5f74c,0x370dc1f0dc5c32c,0x1f20c0f33ccf0dc,0x1307c3717c1f07c,0xbee98be8d8bee84,0xbe9b9e6df8bee98,0x9e1b83e1b8be818,0x6e2f83e0f806679,0x9c1f004c583e1b8,0x5c0304c0300c1f3,0xac0308c0304c1f1,0x7c5700c030fc032,0x0c0304c2361c030,0x3c0308c2300cbb0,0x0c0300c0302c070,0x0c1300c1300c130,0x0c0300c1f03c030,0x0c0304c0304c030,0x300c0300c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c240 : R 240 6 (readPacked [0x806019ce0f9c9cc,0x9ce09806739ce73,0x826019ce739ce01,0x9c9b79467380673,0x8be739cf038be73,0x956019ce098be73,0x946739462f8062f,0xdc61b94137b7e01,0x7cc0300ca307ca0,0x28ca328d8728ca0,0x28ca300ca304c03,0x0028f28ca300c03,0x28c5f30ca328ce7,0x28c1317ca317ca3,0x28c5f00c5f40c03,0x8d83ee857b0dca3,0xa383ee39e6e983e,0x078386b83e9b838,0x0f85e0783e1781e,0x1b81e0783e0f81e,0x0781e1781e0380e,0xd346dd04660781e,0x0c36d377413771d,0x53032f303cbf03c,0x064780601806005,0xf60180601801298,0xce0180641806004,0x067380601806018,0x260180601806018,0x82bd80601806018,0x0c0300c0300d872,0x0c0300c1300c1f0,0x0c0300c1300c030,0x0ce700c0300c030,0x8c0300c0300c030,0x300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c246 : R 246 6 (readPacked [0x806739ce73801fe,0x806558067380601,0x976019560195655,0x956118f60182673,0x80601956039ce01,0x956198060180601,0x806019ce4180655,0x806338060180601,0x004258060180609,0x00c0300c1c9bc1f,0x96c0300c1300c1f,0x00c0b01c0f1ac00,0x042c300c2300c03,0x8ac0703c0300c13,0x00c0300c0302c13,0x07c0c9fc0304c13,0x00c1300c0300c03,0xec75b00c0304c03,0xe39c6ed8ae918ae,0x0f8a86f8aeec32e,0x0783e1786e0f85e,0x1d81e0f85e0783e,0x0f81e0b83e67839,0x2783e0f83e0782e,0x1b83e0f81e0781e,0xd8d260781e0781e,0xc733ddb07d2307d,0x3b070e307ddb07d,0x0f07c7703c0f070,0x0701c1f03c1c90c,0x1f0bc0f03c0303c,0x8f03c1f0bc0f03c,0xfb00c0f04c0f0dc,0x0e0f81e0781e067,0x19b981e0783e038,0x3e0381f0383e038,0x1e0381e0786e078,0x193f81e07b8e0f8,0x060781e1781e078,0x060180601946018,0x1e0182607806098,0x0c00c8607806098,0x1ca300c0300c030,0x0c0300c0300e070,0x0c0300c0300c030,0x0c0307ca300c030,0x4c0300c0304c030,0xac0300c1300c030,0x300c032]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c252 : R 252 6 (readPacked [0x83e726de0f83a12,0x9660783e0783e07,0x83e0783e5d9ce0f,0x8393381e0f81e57,0x83e2b81e0981e07,0x9ce59a068981e09,0x83e066e6078ee27,0x81e0783e5183e07,0x81e1781e0981e07,0x40c0746c1f742f9,0x40c0742c0467c07,0x00c0300c0740c07,0x07c0f00c0300c03,0x00c1300c0300c03,0x00c0f00c0300c03,0x0fba19ac0300c03,0x0e34677ba60fa36,0x0e1ce0e24e0fa6e,0x0783e2781e0781e,0x0f97e0783e2781e,0x0f81e0781e0380e,0x0781e1799e0781e,0x1f0047581e0781e,0x1f00c0300c1f23c,0x0097c0300c1300c,0x0300c0302c0703c,0x1f0329700c0300c,0x1300c00a6c0300c,0x1300c0304c0300c,0x2300c1307c5700c,0x1300c2300c1300c,0x1300c1300c1300c,0x1e4791e008c300c,0x7e003d601806019,0x0e2980705806004,0x0601806018017b8,0x060191e2853e018,0x060192e018064f8,0x1e2b80149806018,0x060980611806099,0x060980611806118,0x047580609806098,0x0c0300c1f28c1f0,0x0c1300c1f04c870,0x2c0703c0321c030,0x0c0300c0300c030,0x0c0300c1f03cb30,0x0c0300c0304c030,0x0c1307c5703c130,0x0c3f00c7700c230,0x0c1300c1300c130,0x300c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c258 : R 258 6 (readPacked [0x8060f9460f80244,0xb0e0183e4380601,0x806438060182611,0x806018060580e07,0x83e078060182601,0x806098060180601,0x806098060180609,0x806118060983e2b,0x826098061f80609,0xe66018260182601,0x1dc0f07c7703c0c,0x03c0701c1f03c1f,0x03c0f03c1f03c1f,0x07c0f03c1f0bc0f,0x03c0f03c0f0dc0f,0x04c030028f00c03,0x00c1300c0303c03,0x5066b03c0304c0f,0x018060180601b0e,0x018060180601956,0x11806018061b806,0x018060180601806,0x09806018060e51e,0x018260180601806,0x0caa60180611806,0x1f03c0f07cb303c,0x0f07c0f01c0701c,0x0f00c5300c0303c,0x0f00c0303c0304c,0x0f03c370bc0f07c,0x3e0082303c0f03c,0x0e078060183e518,0x0e01806098060f9,0x06018160381e019,0x3e0780601806018,0x060980601806018,0x460182601806018,0x261f86601826018,0x060980609826018,0x0d1b74155806098,0x803c1cd034ddbf4,0x7c1f07c1f00ca32,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c264 : R 264 6 (readPacked [0x8060f9460f801f4,0x806098060f80601,0x8160381e0190e01,0x806018460180601,0x806018060f81e01,0x806098060180601,0x8060983e2b80609,0x8061f8060980611,0x07c010960182609,0x2ec0300c0307ce7,0x00c130824700c1f,0x02c0703c032ec03,0x00c1300c0300c03,0x00c0307c0304c03,0x00c0304c1300c03,0x00c1300c1f00c03,0x0cc0304c0300c03,0x8dba0aac0304c13,0x21a0077a6ee1a06,0x0f8060781e51940,0x1b7412d81e0183e,0x441d0f34ddc774d,0x1f07c1f03ca3280,0x71399761052b03c,0xf60997609846099,0x4e5995131956118,0x265582611826398,0x56118265c54e098,0xd60982609826105,0x0c0307ccf07c011,0x824b00c1c7bc030,0x3c0325c0300c130,0x0c0300c0302c070,0x7c0cabc0300c130,0x4c1300c0300c030,0xec0304c0300c030,0x4c231ec0304c1f2,0xcc0335c0319c030,0xc0304c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c270 : R 270 6 (readPacked [0x8265d9c65d8414a,0x8463d8265d82611,0x8e61396655c1655,0x826099560984609,0x8464f846099715b,0x743ad8260982609,0x4dce374c8746c87,0x07c843d12b71c87,0x03c1f13c5f07c4f,0x03c4307c0f10c1f,0x07c4f03c1f03c1f,0x03cbf2dc1f13c0f,0x17c3707c0f03c4f,0xe85a303c0f03c0f,0x9b97ee983e8d83e,0xb58387d83ee383e,0x3b80e0381e0783e,0x5181e0f8ee0783e,0x078be0781e07806,0x898060781e2781e,0x0300c1f28c1f004,0x1308d8707c8700c,0x0703c0321c0300c,0x1300c0300c0302c,0x2300c1f03c0300c,0x1300c1300c0300c,0xbb00c1300c0300c,0x1300c2300c1307c,0x0304c13002cf00c,0xc140c0304c0304c,0x4e03b4603b460fb,0x4603a7e03b46023,0x06018060780e03b,0x060180601806038,0x060181e01806018,0x1d0307dd08c6018,0x1d1b01d0301d030,0x0c0f0105301d030,0x0c0300c0f00c030,0x0c0300c0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c276 : R 276 6 (readPacked [0xb5613b571dc71c2,0xb561235613a9e57,0x9465180e0782e13,0x806018060983e01,0x8060983e0182601,0x83e07806018ce01,0x806018060182601,0x8d3858060182601,0x5fcaf69c2769e37,0x11c2769c2752c27,0x0dc3701c0f05c27,0x00c0304c0307c03,0x00c0300c1f00c03,0x04c0307c0f00c13,0x00c0304c0300c03,0xeb9ceea61300c03,0xd79cea39ceeb9ce,0x07a0e839cedd9c8,0x519460180651946,0x518060194633946,0x0f8065181601946,0x6c5be018be51946,0x78c3778c37782bd,0x4fc37781b363c37,0x07c1f03c3768c37,0x02c0f0dc0f00c03,0x00c1f07c5f00c37,0x00c0f07c1cb6c03,0xeb86eeb86eea5f3,0xa386eeb9cebd86e,0x0f83e0786e8386e,0x1b81e0e6ee01806,0x0f86e0186e05806,0x0783e518060183e,0xd37416983e51806,0x5740d1b74dbf74d,0x1f072df00c03280,0xc1f07c0300c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c282 : R 282 6 (readPacked [0xabed5b56f5bd1cc,0xb560bb560a36e0b,0x80607806065b60b,0x8017381e0181601,0x8260180e0387e01,0x806058060181601,0x8060181e025c601,0xe16018060580601,0x03d4741d0703dd4,0x03d0703db7031bb,0x01c0701c0703103,0x01c0701c0f002eb,0x01c071ac0703c07,0x00c0317c07012e3,0x00c0301c0302c03,0x51ba95ec0700c0b,0x0237e03a8e03a0e,0x03a0e03a0e03a1e,0x018060180601806,0x0181e2f80601806,0x01806018061f806,0xd77538580601816,0xac4ecaf51caf41d,0xa328d0741caf43c,0x6700c6700ca300c,0x6700c0728ca300c,0x6700c0b00c0300c,0x0300c03282eb00c,0xe700c0300c3f00c,0x0e83baeea75b002,0x2e8382e8782ea3a,0x1e018196f8282d8,0x260180e03806018,0x0e3580601816018,0x060580601806078,0x1e0181601816018,0x1601816018061f8,0x1da378de0b46018,0x1da30113f01d8f0,0x0c0301da301d3f0,0x0c0300c3703c030,0x02e700c0300c0b0,0xcc0300c0b00c030,0x300c00b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c288 : R 288 6 (readPacked [0xa00a19f681ba0b4,0x5d60380883a068d,0x806018017980e02,0x69da70bde4eb601,0x05d3f05da705d8f,0x03c0303c1f05da7,0x01c0b05c4700c03,0x00c0b00c1300c07,0x00c0303c0300c0b,0x03c0705c0302c03,0x00c0300c0b00c03,0xf1bc617bc1aec03,0x17a7e17bc0e1b96,0x0381e0b83e16216,0x03816065e60782e,0x038860785e0781e,0x0f80e0782e0380e,0x0383e078097180e,0x2f753c180e0380e,0x174ec1761d0741c,0x0f07c1741c1751c,0x0701c0300c0f00c,0x0300c0b00c0300c,0x0b00c0b00c0303c,0x0705c0300c0b00c,0x0300c0b00c0303c,0xa954c0300c0300c,0x0e03af603a0e0fb,0x0e03a0e03a8e03a,0x06018060181e03a,0x1e0180601806018,0x060580601806078,0x3ca127601806018,0x0c7700c0f1dc030,0x2c0304c0301c070,0x0c0303c0300c030,0x1c0302c08bbc030,0x2c0302c0300c0f0,0x0c0300c0b00c030,0x0c0b03c2f00c0b0,0x2c0302c0b00c230,0x2c0302c0b06c030,0xc0302c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c294 : R 294 6 (readPacked [0xb8ee9ba607ba1a4,0x21e07a3607b6e07,0x81e3580e060be06,0x80e0381e0181e03,0x80e038060380e35,0x80e0b83e0381e01,0x80e0580e0382e03,0x75dd70bdd4f0601,0x0bd5b0bdd72cd8b,0x01c0f073770bd9f,0x072d701c0f28c0f,0x03c1701c0709c07,0x05c0701c0707c07,0x03c0f03c0702c07,0x01c1701c0701c6b,0x83966ea70b01c07,0x8382ea382e83a0e,0x3581e5182ebd82e,0x01806098060380e,0x0780e358060181e,0x018060580601806,0x018060780601816,0x018160180605806,0xbb39ce765ce5126,0x0339ce739ce740c,0xaf39ce739dd0c5d,0xe73932739ce730c,0xe4cece72ace4cbc,0xe73935f39ce4dbc,0xe739ce739ce739c,0xa339ca333d0328c,0xe733ccf2834f33c,0x0f85e0e9133f28c,0x1383e0791e8181e,0x418399581e0f85e,0xb183e066e60e666,0x0781e0f81e0f819,0x0f81e0f8599181e,0x07819a98399b8a6,0x5d86607819a381e,0x2869e0f81e0f85e,0x0781e0981e0991e,0x3775c375125981e,0x3775ce761c3775c,0x1cddc3741c3775c,0x370dc070dc3703c,0x0f28c070dc1707c,0xc1f28c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c300 : R 300 4 (readPacked [0xa061ba061ba3136,0xa061ba10e79f61b,0x81e0f81e1a23e1b,0x81e1b80e0381e25,0x83e0f839b586e07,0x40c37501e181e0f,0x42e233ec3774c37,0x07c3740c3740c37,0x0dc3703c370dc0f,0xe9a3096c1f03c1f,0x33a06e9ba6dfba6,0x0f83e0f94603940,0xd374c0f462f983e,0x0f74c0f6cc0f71d,0x0f1ac0c1ac0c48c,0x0f01c0f00c0f01c,0x0701c0701c68dac,0x0701c1707c0701c,0xc0701c0705c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (appendSafe (chunkSafe Layer4.safe c6) (chunkSafe Layer4.safe c12))) (appendSafe (chunkSafe Layer4.safe c18) (appendSafe (chunkSafe Layer4.safe c24) (chunkSafe Layer4.safe c30)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c36) (appendSafe (chunkSafe Layer4.safe c42) (chunkSafe Layer4.safe c48))) (appendSafe (chunkSafe Layer4.safe c54) (appendSafe (chunkSafe Layer4.safe c60) (chunkSafe Layer4.safe c66))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c72) (appendSafe (chunkSafe Layer4.safe c78) (chunkSafe Layer4.safe c84))) (appendSafe (chunkSafe Layer4.safe c90) (appendSafe (chunkSafe Layer4.safe c96) (chunkSafe Layer4.safe c102)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c108) (appendSafe (chunkSafe Layer4.safe c114) (chunkSafe Layer4.safe c120))) (appendSafe (appendSafe (chunkSafe Layer4.safe c126) (chunkSafe Layer4.safe c132)) (appendSafe (chunkSafe Layer4.safe c138) (chunkSafe Layer4.safe c144)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c150) (appendSafe (chunkSafe Layer4.safe c156) (chunkSafe Layer4.safe c162))) (appendSafe (chunkSafe Layer4.safe c168) (appendSafe (chunkSafe Layer4.safe c174) (chunkSafe Layer4.safe c180)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c186) (appendSafe (chunkSafe Layer4.safe c192) (chunkSafe Layer4.safe c198))) (appendSafe (appendSafe (chunkSafe Layer4.safe c204) (chunkSafe Layer4.safe c210)) (appendSafe (chunkSafe Layer4.safe c216) (chunkSafe Layer4.safe c222))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c228) (appendSafe (chunkSafe Layer4.safe c234) (chunkSafe Layer4.safe c240))) (appendSafe (chunkSafe Layer4.safe c246) (appendSafe (chunkSafe Layer4.safe c252) (chunkSafe Layer4.safe c258)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c264) (appendSafe (chunkSafe Layer4.safe c270) (chunkSafe Layer4.safe c276))) (appendSafe (appendSafe (chunkSafe Layer4.safe c282) (chunkSafe Layer4.safe c288)) (appendSafe (chunkSafe Layer4.safe c294) (chunkSafe Layer4.safe c300)))))))
end Layer3
end Step128906Sens.B10
namespace Step128906Sens.B10
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xcb6279c8145b294,0x886278d6219c033,0x07eb5b66b3ca807,0x84ed9b1e2184808,0xc0f078480a03613,0x866b2076b388017,0x096278d61399830,0x88613886120d626,0x84a040ae1384f03,0x0a621848100982d,0x84e13b182184e20,0x03c270e2ddb3613,0x03c2701c2309e5b,0x03d1b01d170ec07,0x09db301c070ed5f,0x01c3807c0701c13,0x46c0701c2710033,0x09c0704c250dc07,0x01c0705c0f07c0f,0x09c0701c2701c07,0x0ec1c17c0704c25,0x09c2701c0701c07,0x09c0709c0701c07,0x09c400dc0709c38,0x09c0759c0746c07,0x76c0709c2411c07,0x3594e7194ed81b2,0x51ca65210e5394e,0x47948441483bb60,0x540f03f8be6794e,0x599484815e52118,0x6f94e358bf0a128,0x2f94e2e1ae538b8,0x2f93e339185d94e,0x538be53a16578be,0x46188699484c17e,0x5f6c6418b85b8be,0x3b17c3b17c3b17c,0xb31be530ec5f0ec,0x3b07c3b17c6f1bd,0x5f07c3820c1f0bc,0x3b3bc3b17c1f0ec,0x1f0bc3b17c1f0bc,0x3b07c3b07c2f0ec,0x1f0bc5f3ac1f07c,0x3b0ec1f0ec5f13c,0x1f07c1c33c3b29c,0x3b29c1f17c1f17c,0x1c32c6c27c3830c,0x1f17c1f17c1f23c,0xb6279cea45c258c,0x86279ce219c673c,0xce279ce9dcaea58,0x4e198562184ea41,0x76219ce13a96138,0x861399e73a7071a,0x8613886139a627a,0x49ff84e1592e138,0x8613a907589e738,0x4e1384f19880778,0x3d3b5dd6d956138,0x3d3b01d374ee5b0,0x1d374ee575dc070,0xedb301c075dd770,0xec075dc0701d374,0x1d3b01d3b4ec074,0xe10701d3b5dd730,0x1d374e3db01d3b4,0x1d3b03d7703d3b0,0xec0701c0701c070,0x4c074ed3846c074,0x1d773bc0f4ec04f,0x0c0701c0701c070,0xc0701c0447c073]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0xcb69f9ceb85ca55,0xa769f8d69d9c0a1,0xae6b9a772a27eb9,0xa769db609da769d,0xcbe9da7081a707f,0xa766626a1da7087,0xa70a3a7893a7e35,0x8069da769da769d,0x986b825e9f8d094,0x2608ba3089a5085,0xf2da91879ca4e90,0x62189e35886719c,0x0aba7ed9a772ba9,0xe1399e71a7613a9,0x67384ea59ce7d84,0x61399e9c29e9d88,0x6139a627a86278d,0xa0384e138869d88,0x613a90ad89e3584,0xe1384e122a0af88,0xd746ed3c9f71d84,0xc1f4fd745cc1f13,0xc1f13c0f10d3f39,0xc1f4fc0f4ed3c5e,0xc0f4ed3740d7703,0xd3f63c0f03d775d,0xd7459c0f4fc0f4e,0xc0f4fd3f83c0f4f,0xc0f4dd3c5ac0f4f,0xc0f4ec1f13c0f09,0xc0f4fc1f5dc1f4f,0xd3f03d3f03c0f03,0x17707c4f0323b03,0xc0f5d16f07d6b03,0xd8f03d1f03c0f03,0x89e72e6303c0f03,0x8d8c183e278dea5,0x81e2189e7383e27,0x81e2189f2d83e27,0x81e9d8de0783e27,0x83eb581eb383e27,0x89f1981e078debd,0x8de3b81e2781e13,0x81e278ef0781e27,0x81e1381eb581eb5,0x83e2781e1383e27,0x81e0781e1783e1d,0x8d6078860789e07,0x8de1c2fe0784e1f,0x81e2781e0781e07,0x81e0781e2187ec7,0x39c6f52d48a8795,0x29c6f52c6f29c4f,0x29c6f52d4b96c6f,0x0ed431bc4352c6f,0x1bd4b5dd3b5de17,0x39c6f0ec6f5d187,0x52c733ec3b09d4b,0x52c6f1cc3b52c6f,0x58c6f52c7381c3b,0x29c3b50c6f54d77,0x0ec6f13c3b50c6f,0x1bc3b1bc3b50c6f,0x0ecdb0ec3f0ed4b,0x1bd4b0ec271bca7,0x1bc3b36c6f0e18b,0x0ec3f0ee331bd33,0xa5a915aedb0ec3b,0xa58de5389e738de,0xa5a972d8de538de,0xa58de218de538de,0xd9876a18de378de,0x37876bbcc6a5aee,0x399f61d84ea59ce,0x378e61da9637a96,0x37a9639c1e1da96,0x1da8637aa6bbac6,0x3789e1da863794e,0x1d8de1da8637876,0x6d8761f876a5aee,0xa5876138de53876,0x3787637870c98de,0x1d87e1dc60c7a66,0x61d876]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xa9637a96a461b8e,0xcb63794e279ce37,0x8863794e37a96a5,0xa86378de37a9637,0xa96bba76bbc7e1d,0x8de1d8deba35637,0x876a587613a9673,0xae8cf8dea58e0cd,0x8de53876a18dea9,0x8de1d8de27876a1,0xa963787637876a1,0x94e1d9b61d87e1d,0xa961d84ea59ce37,0x8de1d8de1c36637,0x8761f870d18de99,0x54d07634898761d,0x541a71dd0354d07,0x1cc733ec7311c77,0x3ed373116752c73,0x1cd371cd346bc73,0x1cc530fce31dd4b,0x4dc730fce31cc3f,0x3ec9b1dcf0aec73,0x0f1b71ccfb0fc2b,0x0fc732fc730fc73,0x37a96a45dbb6c3f,0x37a963794e279ce,0x37a96a5cb63794e,0x37a96378863794e,0xbbb661da86378de,0xbbcd637a96bba76,0x13a96738de1d8de,0xa58dea58e67d876,0x07876a58de39876,0xa9aeeb18dea58e7,0xa18de53876a18de,0xa18de1d8de27876,0x1da963787637876,0x3794e1d9b61d87e,0x998de1d8766d89e,0x1d8761f877198de,0x6f52c4f396f5876,0x6f52c6f52d48c7c,0x6f52c6f10c6f1bc,0x74a0d745cc3b50c,0x3b5d1970ec271bd,0x530ec2752ce71bc,0x4b1bd4b54cfb1bd,0x8f1bd4b54e0f0ed,0x4b0ed431bd535dd,0x430ed431bc3b1bd,0x6f0ec6f0ed431bc,0x3b36c3b52c3b52c,0x271bc38a1c6c60c,0x331bc3b1b1bf0ec,0x3b0ed4b0ee331bd,0x9e73a91788eb0ec,0x9621886719cf2d8,0x90e3a7edba772da,0x90cd84e738869da,0x4e67a70e1a7707a,0x4e6989ea189e738,0xce139ce2184e218,0x9627b6e12686139,0xa62039e2184ea43,0x661384e13c1e123,0x038703c431bd49d,0x3c4313ce701c3f1,0x0e5b1bd4b1bd4b0,0xbc0703c4301c3f1,0xbd7703db301d431,0x1c0701c4301d3b1,0x0ce71bc7301c430,0x1c431cd8f01c271,0x1c431ce0f01c430,0x1c2301d5301d8f0,0x1c2703c3b03c430,0x1c0701c2701c430,0x8c0702c0710c070,0x5c6f0ec0f10c070,0x1c4301c0701c270,0x301c0701c3f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0xcb607a7637a9366,0x80e07a7603a6e9d,0xa8603a6e9dcae37,0x8860384e37a961d,0xa769bb6603a6e03,0xa760380e37aee07,0x38603a7637aa603,0xa769c3e603a769c,0x87607a7603a6e03,0x80e1380e03a7607,0x80e9d80e0380e21,0x81eb380e6d80e9d,0x80e1380e038de1d,0x80e8d80e0380e21,0xbd48380e0380ea5,0x4ee5494e5f4fd50,0x4ee5763d534ed3f,0x4ec2b54cfb52d8f,0x4f16b4ee574ed03,0x4e3974ed3b541db,0x4ed3898d3f52d3f,0x4ed3b4ec474ece7,0x30d5079d6b3c39b,0x7bd53631eb0ad53,0xc6cbe849df3c1d4,0xc070fc4396c0f10,0xc2733c6f01c0f10,0xc0f10c4f1ac0708,0xc0f13c3b17d433a,0xc0710c0709c2734,0xd775dc0f4ec074d,0xc6f1cc0710c0701,0xc0710c7783c0710,0xc0b11c0709c4339,0xc074ec074ec0710,0xc0f10c0708c40e7,0xc271026703c387d,0xc4301c2710c0701,0xc2301c0b10c4701,0xc071bc3b03c4301,0xc0701c4301c2701,0xc4301c3f01c4301,0x94e365fbb6c0701,0x8860387e21cb607,0x8461277e3780e07,0xa860788627b6603,0x8860384e37a961d,0x3fe07b6603cae03,0x8e603b1e03808c6,0x88639c1e0388637,0xb1e0384e21c6603,0x3ae03b1e0388639,0x876078860384602,0x80e1380e0384e07,0x80e2180e0380e21,0x81e2180e1180e05,0xcce0380e3787101,0x80e1f80e2180e9d,0x4ec3b506cd80e03,0x4ec074dd3b96c0f,0x4ed3740c3b01c0f,0x09c0701c3b5dc0f,0x10c0709c3b52c07,0x4ec3b52c074ec07,0x63c074ed3b83c07,0x78c074ec074ed3b,0x4ec074dc074ed38,0x01c074ec0f07c0f,0x01c2701c2701c07,0x01ccb01d3b01d3b,0x01c070ec1f03d67,0x01c2701c2701c07,0x01c0701d4301d1b,0xa9ae98050252fc3,0x1faef2a4af2daee,0xbbae6ba30ebbaef,0xbbaef31a96bbc7e,0xd9aeeb984e67aee,0x21aee13aef1fa7e,0xd5a68d7aeec7aee,0xe3c0f07aeec7ae8,0xc7ae8edaeeb1ae8,0x1242673aee9dac6,0x45aeea9ae9e1aee,0xbbaeeba4d6bbae9,0x03aee13aee13aee,0x1fa61e3aee9baef,0xbba66bbcd10faf7,0x0b84e98488ffa66,0x0da66bbb1eafc61,0x1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xcb60784e1da8366,0x80e0784e0384613,0xaee07b6603a7e1d,0x826128160380e1d,0x84e1da960fa8603,0x88603a760388603,0x84e1d87e0384e03,0xb1e0384e1fc1e03,0x84e0382603a9603,0x80e0382e0783e07,0x80e1380e1380e03,0x80e0980e1180e13,0x8760f81e1387ed9,0x84f1980e0380e03,0xc171d80e0380e13,0x4dd3b96c0f4ed74,0x95d7701c0f4ec07,0x5dc0f4ec074dd3b,0x67c074ec0701d77,0x4ed3b83c074ed74,0x6cc074ed387cc07,0x52c074ec0f4ed3f,0x4ec4339c0709d77,0x5dc0f4ec074dc07,0x01c0701c074ec0f,0x01c2701d3b01d3b,0x013d701c274ece7,0x01c075d22b03d67,0x01d8f01d1b01c07,0x01c0701c2701cc3,0x2d81e138718506b,0x0381e1380e1184f,0x0d81ed980f2b876,0x1f80e1380e03871,0x1387f0780e13876,0x67808ef80ec780e,0x1389e3580e0984e,0x2783e65a869181e,0x2180e0b84e6981e,0x2780e2180e9d80e,0x0584e1580e13849,0x1380e09849ef80e,0x0b8493981e0f81e,0x0384e0380e0380e,0x038260381613856,0x038760e45e0784e,0x1180e1380e0380e,0x41e560384e1380e,0x4350e5b0ec5f0ed,0x3f0ec3b0ec5f0ed,0x3b5d28b5de3f07d,0x3b0fc1f50c3b07c,0x3b50c3f83c1f50c,0x1f4fc3b52d7763c,0x3f0ecdb52c3b17c,0x430e1f707c3b07d,0x3f503f307c2307d,0x270ec5f13ce707d,0xfb07c270ed4b07c,0xe307d4309ce75d1,0x5f07ccb07c2350c,0x3b07c3b0728f0ec,0x1f08c1f8cc3b4cc,0x1c8dc1f09c1f07c,0x8e0784e1d9b366c,0x0e0784e03846128,0x66062ee039961d8,0xe60384e0380e1da,0x4e21c1e0384e1d9,0x26039e603b1e038,0x2e0783e0784e038,0x0e1380e0380e038,0x1e1387e3580e138,0x0e0380e038760f8,0x0e1380e1384f198,0x76a580e1380e038,0x0e1380e2180e138,0x0e1384ec7809038,0xa85d80e1380e138,0x6c3b17c38c42852,0xec3b17c3b9525b9,0xbdb307e570e18b0,0x3c3b07c386421c5,0x3c386cc3c6dc1f6,0x3c3872c3f83c1f6,0x7c1cfac387922b6,0x72770ec1ca3c3b1,0x8c1f81c3b07c3b0,0x717f8fc1d03c1f0,0xec1f0ecdb13c3b1,0xc24b8dc388023f0,0x722f07c1f08c1f8,0x3ce7074170941b0,0xec4307c270ec5f1,0x9c9483208902470,0x7c230922307d8f0,0x307c2707c270]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0xcb6079e69862bac,0x80e07b6603ca92f,0xa6607b6603a5699,0x97e03b1e0380e99,0x39f03c1e03b1e99,0x7de023de03a2e02,0x4f607a660788602,0x80f0380e0380e02,0x81ed980a0980e05,0xa773380e03a611f,0x80e03b1e03c6603,0xb660396e1390603,0xa965c48e07b669f,0xb1e038860384e99,0x44e139ce0395661,0xcc60384e0384e02,0x09e5b03c270e319,0x0ec0703c2701c23,0x0ed5f03d1b01d17,0x0e1a301c2701c07,0x01c27101d301c27,0x01c1301d1b01d1b,0x01c1703c1f03c27,0x09c0709c0701c07,0x09c0704c2509c07,0x01c070ec1c92c0f,0x01c2709e3301c07,0x03c2713db301c07,0x01c270ed4b01c27,0x01cc301c2710ce7,0x0923301c2701d67,0x138766cedb01c27,0x1380e1184f2d81e,0xd980e658760381e,0x1380e038769981e,0x0780e138761f80e,0x7980ec780e1387f,0x0f81e1380e0980e,0x2180e0380e0b81e,0x0980e0580e1380e,0x038760f81e1380e,0x1180e1380e0380e,0x128460384e1380e,0x0784e279ce03826,0x0384e1da960384e,0x038860384e03886,0x13b1e0384e1392e,0xe75231d1d603846,0x7b4ee5b52c4313c,0xe74ec27522574f1,0xe740e0f521a709c,0xcf4e2534ed8f10c,0xd313d4313ce709c,0x2739c4309c4309c,0x4f96c2511c2739c,0x4097c4309d4896c,0x2709c2763c278cc,0xae179a6a064280c,0xa6a04d69fb669dc,0xc69db1ea19c60b9,0x7e1786e0b98e9c4,0x2e698493382e17a,0x2e639a72d82e0d8,0x760ba860b85e698,0x2e699a13782e69a,0x813b85ed982a4b8,0x2ec782f198493da,0x060b82e0a4e60b8,0x9e1b29e4329e194,0x9deb52e0f86e1b2,0xfc3b08c5f29e1b2,0xec6ca5c3b17c6f2,0xed330ec1f0ec6f0,0xec2707c2f1734f0,0x7c3b07c2f0ec1f0,0x4c5f20c1f07c3b0,0xec1f0bc3b17c1f0,0x6c3b0ec3b07c2f0,0x307c1f07c1f3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0xc3653c8653c32d0,0xbd6a5c0f0dc3653,0x8462f86653c3653,0x876118be1d8be1d,0x5361d8be3797e1d,0x8262f8763787636,0xa661d83e1d8be0f,0x83e1d84e0f85e1d,0x8760f8760f85e1d,0x8762f83e0983e0f,0x8760f85e1d83e17,0x83e0f83e6d8761d,0x0ee3f0ee153660f,0x0ee3357e170edcb,0x0e00f0ee170ede3,0x00d0f07c0300c1f,0x0ecdb0ec1f0ecdb,0x07c0f01c0f0ec1f,0x0729f07c0307c13,0x07c1307c1f03c0f,0x0ec1f07c3b17c03,0x1bcbb07c3b17c1f,0x0a93b07c1f17c1f,0x1faa70baa6f9aa7,0x0baa6fe30f03aa7,0x378de379e637c2f,0x379e6998de37826,0x99a66998d94da66,0x1d9b6378766da66,0x998de1d8de1d8de,0x1d91e379e61d8de,0x37876478de1d8de,0x153b61d87637a1e,0x0785e1717dcb17e,0x8717e1717de062e,0x1f03c1f0bc3b170,0x1f0bc0f07c2f03c,0x1707c0f05c1f22c,0x0f03c1f03c1f03c,0x1f03c1707c2f03c,0x0f0329f07c5f07c,0x0f05c1303c2f03c,0x0f03c3b07c8f07c,0x8653b6a6cc0f03c,0x1edbb6e53c3653c,0x4653b6e53bd6a5c,0xbe1d8761d8be1d8,0x3e09876378d9538,0x76998760f8762f8,0x760f8761383e178,0x3e3783e1d83e178,0x5e1d8be0f8260f8,0xde1d8760f8760f8,0x460f83e0f83e6d8,0xedcb2ee3f2edb10,0x3d8f2edb32edb32,0xec032edb32ede06,0xec3b17c031bc3f0,0xec1f0ec6f1bc4f0,0x7c6f1bc031bc6f0,0x7c3b01c1f3bc3b0,0xac3b00c6f0fc6f0,0x30ec1f0ec6ca]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0xb961dc7e1db6258,0xbc61dc66afb661d,0x8061c0261db661d,0x8766d8068783e0f,0x8760f8766d8760f,0x83e0983e0780e07,0x83e078395783e01,0x8762f8060f8260f,0x8762f83e1d83e0f,0x83e2f83e379760f,0x54dc754db11d60f,0x98d8754e3f54db3,0x3cc6f6cdb354dbb,0x4cc6f1bc6f1bc6f,0x4cc6ca9d331bcf3,0x1bc3b36d334cd33,0x0ec6f0ec6f0ecdb,0x1bcf30ec6f4cc6f,0x0ec8f1bc3b1bc3b,0x62c3b0ec6f43c6f,0xd9b662fb962fb62,0x2fb662fbc0c9b1e,0x0783e1783e2e116,0x1781e0f85e0783e,0x0f81e0b83e4583e,0x078760783e0782e,0x0783e178860781e,0x0655e1c5560f83e,0x0f81e0785e0781e,0x0781e078760f91e,0xa790ca79052981e,0x4866e4390ca79cc,0x3b08ca76dca77ad,0xbf0ec3b08c3b17c,0x3b1b2bf0ec5f1bc,0x3307c1317c3b1bc,0x1f0ec2707c2f0ed,0x3b07c3b07c2f0ec,0x1f04c5f20c1f07c,0x1f0ec1f0bc3b17c,0x1f07cdb0ec3b0ec,0x7ebbc79eac1f07c,0x3ebbc7ebbb96bbc,0x66bbbc6ba1feba3,0x669980699806d9b,0x7e1d8769980699a,0x762f83e1d806999,0xbe0fa6603a66998,0x6601a665f83e998,0xf48983e5da1963a,0xfc3b72c3b8fc3b8,0xcc3b78c3868d5f8,0x0c1f00c3805c3b6,0x7c0307c1343c1f0,0x3c3b43c1f0ecdb0,0x7c1307c1f03c070,0x7c0f072cb07c030,0x7c3b00c1f04c1f0,0x7d5f2ec1f0ec5f0,0xc1f07c5f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xb96a5c7ea5c7a80,0xb66a5bc71fc7ea5,0x8766d8700e036a5,0x5861d9b6998761d,0x83e658760f87698,0x8760f9961d83e1d,0x8766d83e6d8760f,0x83e1d83e659b167,0x91e0f83e1da661d,0x8766d83e1d83e09,0x2c60f9b60fa1e51,0x54e3f54dc754e3d,0x54ddc6a1af54e3f,0x1bc6f3cc6f6cdb3,0x1bc6f1bc6f1bcf3,0x2fd334cc6cafd33,0x36c6f0ecdb4cd33,0x1bc3b1bc3b1bc3b,0x1bcf30ecf31bd33,0x0ec8f1bc3b1bc3b,0x0ec3b1bd0cb0c6f,0xd98bee58bf1ea2b,0xd98bef0360dbb66,0x0f85e0f8b8478be,0x0783e0783e17876,0x0782e0e58e0f85e,0x0f81e0f81e0b83e,0x0f85e0785e0781e,0x6783e2f83e0f81e,0x1781e0781e64591,0x1d83e4783e0781e,0x0781e0781e65826,0xfb29e4329db5406,0xeb52e0f6ddb729d,0x5f0ec2329db729d,0x5f1bcbf0ec3b0ec,0x3b1bc3b1b2d30ec,0x3b17c1f04c5f20c,0x1f0bc3b4cc3b07c,0x1f0bc3b07c3b09c,0x2707c1f0ec1f0ec,0x3b0ec3b07c1f0bc,0xd307c1f07c1f36c,0x76e58771f876d87,0x76f187719abed98,0x3e0187011876d98,0x766d8068783e018,0x760f8766d8760f8,0x1e0f83e0780e078,0xbe0f8760f83e0f8,0xbe0f8de5d83e1d8,0xdd536c47583e0f8,0x3d538fd536cd537,0xbdb36cd536ee6b6,0xbc6f3cc6f1bcf31,0xbcf34cc6f1bc6f1,0xcd334cc6cb4d331,0xecdb1bc3b36d334,0xcc6f0ec6f0ec6f0,0x3c6f0ec6f0ec6f4,0xec3b1bd0f1bc3b2,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0xb961dc7e1dc7a3a,0xbc61dc66afc7e1d,0x8061c04e1db661d,0x9b601a1e0f8060f,0x8766d8760183e1d,0x83e0780e078760f,0x8396b83e0183e09,0x8060f8260f83e07,0x8de5d83e1d8be0f,0x5245d83e0f8be0f,0x29d4b85d4b38d4b,0xacdb350ccf52301,0x52d0750ccf52d40,0x522f350d4b42d07,0xfcd4b50d48bd307,0x52d40c8d4b19d40,0xc44ab50d40bed43,0x362eb6ccd906d48,0x36d40c62fcc5d4b,0x886db94f388eb0b,0x88707b6edb886fd,0x8762f886db886f5,0x87637876018762f,0x80601806118065f,0x80e0f8060187601,0x806098061180609,0x83e018060180601,0x80601806098461d,0x2c6018060180611,0x10dcb10db329e6d,0x10de310d8f6cdb3,0x0ec5f0ec5f10db3,0x00c3f0ec6f0ec03,0x0ec0300c0300c23,0x07c0300c0308c03,0x04c0308c0304c07,0x00c0300c0300c03,0x00c0300c130ec1f,0x00c0300c0308c03,0xdb886fd94f38af3,0xf588707b6edb886,0x2f87601886db886,0x11846198762f876,0x018763780611806,0x01806118065f806,0x118060984641876,0x0980e0f80601806,0x018460182601806,0x1d83e0180601806,0x018060180609846,0xd98060180601846,0xbb9ccbb9bcbb9b4,0x7781cbb9bcbb9bc,0xf31bcbb85cbb78d,0x6f1b29b1bc6f1bc,0x6f1bc6f1bc6f0ec,0x6f00c231bc032fc,0x6f00c231bc0304c,0x3b00c030ec0f1bc,0x0300c6f0ec6f0ec,0x3b1bc3b1bc3b1bc,0xd3300c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0xc3603c2e37cda26,0xbc603c0e03c2e03,0x80603c2e03c2e03,0x806018061d8061d,0x806018060180601,0x806018060180601,0x806118761d80601,0x806098060184601,0x806018060184601,0x85d4b9b53d80601,0x78d1b85c4386c43,0x00c4381c4385c43,0x0ecdb00c230ecdb,0x04c0308c030ed33,0x04c0707c0308c03,0x00c2300c1300c03,0x00c3b07cdb00c03,0x00c2300c1300c23,0x0ec0300c0300c03,0x00c0308c0304c23,0x20a0300c2300c03,0xdba76dba770da97,0xdba7717a70e1a76,0x2f83e2787601b6e,0x998061180609876,0x0197e018065f876,0x0383e0197e5f876,0x11806098060197e,0x018065f80601806,0x01826018061d83e,0x019560180601846,0x439057980601806,0x3b6dc436dc437ee,0x436dc436fc4383d,0x1f0bc4f21c3b00c,0x0304c131ec0709c,0x0300c6f1bc0308c,0x0308c0304c3b00c,0x5701c1cc9c0300c,0x1308c0300c13084,0x3b07c0308c0300c,0x0308c0304c0300c,0x2300c0308c0300c,0xf653c8280c0300c,0x1edbb6e21b6e21b,0x0621b6e21bd621c,0x261d8be0f89e1d8,0x06378de01846018,0x26106a61d806018,0x3e0180601846018,0x060980601826038,0x060180601806118,0x5e018061d83e2f8,0x0601806118065e6,0xce7390e41456018,0x1e0f90e4390e439,0x5c6f6ddb790de87,0xbc6f1b2a717c6ca,0xfd331bc231bcbf1,0x4d332fd334cc6ca,0xe4631bc392bd330,0x4c3b04c6f0ec6f0,0xb2d30ed334cc6f0,0xe3471bc3b1bc3b1,0xec6f433371bc130,0xc3b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0xc369dc3739ce26c,0xbd69dc1e9dc369d,0x8de378070dc369d,0x8065f8060982637,0x97e018de018de2f,0x876018260197e01,0x806018060197e03,0x806018060980609,0x80601806018de1d,0x806558060980639,0x23e413160180601,0x09db76ddb709dfb,0x09db709deb09e0f,0x00c0307c6f07c03,0x00c1307c5f03c2f,0x00c2300cbf00c23,0x01c0f00c0307c03,0x04c0300c0300c0b,0x03c0300c0304c03,0x00c0300c0304c1f,0x58c0300c0304c13,0x9db6e9dbf721c82,0x9dbd69c2069dc1e,0x99a6699806dbb6e,0x5f97e9980601806,0x99a662f8065f806,0x01806018065f80e,0x41806098065f806,0x01a619d8060997e,0x018065580601806,0x0180601826018e6,0xb709dfb17e41636,0xeb09db709e0f6dd,0x3b07c0309db709d,0x0307c0300c0307c,0x2703c170bcb300c,0x2300c0b0448f01c,0x5b00c2300cbf00c,0x0f00c1300c13043,0x0300c0b0448701c,0x2f00c1300c0300c,0x0300c0300c1f03c,0x0304c1300c0304c,0x862fbf62fc8294c,0x862fc86a1c1f21c,0x5e0f83e2fb6e2fc,0x3e0783e1d83e1c9,0x3e0f85e2f83e998,0x4e0783e0782e169,0xbe078260781e0e6,0x261c656078260f8,0x3e0782e07996078,0x1e6583e0f83e078,0x5e078260781e078,0x7dfb17e415e6078,0x7de872e0f6ddb71,0xbc1f1709317db71,0x7c3b07c2f0ec1f0,0x5c1ccec1f0bc0f0,0x3c1f03c1707c0f0,0x7c2f09c0f03c1f0,0x7c5f07c1f03c2f0,0x3c0f03cc8d23670,0x7c2303c1303c2f0,0x3c130e333073470,0x3c1303c1303c130,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0xc3613c362fc829e,0xc3613bd613c1f0d,0x83e1780613c3613,0x806018260183e1d,0x8160381e018060f,0x806018060180601,0x806098460f81e17,0x806098060980601,0x83e2f8060980601,0x821b18061180639,0x806098060980609,0x86e43904c580609,0x6f1cf83db76de1b,0x00db76ddb76ddb7,0x00c0300c3b0ec3b,0x24c0707c0300c3b,0x00c0300c0300c01,0x2f32f00c030ec1f,0x00c0300c00d7c03,0x00c730ec5f07347,0x00c1300c7300c23,0x20a2b00c1300c13,0xe9a36db84efdc87,0x1784edb84ef5848,0x0183e8783e01848,0x5583e6d80609806,0x0580e0780655806,0x018260180601806,0x0183e0669601826,0x018260980601806,0x0f8be0182601806,0x0182601a2e018e6,0x41366018260867e,0x0f6ddb709dfb17e,0xb709db709db709e,0x0307c3b07c0309d,0x0f00c0307c0300c,0x2300c0300c0b01c,0x0307c0f00c0300c,0x0300c1300c0300c,0x5f00c1300c1304c,0x1300c2300c1307c,0x1300c1300c2300c,0x36fdc872066b00c,0x6edbb6ef5b6edbc,0xb19b9b61006707b,0x225184e65846559,0xb6646ce11826118,0x2609841af846099,0xae09956319b6098,0xadfb90e40dc6086,0xadeb39d8f6ddb71,0x736b17c231adb71,0x0c1317c1308c3f1,0x6c270bcbf2fc232,0x4c1308c1308c130,0x8c2308c1317c2f0,0x304c1304c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0xb6e9dbf6b7c8262,0xbce9c20e9db1e9d,0xa6699806dbb6e9d,0x806998060180699,0x97e0197e5f8065f,0x97e03a66998be01,0x806018060180601,0x8060997e1980609,0x8060180601a6645,0x806098063980601,0x7ee439038580601,0x78ce781db76dce7,0xdcc5f08db76dce7,0x04c5f04c2304c5c,0x09c2f2fcbf08c83,0x04c2304c2304c7b,0xddc2304c5f0bc13,0x04c1304c10dec20,0xe597737977367d3,0xc79773797737976,0x37976d9976f1aee,0x37876378de379e6,0x118de379e6378de,0x998de0180637806,0x1d87601806378de,0x038de018061d8de,0x779b3c18061d876,0x076cc0772c076cd,0x0778c0442c0763c,0x0300d334cc076cc,0x0300c0300c0300c,0x0308c0300cbf0ec,0x0300c0308c0300c,0x0300c2300c0300c,0x81b8c0300c0300c,0x1edbb6e35bf721c,0x4635b6e35bd673c,0x261187e2e6fe2f8,0x7e5f846418262f8,0x26118260d84e179,0x262f85e09826118,0x260982611846118,0x9dfb90e414f6098,0x9deb09e3346db70,0x7c030903709db70,0x6c0300c0307d0f0,0x0c130836300c1f3,0x2c0703c032ac030,0x0c1300c0300c030,0x0c0307c0ce0c030,0x0c0304c1300c030,0xcc1f17c0304c030,0xcc0304c030fc031,0xc0304c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0xcde53b9653cdac6,0xbc6a5b1f37cde53,0x8762f87653b6653,0x8be378761187611,0x87e379e61d83e1d,0x8be0f8762f83e1d,0xa661d8460f8261d,0x83e178760f85e1d,0x83e1d8460f8261d,0x8762f83e0f83e1d,0x8761183e178760f,0x83e0f83e0f8761d,0x6cc4372ca78f49d,0x78c4363db36cc43,0x13c3b00c436cc43,0x08c0304c3b17c1f,0x00c0300c3b1bc03,0x00c0300c2300c3b,0x04c0300c1301c1f,0x00c0300c0308c03,0x00c0300c3b07c03,0x00c0300c0308c03,0xd980ee5c7f1e89b,0xeb80ed980ed980e,0x0f80ed980edd808,0x018760f806018de,0x01846018061f806,0x8b80601801c7806,0x018060180601806,0xc58060180601806,0x007260180601879,0x735de3d04601806,0x3f5de3f5de3f5de,0xb35de2b5d1db5de,0x331bcf31bd336cd,0x0300d330ec6f1bd,0x334cd334cd334cc,0x334cc0300d332fd,0x3300c034cc6f0ed,0x032e38f1bc3b4cd,0x0ee58771e91343c,0x08ef80ed980ed98,0x0ed980edd80ed98,0x06018060183e078,0x1e0f99601806018,0xee018060197e038,0x060180611806007,0x9601806019ee018,0x060180601806008,0x0601806018060f8,0xcc3b72c3b8f4d98,0x8c3879db36cc3b6,0x7c3825c3b6cc3b7,0x7c0f07c1f0bc0f0,0x7c1f07c1f07c1f0,0x7c1f03c0f03c1f0,0x7c0f07c2f07c070,0x0c1f07c1f3638b0,0x0c5f03c1f0bc030,0x7c031cc032ec1f0,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0xb6603c361dc79f4,0xb76023d603b6603,0x81e03b6603b6603,0x80601806018060f,0x806018060180601,0x806018062f8060f,0x8061d83e0180601,0x806019560180601,0x4ce3ce660180601,0x01db301db301e1b,0x01db301dbb011ef,0x00c030ec3b01db3,0x00c0300c0300c03,0x00c0300c0300c03,0x0ecbb00c0300393,0x00c0300c7300c03,0xe5a971e8eb00c03,0xa7a76d9a76d9a76,0x01b66d9a7713a70,0x018061d8be0f876,0x0197e018061da66,0x0f8060197e0197e,0x01806018065f80e,0x0f8060197e01806,0x018060180601876,0x018060180639806,0xb34edcf52d7d186,0x274ee5f4edb34ed,0x1f0ec036cdb34ee,0x3b4cc0308c030ec,0xbf0ec032fc0300c,0x032fc0707c0300c,0xbf00c0300c0300c,0x0300c3b07c0300c,0x031cc0300c0300c,0x96be8eb00c0300c,0x76d9a76bfa76e5a,0xfebfa76c1a772fa,0x06018760f87601a,0x065f80601876998,0x3e0197e0197e1d8,0x06018060197e038,0x065f8065f806018,0x0601806018760f8,0x060180639806018,0xedcb52e01226018,0xedb34edb34edb34,0xec036cdb34e0e34,0xed3300c030ec1f0,0x0cbf01c1f00c030,0x0c0300c2300c030,0xfc032fc3b00cbf0,0xec1f00c032fc032,0x0c0300c1300c030,0x0c031cc0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0xb668db971fc7a6c,0xb66d9b768db668d,0x83e1d8068c076d9,0xa1e01846018766d,0x89e0383e018061d,0x806018060980600,0x806018760f9b601,0x806018060184601,0x80639876018e601,0x8e6018063980655,0x52e390e60195601,0x4e1f34edaf4ed9f,0x6bdaf4eda74e10f,0x00c030ec3b0ec03,0x00c032fc030ec03,0x01c1f00cbf00c3b,0x00c0300c0300cbf,0x0ec1f00cbf00c03,0x00c0300c0300c03,0x1eaa300c0300c03,0xd98eed98eee5a97,0xd98ef13a76c78ee,0x2f83e27876018ee,0x6d8061180609876,0x1d806018061d8de,0x5f806098065f806,0x0383e0180611806,0x118060980601846,0x0f8060180601806,0x118060980601876,0x018060180601806,0xa772ca78f4b1806,0xf764d5385ca785c,0x3b0eca785ca7911,0x1f13c3b17c1f13c,0x6f07c6f1bcf30ec,0x1f0e32707c3b07c,0x3b07c234cd330ec,0x1f23c1f1bc3b08c,0x1f0ec1f0ec1f0bc,0x2307c1f0ec3b0ec,0x96a9c7ae4c1f07c,0x1ea9b66a9b66a9b,0xded9b66a9b70fdb,0xbe379e62786e378,0xe6378be37826378,0x66378de378de799,0x66098d995a6637a,0x7699a66938de2fa,0x76178de1d9b6378,0x6637876178de118,0xde1d8de1c96637a,0x76478de2f876098,0x861d87636746378,0xedb34edcb8fe3d6,0xedbb4ee074edb34,0xbc4f1bc036cdb34,0x0c2300c131bc5f1,0x0c0300c6f1b3a70,0x0c1300cbf00c6f0,0xec0300cbf00cbf0,0x0c1300c032fc070,0x0c0300c1300c230,0x0c031bc3b00c730,0x03ab00c2300c130,0x0c0300c032ac030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0xc7e5db965dc79e0,0xb1e5dc7e5dc7e5d,0x8de5db665dbc0ff,0x8de378de379e637,0x8de37806018de37,0x87601801c78deaf,0x8de01806378761d,0x8760789e1d81e37,0x01dcb0ee3cf0601,0x01d8f01db301db3,0x01db301de301153,0x00c3b00c0307c0f,0x08c0300c0300c03,0x08c0300c1300c03,0x00c0300c0300c03,0x00c0307c0300c03,0xe5a9f1e6e300c03,0xc780ed980ed980e,0xd980ef18088980e,0x7780601a669980e,0x018060180601806,0x018060184601876,0x018061180601806,0xc580601806019de,0xa78fca772ca78f4,0xa77820366e3f8fc,0x1f0ec5f0eca426c,0x6f0ec1f0ec4f09c,0x5f07c3b07c6caac,0x1cf2c3b17c1f0ec,0x3b07c2ce2cef0ec,0x3b17c1f0ec1f0bc,0x3b07c1f07c3b07c,0x1f07c1f1bc3b13c,0xeeed91f1e87307c,0xcec58eed98eed98,0x3e018eed98eeddc,0x3e078060183e378,0x5e0183e01806018,0x01c980601806006,0x06018061180e078,0x9e0180601806018,0x06018060183e078,0x2e3f8f565806018,0x3c776cc776cc777,0x0c776cc777820b6,0x4c6f17c6f13c6f0,0xbc6f0fc0308c030,0xcc031bc0300c031,0x4c0317c0304c00c,0x0c2301c3b00c032,0x0c0308c0304c030,0x0c6f0ec0300c030,0x8c0308c0304c030,0x0c0300c0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0xb6637b9637c7a12,0xbc107b1e37b6637,0x8763613e37b6637,0x83e078760f85e07,0x83e078761d8761d,0x80e0f81e0f83e45,0x83e0f8de2f81e1d,0x846018061c76637,0x806018060183e1d,0x6cc7772e3f8f58d,0x6ed678cc776cc77,0x13c6f00c776cc77,0x08c0304c6f17c6f,0x00c031bc6ceec03,0x04c0345c0357c03,0x00c0324c032fc03,0x04c0300c2301c3b,0x1cc0300c0308c03,0x00c6f0e3b700c03,0x08c0308c0304c03,0x00c0300c0300c03,0x1faef39aef1e7d3,0x09aef1faef1faef,0x99b66d9aef15ae9,0x998de798de99876,0x01806998de378de,0x09a6699a6699a66,0x3787699a6699a66,0x3787699a6601806,0x8f8f58da1e01976,0x8f8fe3f8fc8f72c,0x8f6cc8f89d4363c,0x1f32c6f07c4f07c,0x1f08c0f04c1f03c,0xcb03c1f0fc6f3cc,0x1f4cc1f13c0f07c,0x0f09c0f04c0f04c,0x1f03c1f03c2707c,0x0f03c0f04c0f04c,0x3b07c0f07c4f03c,0x0f03c1303c2f07c,0x771e75b03c0f03c,0x771f9771f976e59,0x76f042ec79771f9,0xde378de37976d99,0xde378de378de798,0xbe378de01806378,0x761d8760180637a,0x3e378de01806378,0x3e3d6361d83e2f8,0x3e3f8fe3f23dcb2,0x3db323de350d8f2,0xbc4f1bc1f13c1f2,0x7c2303c1307c0f1,0x3c0f1bc3f1bcf30,0x7d3307c4f03c1f1,0x3c2703c1303c130,0x7c0f07c0f09c1f0,0x3c0f03c1303c130,0xec1f03c1f13c0f0,0x3c0f04c0f0bc1f0,0xc0f03c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0xb665db965dc79f4,0xb1e5db665dc7e5d,0x8de5db665dbc6bb,0x9e61d806018de0f,0x8de1d8de1d8de37,0x806378261d8766d,0x8761d806018de37,0x876378de1d80601,0x5de3d0e699a6601,0x5de3f5de3f5ddcb,0x5de2b5d1575dd8f,0x00d3307d3353db3,0x00d334cd331bc03,0x1b36b4cc0f4ccbf,0x2fc1f1bcdb4cd33,0x4cc0f1bc4f00d33,0x4cc3b4cc0300d33,0x1e8230ecbb00cbb,0x1faef1faeee5aef,0x15aef2daeec7aef,0x9983e99b66d9aef,0x9987607a6601806,0x79a6601a6609806,0x9982637a66998de,0x99a66018de09806,0x5da661da6601806,0x6f8f4898765d806,0x6f8fc6f8fc6f72c,0x6f78c6f8f21b63c,0x030ec1f0ec6f6cc,0xdb00c030ec3b00c,0x1f0ecdb1bc1f0ec,0x1f0ecdb1bc3b1bc,0xbb53d2b00c6f04c,0x0307c3917c1f1bc,0x0307c3b0ec6f00c,0x96bbc7a44c3b0ec,0x0ebbc7ebbc7ebbb,0x66ba1cebbbc6bbc,0x0601a660fa66d9b,0x660980699a66998,0xde0180699a6601a,0x66998de79a66378,0xd9d3a66998d9b9a,0xde0980699826998,0x76778065da66018,0xbdcb1be3d0e61d9,0x7d8f1be3f1be3f1,0xb0a71bdb31bde08,0xec1f03c3b07c3b1,0x3c1f07c0f22c3b0,0x3c1f1bc3b01c0f0,0xbc3b0ed0f03c6f1,0xec8f0ec6f0fc3b1,0xbcbb03c6f13c1f0,0x30ec3b1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0xc7eafb96afc7a8a,0xbc6afc66afc7eaf,0xa1eae07ed9b671f,0xa616180601a1e0f,0x80687a1e9866e87,0x8023297601a1e09,0x8020fa1e879de01,0xa1e379e65da6699,0x7765da1e366fe5d,0x8260197639a1e36,0xa1e1da565d80637,0x6cc6f72c6f8f425,0x6cd3363c6f8fc6f,0x0ec6f6cc6f6cc6f,0x0ec3b00c030ec1f,0x00c6f07c1f00c03,0x00c1f0ec031bc13,0x0ec6f3cc3b0ec3b,0x0ec131bc3b1bc3b,0x1bcbb00c6f04c03,0xd980ee58df1e66b,0xd980ec780ed980e,0x0f80ed980edd80e,0x018061f80601876,0x018060f87601806,0x018060180601806,0x018060180601806,0xb301dcb5de3cd26,0x1701d8f01db301d,0x3301db301de3011,0x0300c0300c034cd,0x1300c1f00c0300c,0x0300c0300c0300c,0x0300c0300c0304c,0x0ee58df1e64300c,0x0ec780ed980ed98,0x0ed980ed980edd8,0x0601806018760f8,0x065f80601806018,0x3e1d80601806018,0x060180601806018,0x0c2768d439244d8,0xac278cc2770cff7,0xcc1f00c2410c276,0x7c0f32c0300c1f4,0x7c0300c0300c030,0x3c0300c0304c030,0x0c0300c0302c070,0x7c0300c0300c030,0x0c0300c0304c030,0x300c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0xb6613b96a1c423a,0xb6613bc613b66d9,0xa660f80613b1e13,0x83e6d81e018060f,0x806118060184601,0x806018060580e07,0x83e078060182601,0x806018060180601,0x806018260183e01,0x8f58d8060980601,0xa4db36cc2772c8f,0x6cc2778c2488c24,0x00c1f1bc1f00c27,0x04c1f17c0f0bc03,0x17c0308c0308c03,0x04c0307c0f13c03,0x02c0703c0300c03,0x00c1300c0300c03,0x07c0f00c0300c13,0x04c3300c0300c03,0x04c1300c1300c13,0x1e6e300c0300c03,0xd980ed980f0da67,0xd980edd8091380e,0x018760f80ed980e,0x018060180601806,0x018060180601806,0x0f9760180601806,0x018060182601806,0x2772c8f8f579806,0x2763c276cdb36cc,0x1f00c276cc2789c,0x0304c0300c1f1bc,0x0308c0304c1f17c,0x1f00c0308c0308c,0x0f00c0300c1300c,0x2300c0300c0b01c,0x1300c1300c1300c,0x0300c1f03c0300c,0x0304c0304c0300c,0x0304c0300c0304c,0x662fb962fc7ad0c,0xc62e2c6a1b1ed9b,0x3e1783e2fb662fb,0x1e0f81e0f85e1d8,0x660f85e0783e178,0xb60f846078260fa,0x26078260f87e0f9,0x1e0b83e0782e078,0x260781e0f81e0f8,0x3e1781e07826078,0x1e6583e0f83e078,0x1e078260785e078,0x7dcb07e3d226078,0x715b07d8f3bdb30,0x70ab07db307de30,0x3c0f07c2f03c0f0,0x2c0f07c2f03c1f0,0x7c0f03c0701c1f2,0x3c1303c0f07c0f0,0x0cbb00c0303c0f0,0x0c1303c0f13c030,0x0c0303c0f0bc0f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0xb6603b9699c79ea,0xc4e022be03b1e03,0x87603b6603b6603,0x806118060180601,0x806018060180601,0x83e5d8060180601,0x806019960180601,0x806018260180639,0x72c1f8f42580601,0x96c1f63db36cc1f,0x2bc1f6cc1f78c1f,0x03c0f03c0f03c1c,0x03c0f07c2f03c1f,0x01c0f03c0701c1f,0x03c0f03c0f07c0f,0x00c0300cbb00c03,0x03c0304c0f00c13,0xe5a671e73300c03,0x2d80ec780ed980e,0xd980ed980f1380f,0x1d806018060180e,0x018060180601806,0x0183e5d80601806,0x098060182601806,0x018060182601806,0x3b74d5b914c5806,0x3b6ed3b63d3b6ed,0x3300dbb6ed3846d,0x3300c0300d334cd,0x032fcbf00cbf00d,0x0300c032fc074cc,0x5f00cbf00c0300c,0xbf08c3300c134cc,0x0300c034cc5b00c,0x7300c0300c0300c,0x8f1e73300c1300c,0x0ec780ed980ee5a,0x0ef18088f80ed98,0x66018060180ed98,0x06018060180699a,0x06098060f806018,0x260180601806018,0x7e018066b806018,0x2e3f8f605806018,0x2c278cd676cc277,0x0c276cc2778c245,0x0c0300c1f57c1f0,0x4c20d4c0307c5f0,0x0c1300d1700c030,0x8c3300c1307c5f0,0x0c3f00cbf00c130,0x0c0300c0b01c0f0,0x0c1300c0304c030,0x33cb00c1304c330,0x0c0300c0300c1f0,0x0c1300c1300c130,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0xb6603b971fc7a44,0xb660224603b1e03,0x80603b6603bc603,0x8260183e0180601,0x80e5da668980601,0x80601806018065f,0x8065f806018067b,0x8023f8060182601,0x806018260180601,0x0960180601801e7,0x5de3f5ddcb5de3d,0x5de3f5d1275dd8f,0x4cd333bdb35de3f,0x0bc0f07d3307c1f,0x4cd332ed334cc1f,0x4cc0303d330bc0f,0x4cc034cd3349c03,0x03d330bc0f00c13,0x62c8b00c0f2ec4b,0x77b6677b9677c7a,0xd9bc67625915b1e,0x459167616677b66,0x179160f8399c58e,0x4583e1781e4583e,0x078b61781a41896,0x178b6879de5d80e,0x5d8060079e079ae,0x398060191601926,0x0181e018262d806,0x0772d338f3d5806,0x044cc0763c076cc,0x076cc076cc076cc,0x0307c0300c0300c,0x0300c0300c0304c,0x0300c0300c0304c,0x0300c034cc0300c,0x0300c1300c0300c,0xdf1ea0300c0304c,0x76c7a76d9a76e5a,0x66d9a76f1a707da,0x0601a6699a6601b,0x065f8069997e018,0x66018260197e018,0x7e03a660197e118,0x060180601806019,0x060997e19806098,0x060180601a66458,0x060980639806018,0x2c5f8f53d806018,0xf22f8de3f8fc5f7,0x7c5c2dc5f78c5f8,0x3c1f0bc3b07c2f0,0xbc0f07c2f03c1f0,0x9c0f05c1cf3c1f0,0x7c1f07c0f05c1f0,0x3c0f1f3f90fc1f1,0x5c2d22c1f03c170,0x3c0f07c0f07c0f0,0x3c3b07c1f03c0f1,0x303c0f04c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0xb7635baf23c89cc,0xb7635b7119c1697,0x8262fa562f84635,0x8419f8262f82611,0x8260d84e17a2e8b,0x826098a61184611,0x846118262f859f1,0x4f6098260982611,0x46dbb09dd791e45,0x09dbb09dbb09e33,0x07d0f07c0309047,0x00c1f36c0300c03,0x2ac0300c1308357,0x00c0302c0703c03,0xf9c0300c1300c03,0x00c0300c0307c0c,0x04c0300c0304c13,0x0cc0304c1f17c03,0x0fc032ac0304c23,0xa0786a18424ec03,0x67826a182611826,0x13a7e9a72e9b846,0x1073e098460998e,0x9e7e6099060999e,0x0998e67cb6139ce,0x9bb660999e119c6,0x09a81f5826418a6,0x0982719841f7846,0xd982211821ef826,0x5f72c5f8f5a1826,0x5f7823763db36cc,0x1f07c5f6cc5f6cc,0x0f07c0f07c392dc,0x1f22c1f0bc0f07c,0x0f07c0f05c1f03c,0x170bc5703c0f07c,0x5f03c1307c5f03c,0x1307c5f07c2307c,0x1303c2f03c4f03c,0x0f07c0f05c2f03c,0x2f03c0f07c1f07c,0x960fc7a58c0f03c,0x7e0fc671fc7e0fb,0x960fb660fc7e0fc,0x1e0f9960e9760e0,0x1e0f80e0783e0f8,0x96007460183e018,0x1e0381a5f81e079,0x1e0f81e07806078,0x1e1d9760783e178,0x06078260781e178,0x7e3d7260781e178,0x9d8f6cdb309dcb1,0x9db309db309de30,0x0c0307c3b07c030,0x0c0304c0307c030,0x0c0302c0703c030,0xbc0304c0300c030,0x8c0304c1f17c0f0,0x4c0308c0308c030,0x4c0304c0304c131,0x7c0f0bc0304c030,0x4c0300c8f00c030,0x0c0304c0300c130,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0xb6613b971fc7b3e,0x1e613bc61249eab,0xa9e0f80613b6612,0x91e01826018060f,0x826106b6018260f,0x81e019ee019ee01,0x806018060181603,0x826018260980609,0x906018260f8be01,0xa2e0197e0182611,0x826098660182601,0x8060183e067f601,0x806098060980601,0x806098060980601,0x6cc2772c5f8f579,0x6cc276cc2763db3,0x0ec1f00c276cc27,0x00c1f00c0300c1f,0x01c0f00c0300c13,0x00c2300c0300c0b,0x17c0304c0304c03,0x04c0308c0304c1f,0x04c0304c0308c03,0x00c0300c1f03c03,0x04c0300c0304c03,0x58c0304c0304c03,0xd9b660fb960fc7a,0x0e1d60fbc60fc0e,0x0781e0e1760fb66,0x0780e0383e0781e,0x0781e0f85e0781e,0x038760781e0f85e,0x0781e068860f81e,0x018060781e1781e,0x018060180601976,0x078060981e01826,0xb301dcb4ce3d0e6,0xef01db301e0701d,0x0301db301db3010,0x3b00c0300c0300c,0xab00c030037700c,0x0300c0300c03003,0x0307cbb00c0323c,0x0300c0304c0300c,0x0304c0300c1300c,0xb1e39b61091300c,0x266c57609846099,0x31eb841a1c0f078,0x460892e139966c7,0x1e0982703846098,0x4e10826118266c8,0x360982609b1e088,0xce099066da16088,0x61d7b6609906118,0x261982211826c7b,0xcc3b72c3b8f4398,0xcc3b7823f63c3b6,0x7c3b6cc382fc3b6,0x1c0f03c1f07c1f0,0x0c1d0ac1f0ec1f0,0x0c1f00c2307c030,0x7c2f07c0300c030,0x3c0f16c1f03c1f0,0x3c1307c1f23c0f0,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0xb661db961dc79a4,0xb661dbc121b1e1d,0x83e1c0e61c1861d,0x80e0781e0f83e0f,0x8760f83a178760f,0x83e1d8de0f87611,0x81e078b60f81e0f,0x07dcb07e3d54607,0x07de307e336cdb3,0x0704f070c707db3,0x32c0f07ccb03c0f,0x03c0701c1f03c1f,0x0742b07c0f03c1f,0x00c0303c0f03c0f,0x03c0304c030041f,0x03c1f0bc0f00c03,0x0ec5b03c1f0bc0f,0x03c1303c0f0bc0f,0x1e7ab00c0f04c03,0xc7946d983ee583f,0x6583ed983ef183e,0x6581e0783805838,0x0380e0f81e0783e,0x0181e0783e0780e,0x0781e3980637806,0x0783e1781e01806,0x0781e1781e1d8b6,0xb301dcb8fe3d2c6,0xb301dbb01e3301d,0x330105301db301d,0x0300c0300c00d7d,0x0300c0300c010ac,0x0300c030741f00c,0x0300c0300c0304c,0x0300c0308c030ec,0x0308c0300c0308c,0x0304c0300c7300c,0xe6e59e71ea0300c,0xe6f048ec79e6d99,0x1e1d9e037b66d99,0x761d876478761d9,0x71a39761d91e5d8,0xfe1d83e3f9765d8,0x765d8760f8760f8,0x3e1d83e1d91e0f8,0x3e0f8720f876278,0xde398761183e098,0x3e0983e09976098,0xccc372d2b8f4ed8,0xccc378cc363cc36,0xecbb00cc001db36,0x0cbb00c0300cbb2,0xec031cc0300c730,0x0c0300c031cc072,0x0c032ec5b00c030,0x0c0300c0300c030,0x0c132ec5f00c730,0x0c1300c7308c330,0x300c7304c330]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0xb6613b962fc7a58,0xb6613c4e13b1ed9,0x8760f8061200613,0x8060f806018060f,0x83e078060180609,0x806118060180605,0x8060183e0780601,0x826018060180601,0x826018460182601,0x826018260187e01,0x96dcb8fe3d7c601,0x8fde092e378fe3f,0xa7c1c17058330d3,0x07c0f072af43c1c,0x03c1cb2cd8b3c0f,0x36d0f0734b36367,0x0349b07c0d2fc1f,0x03c0d10c1f03c1f,0x04c0cec42f07c0f,0x17c0f03c0f03ccb,0x28c1ce0c0f072d7,0xf9c2cf8c0f433b7,0x03c130bc3303c0c,0xd992ee5c7f1e733,0xd81eec792ef1a5e,0x0991e9591e1192e,0x118262384e3f846,0xb78264782611826,0x098a6099ee6f841,0x1f8460991e2687e,0x518260982609846,0xff6cc2772e3f8f5,0x276cc278cc2778c,0x1f3bc1f00c2781c,0x0302c0703c0300c,0x1f36c0300c0300c,0x0300c130837b00c,0x0307c0d10c032ac,0x0300c0300c0300c,0x0307c0300c1304c,0x0300c7300c0304c,0x1314c0300c1304c,0x66a1c7a94c0304c,0x669c4c69db669db,0x4ed9b669db969db,0x7e0fa660f85e078,0x1e0197e5f83e019,0x060182601816038,0x06018065f8065f8,0x060197e018160f8,0x1e0197e0197e018,0x0601826018160f8,0x96018060089e018,0xde74cd601806008,0x9d9740e1f1ae1f9,0x3c371ae1f1add09,0x4c5f04cf33cc271,0x4c5f04cbf2fc230,0x7c2f0445304c3f0,0x4c2308c230cc131,0xc1304c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0xc7ea5c7ea5c7ab2,0xb96a5c7935b1ea5,0x8766d85ed9b66a5,0x97e99a661d9b699,0x8760f9969981699,0x8560f8161d9e60f,0x83e1da661d81679,0x8161d9b60f8766d,0xa622da661d8160f,0x8fe1d83e1d9b60f,0x83e1c8ce1d8160f,0x903ad83e0f83a2f,0x9bcd37edb76de43,0x16db76dcd38bcd0,0x1ecbf2fccb02cc9,0x30cbf2f47732c0b,0x02c7b0445302c17,0x3246f02c0b1ec0b,0x0247b02c0b04473,0x1e9b30246b02c0b,0xc782ed9b66d989f,0xd982ee582ed982e,0x1780e0b81e1d82e,0x01806098060981e,0x0180e038060181e,0x018160181601826,0x018060780601806,0x058060181601816,0x058060181e03806,0x018060580601816,0x3b6ce3f8f565806,0x3b6cd3851d3b63d,0x334cdb36cd3b72d,0xbf00cbf2fd3300d,0x0301d334cc2f00c,0x0302c0300c032fc,0x3300c0302cbf06c,0xbd1dc0300cbf00d,0xbf06c0302c032fc,0x0300d3120c0302c,0x0302c031cc0300c,0xbb00c030047f00c,0xe709c3f0fc9f266,0x6f0f86ef786f0e4,0x923f85e0585a2f8,0x26198260b82e148,0x161781605816238,0x2a4581235816118,0x160581609826178,0xddb790e40e66058,0x4dfb34db734e0b6,0xbc0b0b4636ddb73,0x2c170549f2fcbf0,0x2c0b0ac0b044570,0x2c7b02cbf02c2f0,0x24a3044930bc170,0x2c0b0248702c0b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 5 (readPacked [0xb1ed9b6617c7ada,0xb6617b9617b613b,0x81e0b83e161ae17,0x816069060782e03,0x80e0785e0381e03,0x83e0381e0b80e03,0x81e0b82e028de03,0x80e029360785e07,0x80e0382e0a91603,0x83e1181e3f80e0b,0x80e0580e0580e05,0x80e0580e0b8160d,0x6ccdb8f52980e05,0x72c276c27b63c27,0x07c276cc276cc27,0x03c0300c1f00c1f,0x00c0300c2300c07,0x00c0304c0307c03,0x04c2307c0f00473,0x00c1300c0300c03,0x0bc0f1fc0304c03,0x02c0302c031cc1f,0x02c0304c0b06c03,0x1fc7adac0302c03,0x0bb660bc66d9b67,0x0a0d60bb660bb96,0x0181e65806068ce,0x098060380e0089e,0x078060180605806,0x058123d80601806,0x018060780a4d806,0x018160180605816,0x178060580605806,0x05806118063981e,0x05806058160d806,0x29806058160d806,0x4b8fd4b8fd4b725,0x4b8fd4b8f28b63d,0x3b0ec3b0edb36cd,0x334cd330e4af4cc,0xf307c3b07ccb4cd,0x330ec273cc1f0ec,0xf307c3b3cc1f0ed,0x273cc3707c3b36c,0x3b07c3b3cd330ec,0xbb0ec1f1fc3b07c,0x1d2dc1f07c1f0e4,0x1ed9b6617b92b2c,0x6617c7e17b6147b,0x0e0780e161be17b,0x0e0581e2581e0b8,0x0e0381e1780e078,0x3a5980e0785e038,0x1e0780e0384e038,0x0e0380a5f81e178,0x0e0b82e0380e0b8,0x0e0f81e3f81e038,0x0e0382e0b80e038,0x180e0b82e2b8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (appendSafe (chunkSafe Layer3.safe c6) (chunkSafe Layer3.safe c12))) (appendSafe (appendSafe (chunkSafe Layer3.safe c18) (chunkSafe Layer3.safe c24)) (appendSafe (chunkSafe Layer3.safe c30) (chunkSafe Layer3.safe c36)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c42) (chunkSafe Layer3.safe c48)) (appendSafe (chunkSafe Layer3.safe c54) (chunkSafe Layer3.safe c60))) (appendSafe (appendSafe (chunkSafe Layer3.safe c66) (chunkSafe Layer3.safe c72)) (appendSafe (chunkSafe Layer3.safe c78) (chunkSafe Layer3.safe c84))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c90) (appendSafe (chunkSafe Layer3.safe c96) (chunkSafe Layer3.safe c102))) (appendSafe (appendSafe (chunkSafe Layer3.safe c108) (chunkSafe Layer3.safe c114)) (appendSafe (chunkSafe Layer3.safe c120) (chunkSafe Layer3.safe c126)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c132) (chunkSafe Layer3.safe c138)) (appendSafe (chunkSafe Layer3.safe c144) (chunkSafe Layer3.safe c150))) (appendSafe (appendSafe (chunkSafe Layer3.safe c156) (chunkSafe Layer3.safe c162)) (appendSafe (chunkSafe Layer3.safe c168) (chunkSafe Layer3.safe c174))))))
end Layer2
end Step128906Sens.B10
namespace Step128906Sens.B10
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xa766f9f01e1ba85,0x9b66f9f66da6843,0x0b8119f02da6815,0x06e699ee6d9a016,0x0868ba36699e818,0x49024098339ee6c,0x1166e0de6f96e68,0x9a68a0a6699b668,0x04e7c0e1359a64d,0x0a83c08e4a0703a,0x4d0400c67a0fe94,0x7a0e77a5e77a3a9,0x7a1015a2e8fa3e7,0x58d6499668fa3e7,0x59c84d8d6599ce5,0x59666790e358a63,0x98d04999e3599e3,0x98d61d8664f9ae7,0x5866358664f8d61,0x5966198362999e3,0x58662f8d61813e3,0x98662812e3594e3,0x73bd2f3bcf94061,0x80bcf73ecfb3bd0,0x31ac373ecfb3bd0,0x42bcb31ac6b1acb,0xb2cccf21c6b33ce,0x31a0a333c6b33c6,0x31ac3b0cc9f35cf,0x733c6b0cc9f1ac3,0xb2cc3306c5333ce,0x71ac331ac302cc6,0x30cc33140a829ca,0xe839de979de96aa,0xe840601ba5e979d,0x6598d61b9f67d9d,0x6599ce558d6358d,0x63599e359c8638d,0x63416e6799e4396,0x6358761993e6a17,0x6678d61993e3586,0x60d966318a6678d,0x635860658d65986,0x05e1863594e3586,0xcef3e501866198a,0xcfb3ecef41cef4b,0xcfb3ecef4203b3d,0xc6b1ac6b2cc6b0d,0xce435c6b2cce72a,0xcb333c871ac531a,0xc6833ccf1accf1a,0xc6b0ec3327cd73c,0xc331ac3327c6b0c,0xc3317c3b14ccf1a,0xc5034c6b29c6b0c,0xa3e9fa7abcc330c,0xa2e8fa3e6da466d,0x9268fa3e6da166d,0x126119263596611,0x92661956341de34,0x816119260590e11,0x986618164392635,0x8461b8164384e19,0x846058464981643,0x8160d8d61981605,0x840758162384073,0x816058107b84079,0x605]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x9fe91a2699a61a1,0x9fe7fa1821a367f,0x21050208479267f,0x2307c2205b90e48,0x1fe439264256e4a,0x1c0901988f90e42,0x258862509820092,0xe399f69fa7a768a,0x0239ee7d9f639a0,0x6342a6399f639a1,0x634286358463596,0x6118161186e2195,0x6101ce0590e3581,0xe199a8a38407581,0x60d8461b8160d84,0x605816118161181,0x6118160d8263586,0x501816058160584,0xcdb4ecdb4ecef4f,0xcdb42cdb3dd3f4f,0xce71ac932ccfb3e,0xc0b21cc32cc0b1a,0xc9302c6b02cc32a,0xcc308c9302c8708,0xc2302c8709c3330,0xc2302c230dc0b21,0xc2302c6b0cc0b02,0xc2329c230dc0b11,0xa5a9bc0b02c0b02,0x9f67d9f68fa0e97,0x9f67da482409e7d,0x9666637e6b9867d,0x2be619266185e6b,0x9ae602e6619866a,0x308bd9807d980bb,0x986605366399e60,0x986619861b98643,0x8fe6a2ce61980bf,0x2de6a2a8b58366b,0x2c64799e5c300ac,0x67d8e683a5e96b4,0x6800a67b9d67d8e,0xe338d6118e67d8e,0xe2d84e1d8a61f95,0xe738461b8161785,0xe058d605886059c,0x61186e0590e101f,0x94f84e1831e6198,0x60d86e118160d86,0x635866058ae0584,0x61186e058361181,0x60586e058161184,0xc7341d2f4b50181,0x0573dcfb3ec733e,0xc6b08c733ec7342,0xc0b0bc6b2cc5071,0xc23020a466c230d,0x2270810302c6867,0xc30561a30815702,0xc0b06c2302c1b09,0xc0b02c2302c230d,0x1ab08c0b1ac3069,0xc0b02c0b02c2324]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xa5e9fa0e97a5a9b,0xa102f9ee97a5e97,0x9c84d9ce7d9f697,0x90e739ce7215e59,0x9c86239e7386e73,0x470af9e076208e9,0x9ce6a588dd90e78,0x90e739ae739a951,0x3be723b67385e6b,0x33652286539c86a,0x390f03861794940,0xe83a5e969dba8f2,0x67b9f67d9f67da3,0x6059f67d9f6840c,0x105816018a0e58a,0x0738060d8a65985,0x601810aa3d64981,0x6663de0421e018a,0x601816005560785,0x601806178012f81,0x0f9816018a61580,0x601806003f0fb81,0xcfb34d074bd2d4a,0xd273401f34cf73e,0x1cf33c0b3ecfb34,0xccf21cb330c0333,0xcc05ccc302c8700,0xc0b21c344dc0321,0xc0f32cc062cc08e,0xc0302cc302c0320,0x20f00c1b00c8700,0xc006721302c0333,0xc0300c1b00c4700,0x9a683a5e969db00,0x9a69d9a67b9f67d,0x99e059f67d9a693,0x99e0181601998e9,0x980bb9860590e49,0x8064399e5980643,0x8064181e6598655,0x90e018060580605,0x8066642e0183601,0x88e018060443605,0x4e6018060183601,0x3ecfb47d074bd2d,0x3ed080501819cf7,0x3ccf33ccc33ecfb,0x44cc02ecc330cc3,0x3023b301845ecc0,0x0dc6330c873ccb3,0x302af3122f3013b,0x21cc330cc330cc3,0x8ccc30621f18cc3,0x2e1a32f1471fcf0,0x8d22306c7ca11ef,0x87683a5e96b6a28,0x8767c0d67b9f67d,0x866058767d87685,0x8660181601860eb,0x8e8b04560422e01,0x89e078760b8964f,0x9260586e0180e0d,0x8892c5260586e05,0x5660782e0185e01,0x816018160180e0c,0x8660a47e0185e01,0x806018160581601,0x6018360d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0xa5e71a0e71a5a94,0xa5e71a58379ee97,0x58e198667d9f671,0x86665866158666a,0x9666645e1823665,0x82e1982e458662f,0x82e4385665860c7,0x9a8c982e4386659,0x829658565799643,0x4a61991e1982e19,0x49e0a5160b82e14,0x34d074bd2d4f60a,0x34d0b34d173ecfb,0x33c0b3ecfb34013,0x33c0302c03331db,0x3017f30c0b21c03,0x00c0b00c8303ccb,0x00c8700c2f0bc0b,0x2413f00c8733cb3,0x3019700c8702c87,0x0226702c0333263,0x11c0300c0300297,0x97a5abcc0095c03,0x3b9ee7d9f68fa0e,0x060167d9f67da10,0x18160ef8604f860,0x0b8606441e19856,0x0a590b246618239,0x1982e198295d866,0x0b8662f876144c6,0x3a51e1834937866,0x0b88e0a47e0b851,0xd8359385061986e,0x0a516143f93d888,0x074bd2d3b60b836,0x001ecf73ecfb47d,0xa73ecfb3ecfb3ed,0x1308c2329ca729c,0x6f2f0f04921b292,0x0b08c08afc27231,0x0b2926f0826708c,0xf09fc23241ab08c,0xa72cc50a0c0b021,0x78a1c230dc0b06c,0x0b06c0b0620321c,0xf68fa0e97a5adac,0xf67da103fa567d9,0xc04b810020067d9,0x786180605800543,0x76042507a266001,0x016181929970c19,0x060052e05806058,0xfe05800684e9478,0x0601800fc3ee044,0x06221b659806238,0xd943810a7868a58,0x312180623970db8,0x1d2f4b501801238,0xe0833dcfb3ec3b4,0x2c3b3ec3b3ec3b3,0x0c0b00c3079c330,0x32370212f00c330,0x0c0b00c0703c172,0xcc1700c0302c370,0x0c0302c0b02c030,0xcc00a2c0306c1b0,0x6c0b0dc0306c332,0x1c0311c0b0dc030,0xc008]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 1 (readPacked [0x9ee7d9f697a59ae,0x9f651a0e519f045,0x55e4f9064e5467d,0x8314f80e0f9114c,0x9260393e4182641,0x57e4e5764054e41,0x80959809545860c,0x180e03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer2.safe c0) (chunkSafe Layer2.safe c6)) (appendSafe (chunkSafe Layer2.safe c12) (appendSafe (chunkSafe Layer2.safe c18) (chunkSafe Layer2.safe c24))))
end Layer1
end Step128906Sens.B10
namespace Step128906Sens.B10
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x8361383e15851b3,0x8360d8400182e0d,0x81004060020460d,0x0280c0780607607,0x808318202404820,0x0a6040981580e07,0x0b0160a80f80008,0x220b81a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 10 2) := Layer0.safe 0 _ (by decide +kernel)
end Step128906Sens.B10
namespace Step128906Sens.B9
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x37,0x57,0x67,0x6b,0x9f,0x117,0x127,0x133,0x163,0x16b]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 12 1 8 #[0xff]
def book1 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x2f,0x33,0x37,0x3b,0x3f,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x73,0x83,0x87,0x8b,0x8f,0x93,0x9f,0xa1,0xa3,0xab,0xb3,0xc3,0xc5,0xc7,0xcb,0xd3,0xd7,0xf3,0x107,0x10f,0x117,0x11b,0x123,0x127,0x12b,0x133,0x143,0x147,0x14b,0x153,0x157,0x15b,0x163,0x16b,0x173,0x181,0x189,0x1c3,0x1d3,0x203,0x20b,0x213,0x223,0x243,0x253,0x283,0x293,0x2c3,0x341,0x100828,0x100860,0x308638,0x73cb28,0xb28800,0xb28840,0xb28860,0xc38608,0xc71440,0xd3cb28,0x11414d0,0x1960808,0x26d9648,0x27bee38,0x2a28800,0x2bbee38,0x2e38c70]⟩
def words1 : Array Nat := #[0xffffffff,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0xcc00cc00cc00cc00,0xf000f000f000f000,0xfafafafafafafafa,0xff00ff0000000000,0xfff0fff0fff0fff0,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xffffffffff00ff00]
def page1 := pageBank words1 11 18 12 #[(readPacked [0x3de3fe2be1fe17e,0x6fa6fe5f64ee4fe,0xbffaff9ff8ff7f7,0xcff]),0xeffdff]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x3b,0x3f,0x43,0x45,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x83,0x85,0x87,0x8b,0x8d,0x8f,0x93,0x97,0x9b,0x9f,0xa1,0xa3,0xa7,0xab,0xb3,0xc1,0xc3,0xc5,0xc7,0xc9,0xcb,0xd3,0x103,0x105,0x107,0x10b,0x10d,0x113,0x115,0x117,0x11b,0x123,0x127,0x12b,0x133,0x141,0x143,0x147,0x14b,0x153,0x163,0x181,0x183,0x185,0x189,0x191,0x1c1,0x203,0x207,0x20b,0x213,0x215,0x223,0x243,0x281,0x283,0x285,0x301,0x303,0x305,0x309,0x311,0x321,0x341,0x381,0x403,0x100828,0x100860,0x308638,0x308828,0x308860,0x400828,0x400860,0x73cb28,0xb28800,0xb28808,0xb28840,0xb28848,0xb28860,0xb38c70,0xc38608,0xc71440,0xc714d0,0xc71648,0xc79648,0xd3c308,0xd3cb28,0x11414d0,0x11430d0,0x1349670,0x13496d8,0x1775960,0x17de7bc,0x1960808,0x1960828,0x1970c38,0x2000828,0x2000860,0x24d1440,0x24d3040,0x26d9648,0x26db248,0x273cb28,0x27bcb28,0x27bee38,0x2a28800,0x2a28808,0x2a28840,0x2a28860,0x2a28b3c,0x2bbee38,0x2dbee38,0x2e38400,0x2e38608,0x2e38c70,0x3860808,0x3860828,0x3afae38]⟩
def words2 : Array Nat := #[0xff00ff,0xf0f0f0f,0x55555555,0xf0f0f0f0,0xff00ff00,0xffffffff,0xffff0000ffff,0xf000f000f000f,0xf000f000f000f0,0xff00ff00000000,0xff00ff00ff00ff,0xff00ffffffffff,0x505050505050505,0xf000f000f000f00,0xf0f0f0f0f0f0f0f,0xfff0fff0fff0fff,0x3300330033003300,0x3333333333333333,0x33ff33ff33ff33ff,0x5050505050505050,0x5500550055005500,0x5555555500000000,0x5555555555555555,0xaaaaaaaaffffffff,0xaaffaaffaaffaaff,0xafafafafafafafaf,0xcc00cc00cc00cc00,0xccffccffccffccff,0xf000f000f000f000,0xf0fff0fff0fff0ff,0xfafafafafafafafa,0xff00ff0000000000,0xff00ff00ffffffff,0xff0fff0fff0fff0f,0xfff0fff0fff0fff0,0xffffffff00ff00ff,0xffffffff0f0f0f0f,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xffffffffff00ff00]
def page2 := pageBank words2 10 118 22 #[(readPacked [0x03fe000bf8001fe,0x5f8004fe1811f80,0xd2c19f4005fe181,0x706fd5c19f4b06f,0x19f9706f95c19e5,0x6c1bd9b067660]),(readPacked [0x067e741bf9d067e,0x9fa0067e7c1bf9f,0xe8c1bfa3067e841,0x8067e9c19fa6067,0x1ef9d07be6c1eda,0x8c1efa007be7c]),(readPacked [0x07be9c1efa607be,0x7f8b09de0023fa8,0xd002bf8b0ade002,0x70bdd5c2ff4f0bf,0x2f7970bd95c2fe5,0x742f79b0bd664]),(readPacked [0x0bde7c2ff9e0bde,0xff800bfd802f79f,0xe8c2f7a70bfe982,0x70bde982f7a40bd,0x33f9c0bd6a02f7a,0x3c3bb800dfe00]),(readPacked [0x0ff6683fb800efe,0xff9d0fee6c3f99b,0xe7c3fba60ffe803,0x30fee883fba00fe,0x3fba60fee943fba,0x43fa80fee9c]),(readPacked [0x12f6744bd8011f6,0xbda312f6804bd9f,0x6a04bda712f6984,0x014fe5c53e8013f,0x5be8015fe5c57e8,0x6c5fd8016fe5c]),(readPacked [0x17fa6c5fca817fe,0xfea017fa7c5fe9d,0xa9c5fea617fa8c5,0x019fe0063fa817f,0x6fddf1bf7006bf8,0x7bfa81bd79c]),(readPacked [0x24fe008bf8021fe,0x3da8267f0097f80,0x7])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x43,0x45,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x61,0x63,0x6b,0x83,0x85,0x87,0x8b,0x8d,0x93,0x95,0x97,0x9b,0xa3,0xa7,0xab,0xc1,0xc3,0xc9,0xd1,0x103,0x105,0x107,0x109,0x10b,0x10d,0x111,0x113,0x115,0x119,0x123,0x141,0x143,0x181,0x185,0x189,0x191,0x1c1,0x203,0x205,0x209,0x281,0x301,0x100828,0x100860,0x308638,0x308828,0x308860,0x628860,0x73c900,0x73cb28,0x900828,0x900860,0xb28800,0xb28808,0xb28840,0xb28848,0xb28860,0xc38608,0xc38628,0xc71440,0xc71648,0xc79648,0xd3c308,0xd3cb28,0xd75140,0x11414d0,0x11414d8,0x11414f0,0x11430d0,0x1349670,0x13496d8,0x13496f0,0x134b2d8,0x15d2000,0x15d6100,0x15d7140,0x1775960,0x1960808,0x1960828,0x2000828,0x2000860,0x2208828,0x2208860,0x24d3040,0x26d9648,0x26d9668,0x26db248,0x27bea28,0x27beb28,0x27bee38,0x2a28800,0x2a28808,0x2a28848,0x2a28860,0x2b28800,0x2bbee38,0x2dbee38,0x2e38608,0x2e38628,0x2e38c70,0x2e3cb28,0x31430d0,0x3860808,0x3860828,0x3a60800,0x3afae38]⟩
def words3 : Array Nat := #[0xff00ff,0xf0f0f0f,0x55555555,0xf0f0f0f0,0xfafafafa,0xff00ff00,0xfff0fff0,0xffffffff,0xffff0000ffff,0xf000f000f000f,0xf000f000f000f0,0xf000f0f0f0f0f0,0xff00ff00000000,0xff00ff00ff00ff,0xff00ffffffffff,0x505050505050505,0xf0f0f0f0f0f0f0f,0x3300330033003300,0x3333333333333333,0x33ff33ff33ff33ff,0x5050505050505050,0x5500550055005500,0x5555555500000000,0x5555555555555555,0x88888888cccccccc,0xa0a0a0a0f0f0f0f0,0xa0f0a0f0a0f0a0f0,0xaa00aa00ff00ff00,0xaaaaaaaafafafafa,0xaaaaaaaaffffffff,0xaafaaafaaafaaafa,0xaaffaaffaaffaaff,0xafafafafafafafaf,0xcc00cc00cc00cc00,0xccffccffccffccff,0xf000f000f000f000,0xf0fff0fff0fff0ff,0xfafafafafafafafa,0xff00ff0000000000,0xff00ff00ffffffff,0xff0fff0f0f0f0f0f,0xff0fff0fff0fff0f,0xfff0fff0fff0fff0,0xffffffff000f000f,0xffffffff00ff00ff,0xffffffff05050505,0xffffffff0f0f0f0f,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xffffffffff00ff00]
def page3 := pageBank words3 9 217 30 #[(readPacked [0x006007f4008017d,0x0088075801801f9,0x00c005f800001fd,0x00600be400e02fd,0x60200de402202f6,0x00380ff4008037d,0x00440ff400e03dd,0x600fe401103ed]),(readPacked [0x00c80df800003fd,0x602011f4e08047d,0x882011d98080479,0x007811f800e04fd,0x00c011f802204f6,0x000017f8008057e,0x882019598080679,0x601be400e06dd]),(readPacked [0x00201df802206d6,0x002821f400007fe,0x783821f400a08fd,0x9038237640e085d,0x983823f660e087d,0xc43821f700e087d,0x004021f720e085d,0x605421e401008fd]),(readPacked [0x605821e581508f9,0x005821f581608f9,0x605c21e401608fd,0xc86021f62180875,0x886021c5e180879,0x906021e621808f1,0x986021e641808f9,0x9c6021e661808f9]),(readPacked [0xac6021e68180879,0xc06021e6b1808f9,0xc86021e71180879,0x006821f80190876,0x007421f801c085e,0x008023f4020087d,0xc48821da6220876,0x9421f72220856]),(readPacked [0x00b421f402508fd,0x008c23d40230875,0x987821e801d087a,0xc48826da62209b6,0xc8c024fb2220996,0x00002bf40180af9,0x60382f6580e0bdd,0x802f7b00e0bde]),(readPacked [0x00b42f780300bfe,0x000033f80230bd6,0x00403bf580e0dd9,0x90443b362110ed5,0xc0443bf67110edd,0x60543b658150ef9,0x60583b640150efd,0x605c3be40160edd]),(readPacked [0x005c3bf58170ed9,0xc8603b762180ed5,0x80603b663180ed5,0x90603b662180ed1,0x98603be65180ed9,0x9c603b666180ed9,0xc4603be70180ef9,0xb4603b66b180ed9]),(readPacked [0xc4603b670180ed9,0x8c603b472180ed9,0x00783bf401b0ede,0x00843bf401f0ede,0xc4883b5a6220ed6,0x00983bf40240edd,0x00c03bf402f0efd,0xa83b740310efd]),(readPacked [0x988c3b5b2300e5e,0xc48c3b5b0230ed6,0x98803b6801f0eda,0x00603fe70200eda,0x008047f402210f6,0x9888479a22111e6,0xc488479af2211e6,0xb447f722211c6]),(readPacked [0x00a447b802511ed,0xc0bc45bb02a11ee,0x008c47d7230116e,0x00904b5b02111ea,0x00c04bd802612f6,0xc8c04dd803112f6,0x00c453d802614f6,0x886057c803214d6]),(readPacked [0x00c057e802215f6,0x00c05be802616fa,0x00c85dfb218177a,0x007863e402617fa,0x988863c802018f9,0xc888634b12218f2,0xc8c061e802d18f9,0x6bf800019f6]),(readPacked [0x000073780001bfe,0x00c879f80001dfe,0x000083f40001ffe,0x00bc8bd802221f6,0x0000a7f802d22d6,0x0000b3f80302afe,0x0000bbf80002dfd,0x908f580302f7e]),(readPacked [0x00c08fd802623f6,0x000077e803123f6,0x00007fe80261efa,0x00c083e802620fa,0x3021fa])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x33,0x43,0x45,0x47,0x4b,0x53,0x61,0x63,0x83,0x85,0x87,0x89,0x8b,0x93,0xa3,0xc1,0x103,0x105,0x109,0x181,0x73cb28,0xb28800,0xb28808,0xb28840,0xb28848,0xb28860,0xd3c308,0xd3cb28,0x134b2d8,0x1775960,0x17da208,0x17de308,0x26db248,0x2a28808,0x2bbee38,0x3a60800]⟩
def words4 : Array Nat := #[0xff00ff,0xf0f0f0f,0x55555555,0xf0f0f0f0,0xfafafafa,0xff00ff00,0xfff0fff0,0xffffffff,0xf000f000f000f0,0xff00ff00ff00ff,0x505050505050505,0xf0f0f0f0f0f0f0f,0x5050505050505050,0x5500550055005500,0x5505550555055505,0x5555555500000000,0x5555555505050505,0x5555555555555555,0x55ff55ff00ff00ff,0x5f0f5f0f5f0f5f0f,0x88888888cccccccc,0xa0a0a0a0f0f0f0f0,0xa0f0a0f0a0f0a0f0,0xaa00aa00ff00ff00,0xaaaaaaaafafafafa,0xaaaaaaaaffffffff,0xaafaaafaaafaaafa,0xaaffaaffaaffaaff,0xafafafafafafafaf,0xcc00cc00cc00cc00,0xccffccffccffccff,0xf000f000f000f000,0xfafafafafafafafa,0xff0fff0f0f0f0f0f,0xff0fff0fff0fff0f,0xffffffff000f000f,0xffffffff00ff00ff,0xffffffff05050505,0xffffffff0f0f0f0f,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xffffffffff00ff00]
def page4 := pageBank words4 8 133 38 #[(readPacked [0x4005e400003017d,0x4400010017d0048,0x812017900784807,0x17d00006805f402,0x078280b54000280,0xc0bd401e1202f10,0x401204037900007,0x0803790000100df,0xdd0038200de400d,0x240ff400a0903]),(readPacked [0x280d7400c0a03fc,0x6401f0a03d500a8,0x30c03ed0070280f,0x36d009c300db402,0x074300fa402a0c0,0x80fe40000d03f90,0x402a12037900003,0x27037d00008c0ff,0xf50000a80df4000,0x700fe40001f03]),(readPacked [0x2011c40001d03f9,0xe401f0804757848,0x01f04f500684811,0x57900282015f400,0x0002817f4012080,0x81b45e120806510,0x401208077900784,0x0a08fc0000481fe,0x7900642821e400b,0x782c21d611a0a08]),(readPacked [0x3421c401a0b0879,0xe40210e08797848,0x011087d00a03821,0x87900644421e400,0x0544821c4000110,0x821640161208790,0x401912087900604,0x12087184784821c,0x72a87848214691e,0x846021680211508]),(readPacked [0x9021f401f1a0875,0x5400026087d0000,0x01f08d500807c21,0x8f500847c21d402,0x0a07c21d40211f0,0x421c80291f08750,0x40211c087900786,0x0a09d900a07021e,0xd5a048282765210,0x7048276401f1209]),(readPacked [0x4827440251209d9,0x540281f09d6007c,0x20d0ad100782c2b,0xad97c48342b45e1,0x0a0382b640210e0,0xc2b640000f0add0,0x40000f0ad9006c3,0x100ad1a84840296,0xd9005c482b65f12,0x78482b4401b120a,0x84]),(readPacked [0x48296691e120ad1,0x4611f120ad1a8a0,0xf120ad1a07c482b,0xad50000502b7691,0x000982bf40271e0,0x82b74028270a7d0,0x4028230add00008,0x1a0af90000642be,0xf500a0742be4021,0x682fe40001f0b]),(readPacked [0x7833540001c0bf9,0xd40201f0cc50094,0x01312d900a07c33,0x2790000604b6400,0x094784b4402a1a1,0x457c80002412f90,0x40002118da00008,0x231cdd00007c6bd,0xfd00007c77d4000,0x948f740000024]),(readPacked [0x8c7f54000271ff5,0xe40001e19f20000,0x281cf900008473])]
def book5 : Codebook := ⟨[], #[0x7,0xb,0x13,0x19,0x43,0x83,0xc1,0x105]⟩
def words5 : Array Nat := #[0x55555555,0xfafafafa,0xffffffff,0xf000f000f000f0,0xff00ff00ff00ff,0x505050505050505,0xf0f0f0f0f0f0f0f,0x5555555500000000,0x5555555505050505,0x5555555555555555,0x55f555f500f000f0,0x88888888cccccccc,0xaa00aa00ff00ff00,0xaaaaaaaafafafafa,0xaaaaaaaaffffffff,0xafafafafafafafaf,0xcc00cc00cc00cc00,0xccffccffccffccff,0xfafafafafafafafa,0xff0fff0fff0fff0f,0xffffffff05050505,0xffffffff0f0f0f0f,0xffffffffaaaaaaaa]
def page5 := pageBank words5 7 25 37 #[(readPacked [0x0a02f80120401d5,0xfc005014077002c,0x120701f40080280,0x80bd40240604ea0,0x100a8281be00004,0xa0c06b200c06037,0x1b88048180fd001,0x0120e0371008848,0x2013466241e06e2,0xb89050268c828]),(readPacked [0x140bb200f0605f8,0x7a8000341b64016,0x171612750000a89,0x83bc402e2825aa0,0x10098907f880004,0x171210f])]
def book6 : Codebook := ⟨[], #[]⟩
def words6 : Array Nat := #[0x55555555,0xffffffff,0xff00ff00ff00ff,0x505050505050505,0x5555555555555555,0x55f555f500f000f0,0xaa0aaa0aff0fff0f,0xaaaaaaaaffffffff,0xafafafafafafafaf,0xccffccffccffccff,0xff0fff0fff0fff0f,0xffffffff05050505,0xffffffff0f0f0f0f]
def page6 := pageBank words6 6 7 28 #[(readPacked [0x0b0a01d4d0a0174,0xd8c0a0274a0901f,0x5d1a0804f070503,0xa060])]
def book7 : Codebook := ⟨[], #[]⟩
def words7 : Array Nat := #[0x5555555555555555,0xaa0aaa0aff0fff0f,0xccffccffccffccff]
def page7 := pageBank words7 5 1 26 #[0x30201d0]
end Step128906Sens.B9
namespace Step128906Sens.B9
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book7 page7 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer7
end Step128906Sens.B9
namespace Step128906Sens.B9
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book6 page6 page7 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 1 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer7.safe c0) (chunkSafe Layer7.safe c6))
end Layer6
end Step128906Sens.B9
namespace Step128906Sens.B9
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x00c180f60a00814,0x805c00b8180bc1c,0xc000302900]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x2032f060198000a,0x207980601806018,0xcc0300c0300c070,0x300c000a60280]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x806018060180032,0x0c05300c030003d,0x03ca00f01015808,0x6018000d8060202]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x80603806018103c,0xa60400014c0160b,0x18060a0cb000040,0x305014146018060,0x305c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 1 0x60001014 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer6.safe c0) (chunkSafe Layer6.safe c6)) (appendSafe (chunkSafe Layer6.safe c12) (appendSafe (chunkSafe Layer6.safe c18) (chunkSafe Layer6.safe c24))))
end Layer5
end Step128906Sens.B9
namespace Step128906Sens.B9
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x80e1785e098190e,0x85e2585e1785e17,0x8061b8060183e01,0x85e0185e0186e17,0x0019185e0f83e17,0x07c4b0bc2f00c03,0x0dc0300c2f07c03,0x07c2f0bc030bc03,0x0f80e01800dcc2f,0x018e62585e1783e,0x0186e018061783e,0x1783e1785e0185e,0x0708c2704c00af6,0x0300c1301c0300c,0x0304c0709c0300c,0x0300c0300c1700c,0x030dc0301c1708c,0x0300c0300c0300c,0x5e0f83e0f838fac,0x460f806098063b8,0x260f83e0183e018,0x3e1783e0183e098,0xbc2f0117d806018,0xdc0307c031cc4b0,0x0c2f00c3700c4b0,0x30bc1f0bc2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x85e0f83e0f838f0,0x83e01846098060f,0x83e0f8060f80611,0x8060f8060f82609,0x01c0304c105a601,0x00c0301c1301c03,0x01c0301c0701c03,0x0185e0e28300c07,0x0180e018060180e,0x0180e0180e0380e,0x0700c1f1a1a580e,0x0700c0714c0300c,0x0701c0301c0701c,0x5b00c0701c0301c,0x960180e2585e102,0x963b8de25806258,0xbc205561785e178,0x2c0312c4b12c4b0,0x2c4b1bc4b00c4b1,0xc2f0bc2f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x806038061784096,0x85e178960189617,0x0315585e0f89625,0x00c2f0bc2f00c2f,0x0bc1f00c030bc77,0x0419307c1f0bc4b,0x038ae0382603808,0x07070a182634006,0x6b0bc131ac1f0bc,0x100801e3b8e833c,0x785e17826163ea0,0x78d61785e1785e1,0x98260183e0f83e1,0xd80e1785e0185e0,0x61780e1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x85e1785e09820f0,0x006098d61782603,0x8060f83e0980e16,0x8962585e018960f,0x04c0704c105a617,0x07c0715c6b01c2f,0x01c4b12c1f00c1f,0x01826021430bc4b,0x4185e3580e0385e,0x2f0bc2f0bc2f0b1,0x2f00c1f07c2f0bc,0x08fac070bc2f00c,0xd60380e0389e018,0x0e038b60380e2d8,0x5e038060380e038,0x0e038760380e018,0x1c2f01c2f0b1418,0x7c0307c070bc070,0xc2f13c0700c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x85e0f85e0f828aa,0x8060f8261783e17,0x85e278960f8060f,0x1ac1f07c1f0517d,0x04c2f07c0300c1f,0x0bc1f07c1300c13,0x0f89e0e37307c1f,0x0f85e3183e0f80e,0x038060f8260985e,0x0f88e2583e0f806,0x0301c68020b583e,0xfb0bc6b07c1f0bc,0x5e1785e17858022,0x060f83e1785e178,0x5e1785e17806178,0x7c1f07c1c7d60f8,0x8c1f0bc6301c1f0,0x7c1304c2f07c2f1,0x2c1f07c0301c030,0xc1f07c471]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x80e0183e0e0210e,0x80e0183e038d60f,0x80e0185e0f83e0f,0x83e018260182609,0x1d1a583e0f85e17,0x00c2f1ac1f01c1f,0x04c2f07c1f04c03,0x0bc1f0bc1300c13,0x17838062fb07c1f,0x0f83e0985e1783e,0x0183e0183e0985e,0x0c4b61789e2583e,0x0701c4b01c0304c,0x0301c0701c0300c,0x0608060aac1304c,0x06018260194e038,0x06098260980e038,0x4c4b08105826098,0xcc0307c4b12c4b0,0x30bc2f12c131]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x806038d6020b0be,0x80e0380e0380603,0x946018060380e01,0x04c00070c980601,0x04c07040171dc03,0x2580e01890c8c13,0x098062580e01896,0x258ee0380e25806,0x042d61785e09806,0x070101b19c0701c,0x060980136c0701c,0x060780e0381e038,0x060980e01806038,0x0e0180601806038,0x460180601806098,0x02a980601806018,0x0c0301c0708c130,0x0c0300c0304c070,0x0c1700c0304c070,0x1c1709c0300c030,0x0c0300c0f00c030,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x80e018ee03800a0,0x80e0380e0182601,0x5a6098260182609,0x01c0301c0301c1c,0x01c0301c0701c03,0x01c031dc0300c07,0x03eb8158e820087,0x180019806018260,0x180e03806018060,0x18060193e018060,0x180601806018060,0x30003700c702860,0xe0832301c0300c0,0x601806018062580,0x601806018060180,0x601806018060180,0x180]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x0462580625890c8,0x80e0f80e2580624,0x896018201385e01,0x01c004161780625,0x00c0300c0300c4b,0x82c0300c0300c03,0x018ee0180601890,0x018060180601806,0x6707c1f07169806,0x1307c2f07c1307c,0x0307c0307c0704c,0x9603800f0c0700c,0x060180601806038,0x060180601806018,0x060180601806018,0x2c486e601806018,0x0c0300c0312c4b1,0x0c0300c0300c030,0x0c0300c0300c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x806038062589140,0x806018060980e01,0x806018060380e01,0x826018060180017,0x806018061380601,0x11c00aa60180601,0x07c0700c070bc2f,0x00c0300c0305c4b,0x08c0300c0301c1f,0x00c2f00c0300c03,0x00c0300c0305c03,0x0985e242d300c03,0x018060180e01806,0x018060180601806,0x3f002bd80601806,0x0700c0704c3b07c,0x3700c0300c0700c,0x0300c2307c1300c,0x1f00c0300c0300c,0x0308c0300c0300c,0x96243c300c0300c,0x060180e03896178,0x060180601806018,0x060180601806018,0x016980601806018,0x0c4b00c0300c030,0x0c0300c0300c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x82601806018008c,0x806018060180601,0x18c2ca060180601,0x01c2f01c1301c2f,0x01c0701c6b07c13,0x01c0706c1307c13,0x01c1309c3701c07,0x01c2701c0701c2f,0x3f8064985e3e25b,0x438063d80011806,0x7c5060180617806,0x7f00c9300c7b01c,0x0300c870002700c,0x0e0239b00c1300c,0x4e0185e11806178,0x6e0183e018001b9,0x5e2585e17806258,0x9c745f60f806018,0x1c0701c0700c031,0x0c0300c0300c070,0xc0700c0301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x8261785e16038e6,0x80e0f83e1785e17,0x8060185e0180617,0x80e018060380e01,0x00c1300c071226d,0x00c0300c0701c03,0x00c0304c0300c0f,0x00c1300c0303c03,0x00c0300c0303c03,0x0185e1639b00c03,0x038060380e0180e,0x0185e0380e0180e,0x038060180e03806,0x030003464603806,0x0300c0005c0300c,0x0303c0300c0300c,0x4300c0300c0300c,0x0602036000b8141,0x7c1f071e180e018,0x7c1f04c1f28c1f0,0x1c1304c1f0bc1f0,0x0c0300c0300c1f0,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x8060180601800be,0x806018060980601,0x8060181e0180601,0x0bc072011980601,0x27c0326c0325c00,0xa0c0300c0322c03,0x078ee0180601800,0x018060180601806,0x1c6960180601806,0x1304c2f19c1f07c,0x1304c1f0bc1f07c,0x0307c0303c1f01c,0xd60208850c0700c,0x86038201d806018,0x1c030103f00c002,0x304c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x80e098d6098d0d2,0x8d6358d63580e35,0x8d6038d6098d635,0x081058d01f8f625,0x01c6b04c1304c6b,0x01c4b1ac6b01c1f,0x0380e0f80e0a1e3,0x0380e3580e03806,0x0704c6b1623180e,0x0701c071ac6b1ac,0x0701c5b04c6b04c,0x3b12c1301c0701c,0x0701c0701c07010,0x1e598f01e0a850c,0x4c106e6020063d9,0x0c1f1ac0300c6b0,0x0c0300c0300c030,0x0c4b00c0300c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x8060f8d60385896,0x806018060180601,0x0b1058060180625,0x07c071ac6b01c13,0x12c2f01c6b04c1f,0x35806358060025b,0x0180e358260185e,0x005a625806358d6,0x1300c3300c1f00c,0x1f0bc0307c2f04c,0xc312c0301c0701c,0x060180e35826003,0x060180601806358,0x060180601806018,0x060180601806018,0xac131ac131a1b98,0x0c0300c0300c031,0x0c0300c0300c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x80e038b6098d140,0x806018260380601,0x8060180e0380601,0x80e018060180607,0x806018060180603,0x0bc605f60180601,0x1ac2f0bc2f0bc2f,0x00c2f01c1f07c1f,0xd2c2f00c3700c2f,0x1784e0985e178c0,0x0f85e020761780e,0x0f80e2583e0983e,0x130b17d85e25896,0x0300c6b01c0300c,0x0300c0300c0300c,0xc300c0300c0300c,0x0e0382617826343,0x060180601806358,0x060180601806018,0x060180601806018,0x0c0304c6b001918,0x0c0300c1301c030,0x2c0300c0300c030,0xc0300c031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x80601806018088c,0x806018060980e01,0x07c5c8760180601,0x19c6b07c1f07c1f,0x0bc1f01c1304c13,0x07c1f00c1f01c1f,0x00c0f07c0308c03,0x178d6358d0c8c07,0x358d6098b6038d6,0x038d63580e038d6,0x1c6e6038963d80e,0x2f04c131e03f07c,0x0707c2f0bc1f07c,0x4b01c0707c2f04c,0x0e0225b01c0701c,0x262d80e0380e038,0x0e0380e3583e038,0x0c0304c00696038,0x0c0300c031ac030,0x0c0300c0300c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x8060180601808be,0x846018260380601,0x806018060180601,0x13c40070b580601,0x01c0301c0300c00,0x018002988002143,0x070117d83e018ee,0x0300c2300c1300c,0x0300c0300c0300c,0x9300c0300c0300c,0x06018002b810041,0xa1f58060180e018,0x0c0700c0416c071,0x0c9f01c6b01c070,0x1c0700c0701c070,0x0c0701c0300c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x80e340be160805a,0x030a18ae2580635,0x19c2f00c1c18c10,0x018d634050fac07,0x35806098063580e,0x0f8d603806358a6,0x358d6038063585e,0x2c101cd8d60209e,0x1300c2f0bcb70bc,0x2f1ac0412c2f00c,0x2f04c1f0bc1f07c,0x5e3a2d30bc5712c,0x5e018260185e038,0xd63585e09806358,0x21cd85e218d6358,0x1c0312c0700c1f1,0x0c0301c0700c030,0x0c0301c0701c030,0x301c0301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x82629806038d154,0x806038a62d80601,0x826018060780601,0x806018062980601,0x806018060980e01,0x376018060180601,0x14c0015c0018010,0x5ec0712c6b00c00,0x178c60980e17809,0x3583e0980e0b826,0x0983e0980e0380e,0x0b80e0380e03836,0x038261d83e0980e,0xbd80e0380e0380e,0x2b0bc1301c2f012,0x2f1ac1301c1704c,0x1307c1301c0701c,0x1701c0701c0706c,0x0704c1f18c1301c,0x7301c0701c0701c,0xc60f8260f83e0e3,0x5e0f85e3183e178,0x3e0f8260183e098,0x026d83e0f88e258,0x4c0300c4b04c1f0,0x0c0300c0303c070,0x0c0300c1707c130,0x5c1f00c0300c030,0x0c0300c0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x8063380601800a0,0x806018063580601,0x4b6018060180601,0x0bcb70bc7f0bc90,0x0bc7f0bc871ac7b,0x358f0a0c1304c1f,0x02096038fe03926,0x0180e038fe0390e,0x1f17c007d601896,0x6300c6b0005f07c,0x130bc1f07c1f0bc,0x1f04c1304c1301c,0x0096c1f07c2f0bc,0xd63582611806358,0xd63585e178d6358,0xac6b00155806058,0x7c1f00c1f04c131,0x8c6b00c131ac2f0,0x307c001]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x8062180601800a0,0x806018060f80601,0x556018060180601,0x00c0305c0307c14,0x00c0300c0300c03,0xbec0300c0300c03,0x000a60180601800,0x018060f82e01806,0x018060180601806,0x6b1ac6b002a9806,0x531ac5300c0300c,0x6b00c5314c0314c,0x0300c0300c5301c,0x0300c6815c0300c,0x0300c0300c0300c,0x060392e179588cc,0x06039560393e039,0x7c2c50601806039,0xbc070bc6b08c2f0,0xac6b1ac031ac6b0,0x312c2f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 1 (readPacked [0x8260980e0f820be,0x83e0983e0380e0f,0x8960983e0b82609,0x180601]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6)) (appendSafe (chunkSafe Layer5.safe c12) (appendSafe (chunkSafe Layer5.safe c18) (chunkSafe Layer5.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c30) (appendSafe (chunkSafe Layer5.safe c36) (chunkSafe Layer5.safe c42))) (appendSafe (chunkSafe Layer5.safe c48) (appendSafe (chunkSafe Layer5.safe c54) (chunkSafe Layer5.safe c60))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c66) (appendSafe (chunkSafe Layer5.safe c72) (chunkSafe Layer5.safe c78))) (appendSafe (chunkSafe Layer5.safe c84) (appendSafe (chunkSafe Layer5.safe c90) (chunkSafe Layer5.safe c96)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c102) (appendSafe (chunkSafe Layer5.safe c108) (chunkSafe Layer5.safe c114))) (appendSafe (chunkSafe Layer5.safe c120) (appendSafe (chunkSafe Layer5.safe c126) (chunkSafe Layer5.safe c132))))))
end Layer4
end Step128906Sens.B9
namespace Step128906Sens.B9
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x02e0f82e2f87276,0x81e0588e158be2e,0x8be0783e0783e0b,0x83e0783e3981e05,0x84e1d81e078be77,0x81e0f8760787607,0x88e33b06078be33,0x88e1581e6181e07,0x83e0783e2381e05,0x81e0781e1783e19,0x154d981e0788e07,0x31c3303c270cc33,0x31c3303c270cc33,0x01c3301c330cc33,0x3dcf707c5f39c33,0x01c0308c1f00c33,0x0ec3300c3b01c33,0x07c3331c5f0cc03,0x07c0707c0f07c33,0x1700b07c1f00c33,0x00c3307c3004c33,0x0784e198aa94c03,0x0784e03846138f6,0x0787e0394e1980e,0x098460380e7b83e,0x0780e1980e1180e,0x039b60380e13870,0x0784e03826138f6,0x0380e0382e0783e,0x098460380e1380e,0x0380e1800e0f80e,0x038461180e0380e,0x0f09d24eb60380e,0x0b37d670ed070e0,0x2701c330ed830ed,0x0f01c0300c0708c,0x0709c0300c0300c,0x0300c1300c0303c,0x2301c1308c0300c,0x0300c0300c0300c,0x4e1998a94c0300c,0x4e03846138f6078,0x7e0394e1980e078,0x460380e199ee078,0x0e198760380e098,0xb60380e13876c18,0x4e03826138f6039,0x0e0382e0783e078,0x460380e1380e038,0x0e198380d80e098,0x461180e0380e038,0x7db8be60380e038,0xddcf0cdef0c0130,0xc0030cdc70cdaf3,0x7c3307c1f07c1f0,0x8c1f00c2303c030,0x3c1f07c0307c030,0x0c0307c0307c0f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x81e5781e07849ea,0x80e079ce199ce07,0x8060780e0604e07,0x80e0795e0780e03,0x81e0381e0783e23,0x80e0781e078080f,0x80e0781e0780e07,0x8060781e0380e07,0x33c5f1546180e07,0x01c0f09c0708c5f,0x17c5f01c1302c5f,0x03c2701ca701c07,0x01c0408c0739c07,0x0cc0f09c0704c07,0x01c0701c0709c0f,0x0cc0708c3f01c07,0x02c6b01c0701c5f,0x2cc0701c0701c07,0x07b0e2e04603a49,0x07a5e0603e07a4e,0x038060f86607a4e,0x038060380601806,0x03806038060380e,0x5f02c5f0ec3d186,0x9317c5f17c5f0fc,0x3327c7327c6717c,0x33270330cc9c0ac,0x5717c3f0cc0b17c,0x33170370cc5f0cc,0x3308c5f3cc5f24c,0x5717c930cc5f05c,0x3317c3315c5f0cc,0x26489630cc3317c,0x162f8762f9262f9,0xbe2f8be2f87e2f8,0x3e3993e338be498,0xbe4993e4e05e199,0xbe1f866058be198,0xbe498662f8662b8,0x462f9e62f926198,0xbe498662f82e198,0xbe198ae2f8662b8,0x04ed866198be198,0x3c3309c0f0cc241,0xcc330c07f0cc330,0xcc330c07b03c070,0xc03f07c0f39c330,0x3c5f11c0701c230,0xfc330cc070fc330,0x3c0717cab0cc070,0x1c3307c1f0cc1f0,0xcc5f24c1f07c030,0xcc3011c5f0cc030,0x30cc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x87e2f88e0387276,0x876078b82780e1d,0x81e2e0960782e03,0x82e0394e0387e03,0x80e1f8081d86607,0x81e0b80e1180e03,0x84e0380e1381e19,0x8460580e0380e03,0x8160381e3986603,0x8d60380e0380e1f,0x104b180e1f80e03,0x17c5f33c0f17c3c,0x0cc5f1708317c5f,0x33c5f0cc3303c07,0x17c0f17c4717c5f,0x01c0701c5f01c3f,0x32c5f17c301bc0f,0x0cc3307c0f01c07,0x1cc3300c0701c33,0x0cc5f00c330cc5c,0x76c5f28c0727c6b,0x1d87e2f99e2f88a,0x03816078b82f80e,0x1f80e0780e0782e,0x2981e0b80e0580e,0x1f80e0387e03818,0x0381e0b80e0580e,0x0384e0380e1381e,0x038460580e0380e,0x1f8160381e180ae,0x038082d80e0380e,0x33084b180e1f80e,0xcf0cc570cc3309c,0x5c18c1f17c3f17c,0x3309c1f04c3307c,0x3315c1f0c06707c,0x3309c1f04c3332c,0x3307c2f0cc1f0bc,0x2f08c1f07c3307c,0x1f0cc5707c2307c,0x1c1ac3324c330cc,0xaa76c1f15c1f07c,0x6613866118662b8,0x7e2f99e198ae198,0x660f8662b8be2f8,0xae0f8661383e098,0x66658662b83e198,0x3e178661383e098,0x660f8660f85e198,0x3e0f85e1183e0f8,0x661983e198ae1d8,0x3e0f8383b866498,0xac1f6e30d83e2b8,0x1ca016c334dc301,0x7c3000c334fc301,0x0c0707c1f07c1f0,0xcc1f0cc8307c332,0x0c0700c1f03c0f0,0x7c1f15c5f07c1f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x83e398060f871e0,0x8060e16e0f83e0f,0x80e0183e7baf603,0x8060183e0783845,0x8d60783e5f83e07,0x81e0f8660780e0f,0x83e0f83e07b060f,0x83e0f83e0783e01,0x1cc0327c38e6607,0x27c9c0bc9f01c1f,0x01c1f05c03270eb,0x01c0327c9f2708f,0x00c0327c0f27c0f,0x01ceb27c9f27c9f,0x00c9f27c0f3dc0f,0x17c0f17c1f17c5f,0x3993e1d8e614823,0x078164e0564f83e,0x4f81e0f81e0f87e,0x0793e4f81e33826,0x0783e1f81e5981e,0x0610e079ee0783e,0x0f88e078460781e,0x0788e0f8be0f81e,0x4581e0781e0781e,0x9c21c0f49c0f492,0x1f60c1f5cc1f61c,0x0700c0c49c1f4bc,0x0700c0301c0717c,0xd303c0f00c0701c,0x1e0787e0781e127,0x1e6981e73818d78,0x1e038184981e038,0x2e0381e6d81e038,0x060780e0781e078,0x1e0381e0781e03b,0x060381e0781e038,0x0601aee0780e038,0x3c5f721e180e078,0x9c9f4dc9f72c9c2,0x7c9f5fd7b6cc9f7,0x1cab00c5f17c071,0xc330cc5f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xb0e2fb7e03a4936,0xb5607b0607a4e07,0x8660241607a4e07,0x806038060380603,0x806198060180e03,0x6ec336e23180e01,0x6bc5f6ec5f4dc5f,0x0cc5c0bc5f67d77,0x0cc3334c330cc1f,0x00c1f00c1f07c1f,0x2fb762e2115ec33,0x4fac64fa6e4e136,0x2f87e4fa784ba2e,0x038062f8be03806,0x038be0181e018be,0x1981e018be2f80e,0x5f6ec336e2e5866,0x9f45c5f6ec5f4dc,0x3308c5f48c5f670,0x330cc0700c1f0cc,0x330cc0700c3301c,0x1f00c1f07c0700c,0x0e1c87300c330cc,0x0e058be0381e1f8,0x0e0381e0381e1f8,0x3e0781e1f80e058,0x4e1d80e0380e038,0x460380e03876078,0x0e3580e0387e321,0x3e0381e0b80e118,0x0e0380e1380e038,0x035d80e0387e038,0x3c6428c3b49c3f6,0x1c6750d275bc675,0x1c0702c0700c070,0x1c0300c0700c0b0,0x0c0300c0700c0f0,0x0c0300c0f01c030,0x0c0300c0308c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x8be6783e1d87258,0x87e0f8762f83e0b,0x8760788e0f82e07,0x82e0795e2f81e0f,0x8be7383e9181e0f,0x83e0b81e1381e07,0x85e0f8660f81e13,0x84e2381e0781e07,0x8660f8763581e07,0x81e0781e0781e2f,0x03c270cc5522607,0x0cc0703c2701c23,0x39c1f03c2701ca7,0x01c3301c2301c07,0x33c0701c270e0a7,0x07c0f09c0704c07,0x01c0701c0705c0f,0x01c1309c0701c27,0x01c0701c070cc1f,0x01c0701c2301c27,0xa78705384ec0733,0x93876a1a4e93876,0x0380e1180e19876,0x018060780e01806,0x018060780e01806,0x138060180601826,0x018160180603826,0x598060180601806,0xf42ac0f48c0c412,0x1f45c1f58c1f4dc,0x0334c0700c1f4fc,0x0701c0303c0301c,0x0f03c0303c0f01c,0x6e6815e023f140c,0x3e07a2e07a4607a,0x060393e07a4607b,0x0e0380603806038,0x060180e03806038,0x7c452c603806478,0x0cd701cf701c170,0x4c2b01c0300c130,0x0c0300c1300c0b0,0x0c0302c0b07c030,0x4c0703c0300c030,0x4c0300c0300c0b0,0x0c0302c1300c030,0x4c0302c130ac1f0,0x0c0304c0300c030,0x300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x95e0781e139e9fe,0x81e699ce6981e07,0x81e0381e1381e03,0x81e0380e0381e03,0x80e0381e0780e07,0x81e0780e0784e07,0x81e018260381883,0x81e018060180669,0x1743981e0180607,0x17c0f01c5f17017,0x00c1317c030ec5f,0x00c5f17c5c40c5f,0x48c335ec0317c3b,0x0cc070ec03000bb,0x00c0702c0717c9f,0x01c6b17c0327c67,0x17c3317c9f3bc5f,0x44c0717c3300c03,0x3380e4f83e61802,0x0821e0380601806,0x358060180601816,0x018160980e3581e,0x018160181601876,0x018160f80601826,0x018060180601816,0x01806018160f806,0x018260180609806,0x0d0460180601816,0x5f17c5f03c0f36c,0x3b01c0c44c0f01c,0x0f03c0f05c0701c,0x0701c0701c0701c,0x0703c0701c0703c,0x0700c3b01c0703c,0x1700c0300c5f07c,0x0301c0319c0703c,0xde0082303c0303c,0x2e01806002505d9,0x060180601806002,0x060412e01806018,0x060180601826018,0x06018160180e038,0x060180601b06018,0x060182601806098,0x060180601806018,0xdc5c2c1cd806018,0x109f0111b341b33,0x3c0701ce700c0f0,0x3c0300c9f00c0f0,0x300ca30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x866198600d86258,0x23e198661825e19,0x83ebb8661986618,0x8be0f80e1186691,0x87e198660387e19,0x83e198be5586603,0x80e038660f83e19,0x8060983e0184619,0x826018060180619,0x806038061d86601,0x00c0303c0ceb601,0x00c0300c0300123,0x00c0307c0700c03,0x00c0300c0360c03,0x07c0300c0300c03,0x00c1300c0302c03,0x04c0300c0300c03,0x00c0300c1300c03,0x0f83e2388a8ac03,0x0f88e2f8be2fb66,0x0f88e0788e0f81e,0x3b81e0f81e2f81e,0x0781e078be5183e,0x0f8660f81e1383e,0x3581e0781e0785e,0x0983e238e60f88e,0x2581e098be0581e,0x0b81e0981e23826,0x2382e2781e0981e,0x071ac9f114b181e,0x0319c6701c9c30c,0x0304c0302c0700c,0x0b27c0300c6700c,0x0319c0b00c0308c,0x0302c0717c0300c,0x0300c6700c0304c,0x9f00c0300c002fc,0x030ec0304c0302c,0x0300c0300c3b00c,0x1e121621cc0300c,0xb8df8be2f99e2f8,0xbe2f8be2f8be2f8,0x0e2f8be2f81e038,0x0e738662f80e0f8,0x0e2f8662f8be078,0x662e21619866078,0x06338be078061d8,0x464f806018062f8,0x0c64fa62f806019,0x0c9c0cc0301c730,0x0c030ec0302c070,0x0c2302c9f00c030,0x0c0b01c5f00c030,0x1c0300c0300c3b0,0x8c9f00c0300c003,0xec0300c0304c030,0x0c0300c0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x81e1f8be198a9cc,0x8be2f8b8318be2f,0x80e2f8be1980e2f,0x8be1980e738660f,0x8761981e0f8be19,0x876198061d80e01,0x806018064f86601,0x0462f806019464f,0x0dc0301c3f17c91,0x0ec0302c0700c5c,0x02cf700c0300c03,0x00c0308c030ec03,0x02c0b01c3300c03,0x19c0300c3b00c03,0x04c0308c5f00c03,0x00c0308c0300c03,0x2a78300c0300c03,0x198660784e19866,0x0386619866180ce,0x0f866039a60f866,0x2f8660380e1983e,0x1383e0783e1983e,0x118660187603866,0x01806018be0f806,0x6186601806198be,0x3f17c070fc5f244,0x0700c0302c0b01c,0x0300c030ec0302c,0x030ec0302cf700c,0x3300c0300c0032c,0x0300c0b00c0b01c,0x0300c6700c030ec,0x0300c1300c2317c,0x0300c0300c2300c,0x66198a9f4c0300c,0x66638661981e138,0x0e198660380e198,0xa61980e6983e198,0xbe1980e038660f9,0x4e0f81e0f8660f8,0x9e198061d80e198,0x06018060183e181,0x1619806018662f8,0x4c5f0ec5f0ec393,0x2c930ac5f17c5f2,0xcc5f17c5f0ec5f0,0x7c3b27c6727dbb0,0x5c5f0cc9f0cc831,0xcc0b24c2b17c331,0x4c3317c3317c3b0,0x7c930cc5f3cc5f2,0x7c3317c130cc231,0xcc5f0cc5f0cc571,0xc330]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x9262f9260187258,0x816038be0387e2f,0x876018160187601,0xa4e018464f80601,0x80601876001de01,0x8060580e3386601,0x8061d806058061d,0x806118be0180601,0x806058061180609,0x806018060180611,0x0cc301dc312c601,0x0cc070cc330c1db,0x0cca328c1f0cc07,0x0cc070cc270cc33,0x17ccf0cc5f33c07,0x01c1f03c1f17c33,0x00c0b0cc070cc1f,0x00c0b0cc030ec07,0x0ec030cc030ec07,0x24c0327c030cc03,0x498be2298b0cc33,0x2f8be2f926498be,0x481be2f8162f8be,0x41938478662f876,0x4e1c6198464f866,0x198be198ae2f866,0x1d8e073866058be,0x2f9e62f926198be,0x118be198be49866,0x2f8662b8be05866,0x38966198662f866,0x270ec0b0fc3f24c,0x2702c0831c2021c,0x0b02c3b02c3c28c,0x0b06c1308c4708c,0xdb02c0b02c0b02c,0x0e118662b8662a9,0x0e098660381e138,0x0e038be0f81edf8,0x1e138705380e098,0x0e0980e03866038,0x0e0b81e0f81e138,0x460380e0380e038,0x760384e199260f8,0xee0387e021e6038,0x46038460384e121,0x7c010960384e038,0x1c3f00c0301c031,0x0c3b00c2301c3f0,0x3c0300c0b00c0b0,0xac0700c0300c030,0x0c0b00c6700c071,0x0c0302c0b00c0b0,0x0c0302c0300c0f0,0x0c0300c0b00c0b0,0xc0300c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x8460380619861ea,0x83e0381e1380603,0x806038060380e19,0x80e038be0381e67,0x80e0380e0180e03,0x806018be0180e03,0x80e018760380e13,0x8060380e3780e01,0x27c031947580e01,0x00c0319c0301c03,0x00c0319c030ec9f,0x19c9c26c0308c03,0x00c0b00c0b00c67,0x00c0032c0301c5f,0x00c0b00c03000ef,0x00c3b27c0300c0b,0x00c0300c030ec03,0x00c0300c0b00c0b,0x2f8be2f8be667fb,0x2f8662f8be2f8be,0x2f8bedd8be03826,0x738660380e2f8be,0x2f8660380e2f9a6,0x918060380e19866,0x4f806018062f93e,0x0393e1386601876,0x010962f80601946,0x0700c0301c030cc,0x2700c0300c0303c,0x030ec0308c0704c,0x0302c030ec0302c,0x070ec0704c030ec,0x0300c2300c0300c,0x1300c0303c0300c,0x0308c0300c0300c,0x621cc0300c0302c,0x660381e038662b8,0x0e038be0f81e038,0x0e1980e0784e1d8,0x0e0580e0380e138,0x0e0586613876158,0x0e0580e13816158,0x1e0f81e0380e598,0x0e0380e0380e0b8,0x960384e03816038,0x0c0301c033cc010,0x0c0300c0303c030,0x2c0300c0301c070,0x0c0b00c0b02c030,0x0cd700c0b030ab0,0x0c0b02c2b00c0b0,0x0c0b00c0303c030,0x2c0300c0300c030,0xc0302c0b0ac030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x80603806659c9cc,0x80e0380e0380603,0x80e0615e0180e09,0x80e0384e039a603,0x80e1380e0380e01,0x806018067980603,0x80e018160180e03,0x3b6038060380e13,0x0cc330cc3308c21,0x17dbb07c3315c33,0x0bc3307c5f48c1f,0x07c3033c1f0cc1f,0x15c1f0cccb0cc57,0x07c2f0cc1f0bc33,0x0fc1f07c3307c33,0x02c3315c930cc57,0x1ac330ec330ec1f,0x08c1f08c1f02c5f,0x2f80212c1f02c1f,0x018760180607806,0x018060180607876,0x79806018060780e,0x0181e0380601800,0x018060180611806,0x1181e1d8e601806,0x058060580633806,0x058060580605806,0x6b0c4ed80605806,0x070cc0703c070c0,0x2701c0728c1f03c,0x3301c2703c2701c,0x0701c270f0f701c,0x0f07c0f01c071bc,0x2701c0701c0705c,0x0b03c270fc0701c,0x2b01c0b0cc3b01c,0x6b01c0b01c2702c,0x2709c5b01c0b01c,0x769b8ae9073301c,0x768ba46ad8706f8,0x4e1980e198769f8,0x062f83e01806038,0x0e0f806001f6018,0x060180601846018,0x060182619806018,0x060180601806018,0x8c0348c5f482958,0x5c0358c034dc003,0x1c0f0cc034ac034,0x0c0300c0300c3f0,0x0c0300c0300c030,0x300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x1ce33a2e1fa41d6,0xa7e91abe33a6e32,0x87e0380e0387633,0x806038060180603,0x81e03806018061d,0x806018007f80601,0x806018060780601,0x806018060184601,0x34c003ac5f6e2d1,0x45c0358c034dc00,0x0cc0717c034fc03,0x00c0300c0300c5f,0x00c0300c0300c03,0x00c0300c0300c03,0x1d80e1f8ba30c03,0x0180e018be23806,0x018061d80605806,0x0181601800959ee,0x038660180601a46,0x1d8460184601816,0x338060187601806,0x11806018be01806,0x018061180605806,0x30fa60180601806,0x330cc570cc3331c,0x070cc330cc0f09c,0x5f01cd334c1f0cc,0x3307c1f01c3307c,0x0707c3307c5f0cc,0x2300c1f0c12f07c,0x030cc5f24c0700c,0x0300c3317c0300c,0x00778bede4b30cc,0x005f80693806a78,0x062f806a1806c18,0x06018be01806018,0x060180601806018,0xcc0749231806018,0x0c0349c0361c003,0x0c0749c034bc036,0x0c0303c0300c030,0x0c0300c0300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0xa9e661ee13a49b8,0xb0623a863ba4e23,0x81e038661990623,0x8664f81e0386603,0x81e0f81e0380e03,0x8760380e0380e0b,0x80e038660381e13,0x01c310960384e03,0x03c0300c0301c03,0x00c0b00c0300c03,0x00c3b00c0b03c47,0x01c0700c0b00c0b,0x02c0302c0300c03,0x00c0b02c0302c03,0x00c0b00c0303c03,0x02c0302c0300c03,0x0f839b8c0300c03,0x038260380603806,0x1980e0381e13806,0x0380e038060380e,0x0380e0180e0380e,0x018060183e0380e,0x1380e0181603806,0x038060180e0380e,0x0301c0301c31316,0x0300c0303c0700c,0x0301c0704c0b00c,0x230ed8300c030ec,0x0f00c030ec0300c,0x0300c0304c0300c,0x2311c0300c2300c,0x0b00c3b00c2303c,0x6b00c0b00c3b00c,0x0308c0308c2300c,0x161e2014ac0302c,0x284584e1d816238,0x161f84e058161c2,0x1e05816158861d8,0x360984623846042,0x160581605816058,0x8c3331c307b4ed8,0x4c3301c0f09c070,0x1c3046c0c24c070,0x1c0f09c0704c070,0x4c0701c270fc330,0x7c0f09c0704c044,0x1c0701c0705c0f0,0xcc3b0711f01c070,0x112301c3f01c0b0,0x1c2301c2701c3f0,0x301c2701c230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0xa906a1b61fa41b8,0xa505ba2e39ac639,0x806038062f8be39,0x806018060780e01,0x806018060380e01,0x81e018060180093,0x806018061380601,0x17d20a560180601,0x27d2327d4b27d23,0x27d282ed17270c3,0x00c3317c03170fb,0x0cc0317c3f17c5f,0x00c5f17c03010ff,0x4fa862fb792cc33,0x4fb864fb864fa86,0x2f8be4fa8673b36,0x0381e038be198be,0x198be0380e2f80e,0x4301d248264f80e,0x0b03d2f03d4317d,0x0f03d2f03d2f03d,0x3303c0701c0701c,0x6b01c0701c070cc,0x8ea199ea184e926,0x8e8588ea18eeef8,0x0e0785e03866038,0x0e1993e0780e198,0x660f9060780e038,0x4e0380e0380e038,0x960380e1980e078,0xcda30cd3f07db8b,0xcd3f0cdc728ddf0,0x7c1f07c1f0cdc70,0xcc8307c3320c330,0x7c1f07c070cc1f0,0x7c2717c1f07c330,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x8f60795e738aa58,0x80e0784e0384657,0x9ce7380e5394e73,0x80e0394e5780e03,0x95e0380e5780e73,0x80e0995e3d80e53,0x80e5781e7381e13,0x3c60380e0380e03,0x80e6993e0784e02,0x80e0380e0380e03,0x03c2739ce12c603,0x03c2701c232bc7b,0x39c0729ca739c07,0x01ca72bc0701ce7,0x01c072bc0739c07,0x04caf1ec0729caf,0x2bc0f39c0f09c07,0x01c0701c0701c07,0x39c8f03c27011fb,0x01c0701c0701c07,0x019ce1c82301c07,0x0f9767380e0f82e,0x0f87e019c8bd9ce,0x1d83e739c89f80e,0x739c89d80e019ce,0x198067381e7381e,0x03806739ce739ce,0x7381e7383e739ce,0x9ba2e4f93e03806,0xe70ecbb214899c8,0x2b07cbb39c1f05c,0x4707c3f03c0b2ec,0xe703c1f03caf2e1,0x0f39ce703c2729c,0xaf07c1703c2303c,0x0f2ec1f39c1f03c,0x3f03c0b03c0f03c,0x3327c1f0314307c,0x0f03c0f03c0f031,0x9e7c26e90350aac,0x061b8001da2e7fb,0x1e0380e01808a58,0xece44fce47c1e18,0x7ce77dce746ce76,0x7c0727cab44ce74,0xdc9f27c0727c072,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0xa2e91a96dda40a0,0x83e078381fa4695,0x7d60380e0383e4f,0x03cfb27143011fc,0x03d1703cff03dcf,0x01c0701c0703d23,0x01c0701c0701c03,0x9c28e5640990c07,0x5da665db9e5da28,0x0381e4f8d68ba2e,0x0380e0393e4f93e,0x0380e3581e4f81e,0x4e2960780e0380e,0x0380e0380e0380e,0x3717dbb01d209b6,0x2b03d1703d2303d,0x3301c2303d2303d,0x0701c0301c0301c,0x0700c0701c0300c,0x761f90a1cc0700c,0x560f80e0782e038,0x8e0787e038161f8,0x0e0580e0381e078,0x0e0383e0781e1f8,0x1e0b80e1180e038,0x0e1380e0381e078,0x1e138760380e038,0x0e0380e038d6038,0x90b11d60380e038,0x0ce703caf39c0f0,0xece739c5f39ce47,0x9c0f01c5f39ce46,0x9c0707c0739ce73,0x3ce711c0739caf3,0x3ce739c0329ce70,0x7ce739ce739c005,0x0ce739ce703c071,0x4ce70319f17c9f0,0xc033]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x9ce0f9760f97276,0x9760187601b0603,0x8061d8065781e57,0x83e6381e5780601,0x8065d80605806e7,0x8061183e0780605,0x8065d8060180623,0x38e0182e0181601,0x8061d800cd80e06,0x806e78060180601,0x014c58060180605,0x03c0729c1f2bca7,0x01ca72b1cb03ce7,0x2bc0701c0f01c0f,0x02c0f2bcbb01ca7,0x02c0702c0702c07,0x07c0703c0729c07,0x02c0701caf01c07,0x03c0719c0702c07,0x01c0701c0707c0f,0x01c0701c0b01c0b,0x078060181e066e3,0x018060f80e01806,0x0034e0381e01806,0x018060180609806,0x058060182601806,0x018060180601806,0x018060380601806,0x1c1021d80601806,0x23001cc6dc8f23c,0x6300c030c1ab01d,0x0734c0468c5f01c,0x0f03c9f39c0703c,0x7e738666273300c,0xceeb9ce2f8be078,0xce73866038be739,0x76039ce5783e039,0xa6739ce01866018,0xbe739ce739ce002,0x3e019ce7381e0f8,0x066993e1980e2f9,0x0c0705ce7333e98,0x0c0b01ce455ce70,0x9ce700c0300c3b0,0x9c0300c0308c0b3,0x0c0304c0308c073,0x0c0300c0329c030,0x0c3b00c0b01c9f0,0x0c0300c0300c670,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x81e1f9ce19989e0,0xbae739ce2f9ce2f,0x9ce1980e2f9ce73,0x80e7395e039ce73,0x9ce019ce198061d,0x9ce739ce73806c1,0x806739ce0783e2f,0x9a6f1866038be4f,0x0ec5f0ec3918601,0x17c5f33c5f11c5f,0x17c5f17c3b17c3f,0x0ece72bce76ec33,0x17c3339c3331c5f,0x17c130ccc717c33,0x0cc5f0ccc717c33,0x0ec3309c5f0cc5f,0x17c3317c3320c5f,0x1c93b0cc3317c9f,0x2f87e1f8be2f876,0x2f8be678661384e,0x2f8be2f8762f87e,0x1d9ce579cedd866,0x2f8662f9c8ad8be,0x2f8261998e2f866,0x198be1998e2f866,0x1d866138be198be,0x2f8662f860af8be,0xc50e6198662f93e,0x330cc0f09c330cc,0x270cc330cdd70cc,0x076ec1f0cc070cc,0x3b01c3309c1f0cc,0x3b0cc5f00c3300c,0x3307c5f28c3300c,0x1f00c3307c0f07c,0x5f07c070cc5f24c,0xeb0cc030cc305bc,0x0e0b8be23998e88,0x56038b8b98be018,0x0601876018161d8,0x760181099866018,0x060180601846018,0x06098061180e198,0x060180611806018,0x460580e35866018,0x063380601806018,0xccc518601876018,0xcc330cc0f09c330,0xcc330cdd707c1f0,0x8c1f0cc070cc270,0x1c3309de30cc074,0xcc030cc3300c3b0,0x7c5f28c3300c3b0,0x0c3307c0f07c330,0x1c1f0cc5f24c1f0,0xcc030cc336cc5f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x99e2f88e0187276,0x8be2b99e0387e2f,0x8061d8061d8061d,0x806119ce198061d,0x8061d800bf806c1,0x806118be1980601,0x8061d806118061d,0x906018060180611,0x8061d8061180e19,0x806018061d80611,0x3149d8060180601,0x03c270cc0f0cc33,0x01c3301c330cc33,0x0ccd334c1f34c33,0x07c0707c0f07c1f,0x0cc5f6cc1f0cc33,0x0cc070cc1f0c187,0x0cc5f33c0700c23,0x0cc030ec070cc27,0x00c9f0cc030ec33,0x669630cc030ec33,0x238be678be238be,0x1f8be678be1f8be,0x72276198be678be,0x7231673a2e1998e,0x2f866738662f99e,0x1998e2f88e1998e,0x198be1998e2f87e,0x8b866418be198be,0x198be67860c78be,0x61866198be4f8be,0x4711c5f11c5f114,0x5f17c5f17ccf17c,0x3f0cc5f0ec5f0fc,0x3309ce70ccc7391,0x5f0cc5f0cce45dc,0x5f02c3331c5f0cc,0x3317c3317c3331c,0x3309c5f0cc8317c,0x5f27c5f0cc5f0ec,0x16238714ac330cc,0x76578761d87e439,0x8e13876562a6119,0x461d8463f876118,0x761187e123be1f8,0x4611870c1876118,0xbddb03caf174898,0xbc5f01c0f01ca72,0x7c3b0cc2301ca72,0x1ca701c3b01c0b1,0x1c0739c3303ca70,0xbc0f0cc0f01ca70,0x1c0b01c2301c072,0xcc0f01c8301c070,0xec0702c0701c5f0,0xc0701c0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x81e0395e07861ea,0x83e0784e5386603,0x99e038160380e73,0x80e038160384e19,0x80e0395e0783e07,0x80e0580e1380e03,0x80e038660f81e03,0x80e0580e1380e03,0x17ce73343980e03,0x39c5f39ce775ce7,0x01c1339c3339ce7,0x39ce739c0f2bce7,0x39ce456c0301c07,0x39ce739c005fce7,0x01ce709c0739caf,0x01c0739ce717ce7,0x27de317c9f00ce7,0x0194a3ac0334c07,0x53806039c8c59ce,0x538061d9ce73806,0x5d9ce1380601806,0x018460194e539ce,0x0194e039ce01816,0x018060180653806,0x0393e0181601846,0x01806018068b806,0x018060580633806,0x0709c0f00425806,0x0303c0700c0301c,0x0704c2700c0300c,0x0302c030ec0308c,0x030ec0302c030ec,0x0304c0300c0701c,0x0b00c2300c0300c,0x0301c3b01c1300c,0x0300c0300c0300c,0x3e0f83e1696300c,0x1e0f83e0f83eeb8,0x3e182be01bc6dd8,0x663183e018460f8,0x060f81e0783e078,0x3e0f83e198ae078,0x3e0183e0e30e198,0x3e0784e0780e098,0x0e4f80e0383e198,0x06038460f80e138,0x5c070c38580e038,0x0c0700c0700c077,0x1c070018301c9f0,0x0c0701c0700c070,0x0c0701c0701c030,0x1c0f2bc0301c130,0x1c6b01c0739c1f0,0x1c0701c0709c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x81e0395e079ca3a,0x81e5780e579ce03,0x95e5d80e039ce73,0x84e739ae0384607,0x80e0395e0585603,0x80e0395e079ce07,0x95e1580e1380e03,0x9464f81e0380e05,0x80e3580e0380e03,0x2042580e0380e05,0x03c2701c2703c33,0x07c0c50c070cc07,0x03c0704c0701c9f,0x01c0701c1703c1f,0x0cc1f03c270ec07,0x01c0701c0701c07,0x01c270cccf01c0b,0x01c0b01c2701c0b,0x1096301c0b01c27,0x0180e1831e19806,0x8b8009b83e01846,0x0980e0f80601806,0x018060182601806,0x018460387e0f806,0x1d8060180601846,0x0f84e0184601806,0x11806118760387e,0x058063380605806,0xd58060580611806,0x0301c0464c0f003,0x0300c0303c0700c,0x0b00c0301c0700c,0x0701c0300c0300c,0x0b02c0300c0300c,0xbb01c2700c0300c,0x0b00ca700c2303c,0x0b00c0b00c0b00c,0x4e07866629b300c,0x0e1980e0784e038,0x0e039a60f81e4b8,0x2e0783e0780e098,0x0e1380e0380e038,0x0e182de0f81e138,0x7e0380e0380e038,0x666780e1181e138,0x0e138161580e138,0x0e1380e0580e358,0x325980e13816158,0xe1472bccf0fc473,0x1c272bc2455cc72,0x9c3f09c7f11cc71,0x917320c4709c3f0,0xc2709c3c64c3f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x2ee0032e73a4154,0x9fe01bee019f600,0x8160786603a2e03,0x8060193e0180601,0x806018060180601,0x186018060180601,0x09c330cc570cc31,0x0cc330c1ef0cc0f,0x48c1f0cc3331c07,0x02c030cce7011b3,0x0cc3317ccf01c03,0x07c5f28c3300c3b,0x00c3307c0f07c33,0x07c1f0cc5f24c1f,0x0cc336cc5f0cc1f,0xbd9cedc5a30cc03,0xfb806c7800b1800,0x4f80e8b80ec9806,0x018064f81e1980e,0x018060180601806,0x018060180601806,0x5f393c180601806,0xe703caf17c3315c,0x3301c5f39ce47dc,0x3307c1f39ce739c,0xcf01c0302c0339c,0xe700d8339c3339c,0x0707c5f39ce739c,0xb717c9f00ce739c,0x7940c0334c33011,0x9e01b2e002fe73b,0x0603b360029e01b,0x060181e4f93e03b,0x06018060780e018,0x06018be01806018,0x018301d248c6018,0x1d0b00dcf00d070,0x0c070101f01d830,0x3c0700c0300c030,0x0c0300c0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x95eed81e2f99a44,0x95e2f80e0780e53,0x8be1d8661180e53,0x80e5380e1d80e05,0x80e038be7381e53,0x95e078660780e53,0x80e0580e1180e03,0x8660780e4180e03,0x876038160380e2f,0x0460380e0380e03,0x39dd717ce73920d,0x0cce739ce717ce7,0x03caf39c0704ce7,0x00ca739c0701ce7,0x39ce700d8339ce7,0x39c2701ce72bce7,0x01ce739c5f39c07,0x39c5f27c0339c07,0x467d300cd301c9f,0x0180e018090180e,0x00336038060380e,0x0380e0180e0380e,0x02346038060180e,0x0180e098060380e,0x1984e0380e079b6,0x0580e0380e0380e,0x0380e0384e0180e,0x1f07c1c8448980e,0x0f07c1f07c1f75c,0x1f00c2307c1f48c,0x3318c1f00c2307c,0x0307c0f03c1f03c,0x1f03c1f0cc5703c,0x1f00c1f07daf0cc,0x1f03c2703c0704c,0x0709c0727c0701c,0x0701c0301c2307c,0x0603bae03939c2c,0x0e0180e03806038,0x060380e03806c18,0x0e018060380e038,0x0e098060380e038,0x664f80e0795e018,0x4e0380e3580e038,0xc51580e0380e038,0x1ca72b20703ce47,0x1c1302ce701c0f0,0xec0701ce739c0f0,0xec8701c0b03caf2,0xec8b01c0b39caf0,0x9c072bcaf01caf0,0x1caf03ce703c072,0x2c0708c0701c070,0x91ab03c047fc070,0x1c0b01c0701c073,0x301c0701c230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0xbde1830e0fb717c,0x08e19b8e69b9e19,0x83e0f83e19b5e18,0x81e0783e4f83e0f,0x8060f80e0f80e07,0x83e018460183e0f,0x39dd4a060380605,0x39db739def3918b,0x45d1739dc739db7,0x01c9f0cc9f27c9f,0x27c0701c9f03c6b,0x01c5f27c0701c9f,0x8b860c783eea553,0x8b86687b6e81866,0xa583e0f86025866,0x0f81e1981e07838,0x0381e0383e19866,0x4580e0380e2f80e,0x0f62c9c64c07752,0x0f45c0f4cc0f6dc,0x0701c0701c0f6dc,0x5f01c0f1ac0701c,0xe301c0701c070cc,0x267c2c8b595e906,0x2e8b82e7f826db8,0x060380e3581e4f8,0x06018060780e018,0x16018060380e018,0x0e0380601806018,0x060180601806018,0x6ce483231806018,0xdce76dce77bce45,0x7cab45ce771ce76,0x7c0f00c3327c032,0x0c9f27c0327c0b2,0xc5f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x9f6182be0e42136,0xa2e199fe31a0619,0x86e0183e1809e19,0x806198660781e01,0x8660580e0383e19,0x15c33154618be01,0x01c0f09c0708c33,0x07c0f6ec0704c33,0x03c270ec0701c5f,0x01c0709c070cc07,0x07c0f09c0704c07,0x01c0701c0705c0f,0x07c0f09c3b01c07,0x09c0701c0701c33,0x54c0701c0701c27,0x2fba62fb7e2fb79,0x2fb867229e2fb7e,0x03806198662e17e,0x018660181e01866,0x0f83e038061980e,0xe50964f8660383e,0x3317c570cce731c,0x070cc3339c0f2bc,0x0b00ce739dcf17c,0x0317ce748c0700c,0x070cce7391f300c,0xa739ce717c1f07c,0x0739c3307c0339c,0x8f0cc8f00c0339c,0x490ec0327c5f01c,0x9e2fa4e2fb7e2fa,0xd62fbbe73ace2fb,0x0e0180e0380e2fa,0x0e0f83e01806018,0xfc5f6f28193e018,0x3c5f6fc5f73c5f6,0xcc5f49c5f70ce77,0x0c0707c070cc1f0,0x0c1f07c0301c330,0xc9f00c1f0cc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0xb9e19b7e03a4922,0xae607bbe07ace07,0x80e0380e07a4e07,0x80e018160380e0f,0x806018060380603,0x61c336fc0749231,0x49c0f4bc0f73c0f,0x01c0701c0f49c0f,0x01c0307c0701c07,0x9ac0300c0301c03,0x09ba653b7e4ba49,0x0bace0ba4e0bbbe,0x018060380e0393e,0x018160180603806,0x018063380e03806,0x0780e0180601806,0x118060580601806,0x0327c0700c1f274,0x0700c047fc0300c,0x6701c07011c727c,0x0301c0700c0301c,0x0301c0700c0700c,0xaf00c0704c0701c,0x0701c5f01c0703c,0x0701c3f00c0702c,0xca30c0701c0701c,0x760180603806039,0x061d8060581e539,0x460580605806058,0x4e018060180e038,0x1e018065394e019,0x160180653806018,0x0e0180601816018,0x160180601806078,0x060180601816018,0xcdbb01d209b6018,0x3d2303d0303dcf0,0x1c0703d5703ddf0,0x0c0301c0302c070,0x1c0300c0700c070,0xc0301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0xa46e7b9edda40a0,0x93e0180029a46ef,0x9160180e0393e0f,0x0cdcf0cdbb0cdb8,0x0cdbb0cddf73dcf,0x07c1f07c1f0c057,0x00c1f07c0303c0f,0x7cc0307c2307c33,0x01b9e01b7669b71,0x020b603bbe03b9e,0x3393e0191e03b9e,0x01806018ce01806,0x0183e0180601806,0x058060184601806,0xc7391f54a601806,0x0703caf01c2339c,0x0b39ca739dcf39c,0xa72b20701caf01c,0xaf39c0703caf01c,0xac72c072bc072bc,0x0f09c0704c0729c,0x0b01c072bc0f39c,0x0301c0701c0b01c,0x07391cf03c27012,0x0701c0b01dcf01c,0x669048b01c0701c,0x9e81866e7866918,0x602f86691866efb,0x3e078060f806018,0x3e1983e47806078,0xbdd8d7601866058,0xed8b2ed8b33d3b2,0x3c334ed3b2eda72,0x2c3307c0f01c170,0x1c670cc9f03c070,0x1c0701c0f07c0f0,0x1c3307c0f01c070,0xc0701c0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0xb9e73a6e73ba940,0xb5673bde73ba673,0x93e0f93e9ba6e73,0x82e0393e4f81e03,0x80e0393e4f80e4f,0x07dd4aa6038be4f,0x07d1761dcf07d37,0x07d3707d3707d47,0x01c0707c0f03c0f,0x03c0f07c0f03c0f,0x01c0701c5f03c07,0x9b80eea48b01c07,0xd181ec581ec393e,0x0381ec381e9b81e,0x0780e0380e03806,0x0380e0b80e0f8be,0x3707db8b960380e,0xa307def34dcf07d,0x0f07def07d3707d,0x0f07c7303c0f03c,0x0f01c0f01c0707c,0x0f0bc3303c1f03c,0x7940c0703c1703c,0xa62fb9e2fbd62fb,0x9e2fa8673b2e2fb,0x1e038660f8662fa,0x3e0380e1993e018,0x0e0f8660380e0f8,0xcdeb01d248c64f8,0x3d4303d0703d870,0x1c0303d8703d870,0x3c0701c0701c030,0x1c0701c0707c1f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0xba663bd613a49b8,0xa0e17a9e17a864d,0x93e0780e0783e17,0x81e0781e038160f,0x81e3981e0380e03,0x8460380e0380e0f,0x80e0383e0381e0b,0x17dbc8760382e03,0x17dbf17deb17d27,0x170c717d4339153,0x07c0303c0307c03,0x07c1f00c1f01c0f,0x2fb7e2fa4922c9f,0x73b062fa4e2fa9e,0x198662fa4e2fa5e,0x0f806018660f806,0x0f83e0183e0381e,0x334dc334823193e,0x334ade345c3348c,0x0f03c3018c3348c,0x3303c1f03c0707c,0x1f07c0f07c1f23c,0x7673a96724190ec,0xa6722b673b7673b,0x660f8666819673a,0x3e0193e4f866018,0x42598be1993e4f9,0x7c8f6ec1f4dc1c8,0x9c1c33c1f4fc1c5,0x1c1f03c0f03c1c1,0x3c0f07c0f03c070,0xc0300c5f03c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0xa6e19b96183b136,0xa7e182de55b7619,0x83e0783e1800e19,0x8660f8664183e0f,0x8ae2f83e0183e07,0x6ec337229583e0f,0x6ccab72c334dc33,0x03c3002c334fc33,0x0cc1f07c6307c0f,0x07c0f0cc1f0cc83,0x07c1f15c5f07c03,0x918bea58be904b3,0x95bc68b8bedd8be,0x0f866198be918be,0x19866198660f866,0x318be0f8be0f83e,0x330cc5715501866,0x5715df30cc230cc,0x1f04c5f07c470cc,0x3307c3307c5f6ec,0x3331c3c75c1f04c,0x1f0cccb0cc5707c,0x2f0cc2307c2f0cc,0x1f07c3307c3307c,0x5711c3307c2f08c,0x3324c330cc1f0cc,0x1f15c1f07c1c76c,0x66198661384a4ec,0x3e5d8662b866118,0x3e73b760f826738,0x8e1983e09846198,0xce1998e0f8662b8,0x3e5d8660f866679,0x3e1983e5d866118,0x660f8e60f83e198,0x660f8662b83e098,0x3e0f83e0f8664f8,0xfc5f7ac5f6f2818,0x0ce45fc5f6fc5f6,0xcc1f0cc5c3bc5f5,0x0c9f00c030cc330,0xcc0300c1f07c030,0xc9f00c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0xb7e03bd619a4904,0x1e603a860230603,0x806018060204602,0x806018061981e01,0x31d24cd60180601,0x09d4325dbf09deb,0x07c030900f090f7,0x01c0f00c0327c0f,0x03c0300c0300c0b,0x00c0300c0307c83,0x00c0307c0300c03,0x0f80244c0304c03,0x01826018064f81e,0x01826103be0183e,0x0580e0780641806,0x018260180601806,0x018060183e07806,0x018060980609806,0x0983e6380609806,0x1d8060980611806,0x018260182609806,0x3707db8c3601826,0x3f0718734dbb07d,0x0f070130706b07d,0x0f07c7303c0f23c,0x0f07c0f01c0707c,0x3303c0f03c0f00c,0x0303c1303c0f0bc,0x462bbe62ba69ccc,0x462ba7e63a2e91a,0xce0f81e0f83e2ba,0x1e0f85e0783e183,0x3e0782e0f93e0f8,0x1e0783e0783e078,0x3e0f81e0b83e078,0x560781e0781e0f8,0x7d3717dbb17d20a,0x7d9f39d1717d231,0x7c330cc2317d231,0x7c030cc3307c030,0x0c0307c0703c330,0xc0307c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0xb0e2fb762fa4154,0xa5673a2e2fa462f,0x866198462fa462f,0x806198660f8060f,0x83e0381e018660f,0xeb60183e0f80601,0x0fd370f1d733d14,0x0fd230fd3f48d23,0x00c0709c3301c33,0x01c007ac3327c07,0x00c0301c1f00c03,0x20c0300c0300c13,0x00c0300c1301c1f,0x68c0300c0300c03,0x2fa6e2fb762fb71,0x2fb3e73a2e2fb76,0x0f806198062fa46,0x198061986619866,0x0780e0f8660f806,0x0f83e1983e0f80e,0x370cdcb0c1d8aa6,0x3f0cdb32ddcb0cd,0x3318c1f0c0170cd,0x1f0cc8307c3320c,0x1f03c0f07c0f0cc,0xa307c1f15c5f07c,0xbef58bedd8bedc5,0xbecf9ce8b8bedd8,0x3e01866018be918,0x3e0186619866198,0x1e0383e1983e019,0x3e0f8660f83e018,0x5c3308c330c4618,0x7c130cce483c331,0x7c130cc1f39d230,0x7c3315c470cc470,0x7c3333ce70ccc70,0xec3308c1f2ec330,0x7c1f0cc1f0cc1f2,0x5c1f04c33072130,0x7c3327c3307c331,0xc1f07c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0xa9e2fa4e2fb7922,0xa5e73b062fa4e2f,0x8660f8062fa4e2f,0x81e0f8060f81e07,0x93e0f8060f83e01,0x49c0761c336f26d,0x49c076ac0466c07,0x00c1f00c0749c07,0x00c1f04c0300c03,0x00c0300c0300c03,0x83900ee6bb00c03,0xc184e8438eb384e,0x2f83e0184e9384e,0x0580e078060183e,0x0f81e0180601806,0x018060180601826,0x018060983e01806,0xb8a560180601806,0xa701d2301d870cd,0x2301d2b01d23011,0x1f04c0300c0301d,0x0300c0300c0300c,0x0300c0300c0300c,0x46a5b70a0c0300c,0x1837a4695a40d5a,0x06018060f93e078,0x1d4f231e0966078,0x1d3301d1701dcf0,0x0c0301d23011070,0x7c0300c0314c030,0x0c0300c0300c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0x8060f93e0f80244,0xb060183e4180601,0x806418060182611,0x806018060580e07,0x83e078060182601,0x806098060180601,0x806098060180609,0x806118060983e2b,0x826098061d80609,0xaa6018260182601,0x0cdbb0cdeb0cdb8,0x0c10b0cd9c67daf,0x07c1f07c1f0cdbb,0x00c1f07c1f03c0f,0x00c0f00c0307c1f,0xdc4db00c0300c03,0xd7866dd866f5866,0x39866dd866ce346,0x0783e0f83e0f860,0x0f83e0f83e0381e,0x0783e1783e0f81e,0xb72bd3b33dd8d76,0x0f2bd332b1cb2bd,0x030cc1f0cc00441,0x6700c3327c0308c,0x0300c6701c1f00c,0x3307c0300c0300c,0x0300c0300c0300c,0x6e73ba954c0300c,0x2e7237673b9e73a,0x388c22e73b8e73a,0x1e4f8060193e0f9,0x064f8260193e198,0xbe4f8060193e4f8,0x7d3707dd4b46018,0x7d3307d1473dcf0,0x3c0f0707b0711f0,0x1c0707c0f03c0f0,0x3c0f07c1f03c070,0x0c0300c5f00c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0xb9e03a6e4fba936,0x24603a6603a2e03,0x806018060204e02,0x83e2f8060180601,0x806018260180601,0x52dbb6e37180601,0x671af45c3f48c3f,0x0cc3300c3f48c3f,0x00c9f00c0300c33,0x01c1f00c030020b,0x00c0300c0300c13,0x00c0300c3307c03,0x5ec0300c0300c03,0x2fa462fa962fa41,0x2fa50d9a2e2e37e,0x0f866183ce2fa46,0x003d61986611866,0x1980e0f83e1993e,0x71866318be0f8be,0x3f48c3f52dbb6e3,0x3f48c3f4acaf45c,0x0300c330cc3300c,0x0300c6700c9f00c,0x0300c1301c1f00c,0x3307c0300c0300c,0x0300c0300c0300c,0xde73b712cc0300c,0x2e7238673b9e73b,0x666825673b8e73a,0x0e1993e118660f8,0x3e4f8064f93e198,0x7db8a562f8664f9,0x7d1723dcf07d4b0,0x707f0712f07d330,0x7c0f03c0707c0f0,0x3c1f03c1f01c070,0x0c5f03c1f04c0f0,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 1 (readPacked [0xa4619a9619a4136,0xa4619a50dba2e19,0x81e0381e1810619,0x81e0381e0383e07,0x81e198260f91e19,0x183e0f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c6)) (appendSafe (chunkSafe Layer4.safe c12) (chunkSafe Layer4.safe c18))) (appendSafe (appendSafe (chunkSafe Layer4.safe c24) (chunkSafe Layer4.safe c30)) (appendSafe (chunkSafe Layer4.safe c36) (appendSafe (chunkSafe Layer4.safe c42) (chunkSafe Layer4.safe c48))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c54) (chunkSafe Layer4.safe c60)) (appendSafe (chunkSafe Layer4.safe c66) (chunkSafe Layer4.safe c72))) (appendSafe (appendSafe (chunkSafe Layer4.safe c78) (chunkSafe Layer4.safe c84)) (appendSafe (chunkSafe Layer4.safe c90) (appendSafe (chunkSafe Layer4.safe c96) (chunkSafe Layer4.safe c102)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c108) (chunkSafe Layer4.safe c114)) (appendSafe (chunkSafe Layer4.safe c120) (chunkSafe Layer4.safe c126))) (appendSafe (appendSafe (chunkSafe Layer4.safe c132) (chunkSafe Layer4.safe c138)) (appendSafe (chunkSafe Layer4.safe c144) (appendSafe (chunkSafe Layer4.safe c150) (chunkSafe Layer4.safe c156))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c162) (chunkSafe Layer4.safe c168)) (appendSafe (chunkSafe Layer4.safe c174) (appendSafe (chunkSafe Layer4.safe c180) (chunkSafe Layer4.safe c186)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c192) (chunkSafe Layer4.safe c198)) (appendSafe (chunkSafe Layer4.safe c204) (appendSafe (chunkSafe Layer4.safe c210) (chunkSafe Layer4.safe c216)))))))
end Layer3
end Step128906Sens.B9
namespace Step128906Sens.B9
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xb800201613b2320,0xb4629b1eafc4629,0x84e1f9ce2800629,0x84e038461390e07,0x896039961f80e07,0x8460380e1fa9e07,0x80e1f88e0380e09,0xa360380e1388807,0x84e038261390e03,0x80e0382e0783e07,0x8460380e1380e03,0x80e1f8380b80e09,0x8461180e0380e03,0x12d915e60380e03,0x20d9320ddf5101f,0x20d9320d9806e0b,0x01c231ac5f1acfb,0x04c0b1ac0703c27,0x32c0701c6b1ac07,0x01c6b01c0f09c07,0x01c1301c0701023,0x01c2703c3f03c27,0x12c0701c0701c07,0x01c071ac3f01c23,0x01c0701c0b1dc07,0x1f8bec8c0b01c07,0x180681d956d5950,0x2f95015956d6058,0x1f84e1f8461f8be,0x258d67d87e2f87e,0x1f83e1f8be358d6,0x2f83e1f84e0f826,0x1f9ee1f8be0f87e,0x0f85e1f84e0f826,0x1f83e1f83e1787e,0x0f83e178460f83e,0x1f87e0f87e2f88e,0x0f83e0e08e1f956,0x9320d914a60f8be,0xcb39da81305320d,0x5339d9812d8f39d,0x5f07c1730127201,0x1f12c0f02cc3300,0x7304cc303c1f03c,0xd303c0f30cc303c,0x0f07c0f07c4b03c,0x0f03c0c15c0f30c,0x1f03c1f14c0f08c,0x0f03c0f14c1f1ac,0x96c8af303c0f03c,0x06c9906d5c1f078,0x06c9906fa0b6c79,0x1e138d185891a79,0xd60381e1380e118,0x0e8b80e038d6358,0xc6038d60381e138,0x4e038260380e020,0x0e0384e0787e078,0x462380e0380e038,0x0e038d61e0ce038,0x0e0380e0580e238,0x4c485155180e038,0x1c776ac741cc536,0x1c776bc7776d937,0x2c0f1ac0f05c071,0x1c0f01c0f12c070,0x3c0f12c0702c070,0x1c0701c0701c1f0,0x1c071cc0703c271,0xdc0701c4b1c0770,0x1c0f05c0708c071,0x1c0709c0701c1f0,0xc0701c4b01c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0xb569e0fe12662d0,0xbe6280f6c9b2629,0x84e1f9ce29b2629,0x80e0784e0384607,0xa4e0784e039961f,0x87e2380e0380e1f,0x80e0384e2210603,0x81e1380e0980e7d,0x80e0380e0b81e0f,0x8261380e0384e03,0x80e0380e1f83e03,0x80e038460384e03,0x250031cd9145603,0x08c571c12b1d097,0x04c4f1514b1dc13,0x12c531cc1308c57,0x1c0a308d930413c,0x1dddb14d8f04c13,0x04c571cc7f04c57,0x04d8f04c5721dd7,0x04c2b25c470409b,0x04c3308c4708c57,0x06c1315c1304c13,0x0f8a629b246ac13,0x3442e0f8a628026,0x0f8a63425e35a7e,0x2829e0f8a607896,0x3581e0f8a607896,0x062860e0b60784e,0x0781e3414e0fb26,0x4a0f60784e25b1e,0x358ee078a60f8a6,0x078a63bbae078a6,0x0784e0613e07b1e,0x0f8a60784e0f8a6,0x0781e0785e0f87e,0xa381e0b81e2981e,0x2992ec981e13888,0x098d6398785583e,0x418185781e3981e,0xc781e298a05981e,0x2981e2381e2588e,0x100ac732c4d981e,0x771cc772ed1038d,0x7313c732cc7313c,0x472604f32c732cc,0x732ccc83dccb64c,0x470ac772ac7311c,0x732cc470ac7033c,0x471cd4b1c0db11c,0x631cc5711c6344c,0x7311c631cc4f11c,0x144cc4711ccb11c,0x56540863595655a,0x1635956545be359,0x56359563595655a,0x963595635896359,0x1e1f92e35956358,0xf661b261f92e61c,0xbe3587e35956601,0xa61f84e35a7e1f8,0x7e359561f84e341,0x7e2f8d6a18d6558,0xd62987e2f8d6558,0x7e2f8d62587e2f8,0xc61f87e3587e358,0x5689b261f8be238,0x661f8be5421e359,0xe61f88e35956399,0xbe35a26358e6358,0x561f88e1f88e1e1,0xfc4c09cb0a061f9,0xfc9814c9f2cc4f2,0x1c281c10313c282,0x90ec41c4c39c283,0x3c2b0ec5718cbf1,0x30ac2b1fc2b1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x8c65407e55a126c,0x8ae55896298ce25,0x8486192e41c1e13,0x84e280fe13c1e25,0x1e0858907584865,0x8a62f8a63384e18,0x84e2584e2584e1b,0x856541ae2f8c613,0x976242262597613,0x8ce121fe1222e25,0x2ad91636138ce13,0x44dab44d93440e3,0x44db025d8f64dcb,0x1ac6b1ac6b12c4b,0x11ca846c6b02c6b,0x301573005f0fc6b,0x0fcc047c3f08c6b,0x1ac3f1ac3f17c6b,0x1ac471d1230fc0b,0x0fc6b50c6b2ac3f,0x0fc231ac3f1acab,0x0fc6b0fc5f1ac13,0xcbb29a4c3f0fc6b,0xcbba62bb806c1ce,0x259562bb6e2bbae,0x2b84e2381625896,0x3b84e0581622260,0x118160588e05890,0x058160d826118a6,0xe96d60581605816,0xd765d9714dc32a0,0x5f0fc5f14db714d,0x0703c2701c230fc,0x6b0306301c130fc,0x8301c1301c070fc,0x070fc0703c27110,0x1f03c2701c1301c,0x0701c0701c1703c,0x3f11c1f17c0701c,0x044dc0711c0709c,0x0709c244ec0712c,0x0709c0708c0708c,0x56381dec9b229ec,0x3609b8e09b2609b,0x06038d609b36081,0x960389601806038,0x160188e01846038,0x060780601816018,0x0e3b80e01806018,0x160181601806058,0x1e0180605816018,0x160180605806018,0x160180601816018,0xac683c4c5806018,0x7c0f64c0f64c0f6,0x0c3f0fc0f66c0c2,0x3c2700c0708c070,0x0c0701c3f07c070,0x1c0703cfb00c070,0x1c0301c0701c070,0x0c3f01c0701c070,0x1c0701c2700c030,0x1c7b01c0301c031,0x301c0300c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0xb56641eec9c1a9e,0xb1e6416e65b2665,0x80e602ae65b5851,0x806018e60180e01,0x806018063988e61,0x806059803580611,0x8e60180e3580605,0x806018009980601,0x986018060580605,0x8060188e0180623,0x806058060580601,0x6acc03e4c580601,0x63cc02ecc364cc3,0x1ac68d4cc36b0a7,0x1ac6b1ac6b1ac6b,0x1bc6b01c131ac3f,0x49c3f01c071ac68,0x1ac3f01c071ac6b,0x1cc6b01c070fc3f,0x30c0300c031ac03,0x01cc309c3f00c47,0xc8a7b1ac0300cc7,0xe388ed58887f84e,0xd788ec788ec9b26,0x0180e0180e1f88e,0x018060181e03806,0x018460382613806,0x0188e018160188e,0x038260188e01816,0x11806018060388e,0x0181e0180601806,0x018060180609806,0x018060181601846,0xab2a10309d91546,0x9314d8f4ddcb14d,0x3f0fc5f14db314d,0x0f01c3f01c0f01c,0x2711c0701c3f1ac,0x0709c070fc0703c,0x470ac0702c0701c,0x0b0ac0702c3f09c,0x0734c0702c0709c,0x0705c0f07c0f01c,0x0b01c0701c0701c,0x26c8a7b01c2701c,0x26c9826d5a9083b,0x26d782047826c78,0x060180e0180ea18,0x06018060181e018,0x16018060180e038,0x060580605816018,0x062380605818438,0x060581615806058,0x06058060181e018,0x160180601806018,0x260181605856018,0x3d9303dab501092,0x3daf0309303d8f0,0x1c0301c0349cf70,0x4c0701c0701c030,0x1c070308b00c070,0x0c0701c2701c3f0,0x1c0709c0701c070,0x1c0300c0300cf70,0x9c0700c0b00c070,0x301c0301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xb565421e2fb22e4,0xb5855b1ec9b2655,0x8be1f8be5405655,0x87e2f87e1f87e1f,0x87e2f8d6340ce0f,0x83e1f83e1787e0f,0x9ee1f8be0f87e2f,0x83e1787e2f83e1f,0x87e0f87e0f85e1f,0x8161f8be2583e0f,0x8ee1f88e1f88e0f,0x8460f8460f81635,0x12d914f60f8160f,0x1cd931cdab1c113,0x1dd931cd982bd8f,0x00c0303c0301c6b,0x00c0303c4700c47,0x00c0303c0700c03,0x01c0300c004dc03,0x00c0308c0300c0f,0x11c8300c0300c03,0x02c0311c0311c0f,0x02c0302c0302c03,0x02c0302c0302c03,0x29b506e22e13b23,0x29b5e281666db26,0x0387e1e61e28006,0x6381e0387e0381e,0x1380e1380e0387e,0x9d80e1f9f60381e,0x038f60380e13890,0x0382e0783e0780e,0x0380e1380e0380e,0x2380e0581e13896,0x138161580e0587e,0x0580e3b80e0580e,0x4980e1384e3380e,0x076ddb76dcef653,0xb76dd0760d9f8cd,0x4b14ca312cab12d,0xcf2a15b14c272ac,0xcf2ac2714c2712c,0x272ac5f14c2733c,0x27091631215f12c,0xf6a3be697b229ec,0xee99b3699be699b,0x0e3580ecdb3699a,0x0e258d60381e6b8,0xd65587e4b81e298,0x1e0380e2580e138,0xae0380e038d6938,0x0e678d60399e079,0x0e0399e6780e678,0x4e0380e3587e078,0xf60380e03896038,0xbd478353d80e038,0x5d5385d537fd536,0x0daf6be1b7bd538,0x0cc344cc330d133,0x4cab30cc330d133,0x4cc309cc330cc34,0xacc312cc309cc31,0x6d2730d1349d271,0x9d2733d2749cc05,0x0d131acc31ad270,0xacab30c6b30c6b3,0x330cc730c271]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0xbf67db5e13b2276,0xaee29b5ecdb4e29,0x80e1f80e29b5e29,0x81e0387e0381e17,0x80e1380e0387e61,0x87e5583e2f81e29,0x80e2580e2580e13,0x87e0381e0380e25,0x80e0380e0384e03,0x80e0380e1f83e07,0x6453d80e1384e03,0x8cd337fd4b6bd2f,0x6bd3368d3368d33,0x03cd701d2701daf,0x49d2703c0749c07,0x49c0703c0701c07,0x01ccf33c0733c07,0x03ccf14c9f01c27,0x01c2749cab01ccf,0x03c0701ccf12c67,0x01c0701c0749c43,0x01c2701c7701c07,0xdd956d78bec8af3,0xd7b46c5b3719956,0x1f8be1f956d7956,0x1f8be1f87e2f87e,0x0f87e2f8d61f83e,0x1f8be0f87e0f87e,0x2f87e2187e2f83e,0x0f87e2f8a61f83e,0x0e2ce1f9561f87e,0x1387e2983e1383e,0x3b87e5587e2583e,0xed83e1383e138d6,0x837ed136bc4b644,0x8366da35dc8366c,0x5301c6b01c8366c,0x6b03c071ac0703c,0x0703c0701c071ac,0x0701c0457c071ac,0x0701c6b0fc0f01c,0x2701c0701c4b1dc,0xab0fcab03c5301c,0x7701c4b01c271ac,0x4ec8b6b01c2701c,0xb7198a6fdb5ed78,0xa6d18a6d78a6d19,0x0e0785e0387e038,0x0e1f98e0780e1f8,0xf60381e2980e038,0x0e13890b180e1f9,0xce0780e038f6038,0x0e0380e0387e0e2,0x3e0384e0384e138,0x560384e0784e299,0x4e258ce0384e1f9,0x26038ee038ee038,0xcdc35a16b4bd917,0xcda34cd8f4ce234,0x3c2749d202408f4,0x3c2701c2333c870,0x9c0732ccb49c070,0x1ccb33c0701d274,0x1c0733c0749c070,0x4ccf21c0732ccf0,0x3c0f49c0f09c070,0x1c0701c0701c073,0x9ca703c270132f0,0x1c0701c0701c074,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x2ee99b269847ad0,0xaee9dc469dae0b8,0x4366a4a6c7b1e9d,0x83e922fe0f89692,0x83e2581e059ae15,0x81e0f81e679a8c5,0xa4e9381e1399693,0x83e0b81e1181e07,0x9ae0fa4e0f81e67,0x81e0581e0781e07,0x2f60f818c383e25,0x81e0781e0781e92,0x83e0f4bd9177607,0x4cd8f4cd934cdbf,0x3335764d934cd9b,0x33c3303c2749313,0x49c0703c2701c23,0x32ccf01c0749d27,0x01ccf49c0733c07,0x01ccb01ccf01ccf,0x03d2703c2701c13,0x33c0701c0701ccf,0x03c2701c2301c07,0x01c0701c0749183,0xa8c0701c0701cb7,0x3a32629b2625b1a,0x41aeeb1af63bae6,0x0388e2585641b1e,0x25856078d607896,0x078a60789603816,0x2580e0580e0381e,0x0380e0383e0781e,0x0781e0b80e1180e,0x0380e1380e0381e,0x2581e1388e0380e,0x0380e0380e0380e,0x0f09d916860380e,0x8f57d9314dab2ae,0x3314d9314daf14d,0x3303c270fc5f09c,0x0703c2701c2309c,0x6b03c2701c470fc,0x0704c2701c070fc,0x0701c2701c3f01c,0x1f03c2701c1301c,0x0701c0701c1703c,0x070fc1f17c0701c,0x2301c2701c0701c,0x66c91ab01c0701c,0x3e99a60b783e99a,0xd90f83e99ad9338,0x1e97a614bade9fa,0x3e2981e2583e998,0x1e97a5941ade078,0xdf1183e99a76c98,0x1e0b81e0bade97a,0x770581e97a611f8,0xde9581e9983e99a,0x1e99a60cd81e99a,0x60cf81e99a67058,0x3e4181e9781e97a,0x3eb783e2981e138,0x2e0782e0781e998,0xfe0782607a66078,0xa6064660fabe064,0x460781eb634e0f8,0x4607a3e0782e07c,0xfd0a3560781e063,0xad3f14cef1acab4,0x4cef1ad3f4f2e31,0xad3f4fe2f1acab1,0xad3f1ac4b1acab1,0xfd3b1ad3f1ac4b1,0xb1b30fd3b5be0f0,0xac3f1ad3f5b1e75,0x11bb0fc2711ceb1,0xfc274fcef1ad3f5,0xfd3f1ad3f1ccff0,0xbd571ad3f1c1cb0,0xacab0fd3b1ad475,0xfd3b1ac530fd3b1,0xfc6b0fd3b1ac4b0,0x9c3f11c3f4fc6b0,0x1c3f39c6b2ac3f3,0xfc6b4fc3c7cc687,0x1c3c73c6b49c6b0,0xc3f0fc3f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x3aea3a0e399fa6c,0x8eea23a63ba06a2,0x8e67f8e67f8e67f,0x88e742e69f8e67f,0x8e67fa50f5a56c7,0x88e758ee9f8e623,0x8e62788e758e62b,0x9f63988e3988e75,0x40639b1e239363b,0x9963988e399fe22,0x4fd094562388e39,0x12ceb3be2f14cef,0x4be2b4fc4b14cef,0x12c246ad3b4ce0f,0x09cef4f1b709ceb,0x4b1fb12cef401db,0x14c6709cdf4b1df,0x09c4b09ce314d3b,0xbcc270ac273bc4b,0x091bf39c5383c24,0x7bc2482c487dc4b,0x839f940c2709c24,0xf19fe7fa0e8041e,0x7789e1435e742e8,0x27856478ae758b6,0xe1930c83fe27856,0x158562640e27850,0xbb511d74f3154a6,0x1b82e3f51e3b511,0x6b12c4b63d8f51e,0x4b1ac6b1ac6b3ec,0x245fc3f1ac471ac,0x130fc271ad2495d,0x3f1ac3f1ac3f492,0xe71ac0b0fce71ac,0x6b0fc6b0fc6b0fc,0x470fc271ac3c96c,0x3f1acc31ac3f1ac,0x90ed9deca70b0fc,0x0ec0336e7a0ebe3,0x364f8967dbaeeba,0x466b99e2388e259,0x462984e2399e224,0x961188e11916238,0x462384625849918,0x86118462244e238,0xcd73511df4bd916,0xcd774c19f4ce0b4,0xfc0f1acf82709b4,0xac0703c0732cccc,0x1c3f08c0732ccf1,0x2c0711c0702c6b1,0x1c6b49c0f32c073,0x3c3f03c0732c070,0x2c0708c0701ccf0,0x3c0725c0701c070,0x1c0b01c071ac3f0,0x1c0701c0701c470,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xbc69e3c697c5276,0xb4699c1699af699,0x99e0787ec7b1e99,0x84e6587e0381e03,0x84e0380e1fa4e07,0x8160384e1f88e03,0x99e0783e0780e03,0x80e1380e0380e03,0x87e0f81e0380e05,0x80e1380e0380e03,0x7950180e0380e05,0x65d6f88d6f8ed6c,0xd60a428d6f86d6c,0x49d24d0c6b49d24,0x49c3f49d2749c6b,0x49c0f33d2701c13,0x49c0332d2701c07,0x49d2749c0088d27,0x01d2709c0749ccf,0x01c0749d271ad27,0x30d271acc300d27,0x17c1a9ec0343c07,0x95c1695bd6943d1,0xc7b1e97bde95c16,0x03a492380e924ae,0x23a4e9380665806,0x9384e0180601996,0x0181601846939ae,0x658060199603a4e,0x018460180601806,0x658060398601816,0x398060180601806,0x3d8060180605806,0x475cc447bc27645,0x4b5dc47631a35ec,0x0709c070fc4b63c,0x0303c0700c0301c,0x0704c2700c0300c,0x0302c0311c0308c,0x0311c0302c0311c,0x0304c0300c0701c,0x0b00c2300c0300c,0x0301c4701c1300c,0x0300c0300c0300c,0xa677a798aa2b00c,0xa677896759df178,0x66c9a5f15a7e258,0x4e7789613a7917a,0x06eb84e77a7e7f8,0x5915a5ec789677a,0xa69d8a63384e6fa,0xde2584e2584e718,0x261266613856139,0x762584e9e46e29b,0x4e13b1e13c06244,0xfdc30f1f15e6138,0xf0ab0fda069e230,0x7c1f0735f0f02f0,0x3c1f07c1f073470,0x7c0308c1f071830,0xfc6f07c0308c1f0,0x0c1f03c0f07c0f0,0x7c0f07c3f17c0f0,0x7c0307c1c90c3f0,0x7c0f09c0f01c130,0x1c2701cc301c070,0x1c0700c0708c1f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0xc4607bc6923ea3a,0x0360615e07b4607,0x806026960398606,0x80e0180e0380603,0x8060380e0380113,0x80e018060380e03,0x80e098060380e03,0x87e6180e0799e01,0x84e0380e3b80e03,0x6458d80e0380e03,0x82d3363d547ed2f,0x63d3368d3363d33,0x03c0733c0f49d8f,0x03ccf01ccf49c07,0x33cd701c0749d27,0x09d2711c0733c0f,0x01c0733c0b0ac07,0x01c0733c0f49c0f,0x33c2b01c2701c07,0x49c6f03c0701c0b,0x01c7701c0701c07,0x98a7b01c0701c0b,0xbd8a6e19f0ff849,0x3d8a6c78a6d1c16,0x0384e0784e1f8a0,0xc380e1f80e0784e,0x0980e0387e61818,0x0382e0783e0780e,0x0784e2380e0380e,0x0380e0380e1f83e,0x1f88e0384e0380e,0x0384e038160384e,0x038160384e03816,0x87112008dd915e6,0x8f12d8b82d7b11d,0x070f25b1203312d,0x0308c0301c3c92c,0x0300c230017b07c,0x0300c1301c1f00c,0x1f00c0300c0304c,0x0300c2304c0712c,0x2300c0311c0300c,0x2301c4b07c2700c,0x0b00c7300c0b00c,0xdb00c0b00c2300c,0x26b999102476c89,0x2ec782ebb827058,0x092780e6182f058,0x060780e01806038,0x060380e01806018,0x060180601816018,0x06018060180e038,0x4e0180601816058,0x8e018e6079ae038,0x160181601816018,0x9d917c601816018,0x7e0b14dc07320b0,0x4d8f140b314da34,0x9c0709c0f09c3f1,0x3cb701c3f01c0f0,0x1c1301c070fd0f0,0x1c0705c0f07c0f0,0x3c2701c2701c070,0x1c0701c3f072430,0x3c2712c0701c070,0x1c270fc4701c270,0x1c7701c2702c2b0,0x2c2b01c2701c0b0,0x301c270]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0xb18e841e77c59a4,0xb1e83b4705af683,0x99e7d896299f6c7,0x99e139f1239a8c5,0x84e458a6738a613,0x4962984e2584e25,0x84e2449e2584e7c,0x2a25f09d915e613,0x14d8f64d9314dab,0x0fc5f14d9314daf,0x03c2701c230fc5f,0x0318f01c130fc07,0x09c4701c070fc6b,0x01c2701c3f01c0f,0x03c2701c1301c07,0x01c0701c1703c1f,0x03c2711c0701c07,0x01c0701c070fc1f,0x01c0701c0709c27,0x13a8f07a8f06b93,0x0a32f05a8f07a8f,0x359f67c1705ba8f,0x7d8d63584e35846,0x238d6358a6238d6,0x93996358d6359f6,0x938d67da4e9384e,0x1f82693a4e344c6,0x738d61f9ce3584e,0x35a4e3587e3587e,0x7d87e3584e1e66e,0x878d61f8d61f8d6,0x2ca04ed87e1f8d6,0x2f89d2f83d3364d,0x9371d338cd335ed,0x0f49c0f12c0732d,0x0f01c0f05c0702c,0x0703c2705c0701c,0x0702c0733c0701c,0x0701c1f01c0f05c,0x0b01c0701c0733c,0x0707c0f03c1701c,0x0701c0701c0701c,0x7f07a5f14a7b01c,0x6705a66c9a66d5a,0x7e73b26c9a66d7a,0x1e1380e1181e258,0x4e039966787e038,0x0e1f80e0380e1fa,0x0e6780e6780e678,0x1e0f81e1380e098,0x0e0380e0380e678,0x3e0784e03826038,0x0e0380e0380e1f8,0x1d914060380e038,0x1e2351d9351e0f5,0x4dc751e3388d7b5,0xac6b1ac6b12c4b6,0x9c6b11c6b02c6b1,0x2c3f09c6b49d274,0xac3f1a26b49d273,0xac0b0fc231ac3f1,0xfc6b49c6b0fce71,0xfc271ac3ca6c6b0,0xad0f1ac3f1ac470,0x30fc3f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x33699bbf09c22bc,0x636cbb2e99b3e98,0x84e03996358be34,0x88e344de3580e07,0x996038160399e35,0x99e3580e0799e03,0x84e038260399603,0x80e0399e0787e07,0x80e0380e0580e05,0x8d61f81e138098f,0x80e058093b80e03,0xd260380e0380e5b,0x37e2384e1365d94,0x65dd338e3338dcf,0x11c0b05ccf1226b,0x05c0b11c0b33ccf,0x02c0b02c7f04c23,0x02c4708c149cc0b,0x02c0b02c089ec0b,0xefa5707a5ec8b1b,0xcda58cfa56c9a56,0x0180e93b26e3a5e,0x03996678060180e,0x018160188e0188e,0x0399e0399601816,0x658066580601996,0x658060181e01806,0x018160181601806,0x0181e0380601996,0x058060580601806,0x01806018065b806,0x9303ddf30e0d0e6,0x9303d9b031a303d,0x6b01c0307c6b03d,0x030132700c0300c,0x071ac3f01c0f09c,0x0702c0701c2701c,0x0301c0701c0300c,0x0700c0301c0700c,0x0700c0701c0301c,0xd6ef8d706a7b01c,0xd6c98d6cc34f058,0x3e1f879b18d01b8,0x061187e1f83e0f8,0x7e0e656018061f8,0x3e0f81e019261f8,0x3e1e676018060f8,0xd62383e1f81e0f8,0x3e038461fa1e018,0x2e0380e1f8d67d8,0x0e1f80e2583e1f9,0x1e0d6360380e038,0x1e0f51e2351e0f5,0x4d9351e1788e0b5,0xac6b1ac5f1acfb6,0xac5f12c6b3ec6b1,0x9d271ac0b1ac0b1,0xa26f49c6b3ed274,0xac3f49c0b49ccf1,0xac3f39c6b0fce71,0xad271ac0b0fc0b1,0xfc6b3ec3f1ac3f1,0x3c6b02c3f25c6b0,0xc3f0fc6b4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0xbce39c1ec9b2276,0xb4e0baf60bb2609,0x806038d60bb8e0b,0x82e0250e0180603,0x8160188e0184603,0x8060380e0181601,0x80e018060580601,0x816018060580601,0x80e018060181601,0x816018060180603,0x6458d8060180605,0x88d3388e0f83d2f,0x71d338cd3364d33,0x01c0f01d2749d93,0x01ccf03c2705d27,0x09c0733c0733d27,0x02d2733c471fc07,0x01c0733c0b1fc07,0x01c0733c0f49c0f,0x02c0702c0701ccf,0x01d24a2c0f01c07,0x01c2701c072dc07,0xc8b1b01c0701c0b,0x05a6711acf07a5e,0xc9a6719a6711a67,0x0381e03a4e93b26,0x0381e6780e67a4e,0x6799e0399e03a4e,0x05a4e2380e6781e,0x0380e678161580e,0x0380e6781e9381e,0x67856038160380e,0x939260780e03816,0x038ee0380e0380e,0x914a60380e03816,0x7b14e2383e0f12d,0x9314dcb14e3388d,0x0703c070fc3f14d,0x070fc0703c070fc,0x0f07c0f01c049cc,0x1701c0701c0705c,0x070fc1ca3c0f09c,0x2701c0701c0701c,0x0b0fc2711c2b01c,0x0b01c2701c0b01c,0xf301c0b01c0b01c,0x8f1188f07b26c8a,0x96c989719c46bd8,0x06038794d8901d8,0x094580611806038,0x061180601846018,0x26018060980e018,0x394780601806018,0x060180611826038,0x061180601801498,0x060587e7d83e138,0x060580605806058,0x453d80605806058,0x2c5377cfb83c4b6,0x4c5364c5366e238,0x1c0f01c3f0fc536,0x1c3f01c0f01c3f0,0x3c1f03c07012770,0x9c0701c0701c170,0x1c3f07c0f09c070,0x5c0701c0701c070,0xfc4707c9703c270,0x1c7701c0b01c0b0,0x1c0b01c0b01c0b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0xc4707c1e8db22da,0xb260bc660bc1609,0x80603a1e0bc460b,0x80e0396e0180603,0x8113d8060199601,0x8060180e0180605,0x806018160180605,0x806018014980e03,0x806018060581601,0x8060581e6b80e13,0x816158060580623,0x816158060580605,0x83d2f645c980605,0x82d3364d3377d3f,0x17d9364d337cd33,0x09c0708c3f17c3f,0x03ccf32c3f01c0f,0x33cd701c070fd27,0x01ccf0fc0733c0f,0x01c0733ccf01ccf,0x03c1f03c2701c13,0x33c0701c0701ccf,0x03c2701c1301c07,0x01c0701c070fc1f,0xa4c0701c0701cb7,0xefc46d5b5677c59,0xd5b5679bf679b1e,0x725461799e179ce,0x3f9994f99e7382e,0x1382e179ae1782e,0x7254e1782e0b82e,0x0b82e0b82e12556,0xdf4fdab4bd91546,0xfb4cd734cddf4cd,0x1703c3f6adab4cd,0x5f07c5303c2f01c,0x070fd2703c070fc,0x0733c0f33cd4a7c,0x0732c0733ccf0fc,0x2701c1703c1f03c,0x0701ccf01c0701c,0x0705c3f07c0f01c,0x072dc0701c0709c,0x8f06a7b01c0701c,0x8f13a8f11a8ed5a,0x56d5a8effc76f5a,0xbe358d6358d67db,0xd6178d60b8d67d8,0xd67da4e925461f8,0x4e0ba4e67a4e938,0xd61f9ce3587e73a,0xd60b87e0b8d61f8,0xf61f8d61f8d6938,0x2e1f92e3587e359,0xb61f87e35a1e358,0x7de725dab09d913,0xbdfb0bd730bdab7,0x3c0703c1f0bdab0,0x3c2f01c1707c6b0,0x1c2707c5f03c2f0,0x1c0f05c0701c270,0x3c0702c0701c1f0,0x1c1701c0703c0f0,0x3c0701c0701c170,0x5c1701c0707c0f0,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0xc46b3b5697b229e,0xbfe99b8699b1e99,0x80e07a4ed5b5699,0x81e6780e93a4e07,0x82e0399e67a4e03,0x99e0799e1791603,0x81e03996938be03,0x80e0380e0381e93,0x80e0b99e1b80e0b,0x80e03a4e4981e03,0x80e0b80e3b80e03,0x6ac5f6457980e03,0x6edc361ddf88c5f,0x0bc5f6ac5f6ac5f,0x0bc3f07c0f07c1f,0x0bc0f072a703c1f,0x07c0f05c1f24c1f,0x03c1f03c1f03c17,0x07c2f0bc1f03c0f,0x03c0cabc1f17c1f,0x0bc0f05c0f0bc0f,0x05c3f12c1f25c1f,0x05c0f05c0f05c0f,0x7db5625b2276c0f,0x29bf6f1ae629bbe,0x0787e29bbe29b56,0x5580e1f87e0780e,0x0980e0387e03819,0x0380e0783e0780e,0x1f83e0780e0380e,0x0380e0380e13896,0x4b81e1780e0b80e,0x0b80e3b87e2f83e,0xa180e0b80e0b80e,0x1f88dab6ac27645,0x2f6ac2f7ec2f70d,0x0f01c0f07c2f70c,0x0f05c0705c1f43c,0x072dc0707ce701c,0x0703c0f03c0702c,0x0f01c0701c1701c,0x1701c0707c0cabc,0x0705c0701c0705c,0x0705c0f05c2f22c,0x0712c071dc1f17c,0x0705c170dc0705c,0x471bc6e77b29c2c,0x8679b6e79afeefc,0x666b82e178bee1b,0xbe0b85e459462e5,0x5e1782e3f99e678,0x2e0b82e1382e178,0x761256e2f85e178,0x350182e0b82e0a5,0x3d476ad4764d478,0xfd476b1a86bd478,0xac6b17c6b080c02,0xac6b1ac5311c6b1,0x9c3f1ac5f49ccb1,0xbd2749c68afd274,0x9c6b0fc6b09c3f0,0xad271ac3f1ac3f3,0xfc971ac5f0fc231,0x3c6b0fc6b0fc6b0,0xc3f0fc6b4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0xb56a3c1ea3b22a8,0xb30d9b1ea3b26a3,0x8d67d9f6c9b26a3,0x8d6358d62f8d611,0x8d6358d6238d67d,0x8d6938d62fa4e65,0x85e93a4e3458693,0x9ce3587e3584e1f,0x8d6938d61f8d61f,0x879638d62f87e11,0xa1e3587e3587e35,0x4f2e14a61f87e35,0x83e1f4fdab4fe0f,0x320c74fdf34f1b7,0x0fc3f0fc5f0fc20,0x07cd70fc5f49ccb,0x07c1308c3f07d27,0x0fcfb49c3f39c1f,0x0fc1f0fc2707cd7,0x07c3f07c3f07cd7,0x20c3f17c1f04c1f,0x0fcc30fc1f0fc1f,0x8aaf307c1f07c1f,0x07a7ed5a7f07a79,0x67a7ef9a78ddc1f,0x1f8460f826081a0,0x939961f87e1f8be,0x0f87e925961f8be,0x0f87e2383e0987e,0x6b87e7da4e1f9ce,0x6b87e0f87e1383e,0x0f83e1f83e1f83e,0x0e59e1f8be0f826,0x0f87e6187e0f87e,0xa8b758d83e0f83e,0x0f83cab6acab64c,0xa835cab6b1bc70e,0x3f17c3f08c5f0cc,0x3f17c6b11c3f0fc,0x330fc1f1ac1f14c,0x1f0fc5f07c1317c,0x3f3dc3f17c1f0fc,0x3f07c3f09c1f0bc,0x1f0fc1f0fc1f0bc,0x3f07c1f0bc2307c,0x1f072d30fcab0fc,0x56c8bbb07c5f07c,0x26c9956d5957079,0x56c9956d638ec7b,0x462f8660f85e179,0x8e1f87e1f8be1f8,0x7e345b61f8be358,0x3e098be1987e0f8,0xbe0f87e0f87e2f8,0x4e0f85e1f9ee1f8,0x7e0f85e1f83e1f8,0x3e1783e0f87e0f8,0x561f87e0f87e238,0xbe0f83e0e5ae1f9,0x4e132ae355e60f8,0xa0db2adb74f1cb8,0xfc230fc5f0fc232,0xa2c307c530fc5f0,0xfc6b0fc5f1a2e71,0x7c130fce707c130,0x7c2f0fd270fc5f0,0xfc2307c2f0fc270,0x7c3f07c3f07c2f0,0xbc3f17c1f0bc1f0,0xfc3f07c3f17c1f0,0x7c1f07c1f39c3f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x39ea7c1e1fb52bc,0x00e1e1be1fb5e1e,0x81e0f8060f8061e,0x8060f8260fa1e87,0x9ce0f87e738060f,0x81e0381e1f83e1f,0x8796b81e0f81e01,0x83e0f81e0e5ee0f,0x87e738060f8260f,0x87e2f8060f8260f,0x9860f87e2f83e0f,0xd260f83e2f83e35,0x84e133be3784d94,0x3a0e73bdb73b1db,0x08cc8afc5317c20,0x09c2f32ccb39c13,0x04c2304c2304c7f,0xbac2304c5f0bc13,0x04c1304c10bbc20,0x07a5ed5a7ec8a7b,0xf9a58efa5f07a5f,0x2987e001e077a5e,0x118060987e2f83e,0x0180601a4e0f806,0x01996019961f9f6,0x6580e0f80665996,0x018460182601806,0x0f8060199601806,0x11806098060187e,0x018065780601806,0xab51e0d63601806,0xeb51e0f51e0f51d,0x683e0f751dac791,0x6b3ec6b17c6b3ec,0x131acfb3ec6b1ac,0x24b2c3f1ac231ac,0xcb49d271a2e749d,0x6b0fce749c1349c,0x131ac3f1ac3f39c,0x3f1ad271ac130fc,0x6b0fc6b0fc68b6c,0x6b43c6b04c3f25c,0x564bb2276c3f0fc,0xde124bf07c1e13b,0x06121fe13b5e123,0x5e018063581e0f8,0x46018260f8be078,0x060184601846018,0x0601806098060f8,0x06018060580e078,0x060182601826018,0x06018060f81e018,0x060180609826018,0x3d2f6ad676453d8,0xbd2c5ad2c7ed2f8,0x9d270010841d2f6,0x0d2700c0300d274,0x4c0332ccb00ccb0,0xcc0304d2748c030,0x2c0749c0332c230,0x0c0300c0300c033,0x0c1332c3300c130,0x0c0300c033dcc30,0x0c1300c7300c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0xc1e2fb562fb22e4,0x21e2fb58f840707,0x83e1783e2e07e2e,0x81e0f81e1e58e07,0x9260f85e0783967,0x81e0b83e0782e0f,0x85e0781e0f81e0f,0x83e0f81e0f85e07,0x81e078197b83e2f,0x8260f85e2f81e17,0x88e0f92e0f84607,0x82607826078261f,0x3ed913b60782607,0x7d20712e0f12dab,0x1201f1211312dac,0x00c030fc3f0fc03,0x00c00bac0330c03,0x00c0304c0707c03,0x0fc1f00c0300c03,0x00c0308c4700c03,0x3ec1f0bc0300c03,0x1cc0308c0304c3f,0x04c0304c0304c03,0x13b5707b22dac03,0x13b5e124168dc1e,0x0f806120161222e,0x01826018068781e,0x01826105de0183e,0x0580e0780657806,0x018260180601806,0x018060e5a607806,0x018060982601806,0x0983e7380609806,0x398060984619806,0x198060980623806,0xa8b75dd80609826,0x9364cab6acab64c,0xab64cab6b21763d,0x5cbec3f08c3f0fc,0x130fc68d4c3f17c,0x1f0fc1f1a2ff07c,0xe71130707c130fc,0x3f3dc3f17c1f0fc,0x3f09c1f0bc3f07c,0x1f0fc1f0fc1f0bc,0x530fc5307c2f07c,0xab0fc3f07c3f17c,0x5f07c1f0730f0fc,0x7f07a7970af307c,0x7ec64cf1fa7f1da,0x7e1e25895a7ef9a,0x49ad87e2f87e118,0x3e926060f8261fa,0xa61f8a60f8261f8,0x4e1f9ce0f87e2f8,0x3e6b87e0f87e7da,0x3e1f83e6b87e118,0x7e0e6be0f83e1f8,0x7e0f87e2f83e098,0x3e0f83e0f87e618,0xfd4764d47835518,0x621f63d4764d476,0x8c6b1ad9364d476,0x4c6b3ec6b17c6b0,0xac6b1ac5f14c6b1,0x9ce70fc231ad271,0xfd2749c68c6d274,0x9c6b08c3f0bc6b0,0xad271ac3f1ac3f3,0x7c3f08c6b0f3631,0x3c6b0fc6b0fc6b1,0xc3f0fc6b4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x4de34566345c92c,0x2b692446344c634,0x87e0f87e3426634,0x83e018061f80601,0x8060f87e018060f,0x012b70f2e882661,0x0115f0122701277,0x00c030102301137,0x00c0307c1f00c03,0x7666b00c0300c03,0xb19693d8495d9c9,0x01848078489d848,0x078060183e6183e,0x01806018060580e,0x018060183e07906,0x0183e0180601806,0x294f60182601806,0x934b2834bdab4ee,0x3f4bda34bd8f4bd,0x0307d2707c00501,0x1307c5f00c1300c,0x0307c0300c2300c,0x0332c0332c0332c,0xcb01c0f00ccb32c,0x0304c0300c0300c,0x1f03c0300c0304c,0x0304c0300c0300c,0x0300c0300c0304c,0x2613b562fc1ad0c,0x5e13b2613b1eadb,0x7e0f80613b2613b,0x060f806018060f8,0x060980601806098,0x060983e098be438,0x060980609846438,0x060580e078068b8,0x260180601806018,0x3e0785e01826018,0x060980601806018,0x060182609806098,0xbdbf83e0d776018,0xbd934b23f4bd934,0x9c0364d934bd9b4,0x0ccb00c0349d274,0x2c0332c0332d270,0x1c0308c0332c033,0x1c0304d2732c5f2,0x0ccb32c0332c232,0x0c0300ccb01d270,0x0c1300c0332c030,0x0c034932b00c130,0x8c0300caf00c030,0xc0300c0304c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 4 (readPacked [0xc4613b86725e2d0,0x28e13b4613b193f,0x9860f80613b2612,0x83e4b806018060f,0x806018261064601,0x8060580e078064b,0x806018260180601,0x806018060183e07,0x806018060980609,0x8060983e2f80609,0x806238060980611,0x826018260182609,0x12ddf83e0d5e601,0x12df48ce0712d93,0x0fc0312d9312d93,0x0fc0300c030fc3f,0x07c0300c00c7c03,0x00c0300c0304c07,0x00c3f0733b00c03,0x00c0308c0308c03,0x0cc0308c0300c03,0x08c0304c3f08c5f,0x00c2300c2308c03,0x00c1300c1300c13,0x49839578397a5f3,0x23838b383921a19,0x4181e078380b838,0x0f81e0f9060783e,0x0f81e0181e0380e,0x0781e1787e0781e,0x2f8b38580607826,0xef6329788cef6ae,0xe70814c52cef68c,0xe704ccb04ce4d0c,0xc8cfccb08c8726c,0x1308c131fc2735c,0x133934704c1308c,0x1304c130834b08c,0x304c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (chunkSafe Layer3.safe c6)) (appendSafe (chunkSafe Layer3.safe c12) (appendSafe (chunkSafe Layer3.safe c18) (chunkSafe Layer3.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c30) (chunkSafe Layer3.safe c36)) (appendSafe (chunkSafe Layer3.safe c42) (appendSafe (chunkSafe Layer3.safe c48) (chunkSafe Layer3.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c60) (chunkSafe Layer3.safe c66)) (appendSafe (chunkSafe Layer3.safe c72) (appendSafe (chunkSafe Layer3.safe c78) (chunkSafe Layer3.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c90) (chunkSafe Layer3.safe c96)) (appendSafe (chunkSafe Layer3.safe c102) (appendSafe (chunkSafe Layer3.safe c108) (chunkSafe Layer3.safe c114))))))
end Layer2
end Step128906Sens.B9
namespace Step128906Sens.B9
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xa801205e9ba69b8,0xa880fa669ba9e51,0x88e4f88e4c06e51,0x84e4a0900790e4b,0x84e4b8480a0ae23,0x93e2e0802d8881d,0x84e2384e1b89e2d,0x0a0316861384e39,0x08d334dd3727d40,0x23ce3231a727d44,0x23c4312c5f10c5b,0x2304f1d01308c4f,0x1201b081c310c23,0x17c400fc2323c23,0x15c4b17c230b044,0x10c2310c230cc4b,0x23c971506308c23,0x1006710c9b08c27,0x080530806b10c9b,0x9a6cf08c5f08c5f,0xb39f6aba8ea39ce,0x4da8ea3a7e95a76,0x7b9a64f94e4d9ee,0x4d90e7a0ee4f90e,0x379867b9866b8be,0x4193e2e0e03f9a0,0x45930439362f9e8,0x689a905215aeef0,0x01003e89a7851ac,0xe603ae259868635,0xe87886259862197,0x68618e8212e8037,0x68799e119862184,0xe21986681761198,0xe119668017e801b,0x61196e25a16258b,0x613846618861188,0x86b8904f840e584,0x0778806d88611a1,0x371846118406784,0xcdb490a82c0d34d,0xd334ccdf4ad5b4b,0xccf35cd03ccd02d,0xc27330c8240c333,0xc7b13cbf14cc311,0x09838c4709c4709,0xc443ac4709ccc39,0xaa6afabad0c2709,0xa6e8da7051ab68d,0x8b68b9c68a35e9b,0x23e8ba063b8be37,0x88e3788e8b99e8a,0xa06822068038e37,0xa0095a0085a068b,0x8ee2f88617a0089,0x84e37886618ee87,0x39e37a063788e21,0x8868a2363b8be20,0x9e63788e2026e37,0x6218808b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0xac6afabe9ba69b8,0xa9e6faceb1a5e6d,0x95e2988e6820e9b,0x95e679587e24e67,0x89e5f8a61395887,0x25e2395e2384e3d,0x2762384e6626628,0x39d34dc61384890,0x52d2754d6350d43,0x31ce350d433ad57,0x50cb73814b18c53,0x1e14454ce32dcc4,0x17c3318cc718c33,0x3815718c3314cb7,0x0cc305315f1715b,0x55abeafa3ea0b43,0x5e05013a3ea2148,0x7191e5f91e7191e,0xc7a28b59066b91e,0x5991e4191e71a28,0x71a1659a18b98ae,0x87a46462fe8591e,0x2b98e478be2b98e,0x2b91e2b98e478b6,0xbd8ae459068591e,0x2b91e718a8cd918,0x2b900c191e6591e,0xe750d5f4d3718ae,0xe7510ac2cd5f57c,0x6735ce32f0300bc,0x872c16f2cc5b131,0x7b17cc4621972f1,0x4f2cc5b0bc5b0bc,0x5867c5b0b17722c,0x09a4c2f0b19068c,0x708421e602c0be3,0x381e076600de601,0x260f9562a3662b8,0xe611856559562b8,0x260983e0983e098,0x38db83e098ae158,0xf60982609820dd8,0x013f40147431894,0x0073400bf401134,0x6c4b0ec00110434,0x0c1f00c130ec570,0x0cab00c030ecff0,0xac032ac032ac3b0,0x0cab01c1b00cab2,0x0c0307c0304c030,0xec1b00c032ac030,0x0c1f00c1300c030,0x0c0300c9300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x23e8a2968a31a9e,0x0e8621968a1f68a,0x8ce658c8260968a,0x826338ce339962b,0x8ce659fe3383e33,0x9567f9fe323667f,0x8ce1d9767f8267f,0x82633876338765d,0x876339fe338261d,0x8ce1d8ce1d8ce65,0x8ce778ce0987641,0x53c80644ed8761d,0x33c203d11448c20,0x00c2014c201ec20,0x0ac0300c1b19c1b,0x07c0304c1b15c0f,0x00c0307c0307c03,0x00c0300c1300c1b,0x00c0300c0b01c0f,0x00c0304c0304c03,0x00c0300c1b03c03,0x00c0300c1304c03,0x95a00a9a40caa7b,0x3fa0047a006fa00,0x7f9fe000b82da00,0x019fe01806019fe,0x558065595601956,0x17806099fe2b806,0x5580e7f8065583e,0x018060180601806,0x018265585e01826,0x01806018067f8fe,0x01826018d601806,0x57151995e601806,0x80350e446133151,0x1b1500b15063150,0x0f06c2b0ec1b0ac,0x2b03c1b0ac0f06c,0x1b03c1706c7f06c,0x0f06c0f06c0f05c,0x1b03c1b0ac2303c,0x0f031d306c5706c,0x1f03c1303c2b03c,0x130ec3f06c8306c,0x1303c1303c1303c,0x80ad990ce9db03c,0x80421b0758809b8,0x760188003880338,0x7601806018761d8,0x36018060036e018,0x060180601826038,0x06018760d806018,0x06018060183e1f8,0x261d8ae0d906018,0x26018d60183e018,0xd60182601826018,0xc13b0815c601a16,0x806b0808b080ef3,0x6cef06c03080030,0x0c1b2ec0300c030,0x4c0300c13071bb0,0x0c0302c0703c032,0x4c0300c1300c030,0x0c0300c0306c0c7,0x4c0300c0304c130,0xbc0304c1b15c030,0xfc031ac0304c1f0,0x4c130bc0304c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer2.safe c0) (appendSafe (chunkSafe Layer2.safe c6) (chunkSafe Layer2.safe c12)))
end Layer1
end Step128906Sens.B9
namespace Step128906Sens.B9
open Step128906Sens Step128906Sens.SixInputPrefix Step128906Sens.SixInputCompact Step128906Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x0361203810049b8,0x00612010060200a,0x80e100661183002,0x8301582e1182e05,0x8060981e0e0581d,0x07e0382e0580605,0x08e040860580610,0x6018001a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 9 3) := Layer0.safe 0 _ (by decide +kernel)
end Step128906Sens.B9

namespace Step128906Sens
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SixInputPrefix MorningSuffix
def witness : Circuit := ⟨[⟨.not, [3]⟩,
  ⟨.or, [1, 6]⟩,
  ⟨.and, [2, 6]⟩,
  ⟨.or, [0, 8]⟩,
  ⟨.and, [3, 9]⟩,
  ⟨.or, [4, 7]⟩,
  ⟨.or, [5, 9]⟩,
  ⟨.not, [12]⟩,
  ⟨.and, [5, 4]⟩,
  ⟨.or, [14, 10]⟩,
  ⟨.and, [15, 2]⟩,
  ⟨.or, [16, 13]⟩,
  ⟨.and, [11, 17]⟩], 18⟩
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361517305112413189 : Nat).testBit (tableIndex x)) 13 := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, witness]
theorem lower (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361517305112413189 : Nat).testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have eq : ∀ r : Fin 64, (17361517305112413189 : Nat).testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (eq i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  have fit : (b ≤ 10 ∧ u ≤ 2) ∨ (b ≤ 9 ∧ u ≤ 3) := by omega
  rcases fit with fit | fit
  · exact B10.final ⟨b,u,fit.1,fit.2,run⟩
  · exact B9.final ⟨b,u,fit.1,fit.2,run⟩
end Step128906Sens

end PEqualNP.Outside.V_meta_128906__k13_aux

theorem PEqualNP.Outside.V_meta_128906__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361517305112413189 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361517305112413189 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_128906__k13_aux.Step128906Sens.upper, PEqualNP.Outside.V_meta_128906__k13_aux.Step128906Sens.lower⟩
