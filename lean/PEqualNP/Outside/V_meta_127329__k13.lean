import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127329__k13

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
def target : Nat := 2463655914125195776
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
    if code < 256 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-256]?.getD 0) && edges book next width ts tail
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
  | k+1, v => if v == 0 then [] else dictionary[v % 128-1]?.getD 0 :: extras dictionary k (v/128)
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
private theorem rootCert : Matrix.matrixClique roots roots 9 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.matrixClique (rootState 9 u).words roots (rootState 9 u).bin = true := rootCert
    exact Matrix.matrixClique_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 12) (xs := [44,45,63]) run (by decide)
    have two : successiveDrops target 12 [44,45,63] = 2 := by decide
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all
theorem exactLower
    (lastBudget : ¬ Possible full target (rootState 10 2))
    (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  apply lastBudget
  exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
end MorningSuffix
end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
def book : Codebook := ⟨[], #[0x13,0x23,0xb,0x43,0x7,0x3fb6c32,0x83,0x33,0x63,0x1b,0x1e30826,0x2b,0x53,0x103,0x17,0x27,0xc3,0x3ff7c52,0x93,0x37b6c32,0x3ff7cd2,0x1e73cd2,0x1650432,0x4b,0x3fbee3a,0x47,0x123,0x3b,0x115,0x2e30452,0x334d052,0x2c30452,0xa3,0x3ff6c32,0x8b,0x3c71e3a,0x3c71652,0x183,0x113,0x105,0x73,0x10d,0x3ba6832,0x3c71e32,0x9b,0x1630826,0x3fbec32,0x174c126,0x205,0x5b,0xb3,0x45,0x8d,0xe3,0x209,0x37,0x95,0x87,0x1e71826,0x37f7c52,0x3baea32,0x211,0x6b,0x1e38a26,0xd3,0x3ff7c72,0x203,0x35,0x37f7cd2,0x3b24832,0x3bf7c52,0x215,0x334d252,0x3cd1652,0x1f6da32,0x133,0x1f6f34e,0x2c30826,0x85,0x3ff7c32,0xa1,0x3fbee32,0x51,0x2e39652,0x229,0x174d252,0x174f3a6,0x3bb6c32,0x1f6fba6,0x3bf7cd2,0x149,0x3c5164e,0x3c71632,0x33a6832,0x7b,0x163,0x143,0x37d734e,0x1673cd2,0x189,0x25,0x225,0x10b,0x334d152,0x129,0x111,0x67,0x155,0x174c326,0x145,0x1e32cd2,0x55,0x27b6c32,0x3baea3a,0x11d,0xab,0x289,0x2e38652,0x1f6d24e,0x1e71832,0xad,0x185,0x3fb6cd2,0x334d652,0x334c126,0x375514e,0x1fb6c32,0x1f4f3a6,0x109,0x18d,0x305,0x285,0x195,0x20d,0x37d61a6,0x36d2432,0x1f36c32,0x231,0x1f3c74e,0xb5,0x57,0x3cd3052,0x3324832,0x61,0x2e30826,0x165,0x1e38652,0x334d156,0x5d,0x1e73c52,0x3c5114e,0x119,0xa9,0x131,0x175514e,0xc5,0xc1,0x2e31652,0x3fa6832,0x14d,0xcb,0x174d126,0xa7,0x1f6fbae,0x169,0x3ba6c32,0x1f6d74e,0x3cd2432,0x91,0x315514e,0xf3,0x1c3,0x1a3,0xd5,0x11b,0x3d,0x3c7163a,0x37bee3a,0x37545a6,0x1f6da4e,0x151,0x37f6c32,0x3eb6c32,0x2830452,0x375414e,0x3c7164e,0x153,0x159,0x1e39652,0x1e71652,0x9d,0xa5,0x75,0xf,0x3c5104e,0x1f5514e,0x191,0x1e30a26,0x37b6cd2,0x2a30452,0x37f7c32,0x1f2c34e,0x31,0x59,0xeb,0x13d,0xed,0x135,0xbd,0xdd,0x291,0x251,0xc7,0x1e38a32,0x223,0x1e38a2e,0x3fb6c3a,0x3baee3a,0x125,0x25b6c32,0x3cd174e,0x3f36c32,0xd9,0xb9,0x1f6514e,0x1e3864e,0x1a30826,0x1671826,0x71,0x165104e,0x334c052,0x1ff7cd2,0x69,0x1632cd2,0x3be734e,0x3ff574e,0x334c1a6,0x36d334e,0x174d152,0x1f6c14e,0x2e3014e,0x3324052,0x2c31652,0x1f2414e,0x1e5,0x19d,0xbb,0x193,0x199,0x2c9,0xdb,0xf5,0x14b,0x77,0x1e3ac32,0x1d1,0x139,0xf9,0x171,0x97,0x221,0x161,0xe5,0x3c5514e,0x275514e,0xcd,0x39,0x316514e,0x2e30652,0x107,0xf1,0x1e3824e,0x1e71852,0x1f3c756,0x3fbfb26,0x334d126,0x1e38632,0x165514e,0x1e3082e,0x36d2c32,0x334fba6,0x3757126,0x2c3004e,0xc9,0x2c3044e,0x2e3044e,0x3fa6c32,0x1f5414e,0xb1,0x3cd304e,0x2e3004e,0x3c5014e,0x3c5414e,0x75514e,0x3b2c34e,0x3c71852,0x232414e,0x1f2514e,0x49,0x334d232,0x1650026,0x1630026,0x3b4d052,0x1724832,0x89,0x3830452,0x25a6832,0x23a6832,0x3250432,0x3fe7852,0x17345a6,0x1e73852,0x2e30852,0x3c30852,0x2c30852,0x3871652,0x3871632,0x3b6da32,0x2e30052,0x37b6c52]⟩
def extraWords : Array Nat := #[0xcccc0000cccc0000,0x3333ffff3333ffff,0xffccff00ffccff00,0xf0f00000f0f00000,0xfffffffff0f0f0f0,0xff00ff0000000000,0xffccff0000000000,0x3300ff003300ff00,0x5555555555555555,0xf000f0f0f0f0f0,0xffff0000f0f00000,0xfcfcf0f0fcfcf0f0,0xf0f0f000f0f0f000,0xff00ffffffffff,0xf000f000f000f000,0xfafafafafafafafa,0xffccffccffccffcc,0xffffff00ffffff00,0xa0a0a0a0a0a0a0a0,0xfffcfff0f0f0f0f0,0x3300ffffffffff,0xaa88aa00aa88aa00,0xfcfc0000fcfc0000,0xaa00aa00aa00aa00,0xc0c0c0c0c0c0c0c0,0xff000000ff000000,0xffffffffcccc0000,0xfcfcfcfcf0f0f0f0,0x3000f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xccccccccc0c0c0c0,0xfcfc0000f0f00000,0xffaaffaaffaaffaa,0x5500550055005500,0xf0c0f000f0c0f000,0xffccff00cccc0000,0x5f5f5f5f5f5f5f5f,0x3333ffff00000000,0xcccc0000c0c00000,0xfcfcf0f0f0f0f0f0,0xf8f80000f8f80000,0xfffc0000f0f00000,0x8888888888888888,0x5050505050505050,0x2222aaaa2222aaaa,0x3333ffff3f3fffff,0x55ff55ff55ff55ff,0x7777777777777777,0x8888000088880000,0xcccc000000000000,0xf8f8f8f8f8f8f8f8,0xffcc0000ffcc0000,0xf3f3fffff3f3ffff,0xffffffff3333ffff,0x3300ff3333ffff,0x3333ff003333ff00,0xfcfcf000fcfcf000,0xffccff00f0c0f000,0xcccccccc00000000,0xffffffffcccccccc,0xdddd5555dddd5555,0xfcccf000fcccf000,0xf00000f0f00000,0xfffcff00f0f00000,0x33333333ffffffff,0xf0c0f0c0f0c0f0c0,0xffaa0000ffaa0000,0x3333ffffffffffff,0x7777ffff7777ffff,0xf8f8f0f0f8f8f0f0,0x2222aaaaaaaaaaaa,0xddcc5500ddcc5500,0xdddd555500000000,0xccfc00f0fcfcf0f0,0xf3f0ff00f3f0ff00,0x300000f0f00000,0xffffffffffff0000,0xffff0000cccc0000,0xffccffccf0c0f0c0,0xc000c0c0c0c0c0,0xa2a2aaaaa2a2aaaa,0xfffffffff3f3ffff,0xffffffff2222aaaa,0xc8c80000c8c80000,0xdcdc5050dcdc5050,0xfc00f0fcfcf0f0,0x2222aaaa2a2aaaaa,0x3737ffff3737ffff,0x3330fff03030f0f0]
def fu10d0 := pageBank extraWords 12 1 8 #[0xfe]
def fu10d1 := pageBank extraWords 11 20 15 #[0x23fc87f837f1afe3dfc43f827f0ffe77fc07d80ff19fe31fc4ff95ff09fd,0x9bfc17f9e7f12fe]
def fu10d2 := pageBank extraWords 10 79 21 #[0x404fca227f5a13faf09fd2427e9207d4903fac89fd604fc808bf4059fa002f50017e8407d4083fa00efd,0xc80fb4267f990dfcc04fe600fb2647f9a27fc981f64c0ff566bfab03ed599f6c40fb00c3f404bfa02ffd,0x6c0fb2207d8303ed081f6180fb3c07d8c03ec801f6100db1e07d92037c281fe180ff2007f8f03fdd81f6,0xbdf005ff8067fc00dee006ff0a13b9009dd084fe1827f010bf8f09dc01ffe0c0eb2406d8503ede01f6,0x3c17b8039dc911de001ef006ff8017fc04efe442ff000ff8069fc043fe182bf3417f8039fc00cfe]
def fu10d3 := pageBank extraWords 9 153 28 #[0x2081f500008dd00008fd00401d500401f500402d500402f501681f501682f5007057d00704fd00701f500701fd00c8efd0000aed0000afd,0x1d82f548101b514101f518101f540101f510101b53c101f501902f500c02f500982f500982fd4c101f501582f501882f501301f501302f5,0x1b02f500882f500182f501082f500302f500f02f500602f500802f501a82f500202b500782f500902bd00282fd00302fd00802fd00782fd,0x24201b560484f960481f101104fd01101f501101fd01119fd01604ed01601f501601fd02201f500182d500902b500282f501e02f500d82f5,0x1819f501291fd0129afd01281f501281fd01784fd01781f540484e940481f140481f900b89bd00b89fd02109fd24181d578481f530481f5,0x1e81f500581be182817e00f81f600027fe01381f6c8201b658181d200b01f260201b64c601e64c181d6c4201b602281f50181afd01801f5,0xb81b601f01f640181d601981f602301f600681a600681b614201a610181966c201b610181b684201b618201b68c181d63c181d63c201a6,0x4888196481819614181d61c181d61c181566c2817600581b644281f614181f601201f618181d6182817600e01f648601b630301f601401f6,0x20fe0003efe0199afe00029be00029fe182846e02184be01183de00783de00f91f600f867e00f9afe78281e600e01e630281e601401e6,0xb85ae00b85ee0101cee003835e0088bfe0004ffe00024fe01a05fe005867e]
def fu10d4 := pageBank extraWords 8 159 35 #[0x70c03ea00e0806d401c140be80005056d0000a09da000140794000280fa8000501ed0000a03fa000322bb4000fc576800280aed00a8303aaa8706055400001bfe8001b81f5,0x1311ba0131007540242014a8020282d500404052a008080ad40262016a8002381f10169003e202d0806d405a1015a800070b7d0070508da0003e39f401c0c0ea803828175,0xc04056a000a20bd402630172804c182d501884056a0260a05d404c100da80982827501304056a0007006d4000e015a8000405dd00908032a0080a0754010100ca8020201b5,0x78305aa00f080a940002c15e80182827d0001f05ea00b0406d460a080ba8034101a500682036a284040694608080da9e10101a50002705ea032080ad402c0c1688000b02f1,0x17056a0007c0bd40200c16a8001982f50004605ea035240ad4000341528000682b500284054a004060a540361015a80d8202b500203056a021080ad400c1015a808c182d5,0x38305aa0070609540361413a8002982750005205ea000160ad40221417a8014182f50002405ea006060b5400c1413a80d8302750001c05ea012180ad40181817a8001402f5,0xb89036a484060655812100d88088601f501104036a02c060754088100da800002efd0002e03ea01e0a0b94000701728030282e50002805ca012220a540240c14a8014182d5,0x1e84036a0009205d4001200fa8002a81f50002707ac0004e47d80009c1fb0002a29b65820303240160806c8046580e90058781d202284036a02506075405e100daa024181d1,0x39036c0004006d8000a40db00341818601c8d034c00d0606585080c0c336142012614203034c3050804987080c0cb0e101811601204036c30406065a3080c0c31e1018186,0x3d2007c4000d05df0001a1ff650383028c6060a059802e140d30080e01a601420034c00b0606580740c0eb0e14181565038302ac00b0606d8048140bb0c1418156]
def fu10d5 := pageBank extraWords 7 86 42 #[0xc14079400028181d50000a08069400128501e50003f14069402a501814500a8506055402a501815500a8406065550e1018115000370a05d4000dc201b50001d06071403a1c181450001d06075403a1c18155,0x4050806140002c402950004b100a5400034402850000d100a540101420285000470806c400002b81f10070c0a059401c14181550070508049401c101819500000ac07d40000058a6d0000a0607140002828165,0x38406085400090202b500304060a5406c182023501184060a1401e101828500b04060a4400058202b1000232c0b4400058782d1000007032d400001c35b50000b1006540012c401950000d1006140003440195,0xa070609540002c182b5000240a09d400c141825500000720ad400001002b500000520ad40003418285000391a0a94000d4682a50000d060a5400a101828500d8508089400a10182a50030508089400e1018295,0x503840604180012420135000480806d400002501f500000b0a6d400001703d5000005c47d400001703f500a070609140181828265000170a0a9400080e02a500028400a940002c182950003a060b5400e1418255,0xa8a070604180161c18116020070604580541c1811601d0406061870a1018106]
def fu10d6 := pageBank extraWords 6 21 43 #[0xe14203040a50384060814059281c1a28014101818500fc503030aa8a94060414015160c08a8080541811500a8a83022a54284060414a94080c082803a50181450074203030a7438406041404c3a0c0c2cc3a1c18105,0x2a281c18205002c383042a0200706085402a0e0c10a80741018285]
end CompactFront
end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d0
def R := chunk book fu10d0 fu10d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d1 i = some t → ¬Possible full target t) : SafeN fu10d0 i n := chunkSafe later ok
end Lu10d0
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d0
theorem c0 : R 0 1 0xfb02606abce602403822d52bc0602004b9a0280ce6b54af010fabe807806070080580405002e62288aa228fa0a8b20a8f23091800851ad = true := by decide +kernel
end Lu10d0
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d1
def R := chunk book fu10d1 fu10d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d2 i = some t → ¬Possible full target t) : SafeN fu10d1 i n := chunkSafe later ok
end Lu10d1
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d1
theorem c0 : R 0 4 0x83a0e83a0e86224842108420e98a109920e8da0e8383883a200da0e8426483a109920e8da18a020e8423483a368da4a8d23483a5884250933028826a86210992209aa288aa228fa0a8b20a8f23091abe03abe0829d8621893218892188d22090218902508627ca039c0ca18892180b8308624086240a02188da4c932340d234932409424c9624092a2498a6292a249028092a6a8a22a88a3e82a2c82a3c8c246d6214d60229fe108423484220882208422084220992109402c8424a842200aa10882108826a84236b0234882348826a8d22099234fc24a0a23492a3492a809287a8826ab52288aa228fa0a8b20a8f23091b56853560927f94250a5a50a0280afa6a9aa14942bc9ab549420a06a5005a50048149426a852509d26a82a5090b74a5abe072be03a96852be0329682810063588529607abe02bee82b56852809fa6a82b5697261 = true := by decide +kernel
theorem c4 : R 4 4 0x83a0e83a9683a18dd224842509421083a6483a0e92a0e8804083a109920e8da1083a1883a108d2109920e9621083a4a8d2109424c20a6426a3483a2086210992189f2288aa228fa0a8b20a8f23091abe00abe8529d8da3615a369f0620f85e94236b92361933e13a3694236132e4c885a19836162d614830140269f2288aa228ea0a8b20a8f00402014851ad8421011a10880488804084060882648409488210b2a1012b06c0a10842369f22084042b2a20c8aca17220c8aca2332225a20b2b06b5aca15306b5b062002e112200aa209f2209aa209f2288aa228fa0a8b20a8f2308c3f201812852d9862180ea208921892a20902508627c90218a3a1889218c1ad686240b5a188da408628eb024ac12409428eb924a0f24ad6b5a902249282889240a02249f2288aa228fa0a8b20a8f2308c2308c01085275 = true := by decide +kernel
theorem c8 : R 8 4 0x932209322493258e7ba0892508d22027234892348928ea3a8e1f39e1fa248da4a882ca1522492a249325893308c124c8d24c8d24c8d26a9326292b5ad6a4a92a348d2288aa228fa0a8b20a82a0aa4230918188529d84a1284a1284a62d73f484a3685a2e83a2483a5884a1284a1298a36af2128da441ca121105084a0e84a1296258af2128da16b320e9320e962128d2589aabc84a628924a8926298a3485a288aa228fa0a8b20a82a0ab3a3091a9607ad98ba2e1ba2e9122e1d2449f22e9f24a882248bb0a8ba2e8da62c1b3ec084e8ba249922ec286ac2b0ab9b0ab9306c10381c22492a2491072892d692b08892809126292a448a22a88a2282a2c82a8a88a228c24605a14a9e1685a1685a2e9122eb9a168da189021885a1685b0a1aa168bae685a361084c85a1885acc962e6862348628085a8ec124c85a1894234c221894216962c08ba288aa228fa0a97a0a8f20a82a3091b748527f = true := by decide +kernel
theorem c12 : R 12 4 0x24c8e24c962d6e8a249424c8923423a34892348928e22a248da8ea3898c128eb285c89234893041b24cc2234c226afda4c9623493234a026a8d24cc124c0d24c8d2348a22a88a3e82a0a82ad882a3c8c24607214a761284a129635ce8a128da1284a169120e8920e84a12222128da128487084aca1621283a12b330284a368d26a84a5885a1283a4c83a368d83c9324c84a3485a288aa228fa0a82a0a97a0a8f23091a968527f84b5c84a128da5885a4421a0ea5a2483a9684a1284a12962128d86e8484615a1283a1285a1283a4c83a1285ae6b3340c0b9c83a649330883a6484a580ea4c932128d2168a22888a3e82a2ca580082a3c8c246a5a14a9e1284a1284a12962128da162120e8e20e84a128da62c2a12b2ae484a0e84a1684a0ea3a0e84a16b9a12b920ec8a8ec220e992129628ea38328482c85a288aa228fa0a8b282a0a0a8f2309181a8526b = true := by decide +kernel
theorem c16 : R 16 4 0x84a5884a368bb4084a3684236c8ba084a3683a5084a3684a368da1284a1685a0e83a0e84a1284a2e84a108da1283a1285a1283a3883a1286220862128421688a228a22a88a2282a2c82a3c8c246942149fe1624a168da44962168da201a21094218a02168da1685a4421a168ba7cd02248421885a7c212168b8748584818a168621691244fe22423a24912188809c8622e8822e82a0a8a22a88a3e82a2c82a0a8c246a0214a760e2420e8da249620e94220d020e942109aa0e8da0e83a2483a1084210942508420e8e20e8820e8406083a1083a408921089210892208922089210842308c2288a2228fa0a8b20a8f2308c26a8526b84a368dabc84a3684a1284a1285a1683a0e83a128ba361d87884a36842369aabc84a3683a36942bc84a3684a3698a2e84a108d84a1921283a1285a1283a8e2620e84a18a3a1884a1085a288aa0a82a22a9a0ad0a0a8f23091a50852d9 = true := by decide +kernel
end Lu10d1
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
def R := chunk book fu10d2 fu10d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d3 i = some t → ¬Possible full target t) : SafeN fu10d2 i n := chunkSafe later ok
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
theorem c0 : R 0 4 0x8421011210880468803e8406288210882648420aaa210122e8c0a10883488426ebaa208422082b40102a888348aa05c882a8e981ab581c8420aba33eaa0540a842e9376ba20a88026882d48820a9f2209aa2082a9d842100e2108803a880308406088210880228420aaa2100f2e80d210882108820affa0a0caa888348aa05ad2068882a8e9816b58188420aba33eba0520a036e9376ba20a88024882d4880108820a9ae0e83a0ea5a0e863468921084292ff21083b10842a2d1a0e83a4a83a2007a0e8420e8420a83a0a8620e842348420e8426483a0a92a348d20e8d280d13fa83a0a882188820ad12109721082a5783a9683a0e83b0ea62188900c842be90210afa0e8420aac20e8380a838060220e8420e8420a83a9e8620e842348420e84222c30048d23483a340034400a0e82ac0862c082a18a8a1082a1099261 = true := by decide +kernel
theorem c4 : R 4 4 0x83a0e83a0e86224842108421483a368420e82a0e8387c83a201ea0e8421483a748420a83a18a020e84234843a883aec92a3484214933028424c82a10852209fa1082a2083aec8523983a0e83a0e86224842408420e98a109920e82a0e83878838741da0e8421483a1082a0e90a1883a108d210ea20e850728d23483a58842649320ab02148621082ac09720e82a148be0e83a0e83a18862109021083a109420e82a0e83a241c20e1b06e83a1083a1082a0e90a18932108d21083a109920e82a4092a40b9a0e962c08621082ac09720e82a588466e9b8569bad4192d49b82017ae49b866cf84c9bad49bc0495c0212ae40b858048150002c143761380eb5153 = true := by decide +kernel
theorem c8 : R 8 4 0x80200802008020086200862008620283202852008ba028920082a0080200bbb1486a249307e8020285210852009d20282a0090a0e90a0086200802188020e80a848087c80214808788020a80a1a80a14802448389080a24840708020a80a4086a3480a14902148024483a6280a0a8420a802428924286a148027e80a0a86a5cfee0e83a0e83a1886210842108520e8da109420e82a0e83a508907e83a108520e9d21082a0e90a1883a10c48848407a83a148407683a0a90080902148388e8406e8920a882148627c8420a880be9860681a0681a0c8320c862068420c842068420c852068420c8820682a0681a2086a4c81a0683b248321481a748320a81a42832068321081b128321081a348826a8322081a148307481a0a86a408188286a4086a4a86a148188c8306c86a0a83214882148327e8627e8320a8420a8325c8825c8321488214832208627c8320a8420a832208826b0b60280a0280a0280a1a83206842028620685202862069020282a0280a0280a1a9020281a4080a0e81a1480a7481a0a80a4280a0286a8481a1080a0e81a4a80a148187280a0a86ac2eaa0685202892069020282a1a85244852029fa0682a1a97240972068524085202892189f20682a1082a0297224973ab = true := by decide +kernel
theorem c12 : R 12 4 0x21284a1284a128535ca6a128da168ba0e8920e9621284a1284a148da1484a74910908488c23a1283a1284a58962bc84a1485acc83a4c83a5884a3496214852129fa0e962148924a83a589125883a349d60280a0283baca5a028420280a0686a0680a0685202892068d20282a02c4a0283a0280a10a120281b1280a06852029d20682a0290a8421a028d2068d2209aa028520e852068d2109920282a1082a0680a06dead881a3480a1481a3480a0aa1202a121480a4c81a34a120a81a1481a7e81a0a81a5ce8600802008020083a0083a008020280a028520084a0283a0082a00d0b788020081a0e80202852009d20282a0090a008020280a0283a008520283a0082a008620083a02842028d20285210852009d20e9d20282a1082a0090a0e90a0280a028520084a0283a0082a06852009fa0282a069738380a0280a0280a0eeb29680a1081a0c8820680a0685202892068d20282a0280a022221022a0283a1a8320620a0281a1480a7481a0a80a4280a0e80a34a120281a0281a3480a1481a3480a0a81a148821480a7e83a7e81a348425080a0a9020a86ac2eaa1a8521a92a1a92a1a82a06852069fa0682a06973b5 = true := by decide +kernel
theorem c16 : R 16 4 0x80a0280a0281a0681a0281a0281a0e80a0e80a028420c29a0281a0281a0281a02842068420281a0e80a3884316832328320c80a0c8620c35a068421e8a22a88a3a82a2c82a3c8802488214880a49ae10842348422088220842208422099210828a28424a8422028210882108820a8420ab0234882348826a8d2c09921082a4a27a3492a3492a8092a0a882209fad48820a9f220973ae8e6188624c8622486234882408624094358d52188289a862248609626218902189020a862429324c8d09c8d24c8d2648620a9024a9022498ace90264c9a4a8924a82a249724082a808e60e83a0e83a18892108421083a628426483a0a83a0e2520e8809283a108520e8420a83a428625e83a108d21083a1497a109925e92a348d20e96234a020e82a20852188820a8625c8420a85257 = true := by decide +kernel
theorem c20 : R 20 4 0x20081a0281a0681a0cb6a0c802008020c80a029ea0286a0c8820680a02832028320c882028220c8020c80a1881a0c8420c8020c80a1881a0c842288aa228fa0a8b20a8f2308c21a0aa1a8521a25a6b80a028020080a0280a02812028020081a0281a0281a028020683a0080a248220046a02822288aa228fa0a8b282a0a0a8f23091a0685206289c180a0280a0281a0681a0281a0281a0e80a0e80a028420c8920281a0281a1080a1283a0680a0680a1081a1080a0683a028e20c8ca0c8320283218830d881a068421e81a1081a10842368a22a88a3a82a2c82a3c8802688214880a0b3e08822088220882208822088220c81a0882208822088ca088220883232822088220882208882088321a822088120c84220812088ca1e8120c862108da288aa228fa0a8b20a8f23091a448524a27a6b = true := by decide +kernel
theorem c24 : R 24 4 0x20080200802008020280a028021280a0e802128020083a002b20080a0e8020283a0084a0e8da008620080a028420084a1280a0c80a0084a0283a0094a068420080a0e81a108a22a88a3a82a2c82a3c8802e8407a84092ac600a124c81a028321abca7a802069ea1a8020081a1a832208021a80a188021a8920c83202802008221a80a288aa228fa0a82a0ab620a8f23091a8485284271f3802008020480252802008020081200812008020286a028020080a0e8120084a048220080a288aa228fa0a8b282a0a0a8f23091a0285202269c180200802008020080a0680a0080a0e80216862f080200862008920080a0080a18802128020080a7a2a2028020283a0084a02830aa802128720c802028620c842288aa228ea0a8b20a8f0280b2408524026289 = true := by decide +kernel
theorem c28 : R 28 4 0x802008020e802008620080a0e83a028020e8020083a002ca0080a008020080a028420283a0084a0e8da028020c8320283a003820e40202802068020283a0085a169ba288aa228ea0a8b20a8f2200c2101aa108529d802009c2008020480200802008120080200832188020080a188120084a00812008120281208802048a22a88a3e82a0a82a5e82a3c8c2308c23080a1477e008020080284802048024480a0080200802048020480200802408321a8020283a04802f280a0080a0482200812288a2228fa0a8b2020120a8f2308c2308c2028520780200802048020480200802002b2008120e802048020086200802048120480212802048025280a0280a04802128020283a048025283200832288aa2288a0a8b20aa2a2288a3091a021f20225261 = true := by decide +kernel
theorem c32 : R 32 4 0x20280a022ea0481a168020081a0e8020680a0280a028420481204802008020080a2481a0c81a108020683a0080a388020683a008092481a02802008021a80a0480a048a22888a3e82a2c8180682a3c8c2308184481a14ac60280a4080a04802008020280a0280a4080a02812448120480a0284202802008020080a2080a0281a108120284a0281a108120284a008320083202822028120280a04872288aa228fa0a8b20a82a0ab3a308c20610a06232bb81a02812028020281a068125281a0281a108120480a0280202802028190e81a009820086a0081a0e80a028e20081a0e80a024720680a0681206812288aa228fa0a97a0a8f20a82a308c20c1020c852758120481216812048ba048020283a168020485a0481216812448120083a0484a1680204812048020e8121280202842008120083a0439a164120c832008120083a0683a108da0083a0485a06812288aa228fa0a8b20a8f21807a200fa18852ed = true := by decide +kernel
theorem c36 : R 36 4 0xc68ba448b8d09122e2c8cc8922e948c094a5294b7cbc8ca338ac32224bca628924498a24bc8de8924429a448a22a82a2c82a8a88a3a0d04c1fa1474e0481204812048120485a0484a0080a00812048121681216948c08120485a0484a168da008120484a168020230a008620480260802048020e808dc8020e8121281a048a22a88a3a82a5e82a3c82a0a0c84a86214a76028420280a0281a0681a1680a0e81a0281a02832109127c80a068420284a1681a1080a0680a0683a028e2103fa0683a028420680a0c862028e20c8320c80a068420685a0681af4b720a82a0ad0a0a8f2308c22012220852bb81a062f20280a0281a0c2e20280a0e81a0c2da0280a0e832022ea068320480a0080a068420681a068122e8120480a003c200832068420081a0641a0081a0684206812068120a82a288aa228fa0a8b20a82a308c20c11a0c852c5 = true := by decide +kernel
theorem c40 : R 40 4 0x812128120484a12812043a20083a008020e8120481212812128121284a36810c6812008120481200800ea80204812168122e94af08020e800ec8020e81212800e28020480a048a22888a3a82a2c8380882a3c0e05683a14aee00802008020084a86d7a0083a028190680a0080a00802008e2008e23837a0084a0c9120680a0080212802389820080a008e202802028420084a0c8420c8320c80a028a22a88a3a82a2c82a0a82a90aa05420a14a7606818e281a0c84b7ed7a0683a0c819028320683206982063920c8e2f237a0684a0cb6af298a06832069821281a389820683260b6a0c9820c8420c84a0c84238830aa8320c832288aa228ea0a8b20a82a0aa42e814880852bb81204812048121284a628121281204802008021281204812128121284a62812128121291262812008120484a128da0484a0481200800da802128120284a108da0484a008320084a1c80a04872288aa228ea0a8b20a82a0ab38361420e23aed = true := by decide +kernel
theorem c44 : R 44 4 0x8020e80212802128020e81a2e8020e80a10802128020e8020080202808f480a0e83a02842008020083a063320080a0080a0080a0083a028020681a068020280a288a2288a2228ea0a8b20a8f21018210852898020080212b7b288020e80200808f080a0080a00802388021284a008020e8e0fe98252802028026094a008e2028e210c5a0084a0280202862008e202802609827a8020280a288aa228ea0a82a0ab620a8f2a817312852b18020080212b7b288020e800ea8020e808ee80a0080a0080238802128e236802388020e8e0fc980ca802028026094a008e2028e2102ba0084a0230a008e2028621080a1080238982609ea0080a028a22a88a3a82a0a82a0a82a3caa05ac4a14bde048120484a12ca20484a048120481200802008120484a0484a0481212810c8812008120494a0484a028420484a0481200802388021284a009820081202812288aa228fa0a82a0a97a0a8f2a81620e8527f = true := by decide +kernel
theorem c48 : R 48 4 0x20e838f83da0e840fa8420e8420e8e20e3f2da33a0e8420e31238840b08e2dab68a836a1084288b12768ea26b822689b481a084969a384a3684a1284a1685a0e83a0e84a2e8d8d23521283a3684a1684a0e8e0fc83a12860e48621284216bd2dc82a0a82b4282a3c0f066942146de0485a163ca0484a0484a0484a062d20283a008620484a04812043a204812168ba00808f48020485a0481216812168b8d08120081204812cc800ee3ea0081200819028020481a0482a0a8a22a88a3a82a2c82a0a0e86486214b160083a0084a0084a0083a068ba0083a028420084a00802008020280a0283a0080a008020083a068ba0080a0080a0080a0083a028020681a068020280bb0ec2288a2228ea0a8b20a8f21018a108526b = true := by decide +kernel
theorem c52 : R 52 4 0x2048120481204452048120491200802048120481204810c682204812048121281204812408120485a04812528021a802048120080200812288a22288a0a8b20002a0aa2a2288a3091a008525781204812048120481216812168020c8020481204812528120494a0484a6094a04802048120484a0485a0484a1a86a008120086a24802048021886a24802188121286a048a22a88a3e82a5e82a3c82a0a8c24621a14a9e04812048120481204812128020280204812048120484a1681a16948c081200862048120484a168020280218812048122e85a368021a80204802028020484a06812288aa2288a0a97a228f20aa2a3091a188529381a068690a81a0c92a06832068420c83a0685a0c81a204220683206830b881a0c2da0684a0c81a1a81a0c8690c8320e86a128321a8320c882448321883244882628320c832208320c8920c85a288aa228fa0a8b20a8f2308c2308c24a852ed = true := by decide +kernel
theorem c56 : R 56 4 0x204812048120484a0485a0485a0485a0081a0081204812048ba0484a048ba0484a0c8ba4434a0480204812168121281216812128021a802048021883224802188121280218832248021881212832048a22a88aa682a5e82a0a82a0a8c24689214c060481212812128120680a008121281204811148120485a04802028020485a048120685a2e342048020e81204812cc8020c8020480206842008120681254952288aa2288a548b25488ae2b8a188526b81204812048121281212812048020080212812048120484a0484a0284a4498a048020e8120484a128da048120480200802128120284a048020c8021c81202812288aa2288b4a8b34ad2b4ab3bb2eca0e24289812049a2048120481204811128120481204810c8822048125281204812448120484a0c812048120481212812048120080200812288aa2288a0a82a0a97a0aa2a2288a3091a0085239 = true := by decide +kernel
theorem c60 : R 60 4 0x20e83a1884210841308420e8420e8e238b6a0e8420e8420e88240ed0de83a2083a20e020e88220842108a22a82a2c88a3e82a908c24622a147060083a00842008020084a0083a028192e80a0080a0080238802388322081a1080a38ed0de8020e80a208020e80212802389820080a0080a008322e8322080a38842368022480a1080212832108020c8320280a288aa2288a0a8b22288a0aa4230918888531f81a0686a068321292a5881a0e832068420c81a0c8191a81a0c45a404620684a0c88206830d881a0c81a1a84a068921a81a0c86a0c8821a8322084236832248321083212832108820c832208320c832288aa228fa0a8b20a82a0abda3091a4a8530184a1284a1285a1683a0e83a1284a128ba12842369f0d484a0e84a1684a0e8920e84a188921884a1085a288aa22a9a0a97a0a8f23091a50851c1 = true := by decide +kernel
theorem c64 : R 64 4 0x8112081204812128690a8320093204812048120481114810ba3a20480204812049120086a0081204912049120086a00812448021a92a008121a8120a82a228fa0abe24c0320a82a3091a4ca6a6181204812048120484a04812124220080204812048120481204812048120481204812048ba00832008128482a0a8a22a88a3e82a2ca0a8282a0a8c246802147ce0481204b320481212b32588121681216b32048ba0081a0081244812048111e812128122081212830e6812008120484a0484a0485a0484a0086a008120c8820c892008920484a0c8920c892008920485a0c812288aa228fa0a8b20a82a0a82a3091a4c8531f81a0686a068321292a5881a0e832068420c81a0c81a6081a0c8e240c5a0684a0c8822481a0cb6a068320686a1281a2486a068321a8321a8322084236832248321083212832108820c832208320c832288aa228fa0a8b20a82a0aa423091a4a85301 = true := by decide +kernel
theorem c68 : R 68 4 0x128802048692680a0083a008020c8690c8021a8020486a4480a1a8321a8312281202830f08120c80a1883206842048320681a0c82a0a8a22a88a3e82a0a82ad882a0a8c24686a148e2008020084a4c9620083a008920083a028320280202802008e20084a008920083a60802028e20080a0086a528022480a24842368022480a2484250802128090e8022480a188420089202842008921a8021a8020280a288aa228fa0a82a0a82a0a8f23091a348533380200802128020e802008092280a0080a008020083a0e982f2802028e200862028020084a008e2249426094a00902028e2108da00892028420084a02802028620080a00982009ea0080a028a22a88a3ea0a8282a2c82a3c8c246c4a14b8e048120484a0484a048120481200802008120481212811128120284a0484a00813828121281212812448121280a10812128020e81212812048020080212812008020081202812288aa228fa82a0a0a8b20a8f23091a0e852bb = true := by decide +kernel
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
theorem c72 : R 72 4 0x83a0e8912a83a108421083a1083a3883ada83a10c5a0e8420e44224842508921094224882248822084210a22c49da3e89bb689a26d8b609aa5a72e0083a0084a0084a0083a068ba0083a0283a108da0083a028420084a0083a008020080a028420283a0e80202842008020081a0080a0e8020280202802028020280206802068020280a288a2288a2228fa0a8b20a8f2308c210852cf8120485a0484a0485a04482048122e8120080a00812168120485a048121281a162f0f2812008620481212812128122e81216818b680a0e8021881212812048012880204802068020481a048a22a88a2288a2282a2c82a0a8c24686214b8e008020e802128020e8020080a0280a0e80202802008020e81a208020283a0083a028020084a0083a068ba0083a0283a108da0083a028420084a02802028020280206802068020280a288a2228fa288a20a8b20a8f2308c210852cf = true := by decide +kernel
theorem c76 : R 76 3 0x80a028320281a2e8926280a068424480a0680a0280a0c92a0281a2e8820281a0281a028428480a064ba184c2028190680a0680a0c80a1881a0c81a0c81a0681a069e278aca2aa323e9e22c9e278b8a4688214a4e1284a129621285ae68ba0e83a0e84a6284a124b2128410484a0e84a1684a0e8920e84a208922484a1085ab28aa8c8fa788b2789e2e291a64851cb8020e8020080200a1a0080a0280a0080a008020e892508020683a0080a0e8420080a0e8020083a18802068020283a103fa0080a009820080a3880206802068020280a888aa26b8276a9a2689a2689b62d821096a9d = true := by decide +kernel
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
def R := chunk book fu10d3 fu10d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d4 i = some t → ¬Possible full target t) : SafeN fu10d3 i n := chunkSafe later ok
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
theorem c0 : R 0 4 0x81b0ea601a8020c8620280a0c842028320aac20680200c920a8320aa7a0280a0280a0690222c320280a028680e8201082a068020a81a0aa8a00a8a068020a81a0a81a0085a0a81a3980b0ea6202a1202802028920682ab080a028020aa7a0280222c32c2aaa028180c82a0482aa280a0082a0282aa280aa282a0263e1d01a1c8721c87b448ca1ed121c85a180621c870100521c87a1c02a1c87a7287a1c85a1c9ca1c022729021ec61678024c80200802008720086224062028d20c80a348020282a0082a2480200800168021c03812802028020282a00a7a00872008720286a028020288a0082a020321a9ca02902008721a8020282a1aa8a0282a0283a2498ab1 = true := by decide +kernel
theorem c4 : R 4 4 0x80a0280a0281a0681a02ee20680a0685a0283a102e20280a108302a80a068420281a5688206842028720680a0680a068ba0281a1680a3883202ada0c8ca0c81a16832b481a1ee123980028802008029886824832028d20080a24ac2008020009a00068208020280202802008022480a1a80a0080b2ad920286a4a80a0080a24900188021a8021a8020280a2486e00c3a988020009a00802008920280a0aac2eec52008001c8120aa7a00802008020e88b0c802008081682a0280a028020a80a0aa7a00a7a0aa8a0a801df8020e802008030ea62008002080a1080a028420080a0aac2008020e8001c802028020282a1082a00a7a00802028082280a0080a22c320207a028020204a1e0520082a068020682a0085a0282a0283a75 = true := by decide +kernel
theorem c8 : R 8 4 0x802008020e8021e8020080a0280a0080a0e8020a8020e8021e8384680040802028020282a0082a0e82a008620094a028ca02922d0922028ca0083a6c9b2028020283a0082a068020282a4880a0e80a0a9fe1e87a320e23287a3287a1887a380da1e8ca1e8cb17032188783a0ca16b4238862388ba328ba2e4d6048120485a0487a04812048120080a0085a048720485a0487a160ea040d2048120481a1702a0085a04872169ba048ba048e2048ca0485a02e1a1e812050227a802168125281a04802168121e9860280a0280a0681a0680a0680a0e81a0e80a0a843ba80a028420c0b20281a1080a0682a0282a0680a0680a1081a0281a0e80a0a832328320c8082e81a0e8320a81a1081a1e81a0a87a43 = true := by decide +kernel
theorem c12 : R 12 4 0x2008020083a00803468020280a92d1a028031080aa2d1a008020e80224802028020282a1082a0082a008020280a1080a0080a0e8020a8320c80a0080a1887a6e8020a81a0081a0a87a0082a029720282a7f87a1e8c8488ca1e8ca1e8421e94a1e8caf087a3287a1087aa694a520fa0e842528ca328bad09222e84149802008020e8021e8020080a0280a0080a0e8020a8020e8021ea9aa68020081a0e802028020282a0082aa6802188025280a3280a48b424880a328020e9b20280a0080a0e8020a81a0080a0a80a0a9220283a0282a9d87a1e8c8448ca1e8ca1e8421e9484287a3287a108784694a520f20e842528ca32b42269222e84135 = true := by decide +kernel
theorem c16 : R 16 4 0x80a0280a0281a0681a0281a1e80a0e81a0280a028420c9ca0281a0281a1080a1c87a0695a2e81a0281a1080a0687a028e2068ca028320283232830988322e832068420682a0685a0682a1e95e0280a0280a0681a0680a0687a0283a0680a0280a108305680a0680a0695a2081a0281a1080a0687a028e210c5a068ca028320283232830968322e832068420682a0682a1e8960083a0080200802001520284202a4a02842008020083a0014a0080a0080a0a8020a8020080a02842028020283a0082a0c832028020283a0082a068020282a9280a0e80a0a8960485a048120481204142048ba0480afa84204812168104e812048120695a18802168121c81204812048023280a0085a04872048120c8320085a0494a068120085a0487a1b = true := by decide +kernel
theorem c20 : R 20 4 0x8220882208822088220903a0887a088720480a088221e8205e8220887a088221e8221c87a6e81a568ba088ca0882366872048ca0282208cb20887a0894a0483206823848121681a1090e088220882208822088220887a0887a32bc20481a08822328227282208822088ca088720c95a4482208822088221e8221c8103281a08cb3828122e8320c8220485a0cad21b8220681a06832b480a0a8320883208baa0c80a0a812089820680a028203e82a0883202812028321082a0c8220c8223281a0c8420a8120c82a0281a0e82a0c829fd8220681a06832b480a0a8321a8320282a1a82a089820c1620680a028203c82a088320c16a02812028321082a0c8220c8223281a0c8420c82a0281a0e82a0c829fd = true := by decide +kernel
theorem c24 : R 24 4 0x405014810141100405004150140501481014050d4810540d054050142101411004044d40500411074150140d08411014390140d5a415014150441901409004150140504439014041741526ea8321a8306c86a0c868648308a86a0c868528320a9b0688326c9b2d086ac69b086b188c86a6c9e8408e0428320a86a7286ac69031886a1a9021a89220ef21a82a1a9ca1ab1ad027a1a86a1a82b6882a1a82a1a15a1a9ca1a0b21a82ae081a02822028020a81a069b06881a0281a1082a0c82b4c80a0880a061fa068020c8620a8226c8020a8220687a028089c81a028020683a0a80a0a81a0881a0a7ce088220887a0882232822088221e8122e80afa8220887a08192088220881a568ba088220887a088721e9ba08822048ca028221e820a0878c6822088320c8221e8221e87a6e80afa83a0682257 = true := by decide +kernel
theorem c28 : R 28 4 0x822088221e822088ca088220887a048ba02bea088221e822728220887a08874108220881a568ba088220887a0887208822048ca028221e820a6878ca822088320c8221e8221e8121680afa83a068227580a1080a0280a0681a0687a0283a0680a0683a0282a0c8406e1c20281a1080a06842201320680a0687a028e21030a0680a0683a3211a0282a0c8ca0c2920c80a0c8620c82a068420687a068420682a7581a061d20280a0281a0c19a0280a0e8320281a068420a81a0a1cb1a8320880a062ea068020c1520a81a068306c82a0c82a02820b0818c0802081120a82206818c88020683a0a81a0881a0a95e02d3a981ca0881a1e802068020a80a0a80a0280a028406a82a0682a08802022b20081a0e82a06832068420881a1e802022ba0680a0081a0e82a0282a0828a0082a028220282a2f = true := by decide +kernel
theorem c32 : R 32 4 0x2068187a80a0280a068307680a0283a0c80a0681a1082a0682878c6a0c8220281a008322482a0681a088ca06822ea82a0480a082ca008204882a0881a063320081a0e82a068220a8120682a5780b4ea60788220687a0081a0082a0282a0280a0280a1082202822ea82a04822008020683a0a81a0c81a108220687a0080b2e81a028020683a0a80a0a822008020a80a0882a0480a0a90e0280a4080a08802028020a80a0280a4080a028227280a08baa0a8120280a1080a08802028020883a0a80a068420880a1c80a06ad20a80a0a8220c80a048020a80a0882a0480a028820a9360680a0880a0082a0681a0894a0680a0684206822ea82a04d32028220281a008321882a089b20082a0881a1e80a02cba0680a0081a0e82a0282a068220a8120682a07 = true := by decide +kernel
theorem c36 : R 36 4 0x81a06d42068321c818b68320683206832069b2062520cad2c704a0cb1a068320683256e226c872d0df20683a6c81a0c9b27a8e2068305c8321c8320c833c0da20c83211828ca728c88e9ca329ca32138889487c94a5294b7c178840d036ad2729cb18913bcb1a729ca44efac60aa7256e0882208822088220887a08872088220480a088221e8221e9487c8220887a088721e9ba088220695b2e8234c87a088ca088122e80a08822049b20887a088720485a02862068222f80a1080a0280a0681a0687a0283a0680a0680a0c84272b520281a1080a1cbaa068420281a108820680a0687a028e2103120680a06a9a32a9a028323280a38832028320c81a1081a1e81aa685a0681a75 = true := by decide +kernel
theorem c40 : R 40 4 0x2088720882416a6208820aa8221e82204800a88220887208872088721c9ba0820a088220880a5685a08822088220485a008221e8223294af08221e8221c812168020e822088135080a0893600802008020087414d7a0083a02818cc80a0080a00802008e200cbb2e27a008720c9ca0680a0080a5685a00872008e26c80202802028e20080a108021c80a108ba0c8320c8420c80a0293606818a281a0c87330d7a0683a0c818c883206832069b2062920ccbac627a068720cad2c6c62068320683256e226c872068e26c81a0c9b27a8e206832108321c832108ba0c16a0c83210832b48320c9d60882208822088721cc62088720882208cb2088120082208872088721cc62088720887272c62088220880a5685a088721c9ba088720882208cb208812168020287368bc20887208cb3828120c80ab68227f = true := by decide +kernel
theorem c44 : R 44 4 0x8020e83a6e8020e8726e8020e81a32808b680a108021c80200800a8802028420280a0083a02bea108020083a062220080a0080a0a84202802028020287a0081a0081a0680a028be0080200872deca20083a00802022ca0280202802008e200874188020083a383126094a0080a0080a5685a6094a008e2028e210efa00872029221680a0080a0080a48cca48802608027a9b20280a6b802008021cb7b288020e800ac8020e808b080a0080a00802388021c8e26e802388020e8e0c298086802028020295ad0982528023880a38840608021c80a4885a021fa008e202842008e2029233292200862608027a9b20280ac5822088221c873288221c822088220882208812008221c8221c8220887208212088220880a5685a0894a0887202cca088720882208d9a1c8121680208822049b20282211 = true := by decide +kernel
theorem c48 : R 48 4 0x21c9ba1c8721c87a1e87a1c85a0e8ca6e240928721e9ba1c8426e12a1e8721e872160ea0e8ca1c8b8948421e5760887a1e2d2088720887208872088ca0887206842022da08822082aa08823528ca088221e8105080a088221e8221e8c88e822088220695a2e8220906a08822040e202822088121681a06822578020e8021c8021c8020e81a328020e80a108021c80a9285a00802008020280a0280202a4a008020083a068ca0080a0080a0a85a02802028020287a0081a0081a0680a0286e0083a00872008720083a068ca0083a028420087202a4a168020e8020080202808ba80a1080202a4a0083a008020e8188a802028020282a1080a0080a0080a1e802068020681a0280a43 = true := by decide +kernel
theorem c52 : R 52 4 0x80200802008020080a0280a0080a0e8020a8020083a0083a249420080a0080a0a802428020080a02352028020283a0082a028320285a0084a068020282a063e20082a1286e0080a0280a0682a0681a0089200c920a90a0280a0280a068820682a02832028320480a068020a80a0a97206972068020a80a0a81a068820a809cb802008020e802008620080a02a4afc80a00c420283a108020083a0034a0080a0080a0a8420a8020080a02842028020283a32bc20082a0c83202802028621e9ba0082a068020682a1e80a0e8383080a0a9fe0e838be2f20e840c08420e8420e8e20e30ab42320e8420e842b9070808e21018a38cca48c585826b68ad21084167 = true := by decide +kernel
theorem c56 : R 56 4 0x80200802008020080a0280a0084a0283a0082a008020e800d6802028520080a0a8024283a428020080a02cca028ca0085202362028021280a0e8020a81a148020282a063ea0082a1490e0080a0280a0281a0a81a00803248520a90a0690a0280a0280a06902088520280a0286a0281a0a852068520082a0282a5c81a5c852068520082a0282a0681a4082a14846028020080a0a80a028021482a4280a0082214b0aaa8020282a148121482a5c80a5c80a008021682a0282a5c8025c82a146160080200802008020280a0280202802548020081a0e89250802028420080a00bba0e8020080a0280a0080a0e802028320285a0084a028024283a4281a0080a068034a84a1b = true := by decide +kernel
theorem c60 : R 60 4 0x20080200802188020080a0c80a148022e80a248020a80218802008020e80a7a3720236a008520235a0082a0286a0e80a148024483a6280a24842508020a80a1a37a02852009120282a0090a1a852009120282a1a3faa780200802148120abbbc28020036a149d20b07a008021880200822ec852048025280a0a80a0285202852048025280a42802428527e82aec851c180200802008020080a0280a148021280a0082a008020e800da80202852009d20e9d20282a00802188020280a1080a32802ec80a0c80a148025280a0082a02852068420282a06802ec8524d80200802048020abbb148020035a148121482a4280242802008020083a0885204802128020283a0a80a0280a048021282a0282a42802428520a9720a851e9 = true := by decide +kernel
theorem c64 : R 64 4 0x80200852048020a80200802008527482a4308200802008520082a02852048020a80a028520285204802128020283a0a8020a8527e82a5c6de0280a02f220281a0681a0281a5a80a0e81a1080a2680a028420c3720281a5a80bc681a2680b6a9ea0281a1080a5a81b3280a268320c8325a808e0818d48322681a5a81a1081a2681a109360080a0e80a068520080a0a80a02808de802008527482a428020280a028520282a1481a14e2a00e2a0280a0e82a0282ac28520c8320a8520282a027560086a0e80a06852068320a83202868de8020c86a0e8527482a42802028320c850d882a1481a148320084a0c80a0e82a0282ac283214833c48320c82a0c82a148320a8321b = true := by decide +kernel
theorem c68 : R 68 4 0x81204812048121484a9a8121281204802008021281204812128121484a14812748121291262812008120484a128da048520481200800e0802128120284a148520484a0084a148020c8021281212802024f28985202a6a02812008020080a02852028527480a049120508a0280a108520080200802028820280a14852049fb8a80a148520480a1280a148020c8020c80a02802028020280a208be0280a0280a0681a1081a0281a1480a0e81a1080a0a80a028320281a0281a1080a1481a1080a0a83206818de80a068520283a0682a0290a0cb0a028321483220832208320a81a1481a7e81a0a81a5c9d60280a0080a068520080a0a80a028320280a0637a02852068527480a7482a0682a4280a428020280a1480a0a8020c80a0683a0285206852008021282a0282a4280a42b0a148320c82a149fa0a9726b = true := by decide +kernel
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
theorem c72 : R 72 4 0x20081a0281a0686a2082a0c80200c920a90a029ea0286a0c8820682a028320283290a4202b3a06c9a0c8020a8320a972009720c8020a8320a81a0085a0a831f380200802048020abbc248020038a148121482a428025e97a008021497a0097a0480212802028620a80a0280a048021282a0282a42802428520a9720a851e980200802008020080a0280a0084a0283a0082a008020e800e2802028520080a0a8420a802428025e8020280a1080a008525e80a0e97a02832028021280a188020a81a148020682a0085a0282a149ae04812048120484a0484a04812008020084a0481204812128127480a129126281200813c28121284a3681204812008020084a0480a128120084a148020c8020484a0080a1b = true := by decide +kernel
theorem c76 : R 76 4 0x208822088220882208822088220c81a0882208822088ca08822088320a822088220882208f2a0886a06822088122e83334822090aa1e81216833348325cf29f3802849320680a848d20a9ea0081a7a82a428020686a0c8820086a1ae220a8020adec2880a0a802ce80b2682a5c82a1a5ee008020080a0e82c26de20082a428020a8020080a1a80a0082a0282a4280242812ce8032682a5c82a005260080200802008020281a028020283a409420082a008021880224802028020282a0090a00802029e8e480a0080a0e8020a80a0ca420280212b3a0283b26832008320a8021680a0a86243 = true := by decide +kernel
theorem c80 : R 80 4 0x2068020681a028320c8024e833368220280a008320284a0880a008320246a0c822288aa0a8b20aa2a228ea1a15a1a8521a3998f80a0280a0281a0681a0281a0281a0e80a0a80a028420c39a0281a0281a0a8820a81a0281a02842068420281a0e8caf080a0a832328320c80a0c8620c82a0681b6c87a0682a1681a108424d80a028020b0bb7880a0a82a028020a81a0281a0281a0282a0682a0a80a0a8220082a7e8220a8125ceb94980a0280a0281a0681a0281a0281a0e80a0a80a028420c8920281a0281a0a8420a80a0a81a0281a02842068420281a0e80a0a832328320c80a0c8620c82a0681b6c87a0682a1680a0a81a5d0b261 = true := by decide +kernel
theorem c84 : R 84 4 0x200802008020280a02802028020080270818ec802028020e808e8802028020e80a0083a0681a0681a0280a288aa228fa0a8b20a8f21018210851cb8020480204802008620083204812008120084a008120084a0281200812009a20c8020c8a22a82a2c82a8a88a3a8685e808da808e268e0c80a069a2068320681a0881aaaaaaaaaaaaa8b2aaaaa0c16a0cf1290a40efa920280a06dfa06832068020681a0081a008220680a88b12768ea26b8226c720c1620c96a0c39135 = true := by decide +kernel
theorem c88 : R 88 4 0x2a0832028020481a1681a06818f48020481a1281a008120684a06802068121c8a22a88a3e82a2c82a3c8c230830d083214616a08320281a008120685a0681a0c3ca063da008120684a0681a008120684a06802068121c8a22a88a3a82a2c82a3c83066830ce832146b6008020081a00802008020c802048022e80200812008ba0080a008120047200812048ca288aa0a8b20aa2a228ea1a1920234a02851a380200802868020280a02802028020080270818ee802028020e938ea8020681a0681a0280a888aa768ea2689a2689a1018a1096999 = true := by decide +kernel
theorem c92 : R 92 4 0x20280a0280a0681a0685a203f20282a0680a0680a0e80a028420c3fa0281a0a80a4281a1480a0680a0685a0282a0680a1081a028322e80a0a832188320c8093c81a1482a068520685a4386a0c8120480a0681a04812068120480a0283a008120c81a1080204802048020481a288aa228fa0a8b20a82a308c20c1ea0c8519986aa0a82048320c86a0c82a3ebe01a82a301e29a27ea0832048120281a068120481a04812008120c81a108020481a1281a0681a0680a128020481a288aa228fa0a8b20a8f2308c20c1da0c851b7 = true := by decide +kernel
theorem c96 : R 96 4 0x812048120443204802008120481212412048120485a04812049a20041a0081204812008a22882a2c8001c82a8a88a3a1a8828021468e6680a0293a4e93902c7a0093a0e8020093a023aa4e81a0081a00a22c49da3a89a2689a3c89a269b0809ea5a5760280a0080a029390080a0080a0e80202808e880a0080a008a2ac88a3a82a0a82a3c82a0a8187e81a145260481204812048121280202802048120484a16802024020086204812048ba168da0093a008120080a688020484a06812288aa0a97a22f320aa28681f218851f3 = true := by decide +kernel
theorem c100 : R 100 4 0x4290881a0c819128320683206832069390281a4e93a70830ee93a0c832188320c8620c832708320c8320ca222a89ae089b1c9da3ab188c3725a72a0481a048020684a0481a0c812028191081a068020c80a0081a00802008a2288a22882a2c82a8a88a3a8308a832145c604a7268819048190e93a049a2068120093a7093a0c3b20480a4e4020693a0093a708320c8324e80200802288aa0a82a0a82a0aa2a228ea6c21a7a851df812049a2048120481268812048120c812048120484a4e8120481204802288aa0a82a0a97a0aa2a228fa6c2120085171 = true := by decide +kernel
theorem c104 : R 104 4 0x8120c84a0080a068020c46a0481a0c84a048020681a0680a1281a028120281a0681a288aa228ea0a8b20a82a0abda0c25a0c8519984a1285a1683a0e83a1285a1283a704620e84a1845a1884a1085af4b720a97a0af307024a508513581204812128121681204802068020481216812128120484a009391480204802188321280218812128020c47a008120c812f4b720a97a0a82a0a8286e24224851fd812128120680a128020484a04432048120480202442008121681204912004391280204802064ca008120681254952288aa548b2548e86c23a18851d5 = true := by decide +kernel
theorem c108 : R 108 4 0x20080200802028193280a0080a00802009c24e802028027080a008322e832028020c8420c8320c80a028a22a82a2c88a3a82a90b409e37a1470604802128020080204802128024e9a2048020083a008020080a0481a02812028a22a88a3a82a5e82a0a82a3c8089c80a146160080200862008020080200862008020c862008020e802008020283a008020880288b12768ea26b822689a2689a0226a023818f8120c84a0080a068020c46a0481a0484a048020681a0680a1281a028120281a0681a288aa228ea0a8b20a82a0abda0c2620c85199 = true := by decide +kernel
theorem c112 : R 112 4 0x2048120484a048120481204812048120447204812048ba04812048120481a0681a008120081a00812288aa228ea0a8b20a82a0a82a0c29a00851cb81a04832128020281a0c47a0481a0c84a068120081a028120281a06bd2dc82a0a82b4282a0a82a90830a48321459e044d206802048120280a288ea2c07a0aa40a28509f8120481212812048121681204812048120447204812048ba04812048120481a0681a008120081a00812288aa228ea0a8b20a82a0a82a0c28200851d5 = true := by decide +kernel
theorem c116 : R 116 4 0x4920480200800f2811208120243a0080a0082a2a8ea0a82a0a2c21436a008120084a00801228020280a008120084a0041a048020083a0480a0281200802008a22888a3a8080082a2c82a3c808ae80a1466600802004820280a00802008020e4120080a0680a0e80a0080a008a22888a3a82a0a8082282b1c808ac80a5a5760481244812a080204812048110c811208120448a044d20a82a228ea0abe2000820a828722aa00c813f = true := by decide +kernel
theorem c120 : R 120 4 0x2008028680200a1a664220080a0099a0080a86802024993680a0080a0099a66a920080a029da3a89a26012ac89a26f40bcf23206660480a1680a0285a0281a06812028120480a02819108020280a0abf228f3a228ea0aeda0abf2062ea06a69538120481244812048ba048020285a00812168120484a048ba0481a0283a0081204812004912c802048020685a0081206812288aa228ea0a8b20a828742d218851fd81204800f4812028120080a0a8aa3a82ad8828b2850a9 = true := by decide +kernel
theorem c124 : R 124 4 0x8020e80200a1a0080a0280a0080a008020e8020683a0080a0e8024e802029c20081a0681a0080a02bd2dc82ae082a2682a26840c48425a6de0083a00802868020280a028020280206839144620080a0e8024e802029c20081a0681a0080a02e33d289a2689a2689a26840c28425a6b6028092c8012a80202818f6802068012880a0680a0280a02819128020280a2689a888aa768ea26b822689a06302069697b80200802008092880a0080a0080200802008390a8020281a0283a028020280288a22768ea2689a0201a2689a022fa0296985 = true := by decide +kernel
theorem c128 : R 128 4 0x812048021280a1a8120680a0280a0281932802029e278aca2aa338e9e22c9e278818cc81a144ae048120484a048121681200802128020484a0481212811308120081204812008020e8020481a068020480a04aca2aa338e9e22c9e278840ca83a147560280a168120684a0281a064d20481a0280a0280a064ca0080aaeabab28aa8c8eaae8b2aeaba06322068515381204812128120485a048020084a00812128120484a044ba0480204812048020083a008120681a0081202812b28aa8c8eaae8b2aeaba1031a0e851d5 = true := by decide +kernel
theorem c132 : R 132 4 0x20280a0080a02802028020280a02862028020280228ab2228fa0a82a0a8f20a82a3091a068512b86a0286a1a83138808f480a0c81a108020c8a22a88a3e82a0a82ad882a3c8c24686a1445ea0a821a8121a86a1a8121a86a048121a84a1a802228fa0abe2840920a8f2308c2308c284a692b8120c802048122a8fa2ca0a3c8c23085081 = true := by decide +kernel
theorem c136 : R 136 4 0x802008120080a0080206802008091a802028020480200812068020284a0080a0480a288aa2288a0a8b22288a0abda3091a0285199812044320881204912048120c9525488a22952f88002695222b8ae28029a3be04812048120484a04822048120481204802088a22aa0a8282a2c82a8a88a3e8c246802144861a80a0293a0c8024e802008320c80a18802068020680288b12768fa2689a268f22689b62d821a9693f = true := by decide +kernel
theorem c140 : R 140 4 0x81204812048120481204812048120c4720081204812048120484a0680200812048a22a88a2282a2c88a2282a0a8c2468021463e0480212802008120080200812008020e8020080a0481a0080a1280202812028a22a88a3e82a5e82a0a82a3c8c24680a146160480204802048aa3e8b28282af691a1420600802008020280a0e80a0080a008020081a0080a0080a0e8020680a023c20080a0081a108020680a0280a288aa0a8b2228fa0abda3091a10851cb = true := by decide +kernel
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
theorem c144 : R 144 4 0x409024250240902409024090240902409024090242d03401004090240d144551147d05415054bd054791848d00428b8c01024010940100419004050140102401024010041d0240500405094010140900401144511147d0100505459054791846101428cccea048013881a028020482a2a8fa828b20a91a1427a04812048121a912008120481204a8200812048122288a2288a0abe2000a20a82a3091a00a692b = true := by decide +kernel
theorem c148 : R 148 4 0x2028020480a008021a8120286a0080a064ca0080a0086a0280a54952b28aa8ca32548b28ca32e291a068515381204812048120481204812048120c4c200812048120481a0280204aca2aa328c9e22c9e278a328cb8a468021459e00802008026680202a1a0080a0086a0080a24802028920080a1a88202802028021a8021a8020280a768fa2689a34ab22682b62d8234a69b78113a80a0481200800f480a2a88a2282ad882a46850a9 = true := by decide +kernel
theorem c152 : R 152 1 0x200802068020283a0080a00802248020280202802028020e86a1a80a0080a0081932802028020280a54952b28aa548b28cdbae291a10851b7 = true := by decide +kernel
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
def R := chunk book fu10d4 fu10d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d5 i = some t → ¬Possible full target t) : SafeN fu10d4 i n := chunkSafe later ok
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
theorem c0 : R 0 4 0x202bfa02822acbf81281afe81afe89afe8080e89a0689b9080a76810028200689a2680a268092b80a02ab202ab00c89a0689b9080a7681a76bfa0c0401481afe81afe002080122689a0289a024ae028220cf5a0681a0a82a0280a0aa7bd488a0482a0082a0282aa28220a800ef80a0802bd681a0682a0a80a020220a81a0aa7bd480a228120a8020a80a048220a8010d = true := by decide +kernel
theorem c4 : R 4 4 0x99a0080a0082a0c80a0880a0c82aa282a0c8089580a1a8220080a1881a0280a028220882204aaac280a0880aa280aa2808e580a0681a5480a04802028620280816822eec52048120880a1c80a088220287202822028712180a1a81a028120080a1880a028220482200aaac280a0282202870d1 = true := by decide +kernel
theorem c8 : R 8 4 0x200822008021880a02952008020006a04bbb14822088021c88a028220282202a7a00a7a00802124d60887208822088221e8220887a0881200082088221c822088081682208820228220881208822088081880a088716780208802000820280a0a82a00802008001a8220a80a0aa7a088201c88a0a8081e80a088289882a008021254e0882208872088220887a088226682208c92028220882208822328220880a088220880a0c8212b = true := by decide +kernel
theorem c12 : R 12 4 0x8002e80a94828268281e13f0ea62008002a8020280a0aac200802008382888b0ca52008020206a0a80a0a80a0aa7a0a8120a8013f86b38ce2008321a832668105980024802008020ccda0680a4080200802660820080a0080a0080a0c80a0080a008320080a0c80a0286149 = true := by decide +kernel
theorem c16 : R 16 4 0x200ac2008002a8120080224cab64832028008bce33886a98cabd886a908021a83a1a86b3686a1a80ab0868bd80a02c382c81a0682c308082882a0682b9080a22c301c8202289a0a80a0a808f98020089298ce202802b0802008002a80a000b32ad902e8020208204800e5 = true := by decide +kernel
theorem c20 : R 20 4 0x2008020480200802008620083212802008120080a12f6a04db2083460681a0082a0ceea0680a0c8020a822948320284a0082a0d0f20880a0c82a0a8320882a0848606ee20481a0ccda0680a048124f0ea030e20881a328120c83436ada5681a04832090d117803148021a8920280c32a6200ce202ac32af620080824800bd = true := by decide +kernel
theorem c24 : R 24 4 0x822080d208822088220882200822088221e8122e82200862088220881330822008103a81208812044fe048220481208812048ba088120481440822050fa08812068120085a0881a04822049a2048212b8220882270822088220882208cb2088120482204810a981204812128120485a0480200bf200813108120484a040ca0480204812048020083a008120681a00812028115d = true := by decide +kernel
theorem c28 : R 28 4 0x208822089a20882208a9a08f7208822488120225608822089a20882208822aa823dc8220889a48812022a60887a08822088220882208802088221e0d8388220887a088221e8ca08822048220081204822008113f822080f208822088220880208d4a088220880208820348220882204820e5 = true := by decide +kernel
theorem c32 : R 32 4 0x8221e82208822088220882202822088784010a088221e822088220882202802088220289b3a80a024fe08820468220882208822028231a8220882202822080fa088220889a48396088203e82208822088220880a088220887a088221e80a1082208822688220880a00112088230089a488120257600822008020a8020086208802008033082248c024882200802008020283a0a80a0a82a0082a0a9220082953 = true := by decide +kernel
theorem c36 : R 36 4 0x2048122e81204dc20c81204822048220481a04822049a20081208812083960280a0681a0680a0e81a0281a0281a0281a029c210e020680a068ca0282a0c8304a8320283218832068420680a0a872068198f80a0281a0681a0281a0283a0680a0680a0680a068ca02f7a068ca028720c80a0c830488322e832068420681a0659e088220882208822028231a8220880a08822a682208920b3 = true := by decide +kernel
theorem c40 : R 40 4 0x81a0881a0680a0c8224e83336822028220c80a1c812068ba08832021ca5681a0c82a0a82121802008920c80a00802008620081a0081a00c6a0aa4b102ce008021880202a4a02802008320082a948020082a00cf20282a0a82a928020a3e6048124481206812048122e95a00812088120681352820b3 = true := by decide +kernel
theorem c44 : R 44 4 0x104891044110441119411b3411047c1047c104411044390288d04411044d102889024188bc428220281b7e81a0c81a06822568320880208ada0881bc081b8480a0639a0c80a069a20683206a520c8220880a048188b99a0280a06cc20683206802b88320681a0092208dca0481a02818d1 = true := by decide +kernel
theorem c48 : R 48 4 0xa820c8220881a1e81a0cbea068320a832088220687208e1a088220687206cd20881a088733480a064fe088220882204dc20882208822088ca08822088223282206822088207481208822088cb708192b80200802868020280a0280202802008027081852802028020e80ab88424e13a0080a4887a0681a0681a028095d802008020080a0280a0080a00802009c2061420080a0083a0295a108084c802028020e80a1e8020681a0681a0280971 = true := by decide +kernel
theorem c52 : R 52 4 0x80a06822068020a81a0280a0893a0c1aa008204082a0883232832028720c80a0081a1882a0c82a088320c1da008321882a0c8220c829ad80a0680a028720281a068425486a0880a0619a068020c8625486a08192061a2008203e9520881a0622a5481a54cf206822069519986a0882a0216a0081a068205c8020a822008020a27e02822028020ad3202822028185481a008321882a0c81a108230082a0a8220280a6880a0081a0e82a068220682967 = true := by decide +kernel
theorem c56 : R 56 4 0xa820c8220881a0cbea08822068244a82a0482208823868220881a1c81b34822088133480a064ae1a8320880a0687a068020c8920a80a0c81a0280a0e82a0682a0a8207c818848020811a0a8220681a1e8020683a0a81a0881a0a6661aa820a86a0a1e2001ea00232001b60280a0681a0687a0283a0680a0683a0282a0680a0687a029c2101c20680a0683a3210a0282a0c8ca0c1ba0c80a0c8620c82a068420687a0684206829df = true := by decide +kernel
theorem c60 : R 60 4 0x80a028020280a4e152028020283a5681a0080a02132488120280202800e5822088220882208872088220480a088234c87a088ca088122e80a088223287a6e8220881300822088720485a0281a085ee1a83208822068344c8220881a08baa04e4a0882208e4a0882206e4a088220a812064361aa820a822008021a8004f = true := by decide +kernel
theorem c64 : R 64 4 0x1045393440c2d40c3249d044d1034110049d3849d060a10449102405270a90349d0049d3841927491694910640101404bdc11044d104411044113441104411694110441104439b3411024110240872c50a62088206282208162088220887204822088221e82208822688220881206822048111899a0280a4e93a4e15b1e8024e83ab8c044e8024e8084e922d2b4a0680202818f9 = true := by decide +kernel
theorem c68 : R 68 4 0x4110e411044110e40d08405040c504411044110443d0245d01411044e5044110206901411044090b40d03410aee017a06832061a20c81a0c81a0c81a4e15a0693a4e9c20c14a4eb4a489c20c83218832108320c8320ccc20c8320c5ba0881a08802068720881a0c82292812028186681a0ca4a0680a008220080a023e6068223281a008221c81a028221e81a0c820588320281b7083202802088020280903 = true := by decide +kernel
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
theorem c72 : R 72 4 0x8220c8720080a068020c1ca0881a0c8725683208802b682202822028120881a0281ab645e068220281a0c9a2068306c81a068304882202872008220682452818db8721c87a1e87a1c85a0e87a1c87a1c8583883a328722e1b210878d1822088221c8221e8220882208812068221e8221c8220887208822040da06822328221c8122e8306c822088122e8320c82185 = true := by decide +kernel
theorem c76 : R 76 4 0x802008020080a0622a02802028020080270c020080a0080a708020c8ca0c80a0080a5685a0c8320c8420c80a0259e088021c80200802088021c803009a25680a088020083a0080a4880a488220680a08922048092b80200802188037280200802188020083218ae2028020083a00802488220080b3080372813724ae088321c8020281a0083072822068221c95a0482200ada0880a0880a048220680a06ad917 = true := by decide +kernel
theorem c80 : R 80 4 0x822088221c822088220882204822088207482208822328225681208822088220882208812028220881a0654e068220c8720080a0683076822068321c81a068304a8220082202822028120680a06436082320680208822028084f822088221c822088221e8220881208822081d208822088ca0895a048220882208822088220480a08822068195d = true := by decide +kernel
theorem c84 : R 84 4 0x802088021c8034e1ea0280200802088021c8005c82a02822008020e8220280a08802048020283a004fe008034e1e20280200802008020e16ab880a009220480a0680a0e80a0080a003e60882272a6208a9208822088206295a04822048220882204810c78020087200a62a480a008005882a0280a0281a00808a9 = true := by decide +kernel
theorem c88 : R 88 4 0x4050143d014110e401034115240d0140d0140d2b40d044045ec11044113941104465044110443d02489014110443904465044110440d0b40504411044110207901411044090b40d03410c2c1104401004110141100405240c7f208802008020082078822021920080a0092092 = true := by decide +kernel
theorem c92 : R 92 4 0x80200d3a008088080a0080a00802008020083860ae202802488120281a0283a02802028012180200a1a00802869985e8020280202ae3d099a0080a8680202922168087e23a028020280266802a5152028095d8220287a0280a1e81a0280a08c6a08822928120280a0619a0a81a00822023be00802008020280a0280202802008020e81b36802028020295a1080a0080a0080a1e802068020681a0280953 = true := by decide +kernel
theorem c96 : R 96 4 0x822088221c8220887a08822088720485a00822088720821a088220880a5685a08822088220487a008220881a0280a085ee0083a00802868020280a02802028020083a0081a0e8020283a0080a0e8424e802029c20080b3a87a068020681a028097b8020e80200a1a0080a0280a0080a0081a0e1a8708020283a0080a0e8438093a0080a7080202cea1e81a0081a0680a025ee028088480082802068020280a0e80880c6a0680a0680a0281868ae206802029220880917 = true := by decide +kernel
theorem c100 : R 100 4 0xa820c80a0681a008320a81a0c82a0c82890818948020887a0a81a068020682a0682a06802060c20a4fe08822008720286b5281a0281a0280a0622a568120082200810c7822088221c8220887a08822088720485a008220887208222088220880a5685a08822088220487a008220881a0280a085ee0280a1e822068720680a022335281a0281a0280a0622a5681a0082200810ef = true := by decide +kernel
theorem c104 : R 104 4 0x2008120082a008020083ad28221480204802128020283a0a80a0482a42802428520a26a0a8512b80a0289a0280a0c84226daa0280a268120089a0289a002ce0080200a4afcc420080a008020c802089a20aa5200802028620a80a0a80a0a82a0a82200800328293fa820c80a068020c82a0681a0a830928020887a0a81a0081a0a81a0a81a0081a2e8290d = true := by decide +kernel
theorem c108 : R 108 4 0x81a148020282a0280a028520282a008520082a42b0a148320c82a1480a0a808f9d420696a0683226b4a028325ab4a2680a5a832028620c81a1089a0296a0c89b6a96a0c89a0c4ae008520482a00802188020c822ec802148120084a0282a02852048026890a148320abb2144860080a0090a148020a8284f = true := by decide +kernel
theorem c112 : R 112 4 0x2068020a81a028320c802089a20a8220280a0081a0e82a0880a0a81a0a82b6c8220a8120c8312ba92028321089a0683226daa06b4a2715a00b3a02c9a2680a26818d1802048020a8025e97a008321497a0097a008120084a0080a0e82a028120a80a0a90a1482a0482a144fe0096a00a6a008020096a0096bc68020c862008020e96a008025a96a008025a8020080117 = true := by decide +kernel
theorem c116 : R 116 4 0x26680a9c802de802008020080288b122689a26a2a768ea0c14a0c968db80a028020e8020681a0080200802288aa0a8b20aa2a228fa0c1420c850e580200b7a9c8020080200802888aa768ea271722689a0213a03168d18020083a028020080228ab2228ea0a8f20a8b20213203160bd = true := by decide +kernel
theorem c120 : R 120 4 0x2a481a0280a0281a0280a02a22c49da3a89ae089a268189481a5a3460280a2a8ea0ab623c24a14166a480a028aa3a82a0a8f0908506380a008020081202802288aa0a8b2228ea0abda0225a02850bd = true := by decide +kernel
theorem c124 : R 124 4 0x81a048689c82a0681a028120a832048322e82a00a520c80a1c82a42802028321482a14811218120485a0427204812048020481204812048020284200812048120c832008121c802068020487206811498120685a0a802008089a82a4280a428520482a0289b7a80a028120a802008520a82a14811218120685a0a80a948329482a428120a80a0482a00aaa0082a0a810d1 = true := by decide +kernel
theorem c128 : R 128 4 0x8120c81a04802008a0088b28a8e85c850818320080a028a20a0a31c8e85a9686d99a0280200a7202b7a06a720e8020080288b122689a76f8a26c730015ad2850f980a008020280a0e81a0283a0080228ab20a82a22f8a0b17a0615206850e5 = true := by decide +kernel
theorem c132 : R 132 4 0x812008120c83202832548aa549523a1921422e048122e83204832048325495254be2000aa5518a1a18a00850c7a08020280a888980ec723a1825a1ae6680266a1a66278a680200802268280cab226c72768ec6017b50850db = true := by decide +kernel
theorem c136 : R 136 4 0x20483212802028120081a028120281a06bd2dc82a5e82a0a82a908306e832143e66680202a72008029c81a0081a0081b8cb722689a2689a2689a0c1aa0c968efa280a00800a080a028320280abaaea88b12bb19aba8ea061a206968d981202812048320280a5495228f3a55192548ea0619a06c80bd = true := by decide +kernel
theorem c140 : R 140 4 0x832028020681a0484a0281a06bd2dc82a5e82a0a82a90830768321436e0481204812048120481a0481200812048a22a82a2c88a3a82a0a83074802143e60280200802048020080a008a22a82a2c88a3a82af68087280a1434600a1a0080a0280a0080a00a720080ade8020681a068020280b8cf4a2689a2689a101c2109692b = true := by decide +kernel
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
theorem c144 : R 144 4 0xa427aa48ea26898108287ec80618120c8020080a2a8ea0a82a0a1f2141de0c81206832fc8e80abe2fc1ea9a1b60ca920c82a3a8282c82878a6863 = true := by decide +kernel
theorem c148 : R 148 4 0x812048120481204812068120480ab28aaae8b2aeaba8c8ea0c21a00850e5a881a0280a0081a028020280a888aa768ea26b822689a0621206968d98020028a02802028aa3a89a268988296881a8a90a089a3a8981289880a6861 = true := by decide +kernel
theorem c152 : R 152 4 0xaa81a06c7a0681a071ab6ecf254cf254830148308e833202ee048120caba3b1a02eab88ca6863812028320280a0c80a54952b28aa548b28c8ea0622a06850bd812048120481204812068120480ab28aa788b2789e28ce3a0c22200850e5 = true := by decide +kernel
theorem c156 : R 156 3 0x2008020880a1c80214802148020c8720082200802148021485208f68db802028122a8fa828b20a91a1418e028aa3ea0a2c8f2468504f = true := by decide +kernel
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d5
def R := chunk book fu10d5 fu10d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d6 i = some t → ¬Possible full target t) : SafeN fu10d5 i n := chunkSafe later ok
end Lu10d5
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d5
theorem c0 : R 0 4 0x411044110459104005044102cc110441000411044119e011040c76400d1340013c8980880020 = true := by decide +kernel
theorem c4 : R 4 4 0x320201a26086028880a040048983b832088320009e0c80a0082827 = true := by decide +kernel
theorem c8 : R 8 4 0x20681a5480a0205a0482202872948220880a1c8089fa40d0663c04559038de3640d030d12c780cb2022e02b1e02021 = true := by decide +kernel
theorem c12 : R 12 4 0x82208a501db201882a0009e0080a0295200822008701888a0880a9ea5200802122a608e5208a5027 = true := by decide +kernel
theorem c16 : R 16 4 0x2c8a520a82027802008321880b1499a028020018e0882208822c88201682208166008021899a0280202b239480063 = true := by decide +kernel
theorem c20 : R 20 4 0xa5200832c809e0cc7a0cb2027802b0802008620ccab6483202812001de0c8081882827 = true := by decide +kernel
theorem c24 : R 24 4 0x20882208822048220082204810638220880208822008120413e0481204bf3108120481a94812001b6048120481204812028084f = true := by decide +kernel
theorem c28 : R 28 4 0x208822028220880a08802ba920638220882200822088220413e04812048221e81a0481a051c2081b6088220882208822008220882204822008120482200810b3 = true := by decide +kernel
theorem c32 : R 32 4 0x8220882202822088220889a4818e00802008221e80a00802011ca26cea0a20608822088220882202822088220882202802088220289be480a02346088220882208822028220880226ce877 = true := by decide +kernel
theorem c36 : R 36 4 0x80200e5a9c802b880a0080a008206d8020083a028025680a00820598320080a008220280a0881a028186d80a02f7a0881be681845 = true := by decide +kernel
theorem c40 : R 40 4 0x26680c748029c80b969235081a9c83a0280202256028020080a0283a488120680a0e802022066680a9c80396802488220080a008087780a028020e802068220080a008086d = true := by decide +kernel
theorem c44 : R 44 4 0x99a0099a8699a488101c0920080a021de088320682200802061160c802028082780009 = true := by decide +kernel
theorem c48 : R 48 4 0x411014110452502419044042cc11004010441906405064902cc110446502411044090209fe8020280822 = true := by decide +kernel
theorem c52 : R 52 4 0x2088321c802028220082202822028120680a062560880a0880a1c8020881a08f9a061b66680202a72008029ccea0881a0080a068188b820080a028381e80a0683202922088087d = true := by decide +kernel
theorem c56 : R 56 4 0x20c80a00822068221c80a0481a02818778220882208812088220882208812088088180a00ada088225681202ad859802868020280a02802028029c80202b7a0080be487a068020681a02808e5 = true := by decide +kernel
theorem c60 : R 60 4 0x22072c80660883200802029203b832088320209e0c83013 = true := by decide +kernel
theorem c64 : R 64 4 0x82208822088120882208822028106d9a0680a0680206ae20280a48822021ce008002080a009203b9a0007819 = true := by decide +kernel
theorem c68 : R 68 4 0xa20681c788301a81c768120681869822088301d822028320281a0c822568105982208822088120882208822028106d = true := by decide +kernel
end Lu10d5
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d5
theorem c72 : R 72 4 0x202802b68220895a0480ab6166a481a0281a0281ab881a029220880a022060280a48076a480a0292027 = true := by decide +kernel
theorem c76 : R 76 4 0x81abaae80a8e81c8504581204832051ea088121c80a088206d8120289a04802420ef94a520a81027 = true := by decide +kernel
theorem c80 : R 80 4 0x2011fa0a0422609214116008ea2603a2608b2011602802c4aeabb1f0208504f81abaae80cdb81e96845 = true := by decide +kernel
theorem c84 : R 84 2 0x206aeb6ecf0140a3201163a8981289826a683b = true := by decide +kernel
end Lu10d5
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d6
def R := chunk book fu10d6 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), (fun _ => none) i = some t → ¬Possible full target t) : SafeN fu10d6 i n := chunkSafe later ok
end Lu10d6
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d6
theorem c0 : R 0 4 0x8220004e0881a000760882013822068201d = true := by decide +kernel
theorem c4 : R 4 4 0x2ac81813818098180981ac88081d = true := by decide +kernel
theorem c8 : R 8 4 0x2088201381a0604e06026ac81813 = true := by decide +kernel
theorem c12 : R 12 4 0x200818138020604e060260880013 = true := by decide +kernel
theorem c16 : R 16 4 0x800098000980a009201d = true := by decide +kernel
theorem c20 : R 20 1 0x20681813 = true := by decide +kernel
end Lu10d6
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0 noNext) (appendSafe (cs c4 noNext) (cs c8 noNext))) (appendSafe (cs c12 noNext) (appendSafe (cs c16 noNext) (cs c20 noNext))))
end Lu10d6
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu10d6.safe) (cs c4 Lu10d6.safe)) (appendSafe (cs c8 Lu10d6.safe) (appendSafe (cs c12 Lu10d6.safe) (cs c16 Lu10d6.safe)))) (appendSafe (appendSafe (cs c20 Lu10d6.safe) (appendSafe (cs c24 Lu10d6.safe) (cs c28 Lu10d6.safe))) (appendSafe (cs c32 Lu10d6.safe) (appendSafe (cs c36 Lu10d6.safe) (cs c40 Lu10d6.safe))))) (appendSafe (appendSafe (appendSafe (cs c44 Lu10d6.safe) (cs c48 Lu10d6.safe)) (appendSafe (cs c52 Lu10d6.safe) (appendSafe (cs c56 Lu10d6.safe) (cs c60 Lu10d6.safe)))) (appendSafe (appendSafe (cs c64 Lu10d6.safe) (appendSafe (cs c68 Lu10d6.safe) (cs c72 Lu10d6.safe))) (appendSafe (cs c76 Lu10d6.safe) (appendSafe (cs c80 Lu10d6.safe) (cs c84 Lu10d6.safe))))))
end Lu10d5
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu10d5.safe) (cs c4 Lu10d5.safe)) (appendSafe (cs c8 Lu10d5.safe) (appendSafe (cs c12 Lu10d5.safe) (cs c16 Lu10d5.safe)))) (appendSafe (appendSafe (cs c20 Lu10d5.safe) (cs c24 Lu10d5.safe)) (appendSafe (cs c28 Lu10d5.safe) (appendSafe (cs c32 Lu10d5.safe) (cs c36 Lu10d5.safe))))) (appendSafe (appendSafe (appendSafe (cs c40 Lu10d5.safe) (cs c44 Lu10d5.safe)) (appendSafe (cs c48 Lu10d5.safe) (appendSafe (cs c52 Lu10d5.safe) (cs c56 Lu10d5.safe)))) (appendSafe (appendSafe (cs c60 Lu10d5.safe) (cs c64 Lu10d5.safe)) (appendSafe (cs c68 Lu10d5.safe) (appendSafe (cs c72 Lu10d5.safe) (cs c76 Lu10d5.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c80 Lu10d5.safe) (cs c84 Lu10d5.safe)) (appendSafe (cs c88 Lu10d5.safe) (appendSafe (cs c92 Lu10d5.safe) (cs c96 Lu10d5.safe)))) (appendSafe (appendSafe (cs c100 Lu10d5.safe) (cs c104 Lu10d5.safe)) (appendSafe (cs c108 Lu10d5.safe) (appendSafe (cs c112 Lu10d5.safe) (cs c116 Lu10d5.safe))))) (appendSafe (appendSafe (appendSafe (cs c120 Lu10d5.safe) (cs c124 Lu10d5.safe)) (appendSafe (cs c128 Lu10d5.safe) (appendSafe (cs c132 Lu10d5.safe) (cs c136 Lu10d5.safe)))) (appendSafe (appendSafe (cs c140 Lu10d5.safe) (cs c144 Lu10d5.safe)) (appendSafe (cs c148 Lu10d5.safe) (appendSafe (cs c152 Lu10d5.safe) (cs c156 Lu10d5.safe)))))))
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu10d4.safe) (cs c4 Lu10d4.safe)) (appendSafe (cs c8 Lu10d4.safe) (cs c12 Lu10d4.safe))) (appendSafe (appendSafe (cs c16 Lu10d4.safe) (cs c20 Lu10d4.safe)) (appendSafe (cs c24 Lu10d4.safe) (appendSafe (cs c28 Lu10d4.safe) (cs c32 Lu10d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c36 Lu10d4.safe) (cs c40 Lu10d4.safe)) (appendSafe (cs c44 Lu10d4.safe) (appendSafe (cs c48 Lu10d4.safe) (cs c52 Lu10d4.safe)))) (appendSafe (appendSafe (cs c56 Lu10d4.safe) (cs c60 Lu10d4.safe)) (appendSafe (cs c64 Lu10d4.safe) (appendSafe (cs c68 Lu10d4.safe) (cs c72 Lu10d4.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c76 Lu10d4.safe) (cs c80 Lu10d4.safe)) (appendSafe (cs c84 Lu10d4.safe) (appendSafe (cs c88 Lu10d4.safe) (cs c92 Lu10d4.safe)))) (appendSafe (appendSafe (cs c96 Lu10d4.safe) (cs c100 Lu10d4.safe)) (appendSafe (cs c104 Lu10d4.safe) (appendSafe (cs c108 Lu10d4.safe) (cs c112 Lu10d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c116 Lu10d4.safe) (cs c120 Lu10d4.safe)) (appendSafe (cs c124 Lu10d4.safe) (appendSafe (cs c128 Lu10d4.safe) (cs c132 Lu10d4.safe)))) (appendSafe (appendSafe (cs c136 Lu10d4.safe) (cs c140 Lu10d4.safe)) (appendSafe (cs c144 Lu10d4.safe) (appendSafe (cs c148 Lu10d4.safe) (cs c152 Lu10d4.safe)))))))
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu10d3.safe) (cs c4 Lu10d3.safe)) (appendSafe (cs c8 Lu10d3.safe) (appendSafe (cs c12 Lu10d3.safe) (cs c16 Lu10d3.safe)))) (appendSafe (appendSafe (cs c20 Lu10d3.safe) (cs c24 Lu10d3.safe)) (appendSafe (cs c28 Lu10d3.safe) (appendSafe (cs c32 Lu10d3.safe) (cs c36 Lu10d3.safe))))) (appendSafe (appendSafe (appendSafe (cs c40 Lu10d3.safe) (cs c44 Lu10d3.safe)) (appendSafe (cs c48 Lu10d3.safe) (appendSafe (cs c52 Lu10d3.safe) (cs c56 Lu10d3.safe)))) (appendSafe (appendSafe (cs c60 Lu10d3.safe) (cs c64 Lu10d3.safe)) (appendSafe (cs c68 Lu10d3.safe) (appendSafe (cs c72 Lu10d3.safe) (cs c76 Lu10d3.safe))))))
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0 Lu10d2.safe) (cs c4 Lu10d2.safe)) (appendSafe (cs c8 Lu10d2.safe) (appendSafe (cs c12 Lu10d2.safe) (cs c16 Lu10d2.safe))))
end Lu10d1
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0 Lu10d1.safe)
end Lu10d0
end CompactFront

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
theorem final10 : ¬Possible full target (MorningSuffix.rootState 10 2) := Lu10d0.safe 0 _ (by decide +kernel)
end CompactFront
theorem lower : ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2463655914125195776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 13 ≤ s := MorningSuffix.exactLower CompactFront.final10

end PEqualNP.Outside.V_meta_127329__k13
namespace PEqualNP.Outside.V_meta_127329__k13
namespace Upper

def fn (x : Fin 6 → Bool) : Bool :=
  (2463655914125195776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [16, 11]⟩, ⟨.and, [14, 17]⟩], 18⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper13 : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end Upper
end PEqualNP.Outside.V_meta_127329__k13
theorem PEqualNP.Outside.V_meta_127329__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2463655914125195776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2463655914125195776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127329__k13.Upper.upper13, PEqualNP.Outside.V_meta_127329__k13.lower⟩

