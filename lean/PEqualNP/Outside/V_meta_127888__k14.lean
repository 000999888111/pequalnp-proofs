import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127888__k14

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
def target : Nat := 17330115871674728543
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
private theorem rootCert : Matrix.binateClique roots roots 10 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 11 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 10 u).words roots (rootState 10 u).bin = true := rootCert
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 10; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [32,36,37]) run (by decide)
    have two : successiveDrops target 0 [32,36,37] = 2 := by decide
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all
theorem exactLower
    (eleven : ¬ Possible full target (rootState 11 2))
    (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 14 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  apply eleven
  exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩
end MorningSuffix
end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
def book : Codebook := ⟨[], #[0xb,0x7,0x13,0x2592002,0x23,0x2692002,0x43,0xf,0x1b,0x83,0x71a692,0x33,0x334d002,0x103,0x63,0x17,0x87,0x27,0x2b,0xc3,0x47,0x10b,0x8b,0x4b,0x183,0x53,0xa3,0x107,0xdb6592,0x2f,0x143,0x113,0x79e592,0x203,0x93,0x114d20a,0x1f,0x5b,0x3860802,0x904512,0x123,0x4f,0x3b,0x67,0xc10506,0x9b,0x20b,0xb3,0x124d106,0x8f,0x73,0x334d202,0xe1a692,0x37,0xe3,0x163,0xc7,0x11b,0x1c3,0x133,0x334d102,0x1a3,0x303,0xd3,0x213,0x57,0x718502,0x6f,0x223,0xcb,0x187,0x97,0x18b,0x28b0c12,0x193,0xab,0x243,0x3f,0x283,0x6b,0xcf,0xdb,0x74d002,0xcb2592,0xa7,0x207,0x10f,0x403,0x2512002,0xb04512,0x12b,0x239c512,0x164d002,0x1b3,0x804512,0x14b,0xb0c802,0x117,0x334d20a,0x334c512,0x7b,0xdb2592,0x709002,0x1e3,0x334d106,0x369e592,0x153,0x77,0x127,0x234d002,0x3492002,0xeb2692,0x19b,0xe18506,0x154d20a,0x217,0x861002,0xfb6592,0x383,0xaf,0x5f,0x70a692,0x364d002,0xeb,0xbb,0x9f,0x21b,0x359e592,0xb4d002,0x2aba692,0x719492,0xf3,0x343,0xe7,0xb0c512,0x233,0x2bba692,0x904802,0x334c502,0xc1a692,0x173,0x263,0x512002,0x161a692,0x1cb,0x15b,0x2a3,0x323,0x2c3,0xa08802,0x35b6592,0x3b6c802,0x506192,0x334d012,0x28b0512,0x13b,0x313,0x307,0x30b,0x22b,0x2ab0c12,0x234d106,0x718512,0x1560802,0xeba692,0x165c70e,0x124c506,0x114c70a,0x712002,0x253,0x227,0x147,0x20f,0x12f,0xe0a692,0x70c802,0x124ca0e,0x1d3,0x1a7,0x18f,0x155c70e,0x234d20a,0x29b0802,0xc12002,0x28b2592,0x124c70e,0xf7,0x157,0x167,0x1c7,0xef,0x197,0x1ab,0x14f,0xd7,0x1104512,0x1209002,0x29b2692,0x39f3492,0x3af3492,0xd60802,0x708802,0xcb2692,0x2591002,0x35f3492,0x75d492,0x70a292,0x369c502,0x1af,0x17b,0xfb,0x16b,0x293,0xb7,0x90c512,0x2ab2692,0xc1870e,0xb0c71a,0x29b6592,0x34b0802,0x161870e,0x511492,0x70e34e,0x3a60802,0xf60802,0x2691002,0xe12002,0x334c802,0xfb2592,0xf1a692,0x2960802,0x3592002,0x2960512,0x1cf,0x1e7,0x1bb,0x1b7,0x16f,0x15f,0xbf,0xdf,0x11f,0x7f,0xe1870e,0x34b0c12,0x154d002,0x334d00a,0xe10506,0xa0c512,0x2610506,0x1410506,0x39b2862,0xe7964e,0xc71492,0xe71492,0x70e392,0x39b3492,0xa0c802,0xcb2892,0x3960802,0x2bb0802,0x35b4502,0x2ab0802,0x28b2692,0x259100a,0xa0a692,0xb0a692,0x15f3492,0x25b0802,0x9b2592]⟩
def extraWords : Array Nat := #[0xffffffff,0xffffffffffff0000,0xffccffccffccffcc,0xffaaffaaffaaffaa,0xa0a0a0a0a0a0a0a0,0xf0f0f0f000000000,0xffffff00ffffff00,0x8888888888888888,0xff88ff88ff88ff88,0xffff,0xf0f0f0f0ffffffff,0xffffa0a0ffffa0a0,0xffa0ffa0ffa0ffa0,0xffffccccffffcccc,0xffffffa0ffffffa0,0xfffffffff0f0f0f0,0xf0f0f0f,0xf0a0f0a0f0a0f0a0,0xffccffccffcc0000,0xffffffccffff0000,0xeeeeeeeeeeeeeeee,0xfffff0a0fffff0a0,0xffccffcc00000000,0xfffff0f0fffff0f0,0xffffffccffffffcc,0xf0f00000f0f,0xe0e0e0e0e0e0e0e0,0xfffff0f0ffff0000,0xff88ff88ff880000,0xffffccccffff0000,0xa0a0a0a0ffffffff,0xffaaffaaffaa0000,0xfcfcfcfcfcfcfcfc,0xff00ff0000000000,0xffffffffff00ff00,0xff00ff,0xffaaffaa00000000,0xf0f0000ffff,0xffffffaaffff0000,0xf0a0f0a0ffffffff,0xaaaaaaaa00000000,0xcccccccc00000000,0xa8a8a8a8a8a8a8a8,0xffaaf0a0ffaaf0a0,0xffaaffaaf0a0f0a0,0xcccc0000cccc0000,0xaaaaaaaaa0a0a0a0,0xecececececececec,0xf0a0f0a000000000,0xffffffccffffff00,0xaaaaaaaaaa00aa00,0xcccccccccccc0000,0xffaaffaaff00ff00,0xffccff00ffccff00,0xffccffccff00ff00,0xfff0fff0ff00ff00,0xffffffffffffff00,0xffcc0000ffcc0000,0xfffcfffcfffcfffc,0xff,0xaaa8aaa8aaa8aaa8,0xffa0ffa0a0a0a0a0,0xffaaffaaffa0ffa0,0xffffe0e0ffffe0e0,0xfffffff0ffffff00,0xffccffccffccff00,0xfca8fca8fca8fca8,0xffa8ffa8ffa8ffa8,0xf000000ff,0x1f1f00001f1f]
def fu11d0 := pageBank extraWords 13 1 8 #[0xfe]
def fu11d1 := pageBank extraWords 12 20 14 #[0x43f87fe63f8efe0ff84fe8bfa1fe1bf95feabfaefea7f85fe23f81fd,0x13e83f60bfa3fe]
def fu11d2 := pageBank extraWords 11 97 21 #[0x202fd006bf4403f2181f5080be8e07f4e03fa181fd100fe8c05f5503fa281fd200fe8047f4049fa00afd,0x15fd00aff8509f4283f61417f4617f870bfd105fe182f71c23d8805fc808fe203ff3023fa211fc406fe,0x5417f2a43f950ffcc15fe88aff2a1bf8061fc01bfe01a7b540fdaa0ffd703f6019ff00bffa909f5487fe,0x1bff005ff806dfc202fe4027f3013f806bfc025fe006ff0027fa10ffc00bfd1c37f0c0ff8609fc012fe,0x181fb0e0af8e057c01ebe4013f00e7f8033fc807fe00e7f463bf803dfc00cfe01c7f060bf9007fcc03fe,0x4027d3013e8e09f5284fa8427d0c13e9209f4182f6401fb320fd9807ec703f6ec1fb2e0fdba07ed083f6,0x202fa]
def fu11d3 := pageBank extraWords 10 168 28 #[0x883fd00884fd00a91fd00888fd0120efd01205fd00504f900503f500507bd0070abd00503fd00504fd00a8afd00505fd00508fd0003cfd,0x1801fd00d81fd14201f914181f5141017d1c281fd182816d38401f5201017d20381fd203017d20281f900884f900883f5008827d00887fd,0x381013d00c81fd00e017d00601fd0c1017d00b817d101017d00681fd00481fd1c3017d181817d182017d00901fd541017d54381fd543017d,0xd04f900d03f500d03fd00d04fd00d15fd00d08fd101017938201f9182017948201f90c1017564181f538181f55c1817518181751c1013d,0x18284ea14182f618283e600585ed1c282be1c305ee00608fa00688fa38402b620382be00588fd20386fe20282fa20385fa20305ea00026fd,0x686ee00486fe00c12ee00902fe00906ee00031fe54382be00a8bfd00d82fe00d86ee01787fe01e83f201583f20001ffd14202fa00485fa,0x402027e00020fe0003ffe0002dfe012827e0002cfe00682fe0003efe00482fe00809fe00c09fe005827d00587fd00583fd00584fd00606ee,0x403823e00e07be0191ebe00f07be00602be00041fe00032fe00014fe00027fe0000ffe00016fe00040fe0118cfe00013fe00b827e00b907e,0x401827600a03f600e03f600f03f600603f600042f600013f600983f65c182765c8037600709f600583f500487de00c82be00014be00027be,0x1684fa942027a0002cfa01604fa00044fa00043fa00584f960904ea48202fa48304ea01884fa00683d664182b600a03b638182b600f03b6,0x1384ba38202ba402027a01384fa00e04fa00b04fa00604fa01004fa]
def fu11d4 := pageBank extraWords 9 141 34 #[0xe140ed405c50375000322af400060abd0002e29f400068afd0001427f400090afd015141ef4000d8afd00a0a13e4028283f500a0e16f4038508b500a101ef4028405f9,0x4070404f501c3017d4050405e501c281f94060a05a4044202790110609d405c883750110e08f4000b917d0110809f4000889fd0004833f4038504b90121413e4064503b5,0x90c05f40481017d0120c05b6a1c1013d01b0405f406c3016d2840405e4024281f93050805a4a0c10175305060594e141013d3860a05b4030401f900d1007e5c2010135,0x2605d404c1817500e1207d4024381dd0190404f4000a013d01c0e04f40301013d0002805f4000781fd0002c07f40009817d00d0405f40241017d00c0c05b40343016d,0x4c1ef4000d09fd0000117f5c101013901c0805e4058201f900c0807e6410101799060805a4034181d5c830404d4050181357030404d40501817501c0605d4030181f5,0x90c17a802c283e50002617d802c2826d00b0e17b4030402ba0001e23e8034402fa00c101ba8034406ea00b1017a501c282ba4070c17a8000046fd0004c13e4001303f5,0x2e2df402c2027d0001627f4000786ee0002c1bb8024386de00000a3f400090bed000362fb4000f84f90003e09f4000f87fd00b0a13a4024385da0004017e8024282fa,0xc060ad8000a13b60002641d8038482b600b0609d405c5837500d0c0f18030303e6000182fb400068bed0090e0a78000a103e0001e0af8000b02be0000077f802c3823d,0x689da016080ae8030202ba02d0809e8000609fa00b0809e4058304ea00c0c13a8001404f90121613a4001012fa00d060b5805080336]
def fu11d5 := pageBank extraWords 8 76 40 #[0x80e18281690005088335000009917500000a113d00058504b900030504b900034503d500030503b500038509b5000284879d0000078abd00000b0abd00028485f900030508b900034508f901420385b9,0x121c1011d0003c1013d000581013d0003c3016d000583016d0121c3015d0121c281d9012141017901218281690004c2817501820101390003c401f901a2010179018203016901a203016980e1410139,0x161c2822d00034588e90003c402ba0003c406ea00034481d902c1010139018101013900030481f902c1820169018182016901a0c101550180c10135000509813501c241013501a18181450181818165,0x50990360000098cb600050583350000098b75000305822d0000078bed000345826d00000e879e00000a0b3d000014027d0007c202790007c3823d0002c485e90121c2829a00000e85fa0121c305ca,0x58584e900000789da00034482da00001016ba0000100cba00030482ba00034486ca00030486ea000a0202790242c2026900034583c50000098dd6]
def fu11d6 := pageBank extraWords 7 25 40 #[0x3c481d901a2410159018241013901a243014901824301690004c681550004c6013590e141011990e182814901e201013901e2030169000509913500034509d900030509b901424385990003c508b9,0x34589c902c2c202290003c4829a00000e8dda00000e8cba0003c486ca0005098b350003c5822d000743859a]
def fu11d7 := pageBank extraWords 6 4 33 #[0x747cd789040467c486029203c50999]
end CompactFront
end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d0
def R := chunk book fu11d0 fu11d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d1 i = some t → ¬Possible full target t) : SafeN fu11d0 i n := chunkSafe later ok
end Lu11d0
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d0
theorem c0 : R 0 1 0x3de088120800e0780add006e93dc073da06808063a2e8ba0e83d805824f581409bd404004f4802030008520681a0681a1893a0691a0a961b7 = true := by decide +kernel
end Lu11d0
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d1
def R := chunk book fu11d1 fu11d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d2 i = some t → ¬Possible full target t) : SafeN fu11d1 i n := chunkSafe later ok
end Lu11d1
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d1
theorem c0 : R 0 4 0x992649da5ea527e9d2649929ab5a5e1027e9fa6cc6a6c9926cb2264cdb06e92d4b526e9baba9ba7610a6cbe2761ca74a527aa527ad8a94a82749d27aa8a74b3ace8520681a0681a1893a0691a0a9620a82a89b50360c034a502e9faec9d27a9faf69eb629fa86ea032ea27ebb328c93769fa7ab235222338b5326c2038c9b380ea7abe3381baeca5294a82a2bb01ebb27aa8aec148088520681a0681a18a4a0691a0a9820a82a9d9b82a08a7a080289d2ce9b2749b274a8a6ca6b2409b2809274c682cca26cc6274b231aa6b08c22749babac226eaea74b23261b274b3b24bb01e9ea74a8aeca8274b3ace01a1481a0681a068624e81a0682a5881a06a9ec8852c805b36852f88e2e0032a2853208e2c8852ce852c8902f8052a2a8af604b06c1b0681ac886322c8ba604018c600e06b1881b3693320b8008b82ba81ae01a00602b0681b208630681ace8626b = true := by decide +kernel
theorem c4 : R 4 4 0x25294aac98a52a1aa0a3252a52529886698a52a1a62a1a5223a8e9c25aa2aac94aeeab2eeab086b086427a72188b4a3262a502e98a8cc2a62dea94d8a62c8020152e00320681a0681a1893a188620691a0a962939b85e15a7a1505c9d2ce9b29a9d26c9d26cc905aca058ca2869b3189d31aca26cceb3aceaee9baba9d26eaeb3c9babace8509eaa09d324bb27a9d2ceb380a8520681a0681a1893ad0b420691a0ab8a7595a56b62a8a327095a9aa1a7495aa812a709c270b5a569c2d69588ac2898a2a6cd5b569c2d813270eaad81fabe9baba9c28c9c30aa32a0bb28c9d2ce9d28aa8a74b3b208e20681a0681a1893a0691a0681a0a9629d9aa6a9aa6aa3a829c2d69aa56b5a6aa6a6c9aa6a9aa82a0a56b5ad6a7a64a0a8295b5412256b5a6a1ea9e9baba9c378a3a56b5a8ea82eca3a749d29eb227ebdaf68520681a0681a1893a0681a0681a0a96289 = true := by decide +kernel
theorem c8 : R 8 4 0xb0884b087ca3a9ab0a8e19082b604ca3aa09ba5eb9a9ab9892b0ae6d5080d5048b98a8cfb0eb6364c3aee9bace9dabab633ab6384c2ab4ce380b637ed48a0c233a9baba9baba0421481a0681a0681a068624e81a0682a58aee721e2721c25aa6a72968621da6e97a7610a5aa82fca6a5ac8a72bf33e1d26ec3b0ec8a5ae0b3c18276bba6eb3a76aeab4cf276ce3209daa2d926ec23380ead4e026eaea6eae80e8520a82a0a82a0a82a1893a0691a0a82abb92248922f0bc2ac98ad8922769224892248bc248f8afaf823a98a6ab9a5496a3aab26ab0aa095272a823abbaacbba6aeaac2a837edf254be272a82e0df2d8ab030ab02215b368520681a0681a0681a1893a0691a0a962b194a52ab26298aa094a9a98a52a3252a52529886a98af094a8698a52a3a7096b52ab2fa94aeeab252b0b5228272c20b6a52a00f03e98aa0a32a0c2a9498b24c92e08520681a0681ac4b1218c3206b920a96289 = true := by decide +kernel
theorem c12 : R 12 4 0x23aa6a3aa1a62bea3aa1a70c2a3aa6a7e1123aa6a3a8e89698a5294a86a82708ea7e8ea52242528ea8295a4aa7a628ea8e208ae968762fa7094a7e94828172a2012a28520681a0681a18ada0691a0a9827f922f0920949224827248920662404a920409223ad6b58a1a6ade2e624a54cdafcc8a48beafa8eb589aae6952fc8eb589aae6d6a54bf35ad506a0cb580985a0521481a0681a0681a068624e81a4682a589fe3aa1a3aa1a3a8ea6294a52a1a3a9c23a9fa3a98afa8ea869c286c2be48ea869fa86d8b7c8ea8694b5894a86bc28295a4acfa628ea8e200aa968742f27094a7e94824162a2852a20720681a0681a18b1a0691a0a962a79aad69aa9a9aa6a26ae62327095a569ab1a9aa82beae624a56de256a1b1ac630ec6282b9a5695a56b5ad6a7b0ed52a895ae62a33ec38ba95a70ca270c682cc68128e20681a0681a0681a1893a0691a0a96289 = true := by decide +kernel
theorem c16 : R 16 4 0xbb8c02e2a0a82862d0beaeaf6e0b82a835add8bcae8ba2cae0aeae0e1364a8b80dd2ba2d81a8520a82a0a9820a82a18af20691999bb8b0292a0a8286278aeaeaf6288aca835add8aac8ba6df8a6aeae0e1364a8b20dd038de8188520681a0691a0681a18aca0a96199922fa9209494aa08ea8695a9ab384e9229a993189229a9229aa6a48922528e89695a4899248922482723aa1a3a9aa6a26a54953368ea3a9a8842c2541e0c095a520da520a85eb2000b201681a0681a068624e81a4682a58aee48a6a4825262a8252a1aa8c2a48a6a5e11a48a6a4892248bc2f098a52aa24897a48922488ea529a88c9524a8ea8698a6aa3a869525aa1aa89883498a7a9eaf800af88e20681a0681a18e1a0691a0a9827f = true := by decide +kernel
end Lu11d1
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d2
def R := chunk book fu11d2 fu11d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d3 i = some t → ¬Possible full target t) : SafeN fu11d2 i n := chunkSafe later ok
end Lu11d2
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d2
theorem c0 : R 0 4 0x89a148982ea62148f2389f02a8c2148c2748e23889a148c21489a408c25e8521489a54902408f02c8c2308c2260c23089a6c8c26489a548c20689a18a729c8c2269ba9c89a6e8c264a604ea7206a624c8c2748f27c0a23c8c25e9f25a9f2069f08a8c2849d23081a30862748623081a308623081a6481a308625e863dd92a4a08a7296a5a93ae092a9092a7a92a4a81aa29682096a4aa5a8a97a7e97a0692a189ca4aad01e092760702697a069ca4ca425a9ea5a96aa09381806a5e81a908625e81a7a8623995254952f8852549ca5aafa549ba5495206852549524a96a9e05a6497a6481a548624aa8a72a7ab4a8a649daa29524cbe2be9c8149ca7681a72a8308c226481abe8626481a6e862399529a852549525496a4a8528a9526c9525481a149525403a4aa8a4aa7a9e03264992d695218a6a4a92a9e028109900804a6481a549328a9680496a5e81a5aa800201a6481a8a99ac899a6481a6c9e275 = true := by decide +kernel
theorem c4 : R 4 4 0x85a148585285a768521485a549024085a1485a38a00488fa1489a3885a14872768521485a4a9024085a5485a5e85a168ca3e8721c8725e85a5a8720a85a18a00468724a89a748726e8720a9920685a189da188ca8087288a521c97b128720a85a4c89a80a203a8d2d4a220aa00c289a6e89a6e8720a89a188720a97a0a872189da1903e721327296aa29ca149685aad2909da949da5abf25ac8afc852fc8e33e12862c38481bb0ebf33c9cb260ca729daba9cb66cf2389ca14c9a149ca409cb668502a10276cf276c9a2f89a1489844972148aa38970408aa148c274a337a89a54852148c23889a148c21489a408f0428c22a8c24a89a6c8c2268c2268c20689a189725c9724a89a6e8c2269ba8089a6ea02069724c9703c8f25a8c23c9f23ca0206970b08c206992068c2189d2188c2849d23081a308623081a308638d8d2148d036a2214942389427ac98328d2149f2388d2148f2148d24a902408f27a852148d24a9024094034942348f2308f2968d23c992341623c81a34862888d298a7038a62880ea3c992881429881a889327c94250ae3108f206942949e8989f0289f23c97a7c0fa3c81a7c8623c81a5e81a3c8623c81a5e81a3c9ea7a293f1 = true := by decide +kernel
theorem c8 : R 8 4 0x254852548e25ab824a8528ab22388e2548526c852549026481a14952541824aa8a4aa7a9e17a649931899206952c892a4aa78561aa641487299254a2a5a0da5a97a5a3202e11264a2a649b2578425485214842548e23884214842549506084214842388404c842148ba388421487214842408424a8424a8929e8905c85a6485a5e85a069920684218952188432cc0210842248921685a1681a6481a1086210842248924a85a1692a1681a109322e840348421681a103182c10a1681a2e8621681a1c863b58929e8e2388925485214892388929ea785e89214892388b2908ba388ba388921489a1489238892548905c8ba8a8ba4a89a6c8726c8ca069920689218a7a18892248ba2e8bafee22328723281a8e81a248622e8ba2e890668ca1c1c23281a249322e8b2308b24481a2c9c2260c2268ca068ba188ca0689a18efe248522415a24ad33e152249521485224852248e25c12a2a8522ead2388e22492a1485226852249022495224172248922e8aa2ea5a2419a328723281a248622eafa1c92a269d21c9ba3281a6481a24862b48622e9722ea5b2a8ca88b523281a249322ead234a429c9728081a5c312269ba269ba3281a5e81a2e862b48623281a268640f = true := by decide +kernel
theorem c12 : R 12 4 0x8f0868c2308c08289a309d2268c2268c2268ea9c2123089a3089a6e8c29824a3092a988c23c8c23c9ea309f0908c27c282309d2308c23094a8a8c2309ba748c2309fa6ea68288520681a0681a18a4a0681a0a82a0681ab192a4a9ca5a96a4e92a9092a7a92a5e8624a81a5abf25a93af892a96a2a5ed4a4a862a29ca4aad07a1f2761e07e97a069ca4ca425a9ea5a96a06938741da5e81a9099aa299a5e81a7a9e2a29e26192a14928729ca1492a4096a1492aa6a406ea2a149baca92a1496a5a96a4aa5a8a9787097a0a92a181b2769ba7697a0a9ca18a5abe97ad4bda5e82a5a9326ea429482a904ca5e82a6e8624d92a149286a9c86492a1496a1492adea4062a2a149ba1492a409686896a4aa5a8a97a7e97a0692a18ad2be9ba7697a069ca18a5abe97a94bda5e81a5a93038a429481a904225e81a6e8624d = true := by decide +kernel
theorem c16 : R 16 4 0x8221c8225082208232088208890a0ca220883208832108220e83230aba268322682280872768323082280872648321089a548220e87248822509420caba0c8228083208a020c8420883a0caba0c8228083208a020c84208a028841a0ca2208ab8848220c8420883a0caaa880b21481a0681a0681a068624e81a0682a5881a06fee0c8720c89a0c8321284a1289a0c84a2683212832128420c83a1a9420c89a1289a269b20c8721289a309d20c8721289a269b20c83a1c8ea12aba1289a3484a0c872128328884a108320e84a0c84a0c8d2128328884a10868ca84a2684a1289a1284a1084a0e84a2089a30852301d20681a0681a18b1a0681a0a9620681be782208822348721a84a0c9420883208832108220e82208822348221c9426c832128320889a0c82244832108220e83212832088fa0c8223e832108223e8323c84a3c832268223e8725e832268223e8725e8321089a548223e94294832508221a8c208832108220e83236942988520681a0681a0681a1893a0681a0a9620681bf184a1286a1a84a268d21a8c21286a1286a1084a0e8688886a1289a1a89a128721a84a2686a1289a1a8421283a1a84a3c86a3c90a5086a128f21a84a3c86a10908bc86a3086a1a8c23020a1a86a1086a0e86a3089a6c86a3486a2686a3486a1089a4a86a0e9425286a368c27c0aa0681a0681a1893a188620681a0a9620681bf1 = true := by decide +kernel
theorem c20 : R 20 4 0x2328ca3e912308ca348ca3a8d2328ea7e91094912328d2268d2828ca348c8c08fa3e9423c26a508f89e8d23e2fa3091234912529c234912529fa9a8c0828c2348c27a0ca0681a0681a18c0a0691a0a9820a82a9385a6485a168588e89a3e89a1c87216872168ca169da1c9ba16872169ca648ca808721c872169ca1c9521689a3489a169ca1ca010a89a6e8ca1c898308e20681a0681a0681a1893a0a96206da261822508225084a30832268321c89a6c8221c832268221c8321c89a6c8220e872488221c8720882212832988321c8220c8220c8420883a088208c832268320c822168708e8320885a1c9da0c8420883a1c9220c8320c822168320885a0c8420833a0c87208848868220c8420883a0c8721c898028982e81a0681a068624e81a0682a5881a0708e0c8720c89a129420c89a1289a269b20c8721289a309d20c872128422692a0c83a1c9220c8329884a1284a268d21289a0c84a0c84a108320e84a4284a0c84a0c872128321c84a108320e84a0c84a0c8d2128323484a10868cc84a2684a1289a1284a1084a0e84a2089a30062308520681a0681a18ada0681a0a9620681be7 = true := by decide +kernel
theorem c24 : R 24 4 0x2048fa048c2048ca449fa048ca128ca309fa048ca088ca34b52048ca088ca349fa0483a328ea048ca3281204812328123284a048220483a088ca0483a328ea04810968124481208832988221e8123282210812248c8f6812048220c27208810a282210810d284a048120e8421221a128221084a1c8d0048d03681a0681a068629281a4682a6082a0b106048ca048c204912449fa048ca1a8c2048ca088d20483a328ea088b2349fa0483a4494a048120491244812448121a812088120e8222c8120e8120481204822128221e812088420439a04912048221a89a088122c822108122c86a048120e8421a8c21a8221086a20940149423881a0681a068629281a4682a6082a0af7604912048c204810968120481094812ae812088120e8225c8120e812308123282230aba268221e8d2c281244822108d2548125ca00ec812449120481208aba0887a04822108125c81204822aea62088125c822108125caba048120e842ae212ae82210abaaa0d21481a0681a0681a068629281a4682a6082a0af260481204912448123e8121a812088120e8222a8120e8120481244812808fa9481204822128221e8120884204972048120884a3c822048aa08842048aa048fa048ca08942128f23c9b2088d2048aa3ea420884234952048aa3e3421a8120483a1086a3086a088421a8da888520681a0681a0681a18a4a0691a0a9820a82be7 = true := by decide +kernel
theorem c28 : R 28 4 0x24892248922528ea5692264922489223a8ea6a9aa549523a8ea6ab08a69527a4da70a1a529fa529ba6eb221481a0681a068630c81ae482be67061685a1685a448ca2685a1c992169221c992169221685a328ca1c8721c9aa169521c95216952328ca1c872768726a85a7a8725485a768c27e912349fa44922349fa4494a269ba269ba269b2269ba6c8520681a0681a18c3206b920a82a0a82af78a8a28aa2c8ea2a8b22a27a2c8f2348fa908b2569723a8b22a9723c8b23ca223e92a5c50a2a8aa3a8f2749422a8aa3e9f2748fa4a8aa8c8f22a8fa5e8f27a0ea1482a0a82a6082a0a8629281a4682a0a9fe50272508d23c89a3c26a348f2349b23c97a3495a888d230a623c8d23cd5a268f24aa21168f2508f27a9423c96a509ca3c9423c8c2748f24a8c2749e9288f296a58388520681a0691a0681a18d020a9820a82a93 = true := by decide +kernel
theorem c32 : R 32 4 0x21685a1685a448ca2a85a1c85a488726485a4885a168ca328722c872168725485a728ca328722a9fa1c85a5a8725485a5a8aa448d2448d27e912528f22a8fa4a8aa6c9ba1481a0681a068624e81a4682a5882a0aa76328ca3e912449fa328c2328d2328ea34992328ea442aa448ca3489a3492a328d2548cab48fa329423c9ea508fa7a8d2548f8da8c2448d244922349fa4494a309d2308d24a8c26e9ea1481a0681a06862b681a4682a6082a0ab16108421084248842108aa2c8721084210842108922c85a1685a4a842ac96aa08aa16872168922a85a3ea2a1692a1098a1c8aa3ea422a9c21c97a1c97a768520a82a0a9820a82a18af20691a0a82a6b80216802168020085a0080200802008020483a1e80232802328021c8021c8221c8121681210872548021085a728021685a0080200802088120484200842169ca0080200802328120484204842008420080208802049720083a0c8020484200aaa1c8520681a0681a0681a1893a0691a0a9620a82ba1 = true := by decide +kernel
theorem c36 : R 36 4 0x922489224894a3a95a4899248922488ea3a9aa6ac1a549523a8ea6aa51149525aa8a5694a7e94a6c9b2c88e20681a0681a18aca0681a0a961c187a1e87a1e9221e87a368821c87a1e9221e87a1e88a2088a8287918a39208921688a168726c85a228da22a0a1e98a248fa9688a8e8da708f2368925a8725ead23881a0681a4681a06862b281a0682a589fe0288a0288a0280a2280a0280a0280a0e83a0080a028a2028a20287a289aa0288a0287a289aa0287a223ca008ba088720288a2280a0280a1e80a0287a0287a223e2008220280a0280a1e80a1e80a1e802088ca0280a0288a0283aae80a0ca220280210832888ba3881a0681a0681a068624e81a4681a0682a58f261e87a1ea0a1e87a1e8822888a8287a3a8721e87a1ea0a1e87a228a22485a22b62168721688a2888a8287a5289244a7a22a0a209c2988822492a1c9fa968520681a0681a0681a18aca0681a0a9626b = true := by decide +kernel
theorem c40 : R 40 4 0x20280a028821c80a0280a3680a0e80a028020880a0280a3480a1c8da6c80a0280a0e80a2080a028020880a0280a0e80a3680a028da008223e80a3680a3680a0e89a3a80a368725e80a2680a368725e802268223e8725e80a3680a0e80a0286a02832369425c8520681a0681a0681a1893ad0b420691a0ab8bbf80a0280a0280a2088a028da0283a0280a0084a0280a0280a2080a2680a1c80a0e80a2080a028021280a028da028da028da0283a028da0280a36802128f2028da362b20283a0280a1a8c20280a3689a6c80a0e8d25280a2680a348022686a3486a368c25c1020681a0681a1893a18862d0b420691a0ab8bb58721c8da208da2089a6c8724889a1c89a1c8d2aa89a2089a3a8727689a1c89a1c8da368da3a872768da1c9da2a8f27a8da8c8d2528da6e8d2308da269ba64a6a269b2269ba6e8983e8520681a0681a18c32c4b1206b920ab8ac58d8ae8da208d8ac882369b2208ea368822a89a36aaa30882308ea203a2308823089a368da368ea36a32368da8c8aa3c9ea368da4a8c236a0a3695a369ba309fa369b230a32748d83c8520681a0681a18a4a188620691a0ab8ac5 = true := by decide +kernel
theorem c44 : R 44 4 0x80a3680a5080a3080a2080a1c89a6e80a0e8724880a1c89a6c80a1c832268221c80a1c8720280a0280aaa80a1c80a0e80a028020880a022ca0289a0280a0e80a168727680a02872008221c80a0280a0e80a1680a0285a0082216808ae80a0e80a0284a028321c8722601a261120681a0681a1893ad0b420691a0ab8bdd80a1c80a2080a3680a2080a208da8c80a0e8724880a2680a1c84a3080a1c80a02aaa0280a028822280a2080a0e80a028020c80a0280a0280a0e80a2880a028020c80a0280a0e80a2080a02882008323480a2080a0e80a0284a0284a2089a2a06a2a8520681a0681a18adad0b420691a0a9838d80a1c80a5080a022ca0280a0280a02a220283a0280a00822028c2028820283a308ea02aaa1c9920289a02872008c208872028822080a0280a0e80aaa80a028020880a0280a0e80aaa80a02aaa008228080aaa80a0e80a02aba02832aaa20428520681a0681a0681a1893ad0b420691a0ab8b8d80a1c80a2080a0280a0280a2080a028820283a0280a00832028da028820288236a320283a1c8ea02882269b2028721288230a32028720280a028822280a0e80a2880a028020c80a0280a0e80a2080a02882008322680a2080a0e80a0284a0284a2089a2a8522a1da0681a0681a18b1ad0b420691a0ab8bb5 = true := by decide +kernel
theorem c48 : R 48 4 0x80a0e80a0e80a0283a0280a0283a0e80a028020280a0e80a0e83a3a80a0e83a3a80a0e838f480a1e80a20802108022c80a0e83a0280a0e80a0e80a0e838fc80a028020080a0283a0283a0283a0280a28802008a20280a042520280a2280a0e8025c80a0e222028404c81a0681a0681a068624e8621881a4682a58f4e0280a028da0283a0280a028821e80a3680a288020280a0e80a2080a0280a028820288a0285a028820288200832028da0283a0288a36aa20285a0e8ea128c2028da0280a3680a2280a3680a208820090a3c80a3680a2084a3c80a028da22a3a0288232a5a00872028fa128f2028da5c12a0681a0681a0681a1893a188620681a0a9640f80200802368020e802008022c8aa12802048aa008a20083a008b200802008022c80224802168120c8122c802208022a8a8b68020e8022a8d8b48021683a3a84a3083236802008aa00892008aa0490a308122c8da12802048aa3e27a0088212872008fa048aa3ea420088232a5a128f2128f2801220a82a0a82a0a82a1893a188620691a0a82c2d8a8b88aa2c8a8b68b22a2d22c8ea3089a3e8b2708aa5c8c22c2ea2a8ea5c3aa3089a309ca2c8aa2aa422a8ea2aa423e8f27a8fa2aa32308aa748fa2a98a628fa568c2d48fa7e8aa8c96af08c2748c0468520a82a0a82a188620a82a0691a0a98301 = true := by decide +kernel
theorem c52 : R 52 4 0x22a34a2a97a2c94a2a8b22a2fa2c9f2308fa2c9c25c9225c3b22a9725c8b27ca7280afa2c8aa908aa3a8fa569f2768fa7e8aa8c96a868aa968aa3e9f2749e9288fa728aa8c9f22a8fa2a98a7c2427c1421482a0a82a0a82a0a8629281a4682a60c063e33a3e98a449223e9127e2f0cc942949125091280922809223ea0106a20ca9428042a88912be94262a023a9426c8fa90a3a869426c8fa9096a869427c9ea509b23ea42509ea3ea4250a52809f0a08fa5094294a504e8520681a0681a0681a1893a0681a0a9633380a0e80a0e80a0283a0280a0283a0283a0280a0280a0080a0283a0e9220283a0e8ea0283a0283a0287a028ca00842008ca0283a0e80a0e80a0e80a0280a028020080a0e80a0e80a0280a028a200802288120e85a4880a0e80a0e87a0480a0880a108520681a0681a0681ac4b1218c3206b920a963a194a52322ac98a6281b6698b6694a86a3252a5252988c698a06bea0694a1898a52a1a8e9c25aa2aac81afa81a52932ac94aeeb08c44227230932a32a081a0698a18a52a081a0698a18a3262a50989888a2c289 = true := by decide +kernel
theorem c56 : R 56 4 0x802108022c8022c8a8d88020e84248802108022c8321c802108122c8fa7a802228423a8020037a008820083a00802008b22a832008122c802228020e8022e8020080200812088122e802288022c8020e8322682220802008121a89a048ba20832008122c8022883234832348f81c8fa1482a0a82a0a82a0a862b681a4682a0afee0085a008b200802008820083a00802008b200832008122c802228022c8a8d48020e85a3a802108022c8322c8725a802168122c8fa908022285a4a8020e8025c802008022c84204822048ba00aaa008b22c2ea0083a0c89a08882008020486a268122e9120c802048b2008a20ca220c89a3e8523e1e20a82a0a82a0a82a18b1a0691a0a82c23842108425a842488425a8423688236842168423a8424884272842108922085a2085a108da8c8da3a8da568da5e85a5e8426296a86892968da168da8a97aa285a54842628da368fa36942369da1482a0a82a0a82a0a8624e81a4682a58b8e10840d684210992368821c842168423a92210922103ba5a40210842248821685a16842109221096a362d2368ea1c95a1697a169921098a5aa1a248da168da8a85a1098a1c8da3e8ca1c872768520a82a0a82a0a82a1893a0691a0a962e3 = true := by decide +kernel
theorem c60 : R 60 4 0x21e87a1ea3a1e9221ea3a1e8da2088a1e8ea2a87a1e9221e3ca1e87a2288222a0a1e8924488aa88da3a88a5687a62a3a868925a8fa5e88aa88da22a0a1e98a248fa969faf688a369f236942948dab48e20681a0681a0681a1893a0691a0a962f787a1e38a1e87a648da203822287a3aa0a1c87a1e9221e3c28e40a1e87a2288222a0a1e8921687a4887a8e88aa88da3a88a5687a62a3a868925a85a5e88a3688a1e98a248fa9688a328f2368725e872b41520681a0681a0681a1893a0691a0a9630183a0e83a4883a4883a0e83a0e88a4883a1683a0e9220e9220e9220e83a0e87a1e94a108420e8ea0e8ea1e9aa1e94a8ea1a109521096a0e83a1e9aa1e94a108423a9faa288ac283a7c83a50942548520681a0681a0681a1893a0681a0a962ed80210840dc8020e8424880210802108022a8022c822108725a802108121085a728020e8423a80210842008421035a0083a0080200800de82200812108020e8020e80210842728020084200892008120485a048420083a10ab2002e20083a088720485a00802048122e8121088a088020428a008920885a0885a160221614a0a82a0a82a0a82a1893a0691a0a82c69 = true := by decide +kernel
theorem c64 : R 64 4 0x20e83a0e8ea0e9220e98a0e83a0e8da0e8aa0e83a48838f483a0e83a0e87a208422c83a5283a3a8da5683a3a8aa7e83a3a83a3a83a1e8daa88422aaa23683a3e83a508da728e20681a188620681a1893a0691a0a962a780a1e878e480a0e87a4880a1e80a1e80a3680a2080a1e88a9480a0e87a3a8221c80a1e80a1e87a0287a1e38a0283a0280a0280aaa80a1e80a0e8020280a0e80a1e8790480a0287a0288a0280a1e80a0e879228020485a0288a0283a088720285a0280a0287a22802048920287a028920c80a0885a0285a2402a2415a0681a0681a0681a1893a0681a0a9645580a1e80a2080a2087a8e80a0e87a4880a1e80a2080a2088a8e80a2287a3a8323c80a1e80a02aaa02882283820283a0280a028821e80a2080a228020280a0e80a2880a0280a0280a2880a288020880a2080a0e8322680a2080a0280a288a20086a3480a2080a28832028323480a208a81e8aa1481a0681a0681a06862b681a0682a6103e0285a028820280a028820283a0280a028820280a2080a228020280a2087a8e80a0e85a3a80a1e80a2080a2088a8e80a2285a56832208f28c80a1680a0e80a2880a0280a2087a028a2028a2008220288220a320283a0c89a028820280a028a2288021a8d202882028a20c80a0c8d2028822a8522a1ea0681a0681a0681a18b1a0681a0a96423 = true := by decide +kernel
theorem c68 : R 68 4 0x20e8ea0e9220e8ea0e83a0e83a0e8ea2883a3283a0e9220e3d20e94a0e8ea288ea56a6a0e8ea329920e8ea0e838fc83a3a83a1e88aa884224a5a0e83a1e8591a8421651a2883a3283a1c8724a16a4a2020681a0681a1893a0691a0a962e380a1e87a6a80a0e87a4880a1e80a1e80a2880a2280a2280a1e8022c80a1e80a1e80a0e80a0287a0287a1e80a0280a028020280a0e80a1e80a2280a0e8221680a2880a0280a0280a1e83a008120288a0280a0283a008122480a0284a028223e80a2405a248e20681a0681a0681a18e1a0691a0a983a187a6a87a4887a6a87a6a87a1e8a22288a1e8721e87a48878f288a5688a3a88a6a95a9a87a6a8726485a6487a82878f888a5688a5688a6a95a1e9aa24a7a1697a2288a2287918892169ca228a2988a21c9da1ca7a3881a0681a0681a068624e81a4682a58c7e24952248ea24890f6970e68b8c089298892328925c9225c3b22ea2a248ea9895a889da32ad27ea1a249522e9722ea7a248ca888ca96afa2497224a028845a8097142a622e8ca2ea6092a60589a20a82a0a82a0a82a18a4a0691a0a982e3 = true := by decide +kernel
end Lu11d2
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d2
theorem c72 : R 72 4 0x83a488ea9a83a0e83a0e8ea5283a288ea0e8ca0e83a3a9220e83a0e8a20e8ca0e83a0e3fa0e94a0e87a22b6210892b483a0e87aaa47a103794a8a20e8ca0ea62aa92a149282281a0681a06862b681a4682a58a4e0e94a0e8ea2292256a6a0e922169da0e9220e83a0e83a0e83a2283a1683a0e83a0e83a1e87a108420e83a1e87a3a842108ea2283a3083a5094254002548e20681a0681a1893a0691a0a9625787a8287a4887a1e4121e87a208a22287a1c87a22b62168ea1c992169921e87a228a222a0a1e8921688a2088a1eab22485a7288a3289a32872768705c8520681a0681a0681a1893a0691a0a9626180a0e83a4880a0e83a3a80a0e80a0e80a0e80a0e80a2280a0e810aa80a0e80a0e80a0e80a0283a0e3fa0280a0283a0e80a028020280a0e80a0e80a1e80a28802108022e80a0e83a0280a0280a008020280a0280a228020088a0280a0480a4280a10082108520681a0681a0681a18ada0691a0a983a1 = true := by decide +kernel
theorem c76 : R 76 4 0x2288a2368a2208a22895a708aa2888220882288822895a20a0a2846a2c89a368a236a3a2896a3c8da208a2a8882828a2a88b2309b23c26a208aa5e88290a406281a0681a4681a06862b28621882a589d60e92248bc20e83a489220e83a0e88a4883a1683a0e9224883a0e83a0e838fe88a0e85a0e83a3a83a1e87904842109ca0e83a1e87a3a842108ea22838968388c2ca5403a541820681a0681a1893a0691a0a9629387a6a9aad687a1e87a2888a229aa5287a1c87a1e9aa6a87a1e87a2888ad888a1e8721e87a1e4122295a22872169da2288a228792289216532228a2988a21c23a1ca780ca785e81b6a81a06b6a4e81a46d0a58a4e6a9aa8ea0a7095a569aa6c9aa823ea5695a56c1a6a9ba64aa2a895a8e4829697aa295a709d2709b3069b2f68e20681a0681ada93a0691b42961cb = true := by decide +kernel
theorem c80 : R 80 4 0x842108425a8423a842108a2228a22285a108423a84256842108922285a2285a1085aa89d8a88425a8da7098a168422888a2e8f25e94228afa1481a06b12c481ae481a06863ac82a5890e0e8390e83a3a8ea0e83a628da204321683a0e94a0e83a528391c9892483a0e87a208421087a1085a5e8420e94a0e98a1ea3a36aa21096a1096a1e8da108aa8e942369c86481a0681a4681a0681a06862b282a58a760e83a0e94a0e83a5283a3a83a0e8822885a0e83a62ab20e83a5287a288421087ac2842168420e94a0e94a1ea0a28aa21092a10a5a1e8a2108b282a222096a1481a0681a0681a0681a06862b282a589d62489224892208a22ea5a248ea208a232892248922e8a22e94a2495a328a2328922e98a8ebc224aa236a3a62892328922094a70892a8882288b2309b2329c27629a2ea5a3c882908520681a06b920681ac4b1218c320a962bb = true := by decide +kernel
theorem c84 : R 84 4 0x88a3a88a568826288a3a8a25288a568d27a88a3a88a2247a20432228a2228a2569c22c88a288a22888a2888a2e8722088a348822888a2e89a648d228a2824a2a1481a0681a4681a06862b682a609ae0e94a0e8ea0e8392683a0e83a0e8822885a0e87ac28425685a768424a83a62ab20e83a1e8a2108421e842169da1087a208425cb0a34880688520681a0681a0691a0681a18aca0a9624388a4a88a5688a22882228a2228a25688a2c88a2095a62a1a2295a2894a2295a3495a7ac2a2292a288a22888a2895a528ba808828c88a348822888a2e89a648d228a2a14a287c81a0681a4681a06862c682a58a4e0e94a0e8ea0e8392283a0e83a0e8822885a0e83a4898a9a83aac83a3a94a0eab21eb0a1095a169da1092a0e922ac83a0e83a1e8a2108421e842169da1087a208425cb0a34880668e20681a0681a0691a0681a1893a0a962bb = true := by decide +kernel
theorem c88 : R 88 4 0x2288a2368a2208a2209c2288ea208a23c8a2208d2208a22094a2895a208a22c89a369ea8e4d22896a369ea288f250882528a2a8882288b23c9b23c9c25ea421482a0a82a6082a0ab12c48630c81ae49d6288a2368a2208a22895a708f22888220882288822895a20a0a2851a2c89a364b2288d92a8a25a8f25088228aa220a0a28aa22c8f26c8f2208f25e88290a406e82a0a82a6082a0a862bc8621881a469d6364ba36882708da208d92c882364aa2095a3c8d2aaab2208daaa8f2204c236a0aaa5123ca223696a628f274942368da8c8da828da8c8aa7c9d23c8da7a8aa5e8f27a1b21482a0a82a6082a0a8621882a0a81a46a760e8e91044a0e8ea0e94a0e8ea289c22295a169da0e8ea0e8ea3a8390e83a0e83a288891e85a0e83a0e49a0e83a3a87a8288a10842b487a1085a1087a228422e9a89c8a24a0424a1aa0681a0691a0681a18aca0a962a7 = true := by decide +kernel
theorem c92 : R 92 4 0x2228ea2295a204fa228ea2894a2295a3497a228ea228894a882228a2228a2569c23488a288a22888a2888a2e8722088a349122888a2e8d2648d228a2826a2a1482a0a82a6082a0a862b681a469862292a2295a2288a2088a2888a2895a2289a22882564e13a88a4a8a25288a5689a5697a8688a568a2aa8a2228a25694a2e872204c222a22348a2228ba34992268a28a8528a1fa0a82a0a9820a82a18b1a0691a938424a8423a84210532108422e892268721684210ab21092a2494a109ca169da1095a1084224892168721692a54a221085a72842328d216892c285a261c2a681a0681a0682a6081a06862bc81a469ae0e8393c83a3a8ea0e83a628da2085a0e83a0e83a52839489894e83a0e87a20842108da1085a1083a5283a628d92a8daa885a5e8425a87a368422a9c2168da728520a82a0a9820a82a0a82a18af20691a7f = true := by decide +kernel
theorem c96 : R 96 1 0x20e5020e8ea0e94a0e8ea289c22295a168ea5ea8a0e8ea0e8ea3a8393c83a0e83a288894a85a0e83a0eab20e83a3a87a8288a108414c4ba1085a1087a22842249aa168a24a04a4a1ca0a82a0a9820a82a18af20691aa7 = true := by decide +kernel
end Lu11d2
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
def R := chunk book fu11d3 fu11d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d4 i = some t → ¬Possible full target t) : SafeN fu11d3 i n := chunkSafe later ok
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
theorem c0 : R 0 4 0x8020e8520080200802008520089a0084200802048320081a148020003a008da00802108021c83a568020083a04832288021883a008020084200872008021c8120c8720481a009320003200842008021a8020481a008da0481a1681a009e2269e212a1226812068026689a6684a0684a78e0e0888a1482208822088d2088521a8220c82210832348221090240822068520882006822368220c84a20832248222283216822328d0188221888a088220c848088320802a0c85a080520c81a089321a822088431083206822448d27e8680086a0c85a1a89a0c81a1a99a3499a0c81a0c9e2349e20c81a1681a0c8d2349fbe7832288520c8320c86a128521289a0c84a0c84a1683210832068520c8300284a3684a128321c8800484a0c8722895a1285a0c842269520c8622884a1284a0c872128321c84a168301284a068324c84a268321a0020c84a168321086a0686a3084a8489a1281a1299a2699a1281a129e21281a1681a12cba26cbbc98421084210842108ba1087210842068521084210842248921685a1086248842108922492a1685a4a8424c9522e8427c8421681a1094a98a621681a2e99a5499a1681a1c9e225 = true := by decide +kernel
theorem c4 : R 4 4 0x842488521084210842108522e8421c8421081a148424a842248901a85a169aa16ba21092210842248924a85a1692a16ba2109522e84006842168400203a168ba5485a1c86e0e8ea3883a0e83a0e83a3883a0e87a24892068e20e8381a83a6283a2083a568cacc83a3a83a0e83a0e07a1e870248422483a0e8820e8b20e8800483a32b320e94a3289a1b8020e8520080224890168021080200802008520089200842048020081a1480210802248381a80200892008ba0080224802108381e8120888a008620e8022e80210832268021c8120685a0680266892668020080224caa0482232812068024c802248023284a0081206802368321c8021c8120685a0680266892668120683278fee0487a148120485a14852048420481204812148320482216812108120a852048420485a1e9aa048121681232812088221c822168121087a488121887a04042048420c89a088720882a1681a049e2169e204812088224482216c4a0882a049320c8120802a048ca0882a048aa0c8720c8720882a0c99a1699a0882a1682a089e2169e40f = true := by decide +kernel
theorem c8 : R 8 4 0x80224802108020089200892148020080200802048020081a1480210802248022e802108321c8022c8120685a0680218892188020080200802fee22048220481a00862008ba008020084204822328024c892008021a8020481a008a20ca220081206802188120680218d1e08822088da14822089420890a08832088420c8fa088420881a1482208822088321a832248220c85a0809a0c81a08862088da08832428c20c8223e832168223e8224c8da4282208ae31083206822449427e90a7c90a0c85a428aa0c81a428620c81a1681a0c8620c81a1681a0c9423e9eb83842488521084214842108422c8ba14872108420a85210842488421092a24a5a2e85a16092108624808a168721685a0a842788922e85a32a7a1682a109321c8b24482a2c9c21682a1c99a4a99a6184248852108401c842108422c8ba14872108420685210840208421092a24a5a2e85a16a0a1086248892168721685a068426692a668922e85a44a7a1681a10930088b24481a2c9c21681a1c9e261 = true := by decide +kernel
theorem c12 : R 12 4 0x2008025c8022a8b02c80210802008024e892008022a8022e81200802068aa00842008b20080200802008b2008b2048320481a00862008aa00842128c2008aa0481a1681a008622a86200802008b32a812428f20481a00932008aa008b212802008da4e84a3c8022a8120691206802188aa188120684a18ed6048102a8122a81210812048124ea020484a048223e8122e8120a8fa048420491204812048120883208912048b20882a04862048fa04842128c20c8aa0882a1681a048623e862048120890a3082244c4a0882a0493212812088fa048b2048aa4e84a3c84a3c8220a84a188220a9120a822188fa18e86008025c802008024e8ba008022a802108020081212802068aa008020080200842008b2008020484a0481a008620080200842008aa008022a812128f20481a00932008aa00842008021a802008da4e8120685a06802188aa1886b448c20481a008620481a1a8633384a12a721a86a1a93a3c84a1a8c21286a1286a1684a1084a068c21aaba1a84a1a84a2686a1289a1a85a128421a81a128621a84a1a84a3c86a128f21a85a420a21a81a129321a8c21a86a3086a1a85a1a8421a8c24e86b448c21a81a1a862308621a81a1a862308621a81a1681a1a862168638d = true := by decide +kernel
theorem c16 : R 16 4 0x22e8b8348aa2e8b22e8b2bca422e8f22e8ba0aa2a2c8b22c8ba2c8ba4489a4482a2e8622a8ba3c9424482a2a8622c8ba448f26c9120a8b24c8f22c8b270af24482a3c8621b8ba2e0ca2a0c22e8b22e8b2b2a422e8fa2e8ba06a2a2c8b22c8ba2c8ba4489a4481a2e8622a8ba3c8aa4481a2a8622c8ba448c26c912068b24c8f22c8b270aca4481a3c86225842108424e96a108b24a842348421681a1092a108402e8425a842248babe85a32b521681a1092a1084224970328582a0d2168422c842348421094a4ea725c85a2c85a3486e008420084200802108402e802008024e84200802008120080206842008420084200892008b20485a049120481a1681a008621086200fa300802008020081204812068021880200802008ba048122e812068024c80200822008020e93aae8020481a008620481a0886347 = true := by decide +kernel
theorem c20 : R 20 4 0x20c8520c8e21a9f2128521289a388e20c852128520c9021289a148520c842409021281a148320c0fa128c21284a0c87226102128321c89a6e84a168321089a5484a068322684a1284a0c872128321c84a168306484a0c84a268321a0ea0c84a168321086a1aa7212a122684a1289a1284a1285a1285bab832148520c8e2388520c8303e852380f214832388e2148524081214852009024084a1284a088321c84a088321c8121285a008321081a1281a1883218cb300822088120081a1281a1882208812088307881a4c830388120081aaea120c81a188321881a1881a0481a1881218d6e420f24286a3090a1486a2690a1a8c24286a3090a1686a1090a1a90a1aa7242852ae8e24286a9c90a1aa724285aae17aae86a429f24290a7c9f03690a4285a42842429f242942429f2388e24285242852429024285a148524284240902429421490a849f24290a7c90a4290a1690a16de612852120ea1a8521a8e21a8c27c0da128521a8c2388e2128521a852129021a85212842409021a0e21a84a1a84a2686a121121a85a1286a0684a1886a1286a128f21a9084286a421424281a129321a8c21a86a1aae31086a0686a308c0aa86a1aa123086a0686a188c21886a1a8d2269521a81a1a8c21a81a1681a1a863e7 = true := by decide +kernel
theorem c24 : R 24 4 0x8221482238822349427a8221486a348e2388221483234852148224083234852148221090240832068520882048822508220c84a9c832248223483216822328d070832068223482208832121320c8205283216820668320886a08822b8c420c822448d0b88683a86a0c85a1a89a0c86a0c85a0c83216832348d0caf4e0885214822388e21482208122148e20882046852388521480240902048521480240902088220c84a00832248220483216812081b20683206862088632cc02008120481a0c81a1884a048120481a4cae31081a04820b60e2048020686206812068620681206822043234794046942348f2308f2968d23c8d0628f234a2288a629c12a98a204e8f28818298a227c9423c9425acc23c9425a9024094294bca7c0da7c8f27c8f27c8f25e8f23c97a3c9ea258221c8e23882214822388221c87040822148223884a308323883214822388323882240822088720c89a0883208a121c832068221887218822088320c8320885a0cbfa088320688206822188320c8320885a0c8207a832068224c84a268220c8221281a1289a0c81a0c8620c81a0c86379 = true := by decide +kernel
theorem c28 : R 28 4 0x2008520089a00852008e200972008520089a209c20084214852008e200852048520c9020080200802008420087200802048320481a00862008020084200872008021c8120c8f20481a00932008aa0084200faa0086a00812068023684a2687254802268120685a068021889a1884a8489a00812068021884a0680218f76008520015a00852008e2008aa5c152008520089a369c20084214852008e2008520485212902008020080200842008b2008020484a0481a008620080200842008aa008022a812128f20481a00932008038e86a00e320481a008da2a33a008ba0089a1a8d20089a0481a1681a008da269b21aa12308020481a008621a81a00863fb812148105281214812109024081214812388123ea004e8121484a38812148223e852148122e90240812108120481204812088320885a0424a0882a0486204812b884a308320882a1681a04862048120890a30822168122a8220a8124c84a048220a8122a8f8c68221c84a3c8220a84a188220a9120a8223e8f8ccf4e0c8520c1320ca620c8521285212b7a128f29c12a0c852128520c8ba4090212872148520c8ba409020c8321284a12832128b20c84a168308084a068321884a0c84a3c8321285a0c85a1281a0c862128321286a3084a1686a308f08c86a068324c84ab8e2a1281a128f23c2f21281a4481a128621281a4481a128f21c97be7 = true := by decide +kernel
theorem c32 : R 32 4 0x2048520417204852048e2048fa8016a04852048aa1485204842409021a8e204852088520484240902048120481244812108106a82212822168120882a04862048123e812108123e822128f2088122a8220a8124c86a048fa08812b88420882a048aa3e342088921a8d2088d2048aa169520882a1681a048aa2a34a1a8c21a8220a86a188220a85a0a8221915600852008e2009f2008520089a209c200842148520089a388e200852128520c9020481a1480200162008c200802108021c89a6e8020089a0483226812068022680200802108021c80200872048321c8120080056802108020086a0081200aaa0485a0089a12a12268120084a00d960085214802388e21480200162148e2008520080a288021485238852149020080200802108020087200802048320681206862008632cc02008020681206862008020082206932008020680a068120686200862848320686206862cf80200802008aa008520089a00842008aa008020486a04802008025c8021480238802108025c802009720486a9c812008025c97054802108020090a7c80204a020088a00972209c20084214852008e20085204852429020088a14812168025c90a849f204802428033d = true := by decide +kernel
theorem c36 : R 36 4 0x208852081920884214852088424090208852088d2388e24217a1a8520c94238baa088520c85208902088420884208820788321a832081ea0c8224483206822188321082210832268223e8924a832268223e85a4a8320685a068221884218832428f20cb02088fa0cb02088fa0c81a3c81a089320c94208908508224281a4236a0c832849420c81a0c862508620c81a0c8648780210802108424a80214842148023884238802248022a812168123e81216802108032cc02008021080214802108407280200812048121680200802108021480238802008b2048122c8120080200820468020485a0083a008e20085204852009020083a140f2008120081200d6e00842008aa00802008022a802148021c8022a8022a81212812008025c802108022e972be802148421486a7c8025c812168025c8020097200852008e2008ab2a812aea720480200972008aa1aa7200812808021e8025c8e2ea8022a8521481214802408021e8521aa7200972048fa009720480397812108123e81204812048fa04852048720884a088fa048aa0881204a028016a04842048525c85204902109021a9f2129720885a0497204812808121481238822ae9f2088fb128220486a0482280a204e8122a822888125c86a388121482280852148122a902408125c8521aa721aa720886a088fa08a03b5 = true := by decide +kernel
theorem c40 : R 40 4 0x200892241a2008421485200852008e2009720085200892388e200842148520c852009020481a1480210802248907680200892008ba00802248021089086812088720481a00892008ba008420c89a008720481a1681a0089200802008932a812088ca0480200892008ca1280204802aa8321c8021c812168022481200f7624852241bab41d2248922e8aa2ea5a248ca1c8ca2486224852248e22eafa5c8522e8e2249ca14852328521c90224862148ba5c8ba249ca32a22d48ca249322e8d29c97280970de89a6e89a3297a2e8623289a938121685214812109024081214812388128081214832168e23881214822168521481210902408220a852048420485a169da048121681232812088221c822168121085a728220a812168105c81210832268221c8220a85a068121681204822089120885b1282204832048205281232822043720c8720c872088320885a0885bf181214810668121c85214812109024081214812388123ea00608121490a3881214822148122e90240812108106c81204812048221a822448120882a04862048fa048420889242872088d2048aa1692a0882a1681a049321c93204d1a04822428c23c23208d1a048aa0882a049324281208812b88220a8122a8f8ec9084290a0882a428620882a4482a0886455 = true := by decide +kernel
theorem c44 : R 44 4 0x224a7a388e224892248b22e8ba9e8e22489a248ca068e224890768ba8a8ba268726e8ca068929e8ba2e8ba2421a32870988ca248ba2ca722c9122cd5a26102268ca2e8ca268960089224a5a00842148520085200892241da00852008e2008aa00852008e2008520485200902008ba008420c872008720481a1681a0086224862008020080200bfa00812088120687a068021880200802008420482216812068024c8020084a0081206802208321c8020481a008620481a008639784214842388425a842148b24a8e2ea842148d2148424085a1484214842101ca1092a108922eafa168cad485a1092a10842248708285a1c25a168422c84234842168425289a2685a2c85a3495e0485a688520484240902049a2048ca321c2049a204d22048ca4418a049a2128e2049a2089a20490204842041b20491204842128ba0c872088ca3492a0485a0882a1681a04862168620481204a92048220c822d2e42048220a8d20a81218812048220c20208810928220a8124c84a04822048220a8122e8c8ee8484484a0882a128620882a0886437 = true := by decide +kernel
theorem c48 : R 48 4 0x802108e2388021085214802388021084086802108023880214802388022a8023881214802388021084254802108039284200842008920085a088720085a0481a1681a008621086200bfacc8020080200802048120481a1e81a00862008020887200812068021880200812048920481a009320c8020481a008820481a00863f18425a84210852102127222210842248aa1685a1684218892168726e85a1697a108621085210b7a24ad25c852168521690210862148925c85a80ad2168424ca625ca025c3d216872398aa2a8aa2c8aa2ca2a2a8522c20a3e8c23e8b25c8b25cad22c8529c9723e9722a8b2be8aa148b2de8fa7c9d23e8aa9c12a2a8fa948aa8ca02148aa408aa8c8523e9721184254852148421095214842108422e952108721085a068521092a10892241da1685a7685a0684254842108922492a1685a4a85a108ba101221085a103803e162168ba1687225 = true := by decide +kernel
theorem c52 : R 52 4 0x22a8aa2a8b22a8b28a8aa148b0968fa308fa2c9708e8b25c8522c9029ca623e9722a8b2be8aa148b2ca8fa9c9d23e8aa9c8aa3ea522aa329cb2a2a8522aa32148fa9c84600852002420085200842409020085200a9a008aa5c23a00852008aa14852008ba4090212b2a00852008420080200802008b20089200252048320482a008620085ab884a308320482a1682a00862008022a802248022a812428c20482a00932128022a8120a802368a9068121c84a3c8120a9120a802368a9088120a84a18fc6109287c1fa108521085210e522ca422e8521c852109021681a148421022a108424a892968ba1685ad485a068424a892168721685a06842248ba169129e85a101322c9122c3da1687243802108425a802108521480214802108408a802108021480214802de8022a80214812148024080224802168221c802168120685a068021884218802feb320080200802048120481a1e81a00862008020887200812068021880200812048920481a009320c8020481a008820481a0086379 = true := by decide +kernel
theorem c56 : R 56 4 0x80200802008024e802008aa00842008020484a048620081a008020093a2e80200842008b2008020484a008622080200802108022a802008aa0484a30812068024c8022a802108020086a008020693a0481a1681a009e22a9e21ad123081206802668aa668120686a788aa78d6e1284a1a86a1a93a1286a3084a1a84a1a85a128421a8621281a1aaba1a93a3684a1a84a2686a12a621a85a12842128622086a1286a128f21a84a9886a169089c86a0690a4c86a3086a1a8c21a86a1686a1086a0693a1ad123086a0686a668c26686a0686a788c27886a0685a0686b2e8c32ee3610852109021085210b2a2ca422e8521c92acab2a108521682a14842109ca108424a892968ba168589885a0a8424a242168721685a0a842248ba168ca9e85a108722c9122c43a168724381216a9aa68121085214812a6812168589881214812ca81214812ca83230822ca822a681214812108121681210812168221c812168220685a0a8121885a18812048120482208822fee220881a1c81a048620c8120885a0482206812188220c822048920881a04932088120c81a0c89a0881a08863a1 = true := by decide +kernel
theorem c60 : R 60 4 0x8ba2e8aa2e8b22e8b2bc8ba308ba448622e82a2c9722c8ba2caf25a8ba4489a2e8628a8ab328ba988f24482a2a9e28a9e22c8ba448f26c9120a8b24c8c22c8b20aaf24482a3099a8a99a4d8ba2e8aa2e8b22e8b2b28ba3e8ba448622e81a2c8b22c8ba2c93a5a8ba44a222e8628a8aa4e8ba3c8aa4481a2a99a8a99a2c8ba448c26c912068b24c8f22c8b20693a4481a3c9e28a9e24d802008022a80210802008024e802008aa008ba04802048620081a00842008b2008020093a24802008b2008b20483200862288024e8aa4e8021084a308022a8120685a06802668aa66802008022ccaa0490a3c812068024c8022a8022c84a008020693a128f2008aa0481a4481a0099a2a99a0481a129e22a9e3c9812048122a81210812048124e81212812088fa048ba088620482a0484204a02048120493a168120883208912049720486228813328fb328121084a308322a8220a85a06812788fa7881204822428c208913128220a8124c84a048223e8122c8120a93a12a62128c20882a1299a3e99a0882a4482a089e23e9e3c9 = true := by decide +kernel
theorem c64 : R 64 4 0x86a128321289a0c8321289a0c84a0c8321289a0c8320c8320c8320c808a884a08832508220c2d200832082c0c08320280a02832048220e848008483a81a0681a068629281a0682a0a81a0695e0c848a829a4280a128321290a0c8721290a422ca0084a108321284a4290a0090a4290a423124280a0280a4281208838388520681a0681a0681a18a4a0681a0a82a0681a1b8320c84a1284a26832128322e84a0c83a1229a12832128321c84a0c2ba128420c84a1a84a0c8d212868ac84a1a2fa1289a1284a1289a1284a0e8ba1284a2684a128ca300da0681a0681a18c0a0681a0a82a0681a9d8424884210842108431c8b2108d21085a18842068421027a1092a108922e94a168ca82842189221084224870a085a1c28a1681a109322c842348421681a1081a2689a1681a2c99a4a99a1681a349e275 = true := by decide +kernel
theorem c68 : R 68 4 0x20485a1699204812048320882204822168120485a16812048120c8225082204822048120485a08872048220484216822088220484208810f883250812088121c0121c10206fb20681ada93b4296206da27f822088720882208822028220890a088020283204822168120885a0080a0883a0481200812083aa082a20080a028220c00a0c0fa0681a0681a1893a0681a0a9620681a1184a12a721a86a1a81a5086a5084a2686a3084a1a84a1a8421283a1aaba1a81a5081a128621a84a2686a1289a1a84a2686a1084a0e90a069420684a4c86a128f21a84a3c86a128f21a8424236a1a8c20681a1a8621a8c20681a1a8621a8c20681a1a83a188621a8c21a86a308c0aa86a1a8421a83a1aa1230efe0c832088320c80202820d429a08802020f20681a0693a1881a58818db = true := by decide +kernel
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
theorem c72 : R 72 4 0x8120491204812048120480202812048120480a0080a0483a0483202812008020439a0c8020080202808a880202820068204881a0681a068621881a4682a6082a0a81e048120480a028120481208832028221e8120880204362048120480a00832008020280a028120e29a0811a0681a0681a0681a18c0a0691a0a9820a829df82208822082d20c86a0c2ba08832508220c8220c908b2832268220c8223e85a0c9420885a0c90a0c87208832088fa0c8920883208832088fa0c90910832508320c830449a20a82a0a82a0a82a18a4a0681a0ad2a9d868b086a1286a12868ac84a1a8c21286a1288a42908b286a4286a1286a128f21a8ba4286a2686a1a86a3085a1a86a2085a3a86a1c86a1a86a308d26486a1a8c2304621a8c21a86a1a8a0428520a82a0a82a0a82a18cd20681a0a82ad9 = true := by decide +kernel
theorem c76 : R 76 4 0x200802008020e80200832008120088a2c8020e802008020080204822048010a8020083a0c89a08802008121a89a048022083200812008a22c8ea048323e13a0a82a0a9820a82a18c420691a0a82a6b822082ea0884a0c8220c8d2088220c8d2088020c85a028222282208822088220280202822228220c8320282200812083fa0880202832008320840a0280a0c0220c1320681a0691a0681a18d020a9820a82a8982208822088320c8320888a0c822228d2088220c8320c8220c8a208832083c20c8220c8d208832088320c8321289a0c84a268d0f28320c8a2208320c8a2348ea3c12a0681a0691a0681a18eba0a9820a82a898ca322e23e9124481a948c2328d232bd2348ca3a910b69125e8ca3489a34a0a328d2323ba3e97a329423c2f2508f8c68d23e3b2309fa448d27e9136c8c0aa8c2348c211 = true := by decide +kernel
theorem c80 : R 80 4 0x83a0e83a0e83a0e8a22285a0e83a0e83a0e87a228421088252842168421e88a108ba6a8d22892a1481a0681ae481a068630c82bb068e328c8ca8aa2c912948ca268ca34852328ea3481a14910c8912328d21c8d2328d2068ca188aa3289a1c97a3e8f8cc8fa068aa4c89a448d2448d2069125289a2689a0689a188d2069fa068d21898600800c280200802008022c802008322c802008122c80a0088a008020080a008020080a0088a028020080208802028011480a0c8320080a008120402a0414a0a82a0a9820a82a18a4a0691a0a82a6b868c086a1283a1a84a26868be84a1a8c21286a1290a0e90a1a908c486a1286a128f21a9091086a1a83a1a89a1a8c21a86a2a8b23a86a1a8d21a89a1a8c21a86a308c11886a3086a1a86a268c0508520681a0681a0681a18a4a0681a0a82aed = true := by decide +kernel
theorem c84 : R 84 4 0x80a0280a0289a0280a028720280a0e80a0289a0284a0c80a0280a0280a0280a0e80a0280a0280a3680a0c80a0280a0880a0280a028120280a0c8000c8005681a0681a06862928621881a4682ae29ae0280a0280a0280a0e88a0280a008320280a0280a0280a2880a028020c80a0280a028820280a208020c8d20280a0e8824880a028420084a1e80a0284a3280a128822680a2a1520681a0681a1886218eca0691a0ab8aa7812048120480a0080a048120883200822108120082210802048aa048120080200832008020080a0480a42802028221481a0681a0681a06862b681a4682a6082a0a81e0e83a0e83a0e83a2888a1683a0e83a0e83a1e88a108422094a1085a1087a228422e9aa348a24a8520681a06b920681a18eb20aec1a3 = true := by decide +kernel
theorem c88 : R 88 4 0x80200802008020083a2c84a008120083a0080200802168020035a0483204842008020085a008022c8120c8d204802208020083a2c92212802448120083a3281212812328022084a2684a3e16a0a82a0a82a188620a82a0691a0a982d980a0280a0280a0280a028020083a0280a0280a2880a0e80a108824a80a028120080a028820283a028820280a20802008820280a0480a0287a028ca008ca00882109220c80a2a8520a82a0a82a1893a0a82a0691a0a962b180a028720280a0280a0280a0280a0280a0280a0280a1680a0880a0280a0480a0280a088000e8005881a0681a068624eb42d081a4682ae26de0280aaa80a0280a0688a0288a02882028da0283a0280a0084a0280a0281a2281a028620280a2080a0e80a2080a028021280a068da0680a4c80a028da0283a028da0280a36802128f2028da0681a0283a18862028da0681a028621a8da0681a02862028da3633a0283a0280a1a8c20286a848c397 = true := by decide +kernel
theorem c92 : R 92 4 0x200802008020e8020086a008120088a00800d88020080200812128122e802008020e8121a8123280220802008121a89a343ca04842008821a8020480228868ac86a3e1820a82a0a82a0a82a18ed20691a0a9829380a0284a128121a80a02352128220484a1280a028220283a0480a0e84a1a80a2884a1a8022886a0c8d2088121a9120486a0086a1a86a1a2fa1a82244812088121286a4217a0681a0681a0681a1893a188620681a0a962b1802168020080200802008a200832008120083a008022e8322e802168122e8020e802008020e802048220484200802008120887204802288120c812008a20c85a0c91214ccb3282a0a82a0a82a0a81a4682a60a4e00802008022c802028022080a0083a0084a2c802008122680200802008020280a0083a028020080202802003920c80200802028020880a0080a0280a02812028020e83204042041720a82a0a82a188620a82a0691a0a982bb = true := by decide +kernel
theorem c96 : R 96 4 0x80a0e80a0e80a0283a0e3820280a0281a0e80a0e80a0e80a028020280a0683a0680a1883a1880a0e80a0e83a3a80a1e80a20802108022c80bb6c020281a0e81a028620280a0e80a028020080a0683a0680a4c80a0283a0280a28802008a20283a0681a028620483a0681a028620280a042da02aba02eae0280aaa80a36880de80a0e80a0280a0687a0287a02882028da028a20080a0283a028820280a0281a1e81a028620280a2080a2080a208020c80a068da0680a1883a1880a3680a0e84a3080a3680a068da0680a4c80a028da028832a802428f2028da0681a0288218862128da0681a02862028da02882128f20284a3c80a36fc600800dc802368020e802008020a97200972008b212802048aa008a20083a008b2008020082a1082a00862008022c8120c8122c802208020a8aa0a8021883a188022a8a8d08020e84a30832368020a8aa0a8024c802008aa0490a308122cc4a128aa0a82a00862048aa0a82a008821886212802048aa3e31a00882128f2128f3fb8020083a008022480200832008120080200362008020e83208812248ca3a80200802008022481208812248ba0080200812083c2048010a8320081200830ae8323218a0a82a0a82a0a82b14c0a06d3a0ad3289 = true := by decide +kernel
theorem c100 : R 100 4 0x204810e280a0483a04812049121a84a04822448120881204812028120e80a0490a0480a028120e812043aa08802043e2008122a80a028220080a0e822008020e822048020080204302048120804a081920681a0681a0681a1893a0681a0a962f78121280a0483a028120e8120884a1c84a089120484a1a8c20490a0280a0c84a0484a0280a1a8320c80a028321280a2283212802228220484a0084a1284a0c84a1a0a21a8520681a0681a0681a18ada0681a0a9629d8121280a028321284a128124480a0483a048221287212822448121286a308120280a4284a048324284a0283a028321280a2283212802228220484a0084a1284a0c84a1a8521a2720681a0681a0681a18b1a0681a0a962b183a0e83a0698a0e98a0e8ea2094a0e9120e83a0e3820e81a6281a0e83b9683a3a87a28d5a108babe83a4883a0e83a3a87aaa3da103710e8825283a4494a0e8820e910b883a9caaa39 = true := by decide +kernel
theorem c104 : R 104 4 0x80a028420280a02842028120083a0283a028420280a1080a2480a0280a16812008420280a0280a0e80a028020083a0280a0280a2e8020083a0280a0480a0880a168520a82a0a82a0a82a1893a0681a0a9628980200802108020e802008022c8020c802048b20088a0083a008aa008020080204822048ba008ca0083a008b2008b20083a0c8720885a048b2328ea00882108ea008020486a268122e80220832008122c8022883234832348fa1482a0a82a0a82a0a862c681a4682a0ad1e028021680a0083a008022c802008022c8020086a2c802008122a802008020280a008020280a00800e68020090a008020080a0280a0480a0083a008320840a0080a022c2040520419a0a82a0a82a0a82a18a4a0691a0a982bb80200802168020e802008022c8020c80204802228020e8022a8020080200812088122e8020083a008b2008b20083a0487a0885a048ca00882108ea008020482244812008820c802048020e832348323e9a20a82a0a82a0a82a18a4a0691a0a98301 = true := by decide +kernel
theorem c108 : R 108 4 0x802008420080a0080200802028020080200942028020280a008022a802008220080a008da0080a0c80a0c802028020282208812148102a82a0a82a0a82a0a862b681a4682a0a8be00802008420083a008020080208802048020e8020e802108424a802008420080204812048020e8420083a00842008820083a088720485a0485a0083a108ea00802048122e8120083a088020430a008220885a1482a0a82a0a82a0a8624e81a4682a58c5600802008420083a00802008b20086a008120088a0083a008aa00802008020484a048ba008022c8020e8121e86a1681232802208423a802248020486a268d27e812108022086a008120083a1a8c21a8fa1482a0a82a0a82a0a862b681a4682a60c060080250802108020e802008022c8020c80204802228020e8022a8020080200812088122e8020083a008b2008b20083a0487a0885a048ca00882108ea008020482244812008820c802048020e832348323e8520a82a0a82a0a82a18ada0691a0a9830b = true := by decide +kernel
theorem c112 : R 112 4 0x2028021080a0083a0080200802248020c802048020280a0080200802028020080a0280a008120e80200802008020880a1a810268134882a0a82a0a82a0a8629281a4682a608960280a0287a0283a0280a0280a2880a1e80a0e8020280a0e80a1e87a8280a0287a0280a0287a0283a1e8020480a0e80a1e80a2280a0e80a1e88a4880a0e87a3a8221c8121680a0280a1e80a0e802048920287a028920c80a0885a0285a241a20681a0681a0681a1893a0681a0a9636f80a0287a0280a2880a1e80a1e8220280a0e80a1e80a0287a0288a0280a1e80a1e8020485a0280a0280a0e80a0283a008120280a0280a0e802048920280a0c80a0885a028901681a0681a0681a068624e81a0682a58a9e0280a2880a028a20280a1e8320280a02882203a20280a0280a028a2028020880a0280a1e80a0280a228020880a0280a0288a008221c80a02832028321c80a2c0b2b0c72b0c72b0ac218adab091b6e9827f = true := by decide +kernel
theorem c116 : R 116 4 0x80a1080a0e80a1080a1080a0280a0280a028020080a0e80a1080a2680a0e80a2280a16812168021080a1080a1080a2480a2080a1680a16812168021080a0280a02842008020e80a02812028220285a1482a0a82a0a82a0a8624e81a4682a58bde008420083a00800e680200800d88024280204802008b20083a4288a4285a048aa328ea0084200802008020490a048b2008020081242942048023690a0081200908b29086c8520a82a0a82a0a82a18a4a0691a0a982a7802108020e80200392008020035a0083200812008020e8022a8022c8020e83222822168122a8ca3a80210802008022480204822048720080200812088fa04802368320081200832508306a8520a82a0a82a0a82a18b1a0691a0a982d980a1680a0e80a028da0280a028a20280a028020880a0e80a2880a2080a0e80a2888a4880a16832288ca3a80a1680a0280a1e80a0280a008220280a0280a28802088720280a0c80a0c8a21c80a2c8522c2920681a0681a18a4a0691a0ab8aed = true := by decide +kernel
theorem c120 : R 120 4 0x200842249520080200802248ba0083224802048923280200842248020080200892008920c8020480200800e68022e8020c82216812248021080200812083fa04801148320081200830b483232062321c20a82a0a82a18a4ac491a0a982e380a0e80a0e80a0280a0280a0280a028020280a0e80a0e80a0e88a4880a0e8121680a0e80a0280a0280a028020080a0280a0288a008022280a028120282202842388409a81a0681a068624e81a4682a589fe0287a0283a0280a1e80a0280a0280a028020280a2280a0e80a1e88a4880a1e822168121680a1e80a0280a0287a028020480a0280a0283a008122480a0290a028223e80a248e20681a0681a0681a1893a0691a0a962a780a1e80a0e80a1e80a1e80a0280a028820280a0080a0283a0287a0288a0283a0287a229220287a0885a0485a0287a0287a0288a028820287a2280a1e802248121680a0280a0283a008121080a02832028221680a241ba0681a0681a0681a1893a0691a0a96329 = true := by decide +kernel
theorem c124 : R 124 4 0x80a0e80a0283a0280a0e80a0283a0280a0e80a0480a0283a0e80a0280a0280a0480a0283a0280a028da008022a80a0280a0288a008022280a028120290a02842148402e81a0681a06862b681a4682a589fe0283a0280a0283a0280a0280a0e80a028020280a0e83a4880a0283a0280a0285a008021680a0e83a0280a0280a0e80a0480a0280a0280a228020088a0280a0480a0880a101ca0681a1027a0681a1893a0691a0a962a780a1e80a1e80a0287a0280a0280a0280a0080a0288a0288a0287a229aa0287a0889a0485a0287a1e80a0280a1e80a088120280a0280a0e802048920280a4280a088fa028923881a0681a0681a06b6a4e81a46d0a58a9e0287a0287a0280a0e80a0280a0280a028020280a0e87a4880a1e80a2280a2280a1e88a0287a008920485a0287a0e80a0280a0287a028220480a0280a0283a008122480a0290a028223e80a248e20681a0681a0681a1893a0691a0a962e3 = true := by decide +kernel
theorem c128 : R 128 4 0x8120491204810ea812043521a8223e812088120483a4492204822428720885a048aa08892048aa0483a3e8120890a088122a822048aa08812088122a822048aa088fa04908c4812088223e8f8788520681a0681a0681a4c93a0681a0a962ed80a1e87a8280a0280a0280a0287a028220280a1e87a0280a0280a028da0280a0080a0288a028220285a0280a0280a0e802048420280a0c80a0885a028901a8907681b6a81a06b6a4e81a46d0a589ae1e87a1e87a208a0e888a1e8721e87a1e88a2888a6487a1c85a228822287a528921692a228ca268ca1c9921ca587481a0681a06b6a4e81a46d0a587561084210842208a21c8421684210842268a21c85a16842248821685a4a85a1094a1c8ca448ca1c8725e8520a82a0a82ada93b6a91a0a961b7 = true := by decide +kernel
theorem c132 : R 132 4 0x80a0e80a0e80a0283a0280a228120280a0e80a0e80a0e80a0e80a0283a0287a02802008420280a0485a0280a0280a0288a008020280a008021e822028401c81a0681a0681a0681a068624e82a589ae0280a2280a0283a0280a228220280a2880a0280a208810080a0280a028020480a028221c80a0280a0283a028020480a028020c85a0880a2e0c2b0ac2b091ab0ac2b0ac218adb6e982438022e80200800f880200802008b2128320480200842008aa00892008aa048fa008120085a2e8020e802008022a8120c812008da048020485a008da0484a32812108023684a3c8007a8e20681a0681a06da20681a1893a0a962c58a2283da363d2288822888206a3220a322895a2a8a220882208a22081a6281a28862208a2568b2268da0698a068a2188da288f236882069c2068a24c88228aa22c8c26c8f27081a06882188f0bc88275 = true := by decide +kernel
theorem c136 : R 136 4 0x8121081222812043fa0481208822083c204822048120e812108220e8225082234812228223e8d256812108123e81208822088ca048223289204822048223e812088120883250822082031682a0a82a0a81a4682a0a8629282a60b3e0e83a0e83a0e83a2888a3283a0e83a0e83a1e88a108921e88a448b21e88a108ba6aa7a9a89a2892ade81a0681a0681a06862b282a586b60e83a0e83a0e83a28888fa85a0e83a0e3f20e83a3a87a228421083a0e8ea1e88a168421e88a108ba6a2ea289287e81a0681a0681a06862b282a587560280a0283a0283a0283a0283a0280a0280a228020280a0e80a0e83a0283a0283a0e94a0280a0e80a028020080a1e80a108121680a1080a0e80a0e80a1e80a22812168021080a028020087a0880a101f20681a0681a0681a0681a18aca0a962f7 = true := by decide +kernel
theorem c140 : R 140 4 0x80a0e88a3a80a0288a223ea0280a0280a2283a028220280a2283a0280a0e80a0280a0880a0280a3680a0288a028a202802048fa0280a0880a0280a0083216822028ba148b83281a0681a4681a06862b682beea4e0283a0283a0283a0283a0280a0280a0280a208020280a0e83a3a80a0e80a0e80a0e80a1e80a22812168021080a0e83a0283a0283a0283a0287a0288200842008420280a0485a0280a028020087a0880a102120681a0681a0691a0681a18aca0a9630b80a1080a0e80a1080a0280a0280a0280a228020280a1083a3a80a1080a0e80a2280a2880a228121680a1080a028420280a2280a1e80a008021080a028120280a028020085a0880a1620a162820681a0691a0681a18aca0a962c580a0e80a0e80a0e80a0e80a0280a0280a028020280a0e83a4880a0e80a0e80a0e80a1e80a22812168021080a0e83a0283a0283a0283a0287a028a200842008420280a0485a0280a028020087a0880a108e20681a0681a0691a0681a18aca0a96301 = true := by decide +kernel
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
theorem c144 : R 144 4 0x20283a0e94a0280a0e83a0280a0280a028120280a0e83a0280a0e80a0280a0280a368020280a1e80a0480a1080a028121680a0280a008021e82202840208408a81a0681a4681a06862b2b72589860e83a0e83a0e83a208a10085a0e838fc83a0e83a1e8a2168421e842169921087a208422ca0a348825a2220681a0691a0681a18acadc961b780a0e83a5280a0283a0e80a0280a0280a0480a0283a0e80a0283a0280a0280a028da0080a0283a0283a0283a0283a0287a02812028420280a0485a0280a028020087a0880a1007a1021a0681a0691a0681a1893adc962b183a0e83a0e83a0e8822885a0e83a4883a0e83a1e8a2168421e842169921087a208422ca0a348825a8e20681a0691a0681a18acadc961ad = true := by decide +kernel
theorem c148 : R 148 4 0x2028090480a0280a0280a2080a0280a2080a0288a028322080a0280a0280a0280a0280a0288a0280a0280a0280a02809168220280a0c80a0280a0c80a008020008a002420a82a0a9820a82a188620a82a0691a9380a0280a0283a0280a0280a228820c80a0283a0280a0280a02842028090c8020880a028420e832268220280a2080a028820086a2680a028a2208ea0c80a2c8020c8a88e82a0a82a6082a0a8621882a0a81a46a4e0280a0280a0e80a0280a028220280a0280a0280a028a20287a0283a2094a008120280a088120280a2080a1e80a20802048b20880a0085a048b22a8520a82a0a9820a82a18af20a82a0691a5791102912328d21c8d0f28ca348ca548fa32942508d2328d25e8722694a448d2448d264912349123489a6c8d2349a88c9a20681a0691a0a82a18d020a981e9 = true := by decide +kernel
theorem c152 : R 152 4 0x20e83a0e83a0e83a2888a1683a0e83a0e83a1e88a1084220842168421e88a108926a8d2568a24a8520a82a0aee20a82a18c3206b91a383a0e83a0e83a0e88a1e85a0e83a0e83a0e87a1e8421083a0e8ea1e87a108423a8821e89a448d25487a548520a82a0a82a0aee218fc206b91c18a22843a368a2208a22082a8c8828c8a2568f22888220882288820a98a0a8a2188822895a2c89a3682a6282a288623641a288f2508820a9c20a8a24c88228aa22c8f26c8f27082a0a882188f2209ae028420280a0280a0283a0280a028a2028220280a2880a1080a028a2088a2028420283a0280a0280a2280a008120885a0480a0280212872008222c85332cca0a82a0a9820a82a0a82a0691a57 = true := by decide +kernel
theorem c156 : R 156 4 0x2028091280a0288a0283a0288a0280a02882028220280a2880a0283a028da0280a0280a008120280a0e822348120283a02882028820288a0085a048420280a0086a26822028aa1482a0a82a6082a0a82a0a862b681a46ac60280a0e80a0283a0280a0483a0280a0283a0283a0283a0280a0e80a1e80a008021080a028120080a0280a0288a008020280a0080228812028421482a0a82bf282a0a82a0a862bc81a069362288a2088a2888a2895a228d2228a2368a2228a2228ba1c8a22095a2088a349122888a2e8d2648d228a2a1482a0a82a0a82a0a862c681a467060280a028820288a0283a0288a0280a02882028220280a2880a3280a0e80a3680a0280a028020480a2080a22822348124480a0e80a2080a2080a22822168121080a028021a89a0880a2a8520a82a0a82a0a82a0a82a18b1a0691acf = true := by decide +kernel
theorem c160 : R 160 4 0x80a1080a0e80a1080a0280a0280a0280a228120280a0e80a1080a0e80a2280a2880a228121085a3a80a1080a028420280a2280a1e80a008021080a1080a048020280a00802168120285896858a282a0a82a6082a0a862bc81a46b3e0283a0288a028091680a0280a028090c80a0880a028da2095a0283a0283a028da028820288a0885a04842028823680a0280a0287a028020480a02822508120280a0090a50822022521482a0a82a0a82a6082a0a862c681a46b160283a0288a028091480a0280a028090a80a0880a0287a209aa0283a0283a028da028820288a0885a048420287a3680a0280a0287a028020480a02822508120280a0090a508220224a6882a0a82a0a82a6082a0a8629281a46b160280a0280a0e80a0e80a0e80a0280a028120280a0283a0e80a0e80a0e83a5280a0283a0280a0080202412028120080a0e80a0e80a2080a22812168021080a02802008a20480a108520a82a0afd20a82a0a82a18af20691abb = true := by decide +kernel
theorem c164 : R 164 4 0x83a0e83a0e83a0e8822885a0e83a0e83a0e8d22885a108821085a1087a208422c95a168825a8520a82a0a9820a82adaaf2dc91999802108424a80200802008020881204842248020084210802008420080200822048fa048020080210802008420485a00822008121080204822048021e81200858248589881b6ab726081a06b6abc81a469fe0283a228ea0280a0280a0280a228a2028222280a0288a0e80a0244a0280a028220280a028da0280a2280a2880a008123e80a028220480a028020885a0880a2e8522e0d20a82a0a9820a82a18ada0691a7f80a0e80a0e80a0e80a0e80a0280a0280a028120280a0e80a0e80a0e80a0e80a3480a22812168021080a0e80a0e80a0e80a0e80a1e80a20802108021080a028120080a028020088a0480a108520a82a0a82a0a9820a82a18af20691ad9 = true := by decide +kernel
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
def R := chunk book fu11d4 fu11d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d5 i = some t → ¬Possible full target t) : SafeN fu11d4 i n := chunkSafe later ok
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
theorem c0 : R 0 4 0x2028520885200812009024081a1480a0280202812048200aba20284a0481204ba208fe3f6820008120082208812045c60288a3880a0280a0280a3880a0280a02822068e20280a2880a2080a0280a8488a0cb320288a0280a0280a2280a0203a00822028a20280a02802028020c8020c8720780a148520c8120081a1480a0880a288220288a048020c842e880a08822048220c032e88320c00204802848320c8120c5ee0285212852129020081a1400202832028a20c8480481212862028300201a06932128031081a1284a26a121281a6684a668220c8420684a06cba12cb9df = true := by decide +kernel
theorem c4 : R 4 4 0x80a148520080206852028020080a0e80a02ba2028020080208ba2008020081200a120c8012180a1480214802008521481a14802028020080a0e80a0286202802008020c81a4ce3b8c81a0280220802008220081a0481a028021ca121281a668026681a787ce02852148020485204802409020a8520080a0480a028120081014862028021282a788127884a048020a9320a802048b2048220a99a0499a0a8120a812048b1f380a148320c85200812009024081a1480a1280a0080a048220c0421880a0c8120081a668326684a0484a0c04a0693200e2a068320c8d2069e20c9e206812068320485a11 = true := by decide +kernel
theorem c8 : R 8 4 0x2008520089200803fa802288020089200c12048239a80218eea00802008021480200842048220087a148020080200842048223281200932008021280204802208321c8020480266892668120c9860285200802048520082a14802048100a8120280a0480a1880a048020080208802048420a81206932009320484a0c04b988020a932049320082a008122c00a0a99a0499a0a9e2049e24380a14802148520082214822068520080208842088200c80a048080e8120287a1880a008020c812008420c812048420681206932089320cb0204b020481a0c81a4c8200681a1aa120881a668226681a789fe028520485200802409020082a14812028120081204022028120286202812008120c8020a932048020082a008122c80200822008121082a0481a008022c84a0a99a0499a0a9e2049e243 = true := by decide +kernel
theorem c12 : R 12 4 0x80a0e8e20280b0480a0280a0280a3880a02802068e20283a0283a02e4a0283a0283a0280a0283a04b320283a0280a028a202812cc80a0e80a0280a0288a008020280a0080a00822398021080304802148021080200ff20088a0081204e6a00863ba802008221c8020480266842668020080200852048120083a148020081204892048024c83200812008a2048222580a0ec120280a0280a02c120280a0280a0081bbc80a0e80a0280a0e812cc80a0e80a0280a0283a0280a228020080a0280a028020280a2880a0480a0e8020c7ce0483a6881204812048ca049a212812088120482a688120402a0487a0484a0c83a088ca0487a08a920483a0481208830108220405208812128120881208a92048ca1201212822128ca08a92088ca6b = true := by decide +kernel
theorem c16 : R 16 4 0x80200812028520482a14802048120080200812088420482a0481a1880218a92d28120a86202832009320282a008122490a0a8620a861ad80a1ea9a0280b0480a0280a0280aca80a0281206a9a0280a1e80a0288a028a202822cc80a1e80a0280a1680a088120280a0280a228020480a0280202822cc80a1681e02852148020085200802409020a8520080a0080a00802008001680a1880a008021282a7880278802008021282a4c8020a80a00882048120a8120a80a008820a99a0099a1b80a0ec120280b0480a0280a0280b0480a0280206ef20283a0280a0283a04b320283a0280a028a202812cc80a0e80a0280a0288a008020280a0080a00821e9 = true := by decide +kernel
theorem c20 : R 20 4 0x20084200802108020093a0080210802088020481a0080210802008022a812048fa0481a0084200802008022e812048ba0480200802088020083a4e90a008120081208846008022a8a81880200802008022c8020483204802188020080224802008022e8120c802188b200802008022e8120c89a048024c8020084a008022093a1289a00812008620484a2f8120093a04812048020a81200812048fa048120c812008122a82a048120084a0082a0481a0484a04c4a048020093a0c832048119990a008021293a0886a0686a008024284a1281a188020084a1a8022e84a1a8122e81a0481a1880218832c086ac086a0684a069321a86a1a93b4486a068621a862068621a86225 = true := by decide +kernel
theorem c24 : R 24 4 0x8681e86a1286a1289a1a8482486a1684a1a84a1a90a1a84a3c86a4208a1a9082e90a1286a3086a1a86a4086a1a843fe86a34bca1a86a3086a1a8c21a86a3486a1a8c21a85a1a8be008020080200af22c8020c8ba008120a8022e802008aa008022e8022c80204822508120a8022e80200832088120a80200802048321c812008320080228af204832078022e8b81a802008020093a108020c8020481a008ba008022a802008ba008b200812089420481a008ba008020c8020481a008020081212872048020c802008a24e8120c86e008b200802008aa2a072008020080204822048021880200832268020480218802008021080204822008622e8020081212872048024c832008022893a04831f3 = true := by decide +kernel
theorem c28 : R 28 4 0x832148520c8520c8320081a1484a088321c8220c872048020c8420683208822048220c0fa0c0820480242a120c832048118584a148e21284a048020c0d01e8e214900818523884a1a8c21484a388e2148524084a148524081a140821a832128f20c8482a8121281a12830260c212ae31084a128f28484a128220c84212811d5852380801e8e2408302881206862060ca4286200818a9 = true := by decide +kernel
theorem c32 : R 32 4 0x2088220c84a00832248220c812080e20c8232cc0208802048321281204803308024090204bc81e81204821539a2409a20c8302a9a3488321209268832388e2689a2400a212822848320882a18a9208b4a0a84a0a862081420a9320c82a0c8325082a188321882a1877e1409a1490214a9a1a908228521aa9aa685214802409002884a0482a1884a1aa12008221082a4cd1a1a8321c86a1a15a0a9321aae20a86a1a1720a8621a8620a8120a8621b8221c8e23882208822128320c8220c87208832068e2088221c832268220c822848720c81a088720c8320c82216832081120c822128f2088320884a128f20c8320c83211 = true := by decide +kernel
theorem c36 : R 36 4 0x81210812048120481208832088104c8220481204842128c20c82216812048120890a30822048aa0881212812088122c9024081232bca0884a0884a08912088f9fd8320c0b21485394832128f214832148524081214852009024081a148321284a00832048220c122068320c8120081a12812128304aae38a8320c942048120c8121681e0c8321284a12832128b20c84a0c1021283212832128f20c84a0c84a0c84a1284a1a8c21286a308f04286a0c84a128b33084a128b240902128caf284a4484a12912128f21b822148520885208822088120081a148221280208812048203c81a0884a0481204ae40081208178208120081204822041a185 = true := by decide +kernel
theorem c40 : R 40 4 0x2148e200802308520080a2880214852008e23885214902068520080200802008aa0084a0680200802008338ee3202802368020082200812028021ca12127a60080200802008022c80200812128120080200802008aa008022a812128f20480200802108521480200e720486b3080222852008021a8d200812168022886a848c2008120086a008e60485214902148e2048123e852048e2388520485214802409020a85200812048120c812008105282a04ae21282a0481a1281200802049420482204812041a9f3850308520090240852128e23886a420ba1486a38baa1485240800328485081a18ae21286a048121081a0481a188340286a1a8685681a1a81a4c86a0686a1a19a8486a068621a8620686a4d = true := by decide +kernel
theorem c44 : R 44 4 0x802000d21a8520886a1a8020085200852408024086a428022c86a428122c8120090a128f2148e2428e2c090ac090a4290a429082e90a0490a38baa148524081214a124290a2585238812048fa1480214852009024081238baa14812148524082a148120481200812040ea128120482a04812008120c80204ae200802048f200802088020484204802001b21281239812048120487204810368221282216812088120481404812048fa0884a3c822048aa0881204812109024086a04e720881210cc2048d2f28221a822348122a822168122a86a3086a0886a0885a089ae008521480214802008020685200802008021c8020c81a0080200802088020080a04802848312b = true := by decide +kernel
theorem c48 : R 48 4 0x802148520090240812149a238812048fa1481238baa14812148524082a14802048103c8120490a048120a81204802008020880204842048034684a0c12b98802b8802041c82681239822148520090240852088e23890a14822388e2148524081a148020082210822080fa0c81208112048223e81a08802008320480210832048121081a0481a00832c0812c08120c8203090a84822089ae04810388120484212832088ca3492a04822168120481204812328220c822d2e42048223481204812088304082204132088121281208812048bb5c8482484a0884a088221b812040e204812048120886a089120482204812048420890a088d2048aa0885a0481204822428c23c10a08d1a048aa0881242812088122c8122abca4208a42822428224482225 = true := by decide +kernel
theorem c52 : R 52 4 0x80214802388022e80214802248e238802148321482240812148021480224802248022e8022a802fe8ba00892048ca08872048ca008920080200802108120885a04802008021280204802368321c80204802048029d802148520090240852048103c85238812040e2148e214852408120080200812088420482a0481a1880218b4a0a8220a8620c8020a9320a802041d02882a1882a1881e00852148024090214812040ea148e20481036852388521490200812048020080204822108120a8120686200862a4b4a0a8220a862088020a9320a802049420c82a1882a18896008520089224a5a0080224802008022480210b32048220480200852008e2008ba0085200892388e200842148520c852089020485200852008020089200842048223281200802248023284a00812008820c872008720485a0089204802e3 = true := by decide +kernel
theorem c56 : R 56 4 0x8022489296802008020080200892008320081206c7a008ba00832008720481a008920080200802108120885a04802008021280204802368321c8020480204801fd892248ba2c8ba6c89226872328922e8aa2e8925a8ca1c97a328922e8d2308d23e8a86e89a6c89a328ba328995d8021484214802008420080200872048121c812008420084214802008020084200822008121480200802008022e812048ba048020080208802048020e83200812008120086e0485a68852048120481232a920484a32812088ca688120882a68812040f2049120484a0c872088ca0485a0882a0485a0481208830488220414a088121281208812088122e8c8768482a84a0884a088227f = true := by decide +kernel
theorem c60 : R 60 4 0x210840468421092a248ba1685a1684210842de8922e8721685a108922e85a44a7a168402c8b2448b07885a1c5760084200842cc80214802108425a80200842008020481204802008920085a088720085a0485a008420085200b7a0089200852088520490204852008520080204812248120083200812008a2048026b812388e2148e2048104485238852048e23886a388523881204d7a04822848120686204862fe8120081a0281a188220081a18822c080206822069321281a1281a1881e14822388e214822080fa1490034852088e2ea852149020082210832c0812c081206832069332c8220481206832069320481206932080ca0690a8482206efa08efa0701a1b = true := by decide +kernel
theorem c64 : R 64 4 0x200842388e20080210b3200802008020082200812068e2008420084200e4a0084200892008220085a0481a00842008020887200812068020080204812248120083200812008da0480243802108424a8021480214802de802248021482214812408121480214802fe84200842008420084200892008aa0485a0485a0485a00842008020887200812008020081204892048020c8020480236812009fe0085a1092a008520085200b7a008b200852088520090204852008520080216802008ba00892008120485a04802168020082200812008020081204872048020c8020480228812008e600c5a14802409031682208122089a316b7a08830409a31690200802008320c802088322e8120a812068620086208a92d2f020a8320a8620882a188320a9320a822088fa0a8622f = true := by decide +kernel
theorem c68 : R 68 4 0x802108020080200802168020013a04832048020080330842128c20c8121680200802a6802008aa0490a3081200802008b240902128039c80236bca0484a04912008da0484a25822688204a822508231683316832de832348f04282268832688221690240822088320c832088321c8220c81a088621284208832088321c8220c81a088620c8220c84a2684a068224c8320cae20c81a0c8d23420a0c81a1c81a0c862d9802108425a80200842cc8020080200802088020481b1e8022480208802168120680210802008221c8020481a008020081204892048020c8020480236812007ce1011a10842108922c8721685a10892168726c85a16842248aa168fa9685a108f22a8fa2a1ea168713f = true := by decide +kernel
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
theorem c72 : R 72 4 0x802148024080214802ca8022c8021482216b2aa68021481214802148020085a008022e8022480204812168120085a0085a0082204812008020081204872048020880204802288120890e00852148024090214802001521490214a9a008004e852a6852008022e8020080200802088120a8120a86200862d2802a482a0482a188320a8620c82a4c82a028009682a18896009a21480240902688020014a68d2268d22008004c9a2389a200802248020080200802088120a8120a86200862d2802a482a0482a188320a8620c82a4c82a028023e82a18896008521490214b2a008022a85200852148024090200b2aca8520a85200802008020080200800548320a80200ae21282a0482a008020084a0080a00212048120480a0021a1b = true := by decide +kernel
theorem c76 : R 76 4 0x20083a008020080200c720080204802048020680210802008020e8120487a04ba20083a00802008022e812048ba04ba2008420080208802048020c802048021081208846008021293a1a862068020090a4e80a1290a1880a4e8024e8021286a008ba1286a048ba06812069321a9320cb021ab021a81a1281a4c86a1a81a4ed121a81a6686a6681a7886a788e60080200802008020080204802048620081a00802008020080204812008620e80200802008ba048122e8024c84200802088020481a0081a0c8020481a0099a1099a0481a089e22f81216a9aa681204812048120c8220885aa68120881aa68120485a04812168221c8120881a0485a0c8120885a048220681208832088122482204822048320c9420882211 = true := by decide +kernel
theorem c80 : R 80 4 0x208162001801e81a0681b0281a0a81877802008aa0080200eca00802008120c812188020680200802248020080204832008622880200802008b20483226812068024c8020084a00812188020684a2c89a00812068020a8b20481a1281a2c9ae0083a00802008020080200c7208802048620082a008020e802008ba00892008120485a008620e80216802088120482a009e200802048121c8120a8024c822008120a8020a8120a8226685a669860083a00802008020080200c7204802048620081a008020e802008ba00892008120487a008620e8020082200812068026685a6680200812048720481a009320c8020481a0081a0481a089e257 = true := by decide +kernel
theorem c84 : R 84 4 0x82208162048220881200810888220c0920a82a0a82a0a82b14c0a0681a0adc8f984a021620c8021280a128221684a1222a1280a1a08a0a82a0a82a0a82a18dc20681a0a829218320c8f21284a1281a3484a268321283212832f484a4284a34832128321c84a0c942128420c86a34832128323484a1a172128686684a2684a1289a130221284a2684a128ca258320816864808000820681a1881a0a81881 = true := by decide +kernel
theorem c88 : R 88 4 0x102409024082f40d025e90140902411064050443d02411004083a76d8040901401024190040102409b6484a9c11044190441104411044102d41902405044090211904418024181541505415054314958962415a527f685886a0c86a0286a0486a0086a1a86894868288520a82a0a82a0a82a18cd20681a0ad291e84a1284a1216a1a80a042480209a0a82a0acd206828a9 = true := by decide +kernel
theorem c92 : R 92 4 0x80a0c84a02808608308880a0c84a0084a0484a128488a84a1284a1a0ba0681a0681a0681a18c0a0681a0a8295d8220894208872088320c832068ca0c822f48320888a088220c8320c8ca08832288220c8223e832448220c8d2088320884a448220c84a268321289a3420a0c8d20cdb2118220880a0080a0888a0883202802048207c832088020483200832082020280a0c0b20681a0681a0681a18d020a9820a829858120481206912128ca0482232812088120e8120417a04912048220c8f20887a048ca08812248c87681216812088325082204942088107284a32812088ca0484a3c84a0884a25 = true := by decide +kernel
theorem c96 : R 96 4 0x10040128401005e900401004151941900409004450041d00401004010840102411024011f401164010644d04401164010243513409004410645900409063d3060c8304350142507411024350d4344a4050d4350d4350043502434194290340d0340d036c1265250340d05414b3c050040500405004010140047401014190140111419014090a4150541505415054314940d234150527f8a0c84a121921a23202248060c20681a06a4a06828a6 = true := by decide +kernel
theorem c100 : R 100 4 0x20280a3680a0280a0688a0280a0e80a028020c80a0280a2280a0280a2880a028020c80a2080a0280a2080a02882008323480a2080c0c84a2080b6c80a0284a3280a12a122680a2f802001aa008520083a00802008aa00822008120a852008020080200802048120482a0086200802088120482a3281a0086200802048122c8120ae6200932088020482a008a20882a088624d8020080244802008ca00822148120481a14802001a200912008020087208812328120680232802008020085a048106a8120080200822008120083a0c80204802088ca0086e0080200800688021480a068520080200802088120681206862008640ac02068120686200802069320680a068620680a068618f = true := by decide +kernel
theorem c104 : R 104 4 0x80a00802028020483a008020480a088103682a0a82a0a82a0ac531481b4e82b4c40e0282204810608103481a0681a4e932069608b80a021b20280a028da0280a0a8520280a008020e80a0280a028a20281a028620280a048020280a2080a068820680a4c80a02882008022080a0a80a0e80a028120280a0680a188122081a0680a18832029fe008023c802008020a8d2008020e84a0081200bd200802008920086200802508120c81210802008b200932008022c8120c8d2048022084a2c802188122c8021881212812328022084a2684a57 = true := by decide +kernel
theorem c108 : R 108 4 0x20280a368d86e80a0280a1e80a1880a028a202882028020c80a0280a1e80a1880a1e80a2880a028a20083202882029320280a2880a028a2008322680a2080a1884a2080a0280a1289a0284a2680a6b8020282a00802008020080a02802008aa0082a0082bc28020c802028023682a0082a02802008f20284a028020084a00c4a008020280204942028320c77e4280a0284a068120484a1a80a0290a06812068621284a1281a1a81a1880a1880a0284a1a80a2884a1a8022881a1a81a4c86a0c8d2c086ac086a1a81a068621a81a068621a86a1a19a8486a5780a0080a008120e8020082202162040e20a82a0a82a0a82b14ed206d3a0ad30f9 = true := by decide +kernel
theorem c112 : R 112 4 0x80a00842008020080202802008020080a00802088085a8100a8103c82a0a82a0a862c6b124682a604fe0280210802008020080a00802008020080a008020480a08810088103a82a0a82a0a862c6b124682a605260280a048120280a0483a04810708020080a048121680a028220080a0e822008020e8020081062812088520681a0681a0681a1893a0681a0a961cb80a0e80a0283a0280a0683a0280a0e80a0e80a0480a0281a0e81a0280b9680a0e80a028da008022a80a0e80a0280a0e80a028a2008022880a0e80a0483a0280a028105e80a4280a39 = true := by decide +kernel
theorem c116 : R 116 4 0x8020083a008022489076802008020a8ba0c8020480200800748022e8020c82204892328ea00802008022e8020482204e7b908020084200812088fa048023e832248020489200832508324d802001ca008020e802008020a8aa1a80204802f4802001d2008020084200812128122e802008b2008121a81232802208022c8020486a268d082813468022086a2c802048b2008685c86a4d8120481070812048121a81202802008020081064812048200c8203e81a0681a069324e81a0682a584fe0280a0280a0280a0c80a0280a0280a02872028320880a0280a028a2008223280a02832028321c80a2c062b0c72b0ac218862b091b6e981b7 = true := by decide +kernel
theorem c120 : R 120 4 0x80a288a07880a0280a0281a1e80a0e80a228320280a028da0280a2880a068820680a02e5a0288a008225080a0683a0680a0280a0c80a028a20280a0288a0084a1c8322880a0c9420290e028820280a028da361ea0280a0283a028620280a228020880a2080a1880a028322680a0280a0283a028620283a0288a00822028a2029320280a22802128720c8a2028321c80a2f812048120482208822048420481208822088120885a0483204822048221681208822088321c8220885a3410a0681a0691a0a82a18eba0a981c180a04822028120888a048120480204822081020a82a0a82a06d3a0a82b1503a0ad310d = true := by decide +kernel
theorem c124 : R 124 4 0x20281210812041f2048220482202812048120480a08822048020482208042081220a82adc91a0a82a18a4a0a9816780a0280a0280a0280a021fa0080a0280a0e80a028120080a0283a0280a0485a0080a028020087a0880a1011a0681a0681a0681a18acadc961c180a0280a0280a028220280a021fa0280a2280a028020480a0280a028220480a028020c85a0880a2e06b50d4350d4350ac218adb6e981ad802008ba0080200802008021a8020080200812028020480a048020286a0403a041120704206da20681ada93a0a96171 = true := by decide +kernel
theorem c128 : R 128 4 0x2028088480a02bd20280a0282a3680a0288a0c80a0283a0280a0280a1e80a1880a0225a0082202882028620c89a0880a2080a4c80a028820086a268322080a188020c8460280a0280a0280a0280a028089080a0280a0280a228320280a0c80a008520a82a0a82a0a82a188620a82a0691967812042020483208812088ca04812088ca048120481204812008120882204812028120880a0804a0812a0681a0691a0a82a18d020a981ad80a0280a0280a02822028087e80a0280a0280a088120280a088720280a02802128ca0880a2c072b0ac2b091ab0c72dab6bc498199 = true := by decide +kernel
theorem c132 : R 132 4 0x80a0280a0280a0a882028820288a0c8a20280a028da0280a2880a0a8820a80a02f0a0288a008225080a0a83a0a80a02212028320880a2880a0280a228020c8720c8a202832028be0280a0280a2280a0280a0280a088220013a0a82a0a82a0ad320a82b14c5206d390380a0280a0287a0280a0280a02822088004c82a0a82a0a82b4c82a0ac530281b4e40e028088680a1480a0e80a0280a3680a0282a148220280a0280a0280a028a20282a02862008120280a0282a2082a02862088120280a2080a0a8820a80a4c802048b20282a028a20880a0882a048626b = true := by decide +kernel
theorem c136 : R 136 4 0x20280a0e80a022420280a0280a0280a0280a0280a0280a0082208800168005482a0a82a6082a0a862c6b72465760280a0e80a0223a0280a0280a0280a0280a0280a0280a0082208800148005282a0a82a6082a0a86292b72465760280a0280a0280a0280a0280a0480a0880a0c8021482a0a82a0a82a0a82a0a862b681a0648632122221a8120086a1a2521286a0080a1a86a0486a0886a048021a868509a20a82a0a82a0ad2a0a82a18a4a068196f = true := by decide +kernel
theorem c140 : R 140 1 0x8489284a0c84a0c8488a8321289a0c86a1a2521a86a12832128323484a1284a1284a1289a1284a1284a2684a2684856a9a0a82a0a82a0a82a18cd206819e9 = true := by decide +kernel
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d5
def R := chunk book fu11d5 fu11d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d6 i = some t → ¬Possible full target t) : SafeN fu11d5 i n := chunkSafe later ok
end Lu11d5
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d5
theorem c0 : R 0 4 0x2808048024c01a0684a6614668832688320a9a00080a08a120c822a482004832a48320c830c780a00820069321299b2e13e020000280027 = true := by decide +kernel
theorem c4 : R 4 4 0x80a38c12028e2068e20280b5e80a02a1202b320280a0281202b0202802023be1485214822068520081204ba204812e88220800a84822082f602852048520a8520280a0480aa480a0c8020481000812042f602852048520a8520480a0281202a920282200a920483204810c7 = true := by decide +kernel
theorem c8 : R 8 4 0x202852148021482a14802028020280aa480a0ca9200832a480200346029a2688026882a68802028020280aa480a0ca9200832a480200346029a20882268812069a2028320282202862028020881a6682266832069320081a088223281a7882278526029a39a8226882a6880a0c80a0880aa480a08a9208832a4822a4820db = true := by decide +kernel
theorem c12 : R 12 4 0x20c02a04038278000880200802008020c82204802008020c89a0081200802008121a8d2048020c802008824e8120c4fe0080008802008ba00802048220480200802008020c82204802008020484a1c812008320080228aca0483153802008020080226802128320480200802008022c8120c8d2048020080212802008824e84a2680204802048495d = true := by decide +kernel
theorem c16 : R 16 4 0x9a21aa9a140321a802080721a18ea088320c822d284a0805a0c8135c8307ba84a0486a0086a0c8721a8681886a00812f286a0428e148300c0421a8003b = true := by decide +kernel
theorem c20 : R 20 4 0x8000e848168021286a048121ad7a1a86a1a0621a86a40812f286a1a868e583212802048220c04ade83204822128121283014ae3308320c872048120c8121640e68832a48320c82a6803212822848320882a0806a0c8320c8d20c34700aa9a0a07a1a8603f = true := by decide +kernel
theorem c24 : R 24 4 0x204802048221081204b4a0882200804128308b8020c8e20803aea0ee380400ebaa0007a0681a1af18638523886aea0421a06a008181c8686d = true := by decide +kernel
theorem c28 : R 28 4 0x852088521482206852008120481a04812068201086a848220831e0085214812048120482b1e812008120482a0083200802040880c3460085214812a48120482b1e81204802048120a802088020081234830db802048221081204b4a0883200802f202881 = true := by decide +kernel
theorem c32 : R 32 4 0x2008021080200822048120080200842008020887204812008020081204892048020c802048002481200526048e2ea8120481a3881204d7a0482284812068120880206822c08020886a1a3e6088220c8320c8220c872088320884a08832088321c8220c8220c8320c84a2684a088320c8720c8935c8321c83167832008220c8ba0482208b4bc08320883200d7095 = true := by decide +kernel
theorem c36 : R 36 4 0x2008022e80200812d2802008120c832030508b802008920080204b4a00802048320c80b5c22e08820149a316e5208832349a2089a268902069a2088320c8220881a088020881a0cae208822448213f803168520882012822a48226882a688020c832088120a8020882a0c82208910f9 = true := by decide +kernel
theorem c40 : R 40 4 0x54c0e79553795534250d03153425657910a03d064150c42505499094150c42505425090610543109430a4c010a4290063d8f401524010563d004010040102415004190541901400171df004d10a401344d100549004153440100401004090540106415064050048877eb4805a3807a0a82a1a86054 = true := by decide +kernel
theorem c44 : R 44 4 0x8120481a048120480a048320281200810228120c8020081204868d186a0a81212bd21a8120c8021284a0284a128221684a120c212848d1b0000320a82ac6b134a12e602a0a82a0adc206dc84b = true := by decide +kernel
theorem c48 : R 48 4 0x21abd20c81a0484a0286a048321a84a0c84a0084b5e84a128483084a1239600b00204206d83cc81a0a15600a2088082a8520681a06a4a06828738082603a0681b60c0a0682859 = true := by decide +kernel
theorem c52 : R 52 4 0x20280a0287a0280a028a20289a0284a0c80a2080a0280a2080a02882008323480a2080a128820280a0284a2680a1289a026160282a1480a0280a0281a0280a0080a0280a0280a022a6148020082a14802008020482a0082a0281a0105a022a6008020081a14802008120680200802028088b = true := by decide +kernel
theorem c56 : R 56 4 0x80200802008020a8ba0c892008122480200800228022e8020c8220489200802108020482244812009120c89200812248020c8d20c68e028020008a0a802008020483a00e7a008220280200868b380a0082a00802008020008a008021a802008020480a00832089141880a008021a40e0480a04802008020081020812088520681a0681a4ce1a0681a0a960db = true := by decide +kernel
theorem c60 : R 60 4 0x80a028220480008ac350ac2b0ac2b0b6adaf126027e048120482204812088201282a0ab72dc82a0a8629282a602f6020920280a0280a0e80a0280a288320880a2080a0280a0c89a0280a2080a0280a208021a8d20c88202832348096780a020920280a2880a2080a0280a228020880a0280a0e80a0280a228320880a2880a0280a22802128720c8a2028321c80985 = true := by decide +kernel
theorem c64 : R 64 4 0x8520282a1480a0280a0280a0a80a0482a0282a0280a00808bd80a0a80a0280a0280a0280a028082e822028320280a0c808bd812049120485a04822088220689208812f48120482208822248120885a04832048222e8120885a048322e812088321c82232821998120480204822048120880a080520681a0681a0a82a18d020a980d1 = true := by decide +kernel
theorem c68 : R 68 4 0x80a0280a02822009a20a82a0a82a0a82a18a4adc918a9a02c0101a82b4a82a9281855830268220c8320c8481882a0a82a0a82a0a8637081a062ce605a0a82b7282b028184b = true := by decide +kernel
end Lu11d5
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d5
theorem c72 : R 72 4 0x20280a020ba0a80a0280a2280a02e7a0280a0282202822022f6c09a1284a1284a1284a1207aa682a0a82a0a82b609333481a06336a8320c0b2120181c82a0a82b348187380a0280a0282200c7a0a82a0a82a0a82a18b1adc918a9 = true := by decide +kernel
end Lu11d5
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d6
def R := chunk book fu11d6 fu11d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d7 i = some t → ¬Possible full target t) : SafeN fu11d6 i n := chunkSafe later ok
end Lu11d6
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d6
theorem c0 : R 0 4 0x405264193304e00000000 = true := by decide +kernel
theorem c4 : R 4 4 0x40001027212032006008020c82202ac83b = true := by decide +kernel
theorem c8 : R 8 4 0x8018220c82208832b88220885a0818e08832088220c822088584f850048481d = true := by decide +kernel
theorem c12 : R 12 4 0x400bc882a12f18349a212a980484a120ee68012120768321284a128041a84847 = true := by decide +kernel
theorem c16 : R 16 4 0x1415056e5b840c19c050140501405014190140504405040ef00415004010040100401044050040109103a1481a06f32068283e = true := by decide +kernel
theorem c20 : R 20 4 0x10141501405014050140504405044043be0000482b60f43ce0fb4d105415056690307da6882a0a82a928183e = true := by decide +kernel
theorem c24 : R 24 1 0x21282a0083212802088320c8320c83077 = true := by decide +kernel
end Lu11d6
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d7
def R := chunk book fu11d7 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), (fun _ => none) i = some t → ¬Possible full target t) : SafeN fu11d7 i n := chunkSafe later ok
end Lu11d7
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d7
theorem c0 : R 0 4 0x9a20a82bd0f38319a20c04c00000 = true := by decide +kernel
end Lu11d7
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0 noNext)
end Lu11d7
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0 Lu11d7.safe) (appendSafe (cs c4 Lu11d7.safe) (cs c8 Lu11d7.safe))) (appendSafe (appendSafe (cs c12 Lu11d7.safe) (cs c16 Lu11d7.safe)) (appendSafe (cs c20 Lu11d7.safe) (cs c24 Lu11d7.safe))))
end Lu11d6
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu11d6.safe) (cs c4 Lu11d6.safe)) (appendSafe (cs c8 Lu11d6.safe) (cs c12 Lu11d6.safe))) (appendSafe (appendSafe (cs c16 Lu11d6.safe) (cs c20 Lu11d6.safe)) (appendSafe (cs c24 Lu11d6.safe) (appendSafe (cs c28 Lu11d6.safe) (cs c32 Lu11d6.safe))))) (appendSafe (appendSafe (appendSafe (cs c36 Lu11d6.safe) (cs c40 Lu11d6.safe)) (appendSafe (cs c44 Lu11d6.safe) (appendSafe (cs c48 Lu11d6.safe) (cs c52 Lu11d6.safe)))) (appendSafe (appendSafe (cs c56 Lu11d6.safe) (cs c60 Lu11d6.safe)) (appendSafe (cs c64 Lu11d6.safe) (appendSafe (cs c68 Lu11d6.safe) (cs c72 Lu11d6.safe))))))
end Lu11d5
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu11d5.safe) (cs c4 Lu11d5.safe)) (appendSafe (cs c8 Lu11d5.safe) (cs c12 Lu11d5.safe))) (appendSafe (appendSafe (cs c16 Lu11d5.safe) (cs c20 Lu11d5.safe)) (appendSafe (cs c24 Lu11d5.safe) (appendSafe (cs c28 Lu11d5.safe) (cs c32 Lu11d5.safe))))) (appendSafe (appendSafe (appendSafe (cs c36 Lu11d5.safe) (cs c40 Lu11d5.safe)) (appendSafe (cs c44 Lu11d5.safe) (cs c48 Lu11d5.safe))) (appendSafe (appendSafe (cs c52 Lu11d5.safe) (cs c56 Lu11d5.safe)) (appendSafe (cs c60 Lu11d5.safe) (appendSafe (cs c64 Lu11d5.safe) (cs c68 Lu11d5.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c72 Lu11d5.safe) (cs c76 Lu11d5.safe)) (appendSafe (cs c80 Lu11d5.safe) (cs c84 Lu11d5.safe))) (appendSafe (appendSafe (cs c88 Lu11d5.safe) (cs c92 Lu11d5.safe)) (appendSafe (cs c96 Lu11d5.safe) (appendSafe (cs c100 Lu11d5.safe) (cs c104 Lu11d5.safe))))) (appendSafe (appendSafe (appendSafe (cs c108 Lu11d5.safe) (cs c112 Lu11d5.safe)) (appendSafe (cs c116 Lu11d5.safe) (cs c120 Lu11d5.safe))) (appendSafe (appendSafe (cs c124 Lu11d5.safe) (cs c128 Lu11d5.safe)) (appendSafe (cs c132 Lu11d5.safe) (appendSafe (cs c136 Lu11d5.safe) (cs c140 Lu11d5.safe)))))))
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu11d4.safe) (cs c4 Lu11d4.safe)) (appendSafe (cs c8 Lu11d4.safe) (appendSafe (cs c12 Lu11d4.safe) (cs c16 Lu11d4.safe)))) (appendSafe (appendSafe (cs c20 Lu11d4.safe) (cs c24 Lu11d4.safe)) (appendSafe (cs c28 Lu11d4.safe) (appendSafe (cs c32 Lu11d4.safe) (cs c36 Lu11d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c40 Lu11d4.safe) (cs c44 Lu11d4.safe)) (appendSafe (cs c48 Lu11d4.safe) (appendSafe (cs c52 Lu11d4.safe) (cs c56 Lu11d4.safe)))) (appendSafe (appendSafe (cs c60 Lu11d4.safe) (appendSafe (cs c64 Lu11d4.safe) (cs c68 Lu11d4.safe))) (appendSafe (cs c72 Lu11d4.safe) (appendSafe (cs c76 Lu11d4.safe) (cs c80 Lu11d4.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c84 Lu11d4.safe) (cs c88 Lu11d4.safe)) (appendSafe (cs c92 Lu11d4.safe) (appendSafe (cs c96 Lu11d4.safe) (cs c100 Lu11d4.safe)))) (appendSafe (appendSafe (cs c104 Lu11d4.safe) (cs c108 Lu11d4.safe)) (appendSafe (cs c112 Lu11d4.safe) (appendSafe (cs c116 Lu11d4.safe) (cs c120 Lu11d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c124 Lu11d4.safe) (cs c128 Lu11d4.safe)) (appendSafe (cs c132 Lu11d4.safe) (appendSafe (cs c136 Lu11d4.safe) (cs c140 Lu11d4.safe)))) (appendSafe (appendSafe (cs c144 Lu11d4.safe) (appendSafe (cs c148 Lu11d4.safe) (cs c152 Lu11d4.safe))) (appendSafe (cs c156 Lu11d4.safe) (appendSafe (cs c160 Lu11d4.safe) (cs c164 Lu11d4.safe)))))))
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu11d3.safe) (appendSafe (cs c4 Lu11d3.safe) (cs c8 Lu11d3.safe))) (appendSafe (cs c12 Lu11d3.safe) (appendSafe (cs c16 Lu11d3.safe) (cs c20 Lu11d3.safe)))) (appendSafe (appendSafe (cs c24 Lu11d3.safe) (appendSafe (cs c28 Lu11d3.safe) (cs c32 Lu11d3.safe))) (appendSafe (cs c36 Lu11d3.safe) (appendSafe (cs c40 Lu11d3.safe) (cs c44 Lu11d3.safe))))) (appendSafe (appendSafe (appendSafe (cs c48 Lu11d3.safe) (appendSafe (cs c52 Lu11d3.safe) (cs c56 Lu11d3.safe))) (appendSafe (cs c60 Lu11d3.safe) (appendSafe (cs c64 Lu11d3.safe) (cs c68 Lu11d3.safe)))) (appendSafe (appendSafe (cs c72 Lu11d3.safe) (appendSafe (cs c76 Lu11d3.safe) (cs c80 Lu11d3.safe))) (appendSafe (appendSafe (cs c84 Lu11d3.safe) (cs c88 Lu11d3.safe)) (appendSafe (cs c92 Lu11d3.safe) (cs c96 Lu11d3.safe))))))
end Lu11d2
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0 Lu11d2.safe) (cs c4 Lu11d2.safe)) (appendSafe (cs c8 Lu11d2.safe) (appendSafe (cs c12 Lu11d2.safe) (cs c16 Lu11d2.safe))))
end Lu11d1
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0 Lu11d1.safe)
end Lu11d0
end CompactFront

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
theorem final11 : ¬Possible full target (MorningSuffix.rootState 11 2) := Lu11d0.safe 0 _ (by decide +kernel)
end CompactFront
theorem lower : ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17330115871674728543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 14 ≤ s := MorningSuffix.exactLower CompactFront.final11

end PEqualNP.Outside.V_meta_127888__k14
namespace PEqualNP.Outside.V_meta_127888__k14
namespace Upper

def fn (x : Fin 6 → Bool) : Bool :=
  (17330115871674728543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [18, 15]⟩], 19⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper14 : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 14 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end Upper
end PEqualNP.Outside.V_meta_127888__k14
theorem PEqualNP.Outside.V_meta_127888__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17330115871674728543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17330115871674728543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127888__k14.Upper.upper14, PEqualNP.Outside.V_meta_127888__k14.lower⟩

