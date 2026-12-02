import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_129518__k13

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
def target : Nat := 18445714333825037296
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
private theorem rootCert : Matrix.binateClique roots [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320] 9 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 9 u).words [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320] (rootState 9 u).bin = true := rootCert
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 8) (xs := [10, 42, 43]) run (by decide)
    have drops : successiveDrops target 8 [10, 42, 43] = 2 := by decide
    rw [drops] at bound
    by_contra! small
    have power : (2 : Nat)^u ≤ 2^(1 : Nat) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
theorem exactLower
    (case0 : ¬Possible full target (rootState 10 2))
    (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  have fit : (b ≤ 10 ∧ u ≤ 2) := by omega
  exact case0 ⟨b,u,fit.1,fit.2,run⟩
end MorningSuffix
end PEqualNP.Outside.V_meta_129518__k13
namespace PEqualNP.Outside.V_meta_129518__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Budget0
def book : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x3b,0x3f,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x5f,0x63,0x67,0x6b,0x6f,0x73,0x77,0x7b,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0x9f,0xa3,0xa7,0xab,0xaf,0xb3,0xb7,0xc3,0xc7,0xcb,0xd3,0xe3,0xe7,0xf3,0x103,0x107,0x10b,0x10f,0x113,0x117,0x11b,0x11f,0x123,0x127,0x12b,0x12f,0x133,0x137,0x13b,0x143,0x147,0x14b,0x14f,0x153,0x157,0x15b,0x163,0x167,0x173,0x17b,0x183,0x187,0x1c3,0x203,0x207,0x20b,0x213,0x21b,0x223,0x22b,0x233,0x243,0x24b,0x253,0x263,0x283,0x28b,0x293,0x2a3,0x2c3,0x403,0x220012,0x388012,0xa20012,0xba8a22,0x1268a22,0x231434e,0x231c34e,0x2388012,0x2388022,0x2388212,0x2388222,0x2388262,0x2388a22,0x2388a62,0x238a012,0x23a8a22,0x23a8a62,0x271434e,0x271828a,0x2718a22,0x2718a62,0x271c326,0x271c34e,0x271c38a,0x271c3ca,0x271cb26,0x2734b26,0x273cb26,0x27a638a,0x2b30a22,0x2b34b26,0x2b38a22,0x2b3cb26,0x2ba6d12,0x2ba8a12,0x2ba8a22,0x2ba8a62,0x2d30a22,0x2d34b22,0x2d34b26,0x2d9208a,0x2d9631a,0x2d9638a,0x2d9671e,0x2da638a,0x2f1828a,0x2f38a22,0x2f3cb22,0x2f3cb26,0x31ce38a]⟩
def extraWords : Array Nat := #[0xf0f0f0f,0xaaaaaaaa,0xf0f0f0f0,0xfcccfccc,0xff00ff00,0xffffffff,0x300030f0f0f0f,0x300030f0f0f0f0,0x3300330f3f0f3f,0x330033ffffffff,0xff00ffffffffff,0x30003000f000f00,0x303030303030303,0x303030307070707,0x30303030f0f0f0f,0x303030333333333,0x303030357575757,0x3030303ffffffff,0x307030703070307,0x30f030f030f030f,0x333033303330333,0x333033307770777,0x33303330fff0fff,0x333033357775777,0x3330333ffffffff,0x357035703570357,0x3ff03ff03ff03ff,0x3ff03ff0fff0fff,0x11331133ffffffff,0x1313131313131313,0x3300330033003300,0x3333333333333333,0x333333333f3f3f3f,0x3333333377777777,0x33333333ffffffff,0x333f333f333f333f,0x3377337733773377,0x33ff33ff33ff33ff,0x55555555ffffffff,0x5777577703330333,0x5777577757775777,0xa0a0a0a000000000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0ffffffff,0xa888a888a888a888,0xa888a888fcccfccc,0xa8a8a8a8fcfcfcfc,0xaa00aa00aa00aa00,0xaa00aa00ff00ff00,0xaa00aa00ffffffff,0xaaaaaaaa00000000,0xaaaaaaaaffaaffaa,0xaaaaaaaaffffffff,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xcccccccc00000000,0xcccccccc88888888,0xccccccccc0c0c0c0,0xccccccccffffffff,0xecececececececec,0xee00ee00ee00ee00,0xeecceecc00000000,0xeecceecceecceecc,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf000f000ff00ff00,0xf000f000ffffffff,0xf0c0f0c000000000,0xf0f0f0f000000000,0xf0f0f0f0fff0fff0,0xf0f0f0f0ffffffff,0xf0f3f0f3ffffffff,0xf3f3f3f3f3f3f3f3,0xfc00fc00f000f000,0xfc00fc00fc00fc00,0xfca8fca8fca8fca8,0xfcccfccc00000000,0xfcccfccca888a888,0xfcccfcccf000f000,0xfcccfcccf888f888,0xfcccfcccfcccfccc,0xfcf0fcf0fcf0fcf0,0xfcf8fcf8fcf8fcf8,0xfcfcfcfc00000000,0xfcfcfcfca8a8a8a8,0xfcfcfcfccccccccc,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcf8f8f8f8,0xfcfcfcfcfcfcfcfc,0xff00ff0000000000,0xff00ff00ffffffff,0xffaa0000ffaa0000,0xffaa0302ffaa0302,0xffaaffaaffaaffaa,0xffab0303ffab0303,0xffccffcc00000000,0xffccffccaa88aa88,0xffccffccf0c0f0c0,0xffccffccff00ff00,0xffccffccff88ff88,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xfffcfffcf0f0f0f0,0xfffcfffcfff0fff0,0xffff0303ffff0303,0xffff0303ffff3333,0xffff0333ffff0333,0xffff1313ffff1313,0xffffffff03330333,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xffffffffff00ff00]
def page0 := pageBank extraWords 12 1 8 #[0xfe]
def page1 := pageBank extraWords 11 19 15 #[0xe1fce7f99ff6ffe85fd9ff9b7f66fe61fd7ffad7f2bfe83fc1bf433ea0fd,0x16ffb8ff46fe]
def page2 := pageBank extraWords 10 88 22 #[0x8219f5e067d0c09f5a867d8c83f7820fd7283d59a0fdde83f6120fdce83f5820fdbe83f401ffd5683f404afd,0x601bf4005fdb41bf5586fd8419f73867d6c19f73067d6019f6f867d0c15f6e067db419f55867d0c0df64067d,0xcd6bdafdafe0037f402afe00f7f803efeb619f78867d8c19f78067d7219f59867dde19f6106fdce1bf7306fd,0xcd1bfb866fecccffb7e6fecf9b78040fe0176f8037fecd7f78055fe0155fb85aeeb4e7dad33fedf6bf804cfe,0x8ff4027fd00ebfb7c67e84e7fa133fedf0bf8052fe014bdb3dbdecee7f8038fe014ff8026fd0187f80617e,0x2ff4057fe00eff8001fd8ce5f8064de0163f8058ee]
def page3 := pageBank extraWords 9 150 29 #[0xccd433e806219f6d350cfa01da0f58ce503a807483d613941eb099a0fddf0907e80a483d73b941ea02ea0bd019cfee80be7f7402a41fa02539f5,0xcf7032e809819f735a0ceb7ed067d00f433e805819f730606fb683036d010c33ee69019f403e0cfb69e0675841813ee60c09f6d0604fb09a867d,0xcd6837a805419f403d0dfa029067d014833a808819f40380cfa029867dcf9832e808019f40320cfa02e863d00dc33ee6be19740470cfa01a0679,0x14837e80a41bd73db0cbb9dc867d018433ee68c19f78660cfb999867ddf9833ee7cc1b740400dfa02a867de168336da7219d6d330cfbbed067d,0xe46fa806637f406f1bfa0006abd01986fa80be37f40003dfa02b867d00ec33e80c819740580cfa02c066d00e833ec27219f61330cfbbe1067d,0x1680f680c96b5805a4ffa00056fe0169d7b00006ff4061b5ec030da76e19ad7366b4cfdb7e6b5ec02edabe00026ff00b4dfdb35fb5ac0380ded,0x18633f00018ff8070c2fc03301fd01993fe80018bfb7e68cfc033e15e0001fbf000153f80004bfa0335d9e000097e80b155b805524fa000127d,0xafe80a53bd80529cec02933f601be97b00a4b7c80522bea033d8ee019d1fe800093f400029fa0000afd01862bf00d185f806114fa0000a7d,0x1191be80019778000b3fc00022fd0119d3f00b10bb8000a1fc02123fd01093fe8084ebf80009dfc0004e7e0149cfb00a4cff806fa5fc0002dfa,0x21fa00021fd00007fe80b12fb8069b1dc02c0fed]
def page4 := pageBank extraWords 8 127 36 #[0xcd7ed0655cd683036501483027d014830275cd68302750149a867d0149a8675cd69a867500017867d0002820f50109d20f50002720f500027207501499a0f501be920f50002e9f9d,0x31067d0192d06550002b067d0169d06750186d0675e19ad0665cd6998675df9ad06750001686790149686710002904750002a067d019ae861d0176d063d00026867d0169b8675,0x32865d0002c867d01621066d00028067d0109d067d00027067d0149c867501499867d01be9067d0001686f9014a7067501499867501be906750149686f1019ec066d00031867d,0x1d0df50003533bd00037eabd000308df5000308d7501c330de5019998df501bf30df50003566b50002e8dbd000355fbd0001b8df5019af8dd5000006dbd01625866d01a6c066d,0x1d7d0000013fd0002c126d0000011fd00032dad60002d0af501a30da660186d0a750002d0a7501c30da66019ad01e5019ad27f5000315af6000001afd019aeda96000320dd5,0x1be915f50003752750003652b50001695f1000338fed00030877d000228a7d000340a7d00005087d000248a7d000230a7d0000009fd000380a7d00030817d00031467e000338a5d,0x29f90001c95f50001995fd0003795fd000006cbd0002c52e60002919f5016294e66014a719750002919750002927f5000294ff60002929f10002715f50002715750149995f5,0x6bbd0002c1ced000348fed0002c0ced000000efd0000017fd0000051fe0002122fd0000019fd0002c4e6e00027197d00000197d0002927fd000004ffe000293af6]
def page5 := pageBank extraWords 7 43 36 #[0x5ebd019ae8d9501ab35f9500028867d00027867d0149d0675016290665014a786750196d0655018ad0675cd76d061500017067d01497067500028a0f501627206500027a0f5,0x162715650149395f40002795f501b2933b501bf652b50186d076501a2d0a6501685086501c2d0a650186d0165000328dd5000353ab501a308d6501c308d65000310df50000060bd,0x16fd0002c196d0000018fd0001395fc0001d15f50003633bd00037ecbd0162919650148c88650002918f50002c15e5]
def page6 := pageBank extraWords 6 9 29 #[0x3627bc01b1d5aeca49ed006c9f6a0356595019b04a80cd7a540280cf94940674]
namespace Layer6
def R := chunk book page6 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x20e83a0e83a1e8383b83a0e83a0e87a0e0ec00000 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x10f0120021e0260681a0683a028783b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 1 0x0 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe noNext c0) (appendSafe (chunkSafe noNext c4) (chunkSafe noNext c8)))
end Layer6
namespace Layer5
def R := chunk book page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x802008000009e0081a000760080200802008003b802068001d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x200802008020e80200802008020e878778020004e008020080200802008020087a008020e8f08b802008020000831 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x20080200076008001380a0080a0280a0281845802008001d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x80a028021e878048004587a1e8021e87a1e8023c87a0087a1e8780680a00878a983a0683a1e83a1e012068f23c8186d802008001d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x20080a0080200802028004f8020080202802008020013e0083a0e8002780a028021e8780680045 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x20080a0281a028020280a028186380a0280a0283a0080a0680a0218e0e83a0083a0e87a0681a0e0223c83a028020e2560280a0281a0083a0e0204f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0xa00e0280a0280a0e8020281a028086380a0080a0280a0681a0280a0618e0681a0e81a0681a0e8184f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x20080a00802008020080a001670038020602a3c802000ef003 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x2028020281a0280a0680a02802061b60681a0e81a0681a0081a0e8186380809802008020280a0080045 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x2002404074790004f0013803 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 3 0x10040503405014050040c27800 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c0) (chunkSafe Layer6.safe c4)) (appendSafe (chunkSafe Layer6.safe c8) (appendSafe (chunkSafe Layer6.safe c12) (chunkSafe Layer6.safe c16)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c20) (appendSafe (chunkSafe Layer6.safe c24) (chunkSafe Layer6.safe c28))) (appendSafe (chunkSafe Layer6.safe c32) (appendSafe (chunkSafe Layer6.safe c36) (chunkSafe Layer6.safe c40)))))
end Layer5
namespace Layer4
def R := chunk book page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x8020080200802008020081a028020084a00802128020081a028020000a008020280a088020080a02842068015d8020e802008020083a02800598020281a00802000ee00802108020080200802108020e8020080200802008020880a06802008020083a068020083a2689a0e80153 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x83a0087a08802068f2068020081a0080a0e8f206802008020e8120e81a0283a068120e45e00802008021280200802008020080200802088020080200802088020080a00802004366680004818278020080200802008020080a0080a08802008020080208802008020082200802028020080121 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x21e87a008002783a000220083a0e81a00878598f2008f2088021e83a1e80200838068021e87a0080a1e87a02808d18021e87a028023c8f20083859 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x802008000a802008020080210802008020080200802008f2008020e8f0e581a0681a0681a0681a1e85a0681a0681a0683a0e81a0681a0e818d183a0e83a0e8021e80a0013e3c83a0280a1e80a0087a1e87a0087a06802028089f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x8021080200802008420087a10802008020080208802008220283a268020002a008021e99a008021e8021e87a4c59e0080208802008020087a00802008000a80200822008020e842008020087a008023c4360080208802008020080200802008020080200802048020e80200818db8020080200802008420080200802008021e80200818a9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x8020080200802008020080a028020081200802008020880a0080200812008020680a008020481a0083a0e54e008020081200802008020080a028020080200812008021080a008020081206812008020081a0287a1e526008020081200802008020080a02802008020081200802028020080200812008020081a0287a1e4d600802088020080200802008020080200802048020e8020083a00818db = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0x20280a02802028020480a0280a1e8020080a0281a228020280a0080a068020e8390380a0280a0280a0680a0280a028020280a0e82a0280a0281a0680a02818e587a0287a3c802000ef20083a0e8182b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x8020081a0681a0083a008420083a1e8020e8020481a0e83a0083a0e83a1e0320e83a0e45e008020081200802008020080a0284200802008020080206812008020480206812008020081a2680a1e879538020087a1e87a00802008f21e8023c8020481a3c83a008f21e8ba3c8f0e599a068020280a068023c03a3c80a3c83a108020687a0080206818d1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x20080200800108020083a0e87a1e81a0683a0e83a0e83a0e2f60080a00802028020280a1e83a0280a0080a0e80a0080a02802028020e838ef80a0280a008020080a0480a0280a0681a0281a1280a0080a0281a0280a063be008020080202802048020280a008020680a068020281a0280a02818db = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x16800148020681a061020080a008020280a028020e81a028020281a028020280a0080a0280206818ef80a0080a0280200802028120280a0080a0280a0084a0080a028081287a0e8020080a0087a1e4ae3c87a0083a1e83a008021e87a0087a1e81a0087a1e87a1e878c7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x800148001809e0080a0280200802028120280a0080a0280a1280a028020483a068020080a028020280212802068193f80a008020080a00802028120280a0280a008120080a0204a028021e80200878f983a0e83a0083a1e8020087859 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 4 0x200842008020080200822008020880a0e85a008020084200802108021e842008020003a008021e8f2008021e8021e87a2e616008021e87a1e87a008021e8023c8020481a3c83a0087a3c8f21e8ba3c8f0ef80a028020080a0280a028081281a0681a02818958020080200802028120280a028020280a1280a02802048020680a028020280a008190d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 4 0x21e83a0087a1e8f21e8f01c83a0e8781a99a008420099a0087a0e87a1e80a00879038020080200802008020081a0280200802008020081a0280200802008fa0280a008020280a1e8fa004fe0280a0080a0280a0280a0204a0681a0680a062560280a0280a0080a0283a0680a0684a0280a0280a0680a02818c7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c52 : R 52 4 0x200802008420080200882008021e83a00882008023e802008021e83a00802668fa00802008fa028781a80a1e5761e8020087a0680a1e82a0e83a0e81a028782099a3c0720681a00802068020080a0081a0687a0a4d60080a0280a0207a008020080a1e8021e8781a80a002a6008020681a1e80a0287a0087a1081a06802068020080a0081a1e828db = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c56 : R 56 4 0x8020080200802008020081a0288a00802128020009a008020280a048020084a008020680a00802028822081a00889718020080200802008002480200802008020080a00802048020080a0036e008021e8020087a028004f8a0e8020e8002d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 4 0x81a068020081a0e80a1e82a0080a028782899a1e0aa06802068020080a0081a1e8110d81a3c80a0681a0280a1e80a028020280a0087a02800a980a00802028020280a1e0a20080a0280a068020e27e00802008020080200800248020080a0280202802008420080200802008020080103 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c64 : R 64 4 0x8020e8000cbc312b3022b5b1218e0081a0280a0281a0081a1087a1e8020280a0280a0680202802003461e87a0680a1e87a3c81a3c87a0e80a1e87a3c02a66b623cb6a3c0723cb5a3cbb903802008420084a0080200822008020280a1280200802008020081a0284a00802008020680a00802028421081a0084171 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c68 : R 68 4 0x802008020480200802008020280a0080200802048020080a0a802008120081a0480200802060c20287a1e54e00802008020080206802020b202b3a020ba02b320209206c00c780a028082c80a0283a0080a0280a0280a0280a0e82a0280a0281a0680a023be0e81a0e80a0087a028084f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 4 0x20e83a0680a0e87a1e81a068f23c83a1e03a1eb7a66b321e0aa1eb5a1ebb8ef8020080200802028020080a020ba0083a0280a028020280a0080a0280a0682a0e40e0080200802008020680202b3a020d2020ca02bfa0209a06c00c78020280a028020080a00812028020280a020ca1e83a0280a0688a0080a028020281b0a8020e83935 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c76 : R 76 4 0x2008020080200802008020280a0080204802008020080a0a80200802048020081a0280204802068020e839538020081a0280a0680a06802068421e87a0280a0080a0081a0080a00800e580a0280a0280a0283a0681a028420280a0280a0681a0680a0280a0e81a0684a0a8f20281a0283a268394987a3c8021e8f20280a1e83a0e81a0080a0680a0681a0080a06878d1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c80 : R 80 4 0x200802008020080a008020680a068020280a028082e80a062f60280a0080a0283a0080a0280a0684a0080a020b20080a0280206818dbbd2f2b2ac8b2af2c9045802008020081200802008020280a0080200802068ba0080200812008020680a00802068020e83935 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 4 0x81a0280a0684a0681a0e80a0081a0481a060c20e80a0281a02802068120e81a0081a0445e0080200802028120080a0680a008020280a0280a062a60080a00802008020480a0081a00802008020481a0080a0080a02818db80a0080a0e80a0080a028020280a028020280a028020280206818d1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c88 : R 88 4 0x20080200802008020080200802008020080200802068020080200800db80a0280a0080a0280a0e8020280a0280a0684a0080a020d2068020280a0081a0640e0080a028020080a0481a0281a00802028020481a008020280a0634600802028020080a00812028020081a0281a0280a0680a020ca0680a02818ef = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c92 : R 92 4 0x3a8020281a0081a000da008185f802008020080208822008020e81a0080200842008020083a0680200802008220281a00802668fa0080a0e54e00802008020082200802000e0368023e80200882108020099a66802008fa008023e80a66802008fa668fa0080a665c6008020080200802008020680a4080200802008020080a02902008023e802008fa0680a008020280a3e99a4090167 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 4 0x802008020080208802008020e81a00802008fa008020083a0680200802008fa0290206802008fa668fa3e80a0e59e0080200802008020080202802028220080202802008024080200802001020080200802008012b8020080200802008020081a0284a00802128020084a008020680a008003e8020080a08812008020280a1081a00849718020e80038802008020e80a0e0f06d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c100 : R 100 4 0x2028020280a008020080a0480a0281a128020280a028021280a028084687a0e80a06c2a0087a1e4d6008020081200802008020080a028020080200812008020282a0080200812008120081a0482a00802061120287a1e5c61e83a0683a0e87a1e83a0281a0e81a028020e83a0083a028020e8383c396008f200042f0b303a10ac8c4863 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c104 : R 104 4 0x80200802008020080200128488023e80200802008820099a66802008fa008023e80a66802008fa0299a668015d8020080206802008020204a02b4202b3202b220210206c00bd802028020080a008020280a1e83a0280a0280a0080a0281a128020280a028020281a0a8020e8393580200802008020081a02b4202bfa02b22020fa0211a0ec00bd = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 4 0x1004010040100401004010340500401004010040103405004011f4010040520405004011f405014cd1f400a9c010040100401014090040101401004010048100401000810040100401004007cc0103095004010040d0140c270c7320080a028084880842 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c112 : R 112 4 0x8020080200802008020080a028020081200802008020282a0080200812008020682a028020081a0a8020e8395d81a1e81a0681a0083a028004e18e0081a0080016bc2cc142c8003241b63c052f0b304cb230ec904f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c116 : R 116 4 0x80b0e80a0609e0080a008020280a028020083a0680a0280a0080a0281a0080a0281a0080a00802068191780200802008020680ad080b0280ac8808528080281b042ce0080a0280200802028120280a0688a0080a028085280a028020483a0680a0281a1280202802128020681953 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 4 0x80a0280a0e80a0080a0880a02802028020281a00802028020281a02820e587a3c8021e8f20280a1e83a0e83a068020281a0087a06802068020281a1e3be02802028020e80a00802028020080a0281a0080a0280a0080a0080206818ef8020680200062f0b3054b2004c906d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c124 : R 124 3 0x802008020080200802048020680a0080200802008020680a00802008023e80a028020080a0287a004fe0280a0e80a0080a008020280a0680a0280a008220081a002f600802008120080200802008020080200802008020081a0080200800db = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c4)) (appendSafe (chunkSafe Layer5.safe c8) (chunkSafe Layer5.safe c12))) (appendSafe (appendSafe (chunkSafe Layer5.safe c16) (chunkSafe Layer5.safe c20)) (appendSafe (chunkSafe Layer5.safe c24) (chunkSafe Layer5.safe c28)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c32) (chunkSafe Layer5.safe c36)) (appendSafe (chunkSafe Layer5.safe c40) (chunkSafe Layer5.safe c44))) (appendSafe (appendSafe (chunkSafe Layer5.safe c48) (chunkSafe Layer5.safe c52)) (appendSafe (chunkSafe Layer5.safe c56) (chunkSafe Layer5.safe c60))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c64) (chunkSafe Layer5.safe c68)) (appendSafe (chunkSafe Layer5.safe c72) (chunkSafe Layer5.safe c76))) (appendSafe (appendSafe (chunkSafe Layer5.safe c80) (chunkSafe Layer5.safe c84)) (appendSafe (chunkSafe Layer5.safe c88) (chunkSafe Layer5.safe c92)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c96) (chunkSafe Layer5.safe c100)) (appendSafe (chunkSafe Layer5.safe c104) (chunkSafe Layer5.safe c108))) (appendSafe (appendSafe (chunkSafe Layer5.safe c112) (chunkSafe Layer5.safe c116)) (appendSafe (chunkSafe Layer5.safe c120) (chunkSafe Layer5.safe c124))))))
end Layer4
namespace Layer3
def R := chunk book page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x80a0280a0282a0280a0280a0e81a0682a0280a0a80a0280a0a80a0283a0681a02812028820281a068420280a0681a0682a0287a0280a6884a0682a0e77e0080200802108020080200802108020e8020084210002008020080200802008220281a00802108022080200802008020e81a008020e89a2683a10801df81a0081a3e8023c81a0281a0a8020681a0281a028020681a0281a028020687a0680a0280220802068020880a069aa0683a0689a0681a0a80a02841d58020081200812008020480204802048020e93206802008020080200802008420e81a00802008020080268882fc80a06802108020480a06802108022080a0680a2283a11 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x80a0e02a0080a028000281a0618e0280a0280a020221201a02812028080400a069aa028220280a028126a832029aa0280aa0a820684a029a2028120282a0280a6a81aa081a1280a6880a0480a22a826a9a31480a0881a1282a06a820684a029a2069aaa0c42bb8020080210802008020a8020080a008020080200802008020081200802088020081a028020080200802088020680200803188020080200801c183a0e8ba0e83a3c83a1e8420e8221e8ba0e87a1683a0a83a0e87a1e87a1083a1687a0e85a1e85a0e85aa083a1e8420e9ba4cc721e83a1e85a200020e85a1e8823cc623c83a3c89a0e89a1e8421e8421e85a1e85a9d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x80200802008020088200802008020680a008020082a00802008fa008020680a008023e8fa008020280a04802008fa3e8c2008fa0080a1680a04802008fa028120481a0086e0e83a2e83a0e8f2f283a1e8420e8221e8ba5883a1e83a0a83a0e87a1e87a1083a0887a0e85a1e83a1602a0e87a0483a6e8bb1c87a0e87a1683a1e8123cc623c83a3c83a2687a1087a1083a0a8221e87a16a2600802008020082a008020280200802008020080200802009aa0080200c5a0080200812008000c8020080a0080a0880200802006661e802068000483a0680a0e83a008020081a028009f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x20e87a2e83a1e83a008f2088021e83a0e87a1e87a2e8020e8121e87a2e83a1e87a2e83a1e87a3c8023c8220083a1e9323c0420080a0e87a0687a168021e80a027f60080200802008020080200822008120281a008020880200822008021084a0281a168020080200802088020483a068020480200822008120e8020082200882088521e87a0282a0e85a4383aa08ba0e8f200a8208802668f20e87810802008f2668780e8020e8126687a4c83a6687a2e83a3c8f20099a0880a6699a3c9620699a44802668f2588f202809fd8020088200802008fa0080210802048023e8020280a048020080200802048020a8020081a02802008020480208882188020081a028020480220882188020080a2080a20802108021080a048120680275 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x83a0e81a0280a0e83a028020681a0087a3c0681887a0e87a0683b1e80a1e82a0083a0883a02802028094983a1e8ba0e87a0e83a0280a0e87a1e87a2e83a1e87a2e83a1e87a2e8020e8121e87a3c87a3c80a0087a1005ae881a0087a0280202809ad83aa08ba0e8f23c80a0283a1e05a028026687a4c83a6687a2e83a6687a2e8020e8123c8f23c99a068023c99a3c80a008f20480a0268e0e83a0087a088020e81a0e83a00802068020281a0e87a3c050128021e8220283a1287a0683a1687a0e81a0083a028097b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x80200802008020480204802008020080a028020081200802048020080a02812008120081200802008020680a008120081200822008420282a0282a00802068020e83a1180a0282a0280a00802028020280a0a802028120280a0283a0a80a0281a0a80a0080a048020280a0299a0680a008020280a0280ae868e0080200802008120081200802008020280a008020480200812008021680a008020480204802008020081a028020480204802088022080a0a8020480204802068020e83a1b80200802048020080200802048020080a02802008020080200812008020280200812048320080204802068120a8020081204802008020691202802208023c8f1fd = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0x8020080200802048120c8020480200812008020280a00802008120081200802048020080a00802048020480204802008020680a0081210832008120681216852008120081210802068020499a669ae0681a0681a0681a1e83a0e8220682a0e81a0a81a0681a0683a0e83a0881a0483a0681a0683a0e89a0e8220682a0e85a0687a4c81a0e85a068120e81a1e8421e8ba1e9321e8960681a1681a0681a0280a0684a0681a0687a1681a0683a1681a0683a16802068120681a0687a0e80a0081a0481a060720280a0680a0081a0487a0680206811f381a0681a6e81a0681a268f21e83a0683a069120681a068181c83a1e83a0683a06912669120683a4481a0a8f25881a0e912069120e82a069123c8f25883a3c911fd = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x80200802008120080204802008020080a02812008120483200802008020081a0485a00802048120c80200802048021080200802008020680a00802068020e839fd80200802048020480200802008020080a028020081200802048120080202802008120081200812008120485200822008420282a0081200802008020680a00802068020e83a25802048020480204802008120081200802008020280a008120485200802048120080204882148020681200812008120480200802048020007a0282a00802048020681200802008181c808160426180200092008020082200802008020008a008020480200802000820099a00802008020007a0080200802088020083a10802008021e802008f1c1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x8020080200802008021080204802008420287a008020080210882008120082220862008220080a008020008200812000a2008023c99a00802208f20088200842008820288a008123c8f25895e00842008021084026802008020080208802008220283a00842088620080200802108420087a108020080210802108820087a58802008001e8020087a668020087a0087a1e9322f8020080204802048020081200802008020280a0081200812008120080200812008020280a048020480204802088021081a1680a0a80204802008020682a028020081a0083a0e8be048120481204812209821082a0a8120481204852088420a82a04812088421682a20812168122e8b93f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x2008120080204802048020081200802048020080a02802048120c8020081204802008021081a58802008120483200802048420c802068120081200802048020081a028020081a0087a1e936008020080200812048320081200802048020080a0280200812008120081200812008020088202802008120081200802048020081a02802048420c8020481a0485a1480204802048220081a008f23c9d60681a0681a0681a1e83a0e8220682a0e81a0a81a0685a0681a0e83a1683a0881a0483a0a81a0681a0e83a0e8220682a0e85a0687a2e81a0e85a068120e81a1e8421e8ba1e8ba1e8e6088220882210842108220c84a1686a0882220840268420888a1084024842088ba44842208ba208ba2e8d953 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x812048122481204812208420a84a0481204812148221082a04812048802c812260aa048222089a220601254e0280a0280a02812028120280a0e81a0680a0480a0282a02812028120280a0681a0682a0280a0480a0a80a0281a0681a0a80a0284a028120e8420284a0e80a0680a0ec7a0e8960080200802008020081200812008020280a0080200802048120081200812048320080202802008020480204802048020081a028020081a00802088022080a0a802048f23c8960080200812008120080204802008020080a0280204802048020480200802048120080202802008120081200822008420685a0081200812008020081a1680a00802068020e83a2f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 4 0x8020280a020da00802028020480a0080a02808340c83080a0280a0280a028020280a1280a0280a1e84a02802029a20280a028f20281a6a8020280a0080a06c2a00c2b0e86e0681a0681a0681a1e83a0e8220682a0e81a0681a0681a0e83a0e822068120e81a0681a0e83a2683a0682a1e9320683a0881a0483a1681a1e87a4c83a16859f3802028020080a0280a02912028020480a029320099a3c80a0282a0280a028020280a0280a0080a0280a028020283a0a80a0281a0a8020288a0283a028020289a3c8f21180200802048120c802048020080204802048020080a0280204802048020081200812008120080202802008120081200812100ba008120681216852008120081200812008020680a00882008120689a008101a0529d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 4 0x20280a0280a0288a408ca0280a229020287a0e81a229120280a029020280a0284a1e83a0680a1080a0280a020d20683a0680a3c88a0281a2280a2287a2e80a0680a2287a2e87a2f80a0280a6a80a0280a0280a048f21e81a028120280a0280a0280a049003c81a1e81a0a80a669020281a4085a1480a0281202902068f20682a4480a068223c80a048123c9623c8be0ea822e83a3c99a008f20e878328f2008026687a4c83a6687a4c8020e8126687a2e83a3c8f26681a008f2048f26699a3c962008f208802668f26699a66999f380200802008f2660ea06802048023c8f2660e2008f26681a6685a0687a1e87a06838308f20e89a068f20e85a0687a1e8f21e8ba1e87a3c8f1c1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c52 : R 52 4 0x2008020e8383e81a008120083a008420083a1e8020e87a0683a1681a0e81a0681a0683a0e83a1681a0e83a1681a0e83a1e83a1e0c20e83a0e7060080a0280a008120280a168020280a028021e83a0280a0280a0280a0080a0282a0280a0e80a068ba0080a0282a0283a0a80a0080a0a80a02802028020e839f3802028020080a0280a0289a028020480a008f21e80a0282a0280a028020280a0280a0e80a0080a0280a028020283a0a80a0281a0a8020284a0281a028021e879fd80a0280a0480a2280a0280a0283a0681a2280a2080a0480a0480a0280a0281a0681a2280a1080a0a80a409023280a2280a0483a4c81a1680a108120280a0681a06902448ca028fa6680a06902028820e9120e9129d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c56 : R 56 4 0x80a0480a1280a0280a0280a0283a0681a1280a0880a0480a128121480a0a80a2280a2280a0483a2e81a1680a088120280a1680a0281a0681a1289a3280a0880a020da0681a06c2a02c821e80a0684a028420e85a0e85ab180a0282a0280a0080a0280a0280a0282a0080a0480a0e82a0280a0682a0280a00802028120280a6681a0281a00802028020481a008020280ae872e00802028084080a008120080a00812028020083a0281a0280a0a80a0280a0080a0280a0e82a0280a0682a0280a0280a0e81a028083480a02839cb83a1e8ba0e87a0e87a0083a0e87a1e87a2e83a1e87a2e8020e8121e87a2e83a1e87a3c83a1e932008021e8123c0ca0e81a00ba21e8020087a1e87a1e879e9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 4 0x802028020080a02152028020480a0280a0214a02802041404e80a0282a0280a0280a0080a0280a0280a028020280a028384c80a0281a0a802029a20280a028021e80a0281a12802029a30ac826180a0480a1280a0480a048084a80a0480a2280a12878488384680a0280a2280a0280a1e83a0684a028220280a0280a1281a0e81a1280a0880a028784480a0684a029a20687a0684a028421ec2a1ec3a7580200802008120080204802008020080a02802008020081a1680a008120080200812008220080a0481200802008020680a00802068120083a0e72e0280a0280a008020080a02802028120080a0481a0e80a068ba0280a0280a00802028120680a0280a0080a0210a02802008020680200839b7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c64 : R 64 4 0x87a1e8f23c8f21e8ba3c8421e8123c87a2e8f21e8b85687a3c8ba1e8f20487a109605e8f21e8f21e8f2660e23c812661726687a3c962668f23c82a3c8ba3c8f2108f2268f2128f2048f2588f2589ae0280a008020080a028020080a0480a02802028085a80a0280a0214a0080a0480a021620683a0281a0a80a008020081a008020e6660e83a0e8020683a0e81a008020681a0081a1e8f0501221e81a0e85a0087a088020e8121e81a0ec7a0e8020083a0e83a0e8398f80200802008020681a008120681a1615a0081a0e81a0680a0281a0681a0e8784e11a0e81a0e81a0681949 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c68 : R 68 4 0x20280a0280a0280a02812028121e83a0680a2080a0280a0280a0480a049023681a0e81a0280a029024080a0480a409023281a0e81a4080a3c80a0685a0281a0883a2681a0a80a0487a4c87a578120481204812048821082a128620481204812208422685204812040f24c8424490220812268122e8b94980a0280a0480a0480a2680a2280a0283a0681a0288202812028120216a0210a0280a0681a0680a02902028120e8420685a069021680a0480a2e80a4081a4c81a2681a409123280a4099a0281a0283a4483a8984a1289a2288a128ba1689a12860621822284a2e85a2684a409024c85a448ca409622689a228ba368b949 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 4 0x80a02808788887680a0280a4080a021d0721c20680a6a80a6a80a6880a6a80a0280aa0a820680a689a86e80a6a81202a826a9a24280a0688a028120280a6a81aa019a0688a029aa06a82029a26a81aa09aa8980a1e8020087a0680a1e82a1e8786c80a0e83a0680a1e1aa0287a1e8f06880a0681a0a80a1e82aa08f0668f20281a068020081a00802028020681a1e829e980a0280a0280a0280a2080a3c87a0689a028126a8320280a0280a0280a6a8f21e81a0a80a689a86480a0280a029aa0687a0682a02822028120281a3c81a0a80a208f26a8820280a048120682a3c85a6a9fe008020081204832008120080200802048020080a028020480204802008020081200802028020081200812008121083200812068121680204802048020080206912028022080206812008126699a6b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c76 : R 76 4 0x8020082a0082a008020a802108023e8020280a0488a0c802008020080200842008020680a2280200802009aa20202008020680a008120088200802028822080220802028120481a008824d8023c8820099a3e87a3c83a068f21687a3c81a1e83a068f07c1ca1e81a0283a0e802008f20680a008820e8023c8022081a008820281a0083a0e8f21683a0682a0e8f21686e1e80a0287a0287a1e8f07e80a1e81a2280a1e82a1e8f2008021e8f20680a1e82a0e83a0680a1e1e87081a068020081a00802028020681a1e829cb842109a23e88210882101f07a9a2688821088210a12769a2689a2681ba6a1aa208826aa12849a135 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c80 : R 80 4 0x8020280a0280a0282a008020080a1e87a028020283a0080a06812028182281af081b0a8188481ac88f31481b2459e0283a1281a0080a3c8020081a0687a1680a1e80a0083a3c0823cbc2a0c2a3c1a23cb5a3cc6a3cc913f87a0e81a0287a3c87a3c20a3c83a0e99a0685a6681a668021e87a0e87a3c07a3cb92a0b8a3cb323c19a3cb5a3cbb971802008020080210882008020081a1080210802008420080200842008022080206842008420080200802088020080a0284a00800748020081a0280210802028120481a0084225 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 4 0x200802008020080200232008020680200802008020081a04802028020222a020d202b4202bfa02b32021d206c016783a0683a0083a1e802000caf0c2acc1cad6c488827e1a0e81a0681b120c2f0c2acc1c2d6c487f87a0283a1280a0683a1e80a3c82a0283a0e83a0281a668f08287a0684a0283a0e83a3c0923cbc2a0c2a3c1b23cb5a3cc623cc9199 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c88 : R 88 4 0x2028f20280a068020281a3c80a008020299a1e25a1e8020083a3c0e23cbc30ab323c1fa3cb5a3cc3a3cc915380a0280a0280a0280a0283a0681a0a80a0480a0280a0280a0283a0681a0a80a0480a0282a0280a229aa0681a0682a0a80a0281a0681a0a80a04a820281a12822028120e9ba028223980200802008020080200802002320e81a008020080210802008020e802008083680ae68089480acc8087880ad683b125ee0080200802008fa008020083a068020084200822008020024a0e81a00802008021080a068f2208020283a40b989023a40c2a401da40b5b12c49cb = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c92 : R 92 4 0x80a0288a0280a0288a4080a0288a0287a5883a028422280a0280a4080a0280a1287a0e81a0280a0280a0222a0683a0680a3c88a0281a2280a2287a2e80a0688a0288a1e87a2580200842008420080208802008020883a068020080220802008020e81a00802008020e81a1e8420080a0e8883c88ade9aacc8888088ad68baf872e0699a4481a0e8f22e87a669621e8f23c99a0699a1681a1e8f20287a068388887a028023c83a2681a3c83a16802068121e87a3c80a1e8ba008f21e8ba028021e8423c8f21b87a008f21080a3c81a1e8f2028020e83a0081a0087a0e8021e81a0480a3c0ea3cbc30ab323c2623cb223cc623cc9171 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 4 0x80a0480a2280a0480a0480a4080a1088a02902028120e9320689a0688a0a80a0280a0280a0283a0681a0a80a1080a0280a0281a0681a0a80a0880a0281a0681a0a88a028223c80a0682a028120e89a0e85a89802008020080200842008020680a0080200802008020280a008020680a008020689a028f200902d0c0b02902c89009a903169130468e0280a028120288a0280a0280a0e81a0688a0288202812028120280a0280a0681a0688a0284202902029024026a02902028120e932069120280a0681a06902448ca028fa6680a06902028820e9120e9127f8120481204812048420882a2281204812048220882a0481204822089122a9023e812448124c93135 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c100 : R 100 4 0x8020080200802008020081a028020082200802088020080a0280200802008120280a008020680a0e8220084af084b0a84ad28989e84b1c89b2472e0080a0280a0280a0282a0080a008020287a1e83a0080a068120281a060a206bc206c2a0627206c223cc5206c916783a0e83a0e8f20e87a1083a1e8ba0e87a1283a0a83a0e87a1e87a0e87a0e85a1e85a0e822a083a1e83a6e8ba1e9a20e87a0a8820e82a1e8f31a8f20e8f20a83a0a87a1e8421e85a1287a1687a089ae0689a0681a0689a3c81a0e81a0e89a0681a2681a6681a0e9120683a1e83a0684a0e81a2283a3c20a3c81a0e83a4c09a76b624cb6ad8b124cc724cbb9df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c104 : R 104 4 0x81a0e85a0683a0e87a0683a0e87a0683a1681a0e81a0e80a0681a0e83a0e85a0683a0e85a0081a0483a0e87a0683a2680a1e8ba002220680a0083a028020e839fd81a0081a0880a0628a0683a028020280a0081a0685a0081a0e8020681a0480a0681a0621a0e0fa0ebc20ec920eb330ab220ec720ec91ada280a0280af2bd2f2b32c8b2af2c9075802008020080200822008020680a008020a8020080a02802008020081a02802008420280a0e80216c3216c2a1628222c1a22c7216bd9ad = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 4 0x2008020080200802008020880202802008020082200802008022080a0280af0808aa80b0a80ac880b0a80b1c81b245c60080200822008020081a00802008020082a00802008020680a00802008084080af0808a880acc80ac880b1c81b245c60080200802008020081a028020080206802008008c808a480af0808a680acc80ae080b1c81b244d60280a022920280a0280a1e8020280a0282a0280a0280a0080a0280a0e82a0280a0682a0080a0880a0280a0e80a0684a0080a0222a0080a028020e839df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c112 : R 112 4 0x80200802008020080a00802008020880200802008820280a02bc2022ca02c2a02b2202c2a02c7206c91498020080200802008020a8020081a028020080206802008020024a0280af0808b4808b080b0a80b0680b1c81b2459e028120284a0280a0280a0280a0e81a0684a02822028120284a04852022ca022c20288a028120e8ba0685a0280a1680a0281a0681a1289a3280a0880a022420681a06c2a02c821e80a0684a028420e85a0e85a938120481204812048821082a128120428204812088420a8aa048120423a08840ae2b220812268122e8b949 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c116 : R 116 4 0x80a0280a1280a028020480a008020e80a0280a0280a0280a0080a0281a0680a0682a0080a0880a0280a0680a0682a0080a02802088020280206801d580a0280a0280a0280a0287a0e81a0a80a0480a0280a0280a0287a0e81a0a80a0880a0280a029aa2e81a0e81a0a882028120280a6a81a0e81a0a80a0487a0281a2e8ba1e85a028223980a0280a0280a028220280a0e81a0682a028120280a0280a0a80a0283a0681a0a80a0480a0a80a0280a229aa0681a0682a028120284a0281a0680a048123c80a068ba028120e89a028224d80a0480a1280a0480a10812022aa0229a0288a028120e8ba0685a0684a0a80a0280a0280a0283a0681a0a80a0880a0285a0280a0681a0682a2280a0880a022520681a0682a028821e80a0682a028120e85a0e85a9d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 4 0x81a0080206322008020681a0e83a0683a0e80a0681a0ec4a0e11a0ebc20eb30bec9a0eb220ec4935802008020080208802008020e81a00802008fa008020083a0680200802008fa0281a44802008fa02838440b26abc26ab326a2e26ab2276319c180a0280a02808c4848c280a0480a02300be81a6a80a089a8bc80a0280a049aa4280a6a80a02a82a081a1280a689a8ba80a0480a6a80a029aa06a820684a029a202812029aaa09aa682e2029aa06a820684a029a2069aaa0c426ac42d980200802008020081a00802008020080204802008020280a008020080a0210a02bc202c0a02c0a022da02c6206c1171 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c124 : R 124 4 0x80a0280a0280a02808dc80a04368d881a6a80a049aa0c80a0280a0280a0480a6aa82a081a0a80a689a8d680a029aa02812029aa06a820682a0282202812029aa06a820682a02882a09a2029aa028120481a6aa82169aa18aee008020080200802008021e83a0080200802008023e8020080200802003520e81a0212a02bc202b32023120234a02b221ec498f802008021080200802008020e81a008020080208802008220281a008020883a0880200800d087a0e80a0e84af084b0a848c2338cc84ad2c4b1272e1e83a0683a1e83a0281a0e81a028020e83a0083a028021e1221ebc21eb30c0c9a1eb221ec4a1e3293f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c128 : R 128 4 0x200802008020087a008020080200802008fa0080200802003520283a0214a02bc202b320237202b2202c3a1ec496781a1e81a0681a0083a0280050bc2cc36ac801324390a9e2800e08020280a02c904ebc2cc362c800b2424e008020080200802008020680a0080200802008020680a008023e8020080a02902008023e80a0281a008f84c0ba6abc26ab326ab226ac526e379cb = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 4 0x81a0681a0685a0e80a0681a0e81a0681a0280a0681a0280a0080a028020e878e432a0e80a0682a0283a0a802069a20680a0081a0668e66382003c056bc2ccb230a028eec9077802008020080200802008020680a008020080200822008020080208802008020881a028020215202bc202b32023b202b220202206c91ad8020080200802008020081a028020084200802108020080a02802003aa008020881a02802008220280a1e80222bc222c28e839a22b4a2201b24c91d5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c136 : R 136 4 0x87a1e87a068f2028f2028f23c8020299af4bcaca99ac699aca99af299af299b2440e008020080206802008020080200800d480a028085a80ad080acc80ac880b0a80b1681b244860080200802108020080206802008020080208802008020080208802008020881a028020216202bc202b32023ca02b220203206c91a380a0080a028020480a008020e80a0280a0280a0080a0280a0682a0080a0281a0a8020280a02c3a0681a0281a0a802028220280206801ad = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c140 : R 140 4 0x20280a0280a0280a2280a0283a0681a0280a0280a0480a0280a0681a068220280a028120681a06912028fa0280a04812069320681a0a80a3e99a0281a0a82a0e80a3e8460681a1681a1681a1e81a0e81a0e85a0681a2681a0e83a0e81a0a83a0682a6681a0e85a0683a4481a0e8789687a0683a0e8b85e8bade9daccb72c88bb1c8baee7f61e8023c842028f20687a3c80a0083a0e83a0081a0e8021e81a0480a0e87a3c1723cbc30ab323c3d23cc2a3cc623cc917b83a0e8ba0e83a3cbca0e87a0e8221e8ba5883a1e84a0e82a0e83a1e87a1e83a1687a0e85a1e85a0e820ee83a1e8420e87a0e87a0a8820c83a1687a3cc3a3c83a3c82a0e89a1e87a0487a1684a1e85a1e84289 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 4 0x80a0288a0280a0288a4080a1080a0283a4c81a0688a028122280a0280a0880a1280a0283a0681a0a80a1080ac8808b680a0281a0681a0a80a0a80a1080a2281a2e81a0880a088123c80a0682a028120e89a0e85a9d802008020081a008020080200802003520280a0218a02b4202b3202b22023ea02c5a06c11218020080208802008020680200802008020081a0280200802028086080ad080b0280b02808f880b1681b0454e0280a2280a0280a22902c880a1080a0283a4c81a0688a02842228620280a028220284a0280a0e81a0685a0284202b22023e20280a0681a063da02c0a028820288a0e8ba068223c80a0688a028820e89a0e85a93 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c148 : R 148 2 0x20280a0280a0280a1080a2082a028f21e81a2280a0488a0280a0280a0280a128f21e81a0a80a10888fc80a0280a029aa0687a0682a02822028120281a3c81a0a80a208f22080a028120481a0a8f21688a18a260280a2280a0280a4080a0280a0483a4c81a0684a028120280a0280a0280a0e81a0682a028220280a0280a0681a0682a088320282a0280a2288a0681a0682a2080a0887a0281a0a82a0e85a0285a6b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c4)) (appendSafe (chunkSafe Layer4.safe c8) (chunkSafe Layer4.safe c12))) (appendSafe (appendSafe (chunkSafe Layer4.safe c16) (chunkSafe Layer4.safe c20)) (appendSafe (chunkSafe Layer4.safe c24) (appendSafe (chunkSafe Layer4.safe c28) (chunkSafe Layer4.safe c32))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c36) (chunkSafe Layer4.safe c40)) (appendSafe (chunkSafe Layer4.safe c44) (appendSafe (chunkSafe Layer4.safe c48) (chunkSafe Layer4.safe c52)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c56) (chunkSafe Layer4.safe c60)) (appendSafe (chunkSafe Layer4.safe c64) (appendSafe (chunkSafe Layer4.safe c68) (chunkSafe Layer4.safe c72)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c76) (chunkSafe Layer4.safe c80)) (appendSafe (chunkSafe Layer4.safe c84) (chunkSafe Layer4.safe c88))) (appendSafe (appendSafe (chunkSafe Layer4.safe c92) (chunkSafe Layer4.safe c96)) (appendSafe (chunkSafe Layer4.safe c100) (appendSafe (chunkSafe Layer4.safe c104) (chunkSafe Layer4.safe c108))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c112) (chunkSafe Layer4.safe c116)) (appendSafe (chunkSafe Layer4.safe c120) (appendSafe (chunkSafe Layer4.safe c124) (chunkSafe Layer4.safe c128)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c132) (chunkSafe Layer4.safe c136)) (appendSafe (chunkSafe Layer4.safe c140) (appendSafe (chunkSafe Layer4.safe c144) (chunkSafe Layer4.safe c148)))))))
end Layer3
namespace Layer2
def R := chunk book page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x83a0e83a1283a2e83a0e8f20e87a1083a0887a2e83a1e85a0e82a0e8ba2e0220e84a0e83a1e87a1e8420e85a1e83a1687a1683a168f24083a2e87a2e9631483a0884a1887a2e89a3283a0a8ba1ab0a0e87a1083aa69331c87aaa88a1e85a200120e85a1e8823cc623c83a3c89a0e89a1e8421e8421e85a1e85bc982a0a82a0a86a0a82a2282a2e85a1686a0a8320a86a0a82a0a84a128ba1685a1a82a0c82a0a01a128ca128aa1685804a92a485a1685a7282a86ac22684a708aa169ca2e8da2581a0681a0681a0681a3e81a0899a3c8380281a1283a4c81a0a81a0681a0681a0881aa699a3c83a2681aa483a1681aa481a0681a0881aa683a3c83aa681a1283a1681aa481a0881aa699ab09020e85a06a9266a923ea1a068fa0e89a1086206a92a6c620e93266932a6c8a0e85aa69ca06a92228c3a188220a8a268fa28882148fa208f8008824c89a44a8a3e892208623e8823e8827893226a8a0c89b0aa8aa2932a2c72a489a3e8c228932369122a8fa308fa86a92449329293225 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x83a2e83a1283a1283a2e8f24083a2e87a2e9601483a0884a0c87a2e89a3283a0a8ba1a83a0e8ba0e83a3cbca0e87a1083a0887a2e9621e85a0e82a0e83a1e87a1e8420e85a1e83a1687a1683a1603a0e87a1083b1c87a0e87a1683a1687a208f3188f20e8f22683a2687a1087a1087a1687a16e5e0280a0280a0280a02a920284a0204a028101003a06a92028120280a0280a0288a02a920281202a92c2b0a0682a02a8a02a92a480a0480aa481ac281a0a80aa280a0480aa481ac281a0a80aa280a0488a1480aa4a900c81aa6b0a4c81a0aa9a7280aa284a28b0aa280aa481aa4b0b22de60280a0284a028ba02a920280a028080a80a0487a0e81aa480a0480a2e80a1280a02a920280aa480a0480aa487a0e81a0a80aa280aa49631480aa484a1a81a5883a2e81aa489a3280aa28bb0a80aa4a920281202a92a4c7206a9a0e81a0aa980680aa280a0480aa481a0e81a0a80aa287aa280a1081aa487a16f260681a0681a0681a06882068223c87a0ea9a0684a0e8ba0682a0681a0681a0682206a9a3c87a0e89a06a920e85a06a920681aa681a0881aa687aaa88a0e85a06a920682206a9a0e87a0ea9a069020e85a06a923ca92209e2068820e89a1086206a92a6c720e8ba3c8baa6c8a0e85aa69ca06a92228c3ab = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x80a0280a0280a22902028fa6a05a02812668f2f281a4080a049022480a0280a0280a2280a2280a0480a2299a3c81a0a80a2080a0280aa480a1280a0480b1c81a3c81a0a80b0a80a0480a4081a6681a0a80a3e80a0488a1480a40903188180299a4c81a0a9122a80a3e84a2899a3e80a3e81a4499a44eae0288a0284a0284a028ba028824006202812128321e9620e8ba0688a268ca02812228520280a2280a0280a2290202882028121e9620e81a2280a0480a0280a0280a0480a1287a0e81a0a80a1080a0280a0480b1c81a0e81a0a80a1680a0480a2288b1681a0e81a0a8821a80a2087a2080a1081a2687a16ed610842308421a8423e05a208825a842228da12832108423e882208521086220842268481202a20852109ca30c72208422684a208523ec6230c5a3e8424090000882308823084a0c832588825787a1e87a1e99a1e9623c8829a96a1e8421e8ba588f22e87a169623687a1e8f23c8f22087a2e8f25887a3c89a1e8ba3c8ba1e8b81087a3c8821ec723c87a2e8f2a687a128f22e87a2e8f23e99b1899a1e9326600a1e902669321e9323c962208c23c8823c89a208c23c962208c23c8ba3c8ba588da3c8ba588da3c8ba228c3f1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x81204812048120ca722c81230812048fa2082a26812048102a81214812048222082a048120c8121481204822209326e9325a8da34812288fa288a24c8124c931fd81204812048121481214812048fa2082a22812048121481214812048222082a048121481242812040a20889a6e9aa3e8c2048a23e812448922a9324c77e2e8ba4c93258962588ba369622e962328ba1a09a2e960249622e9622e9621a8ba18a1022a122e96276ba2588da7691a58932589824c96232932249625c971f38ba2e9324c9625896218a7a388ba30962608ba588ba360822e9601e9601c8ba149622e8da588ba8406a848622e942848ba54962609da9a97a4c8a2589824c9624c9625c97225 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x204812048326c872048920481204812249a23e82a408103c8121481204812040ea080e20a8126890a4e8b2048526e90a368d20490a0489242822689b8309aa6896a049ba040a02206a4382208822088220888210842188220c88a16822088220884210842188220c84a1682208842288522e85a2093a0884218820368ba08a12848ba368b83477e1685a1685a26912588ba2e85a2e86a1686a548ea1685a260ca2e8ba2e85a2e86a16832548b2269b8308ba2e85a1a86a849322e9526e8ba1a9ba249521c962589822e8da588c2548b24382a0a82a0c82a2482a0a84a409da4485a0a8920a0ba0a8320a82a120b2169121682a129426a90a7693a6a942129aa169ba1686a1a9da6e85a6a9dae89d9e9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x20882208822088222084210862088321285a088221882208842188c21285a088221084210862088322e85a208c208842188204c8ba089625884a1a8b84a7a6088621812208852088220882210842108220c84a168220c8221888046822148ba60822148220888210112108623088a1084038842088ba44842208ba208ba2e8da0782a0a82a0a82a0a9022285a1685a1a82a1482a0a82a0a8aa1288a168521a82a0a84a2e8ba1685a1a828429020a8ba2882a168aa0a892589621686a409822a101fd8120c8120c8120481204812048821082a0a83204832048320489204852208c204852048103e8120485a1085a1486a04812168421682a20812168122e8b9e9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0x20481204812048320483204812108220a82a048320c812048220882a04812048220885a0a812148122416056822188221882a1a828548420485a04098207a60483204832048120c8120483204812108220a82a0414a0485208862088621698204832048320c8120413a088620882a040fa04812088221682a10812168122e8ba0781204812048120481214812148fa2082a128120481214892088820a812048120485204142088822684a3e81226812088623e97a0a8aa0489258961d58120c8521c812148121481204812048120c8821082a128120c81214882148c21c8121489a148da1c812148120413a0485224822101120a8aa04812040ea08840320b220812268102407a4d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x81a0881a1681a0881a1681a1681a1681a5881a0887a5883a2e83a168421881a0a85a1a81a0681a0681a0687a0e83a1681a0a83a1681a0a81a0685a0681a0e85a1283a1681a0a81a0683a0e83a1681a0a83a1681a0a87a2e81a0e85a061aa0e85a0689a1e8ba1e8ba0e85a1686a0e85a16c838d82a0a82a1a82a1482a0a88a2a82a2e85a0a8321482a0a82a0a84a128ba1685a1a82a0c82a0a84a129ea1685a12a921685a1686a0ac822e89a1686a228c21686a2e8da1ac822580a0480a4080a0480a0480a409a86880a0a8121480a6a80a229006680a409a86480a04998628f06080a0280a0a9aa1a80a2280a0280a0288a668f206902028820282a0284a0280a028085e81a3c81aa480aa299a409322a80a1281a4085a1a80a3e9028680a229020699a0690244c2a028fa669620281a4080a3e9030a99b0a99b2103e068420685a068220685a0685a0685a06a12068221ea120e9320e85a2e1720682a1686a0681a0681a0681a1e83a0e85a0682a0e85a0682a0681a0681a0e83a0e85a0682a0e85a0682a0681a0e89a1283a1681a0a87a4c81a0e85a0616a0e85a069121e9321e9320e85a1686a0e85a16c8383 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x85a1885a1485a1485a189120c85a369608685a148ba369821685a2689a2e8ba2e85a1a8ba168688085a2e1ba2e85a2e85a4c1824c85a2e8da448ba268ba268ba368ba3686e028120282a02812028120282a0282a0282a048320282a0a86a02212028120e20a062020280a0280a0282a0282a0280a0e81a0682a028120282a0a80a0281a0681a0a80a0480a0281a0681a0a80a0480a1280a221f87c81a1681a1681a0a85a1a80a0482b2083a0281a0a80aa283b0a83b20e36028120282a0282a0a86a0282a048320282a041ea028120282a0282a021e2028120e8ba0685a0282a0282a0280a0a80a0282a0280a0e81a0682a02812029620284a0685a0685a0682a168da028120a8320282a0a80a021b20685a0681a0a80a0482b0a80a0281a0681a0a80a0483a0281a0a80aa283a1683a16f26028120284a0284a121da0282a04832028120284a04852021d2021ca0288a028121e1c20e1ba0282a1286a0284a0284a0280a0280a0282a1e83a0684a028220282a0284a1e84a2e86a0284a0684a1686a02822129c2028086c80a1288a0683a4c81a1289a7a80a0880a0217a0683a06c2a02c821e80a0684a028421ec2a1ec83fb = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x82a0a82a0a82a0c82a2a84a409da4485a0a82a0a82a0c82a0c8487485a4485a0a84a6a85a6e85a5482a4284a149a8908585c9ba1882a42922769ba169226a9da76ba21182a0c82a1482a1482a0c9008e82a148ba3085a3685a2a9520a82a0a82a1288a2e85a1682a1482a0a8487285a1685a0a84a4019a1685a168aa0a8aa4c89a169022e8da2e86e2288a6a9024088a4085222852588ba4488a3021078902229022488a149708c9622e9122a88a6a9a864902149a88a97088a122e9bb0a9aa9a932448da40892448a24c97a408922496260962578ba2e9324c96258962608ba588622e8da588b8828ba581c2588ba36962188ba149622ea1062a122e952841722e90a589dae896260932588a24c97a589824c96260962609626098239 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x802008020080200802228222a80204802268023c87a00802008020081268852009a200802688f21e802008020480208802009a20287a0081200882008220080a3c8f26889a14802128f26889a0016836a92f0a92cca92c8a9092a9318ae324bde0080200802008020081200812008020680a00802008020081200812008020680a0080204802009a20280a0a80204802048020080a02802088026880a0a80a1287a128020a0aa0abc20ab520ab220ac92a4c5226c92a7812048120c8121481204812048821082a0a812041ea04812088420a8aa0a8320483204892048920485208862108c20a83214812048221685a0a8820485a148122e8ba118120c8120c8120c8120c812248120c882308421885a148aa048120481204812208420a82a0c812048120485216842168520485204812168421682a20812168122e8ba11 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 4 0x200802002ca202c200802008fa0082200802002b8ac2aa009a2009a2009a200802688026880200a82a0802689a246802009a210802a09a27691a00802209a200802009a202a80a2a826880202a805e0eaa4bc2a4c2aa4b32a425aa4b5b12c4af78021e80a0e84a0281a0e87a1e878a8802028f20a80a0e83a028f0a680a008220087a1e8f0a48020281aa08f0a28f20087a0684a0283a0e83a3c0e23cbc23cc2ac2c2a3c2523cb5a3cc623cc926188a22a926a902222824027a222709a9128888a0ca221ca92a490222902229eab8ac24486a229e288262a4a92a4a9096a989491288a927090224a2240a9ab890286a22b8a1aa490224892448aab88da8895a8980a0280a0280a0282a029320283a0689a0280a0280a0280a0e81a0682a028120280a0280a0681a0682a028120280a0681a1283a2680a0682a029a21617216bc216b3216b2002c524cc9216c2a61 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 4 0x2008020480204802008fa0081200812008421e9620e802008023e80200802008021087a0e8020080200802009a2202f20283a3c88200802108022080a1e80a2287a4019240b9b0ab324027a40b5a40c3a58c4a9381a669120683a3c8ba1e99a5887a3c81a6685a0687a3c80a1e81a0e2b21e80a008f20e89a068f20e89a0081a0887a1e8f2028021e8823c87a2e80a1e88a009986299af0c2acc9989c99ad699b1899b24998baa4e1e8020087a1e8f0b880a008120087a1e8f0b68021e80a3c88a028f20683a1e8f2028f20a80a0e83a02818aa87a0684a0283a0e83a3cc923c1823cbc30ab323c26a3cb5a3cc623cc924380200802008020480204802008020081a02802008020480204802008020081a028020081200802209a20280a008120081200822008426891a0282a0282a008020280aa08020a0f20abc20ab520a2d20ab22a4c5324c92b1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c52 : R 52 4 0x20681a0689a0681a0685a3c81a0e81a0e89a0681a4481a0689a443220683a1e83a0684a0e81a1281a6e82a1a81aa081a0e9ba1081a3c81a1683a268ba0683a3c28a3c81a0e83a4c1124cb92aab8a4cb32e2b224cc724cbbabb802108022080210802108023e80210882008fa00842069120288a00802008120084200802008020680a008120082200802008020280a00812008822086200842008820689a0282a008020280a3c802401a240bc30ab324031a40b2240c6244c93018421088220882108821089a1288210882108821088a128fa3e3123e84244902208422288a588825cbc30ac28c23025cb4a5cc625ec91ad8020080200802108821880200842208020e81a0080210802008021088200802108020e8ba068020080220802008020883a0680200802002ba0281a1e8420083a16802222fa2219a22b4302b322228222c5a2ec129d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c56 : R 56 4 0x20080200802168020a840d080200802008020e81a0085a00802688020a802009a2008026883a06802049a214802008422e8020281a1680268812428020e9a21690a00802009a20281a0e8006c13aa4c32a4b32a4c2aa4c1aa4c72aabdae380200802008020080212820ce802048020087a0e8020080200802049a2148020a802009a21e83a00802688020480208802088020283a168020480208802009a20283a1e9a2168320084a1e84a128006a132a4bc2a4b32a4b22a4c92a4c72b0c930182a0a86a0a82a2282a1682a1686a0a82a0a84a1285a1685a0a8326a82a169b8c885a0a898a889a0a85a128d8488daf09fb0ac2ac8023148db2472e0e83a0e83a3c83a1e84a0e87a1083a0a87a2e83a0e83a1e87a1e83a1e85a0e8221e83a16a820e87a0e9ba2e87a0883a0a8ba1a87a6a83a1e8f0a487a088f0cc8f20e87a1e84a1e85a1e84a5811a58bc2b0c2b0ab2258c525832a58c92e3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 4 0x8020037a00802008020034a00802048020080200802008020080204802008220081a04802008020080208802008f200802008026880a068087480af080b0a80acc80ac880b0a80b1cc932495e0080200800dc80200812008020085a008020e81a008020036a00802008020e8020081200802008020080206812008020080206802002ba02362021ca02bc202c2a02b3202b8202c720ec925781a0e85a0683a0e87a0683a0683a1681a0e81a0e80a0681a0e83a0e85a0683a0e85a0081a0883a0e87a0683a2680a0083a082b20680a0083a028021e1c21ebc21ec2a1eb330ab221ec721ec921e35a7581a0081a0635202802048020681a168020683a0081a0281a0a80a0634a0683a0281a0a80a0680a0280a0681a0682a0281a0683a062aa0ec920e1ba0ebc20ec2a0eb330ab220ec720ec924d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c64 : R 64 4 0x8020080200802048020480200812008020680a00802008120081200802048020081a0280204802048020480200802209a20280a008ba008820282a0282a008220080a028f2008285082af082ad4828ea82b08a9314c9324aee0a82a0a82a0a82a2282a2e85a1686a0a8320a82a0a82a1284a2e85a1686a0a8320a82a1284a2a9ea1685a1686a36962a485a1685a2a82a0c9622689a7a8622e8da128621b802088020880208802088220037a0036a00842008220685a0282a00812008220080200802008020680a008120082208862008120084200842008220685a0282a008020a8020080a02802002ca0280a0e802121da12bc2123a212b330ab2212c7216c9315822088220884a208420885a0a82208860e6392108221682a3e828d08420885a0a8fa3e2c24082a4c84a50bc0e238250c2b0ab2250c7324c91c1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c68 : R 68 4 0x20882208820fc3ea08842083e0f6822088424e9a210822769ba109a2108224684a6e842689d8f49a2129d87c15a7abc27ab30f2c9a7ab2312c49cb802008020081200802008120081a02802008020081200802048020081a028020080a0280204802008026880a0a80a008020280a068020a1ea0abb20ab320abaa0ac1aa4c5216bda3980200802108020080204802008020e8020080200802008020080200822008020a80a0680200802008020082a0280200802003c20280a021e202bc202c2a02c2a02c1a0202a023ba0ec924d80200802008020080200802088020487a0e802008020080200802088020887a0e80200802009a22e80208802048ba1480a0e802009a200822008120283a1e8020282a1e84a5814a58bc2a4b52a4b2258c52583b258c92b1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 4 0x2008020080200812008020083a00802008020080200802009a2008020080114802008010680200822008011280a0680a028088480af080acc80ac880b0a808128091083b248960681a0681a1683a0281a0681a0680a0281a0680a028020280a0083a1e410f883a0281a0a80a0e82a0081a0881a028020e20a0ebc20eb320eb220ec2810c520ec920e43a1b80a00802028020280a008120280a0a4320080a0280a0280a0680a028020280a06839023da0680a06c920620206bc206b3206b2206c280ec5206c91d580200802008010a84108802048020080106802084110280200802049a20c80268802008021080268a82a08020480208802009a200842009a202a820081200882a09a26e4020082200842009a202a82a09da009a07e162a4bc2a4b32a43faa4b22a403324c9329 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c76 : R 76 4 0x84a128ca12852129011e88a2284a0c8522e9821689a328aa1284a4088a2284a2e85a2686a12861103ba2284a2e85a2686a2887212862409030e932169122a8a21c84a289622689a1a86a2e8da228c27585a1685a16912168da2e982168ba1686a368ba369821685a2689a2e8ba2e8da168ba1a85a1a43a168b8d68ba1686a2e8da169c24c2ea4c85a2a8ba36912868ba3689a2e8ca268ca2e8da3695e0e83a2e83a0e8f11683a1e83a0a87a1083a0a87a2e9620e83a0e87a1e87a0e85a1e85a0e8221e83a164320e87a1683a1e8220e9ba2e4721e83a1e8f0b687a088f11a8f20e87a1e8121e85a1e84a5821a58bc30ab330ab22580525846258c92f780a0280a0280a0288a3c45a0280a0280a0280a0284a0687a0680a1080a0280a02818d281a0281a3c81a0281a3c81a2680a0680a44bca44bd2f2b3244b2244b2af2bca44c9225 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c80 : R 80 4 0x80200802008020088200802008020e81a00802008120080200802008fa0281a0080204802008fa3e80a068020081204802008fa3e8c2029320699a0080a069026abc30ac2a6ab4a6ac2a6a05a6a47a76c9289822088620886208882108420885a0a8220884a108420885a0a9a20a8420885a0a882202f22682a2e84a3223232b7a7ab32dcb2232c7236be9c18020088200802008823e8c200812008823e802108020081a4480a0080200812008420084a00842008020680a008120082a00452003c2008020280a00882008820689a0282a0085a008820289a0284a3c8024022a40bc30ab324049a40c2a40c6244c9315822088620882220312108420885a3682a088221284210822168292448a108221682a208822682a2e84a3222232b4302b3120b2232c5a36c11c1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 4 0x82a0a82a0a8621482a0a88a2a82a2e85a1686a2882a0a82a0a84a128ba1685a1a82a0c82a0abaa1284a1685a1686a3284aa485a1685a7282a248ba2689a3282a148ba7e84a368be008020080200882108c200812008021080220812008f21e80200802048fa0c8021080200802008423c87a008120082200802008026880a1e80204802208f22089a148020880210802028f23c8ba0090090902f0a92cc9012a902c890318c9324c060080220802008023e8020080204802108020483a4c81a00802008020080200822008220e81a0080200802008220082a2086a0281a00802208820082200882208620281a1e8020284a0684a4023a40bc30ab3240b2240062404a24cc92e382a0a8aa0a82a0a8aa4882a4082a2e9821682a148aa0a82a0a82a1288a2e85a168aa0a8320a82a123621685a1686a0a9b212900be85a1682a248aa4c89a168aa408c22e8da2e8da39 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (chunkSafe Layer3.safe c4)) (appendSafe (chunkSafe Layer3.safe c8) (appendSafe (chunkSafe Layer3.safe c12) (chunkSafe Layer3.safe c16)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c20) (appendSafe (chunkSafe Layer3.safe c24) (chunkSafe Layer3.safe c28))) (appendSafe (chunkSafe Layer3.safe c32) (appendSafe (chunkSafe Layer3.safe c36) (chunkSafe Layer3.safe c40))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c44) (chunkSafe Layer3.safe c48)) (appendSafe (chunkSafe Layer3.safe c52) (appendSafe (chunkSafe Layer3.safe c56) (chunkSafe Layer3.safe c60)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c64) (appendSafe (chunkSafe Layer3.safe c68) (chunkSafe Layer3.safe c72))) (appendSafe (chunkSafe Layer3.safe c76) (appendSafe (chunkSafe Layer3.safe c80) (chunkSafe Layer3.safe c84))))))
end Layer2
namespace Layer1
def R := chunk book page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x21284a1284a4084a228ca5c8ea128322684a2684a1284a2288a228525c8d21286a588ba2684aa284a221521286226a8a2684a409b2128a244a8a4484a588ca309781e97af0c2accc2ac897b24b031897b24a261a8721a8ea1a14a1a1424813a2a1325c12a1a8ea601223611a1a86a488aa328ca608da368ea1a8704410a321003e8da360f21ac2a500e83895254c2a48c826097a368ea5cc2a60c2a60c82578721c92a2c8d23498a388ea3a0d8340c8300b82c0a8289482609256088209881e9901c068184ae328caac9e8160525c04a328701003a5ec2a32872acab2baaca5c8d232a0ac0ada5e8ea32a000c02ab2c52acc700801ab4012acc2abaa2abac6002afabca42ba002c0a52c0c62c0a5ac0c8a57 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x20a82a0a82a0a82a2e82a2e85a169ca0a8320a82a0a82a12a922e85a1686a0a9b20a82a7284aa485a7286212a921685a169ca0a8922e9fa2685a1aa90740f82eabaf0abaccabac802314adb24abb249d60a82a0a8620a86a0a82a2282a1682a1686a0a82a1a8687282a1882a0a84a1285a1685a0a832228920a86a2e1c20a862a482a16a986e85a72862261722682a1684a360b236bc236c2aaec2b0ab2006c5236c929388220a8a688f86c9386a8820c8fa201a23e19a2019062a8aa28fa0ca722c882788fa208fa209e2b8ac2a218220862a2a8aa2a885ea905cae286a32528fa288fa30a1aa4ae2b8a4aa20e826aeaf0c2accae85aaead6aeb18c9324b3e0a82a0a82a0a82a4c82a4c89a161620a8320a82a0a82a12a924c89a1686a0a9b20a82a12a921689a169ca0a83212a92449ea289328c9121686aa415838092aebc2aeb32aeb2002c52bec92aec2a6b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x2048120481204812049b204830968109424a048120481204852049b208a8aa6a92049b26c822a282aa4822a282aa482218a8a782408e82a72a922aa9aa211036aa2f0aa2ccaa2c8aa30a03314c93249d604812048320486a04232048120422a0485a0a8121a8120c812049b2048126c822a285a0aa8888a8a1882a3682a1a8126c9b208a887682a7282a08a8a0a82aa6848420d2a8bc2a8c2aa8c2aa8c180ac52aec929382208822088220888208842188220c8ba16822088220884210842188220c8ba1682208842289e21285a58a8a108620821a1285a5889a1286a268ca320ca32bc232b530ab22b2c523221324c926182208820828a0808220c822089187e1f2108207a1e20883270872089c2089c208a8aa2842089b2aaa9aa29b208862aa9c27e92a08862a2a8876842289e2a4a986ea8aa217aa4a9aaaa88400c2acbc2acc2aacb330ab22acc7324c92d9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x20485204832048320486a202aa04832168da0a86a0481214812048121489220812168da0a81204812048221085a0a812048207c82a0a822201a20a82a2684a2a2a22a1322abc30ab322ab8014c5236c927f842108c210852108f8a688210832148ba6085a108423e8822084220862108622e8589622a2084220862109c2302922e85a3e8f866882188f8a28c0a0932169622688a3289a329704a972f0c2accc2ac8970129709e98324aee1685a1685a4485a368ba6085a1686a3685a1689a268ba2e8ba3685a2e86a168689485a2e1ea2e85a1a8ba7285a1a93064932168aa4c162168aa2e8da268ba3289a3298048982f0c2accc2ac804314983249809ca760a86a0a8320a8320a86a228920a86a2e26a0a8320a82a1a82a0a8889882a1682a1686a3682a0a84a1285a1685a0a8309282a161e21682a2618a2682a1684a36c923611a36bc30ab330ab200ec5236c927f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 3 0x812048120c83204812108520485a0a812048120c8120c812048220885a0a81204232088220a82a049b20485208862089c20a9ca0a86a08a8a0a82a1684a1a14a1abc21ab321a2bb0ab22acc5324c92758120c8120c812248121a842788120c85a3682a1a81204832048320c812048420485a0a81204812048220885a0a812048220891a0a82a089a20a82a1684a1ac2a1a1421abc21ac2b0ab227ac5236c92758120481204812148923e29a049122226204812048120485204852088824488a04812049b204832081fa0a88a088fa0a902088623e2b20a162408aa449024813a48bc30ab3248b2248c2816c5324c9275 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer2.safe c0) (chunkSafe Layer2.safe c4)) (appendSafe (chunkSafe Layer2.safe c8) (appendSafe (chunkSafe Layer2.safe c12) (chunkSafe Layer2.safe c16))))
end Layer1
namespace Layer0
def R := chunk book page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 0x21c87024088200781c8701a062749d28a9f238a0296a0816050120400e0328e02808a42960180400a98bc30ab330ab2000c5324c91a3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 10 2) :=
  Layer0.safe 0 _ (by decide +kernel)
end Budget0
end CompactFront
theorem lower : ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445714333825037296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 13 ≤ s := MorningSuffix.exactLower CompactFront.Budget0.final
end PEqualNP.Outside.V_meta_129518__k13
namespace PEqualNP.Outside.V_meta_129518__k13
namespace Upper

def fn (x : Fin 6 → Bool) : Bool :=
  (18445714333825037296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper13 : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end Upper
end PEqualNP.Outside.V_meta_129518__k13
theorem PEqualNP.Outside.V_meta_129518__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445714333825037296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445714333825037296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129518__k13.Upper.upper13, PEqualNP.Outside.V_meta_129518__k13.lower⟩

