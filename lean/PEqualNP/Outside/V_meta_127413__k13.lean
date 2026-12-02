import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127413__k13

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
def target : Nat := 18374756002296048255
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
    let code := s % 512
    let tail := s >>> 9
    if code < 128 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-128]?.getD 0) && edges book next width ts tail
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
      let n := code % 1024
      let bits := code / 1024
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
private theorem rootCert : Matrix.binateClique roots [12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720] 8 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words [12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720] (rootState 8 u).bin = true := rootCert
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [8,9,15]) run (by decide)
    have two : successiveDrops target 0 [8,9,15] = 2 := by decide
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all
theorem exactLower
    (nine : ¬ Possible full target (rootState 9 3))
    (ten : ¬ Possible full target (rootState 10 2))
    (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  by_cases bin : b ≤ 9
  · apply nine
    exact ⟨b,u,bin,by change u ≤ 3; omega,run⟩
  · apply ten
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
end MorningSuffix
end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
def book : Codebook := ⟨[], #[0x7,0x23,0x13,0x43,0x2692002,0xb,0x83,0xf24802,0x63,0x103,0x27,0x17,0xe1a692,0x2b,0x47,0x33,0x53,0xc3,0xf34c12,0xe18706,0x4b,0x87,0xa3,0x93,0x270e20a,0xf2ca0a,0xf,0x2eb0c12,0x1b,0x705142,0x8b,0x71a692,0x2706002,0x67,0x177cf26,0x73,0xc7,0x37,0xe3,0x183,0x143,0x3106002,0x123,0x6b,0x706002,0x1106002,0x3b,0x2f24802,0x203,0x57,0x107,0x2e34c12,0x8f,0x97,0x10b,0xa7,0x2f,0x2eb0802,0x2e24802,0xcb,0xf34c02,0x270e202,0x2ea0802,0x4f,0x3186002,0xb3,0x3492002,0xf34802,0x3041106,0x70d34a,0x113,0x110471a,0x151471a,0x70e20a,0x2686002,0x1f,0xab,0x26920a2,0x1c3,0xf24862,0x130c712,0xf24c12,0x2606002,0xd3,0x2ea8a0a,0x2eb0c02,0x9b,0x5b,0x130c716,0x1774f26,0x3241106,0x130c71a,0x303,0x2692006,0xf2ca02,0x715552,0x2e34802,0x177cf2e,0x177cf36,0xcb2eaa,0x715142,0xf2c802,0x2f34802,0x151470a,0x278e20a,0x151470e,0x163,0x2f34c12,0x77,0xeb,0x2618706,0xf248a2,0x270d34a,0x220c716,0x209261a,0x271a692,0x207,0x176cf26,0xc70e1a,0xe7,0xe18716,0x2093452,0x22aaeb2,0x1553492,0x70e202,0x2e24c12,0xb7,0x187,0xe1870e,0x802092,0x351470e,0x3306002,0x3f,0x18b,0x377cf26,0x36faea2,0x2691142,0x1c7,0xa0a692,0xc12002,0x2692086,0x14b,0xc1470e,0x1506002,0x147,0xf04802,0xf65142,0x8a2002,0xe60802,0xf24806,0xe1a002,0x2716002,0x3653492,0x1cb,0xcf,0x20b,0x2693452,0x2000862,0xa0c716,0x1106092,0x127,0x70d142,0xf34c92,0x2eb0c92,0x220a692,0xf24c02,0x12b,0x153,0x117,0x7b,0x6f,0xaf,0x330e20a,0x330c716,0x1a7,0x1a3,0xf0ca0a,0xf14c12,0x136cf26,0x1164f26,0x1778f26,0x1167186,0xe12692,0x2eb3492,0x278e692,0x270ca0a,0x2714c12,0x1565106,0x2fb0802,0x171471a,0x2ee3042,0x2786002,0x3040802,0x1753492,0x2e24c02,0xe0a692,0x3570e1a,0x2fa0802,0x3065106,0xfa0802,0x1751106,0x3265106,0xdb,0xbb,0x213,0xf24842,0x2ea0826,0x270e2a2,0x132cf36,0x2ea0862,0x3106092,0x349261a,0x2ea0806,0x1506092,0x2f248a2,0x2091552,0x2691552,0x2f24862,0x1592002,0x3506002,0x167,0xd7,0x5f,0x283,0x243,0x70ca0a,0x714c12,0x704802,0x111470a,0x1543092,0xf25106,0x3553492,0x1364f26,0x3206002,0x2f0ca0a,0x2f14c12,0x1368f26,0x2e34c06,0x1167092,0x1143092,0x2fe7186,0x1552692,0xc53492,0xeaa692,0x3565106,0xaaa692,0x8a2006,0xc12692,0xa08716,0x1770e1a,0xc1471a,0xc92002,0x3165142,0x2f34ca2,0x3143092,0x1107002,0x1160802,0x2605142,0x2e24c06,0x3692002,0x2e65142,0x350471a,0xfe3042,0x32e3492,0x310471a,0x1760802,0x3504702]⟩
def extraWords : Array Nat := #[0xffffffffaaaaaaaa,0xffaaffaaffaaffaa,0xc0c0c0c0c0c0c0c0,0x55555555,0xffffff00ffffff00,0xfafafafafafafafa,0xfffff0f0fffff0f0,0xffffffffffaaffaa,0xffffc0c0ffffc0c0,0xf0f0f0f0a0a0a0a0,0xfafafafaaaaaaaaa,0xffff0000ffff,0x3f3f00003f3f,0xffffffffff00ff00,0x550055,0xff00ff00aa00aa00,0xfffafffaffaaffaa,0xf0f0f0f000000000,0xffffccccffffcccc,0x505050555555555,0xc0c0c0c080808080,0xff00ff00ff00ff,0xffffaaaaffffaaaa,0xffff0000ffff5555,0xc0c0c0c0d5d5d5d5,0xf0f0f0f0f0f0f0f,0xf0f00000f0f0,0xff00ff,0xfff0fff0ffa0ffa0,0x5000500550055,0x5555555555555555,0x3f3f00002a2a,0x3333333333333333,0xff000000ff000000,0xcccccccc88888888,0xfff0fff0ff00ff00,0xf0f0c0c0f0f0c0c0,0xff000000ff,0xffff00ffffff00ff,0xfffff0f0aaaaa0a0,0xffffc0c0ffffd5d5,0xff000000ff00,0xffff0f0fffff0f0f,0xffaa0000ffaa,0xf0f00000f0f00000,0xffffffffffff0000,0xffffffaaffffffaa,0xaaaaaaaaaaffaaff,0xffff0000ffff00ff,0xfffff0f0ffffa0a0,0xffffffff,0xffaaffaaaaaaaaaa,0xf0f55555f5f,0x55005500550055,0xffff0055ffff0055,0xff00ff0000000000,0xffaa0000ffaa0000,0xffff0000aaaa0000,0xffffff00ffff0000,0xf0f00005f5f,0xffff0000ffff0055,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xffaaff00ffaaff00,0xffffffffaa00aa00,0xffffff00aaaaaa00,0xffffff00ffaaff00,0xffffff00ffffaa00,0xc0c5c0c580d580d5]
def fu9d0 := pageBank extraWords 12 1 8 #[0xff]
def fu9d1 := pageBank extraWords 11 12 14 #[0x5fc5ff0bfdffa7ffa1f66bb96de5bf8cbe33fb37e]
def fu9d2 := pageBank extraWords 10 33 21 #[0x5816f2c05f806dfc6013e302df1805f8c057c602fe0157f5432f8037dcd8cae0137f6615fb304fc0047e,0x15f70a05fc04ffcf817a7c2fd3e0be9f0bfd08176842fb420bd9a02dcd05ee681772c057960bbd396de,0x1017b]
def fu9d3 := pageBank extraWords 9 29 28 #[0x301013a301017a302813e0002cfe0160cbe015017ea86013e00d816e00d82ee6c6012e6c602ae013017e0131aed002027a002847e00b047d,0x15816e01582ee013817e00037fe7c2817a84101728428176681016a682816e581015a582815e9cb015e01b017a]
def fu9d4 := pageBank extraWords 8 9 34 #[0xac1016a0006e05e80016017a02c1804e806c1016ad8c0404a8098d016d0004e11f40013047d]
def fu10d0 := pageBank extraWords 12 1 8 #[0xfe]
def fu10d1 := pageBank extraWords 11 17 14 #[0x1fb817ebbf8efe07f85fe5ff82fee3fa2fe1bf92feb7f83f6fffbefe,0x13f6]
def fu10d2 := pageBank extraWords 10 64 21 #[0x4817f5a05fad05fd18176181f30605dae07ec703f60c0fb0a0fd9707ec182f6481f30805f4009fa01cfd,0x127f0405f8505fc034fe0207f720bf9002fdc017e8816f4405fa205fc305fe005ff1405b8a02fc9017e,0x1c0f70e17b970fdc382eeb873f1005f8e02fc0417e0047f00bff8502fc281febc2ff00eff970bfdd017e,0x5c0bd0405e8203f4b82fa01a7d0c05e8017f4987e64c0bb2617d8013ec982f64c37b0097d8702dc707ee]
def fu10d3 := pageBank extraWords 9 104 28 #[0x384ed004047d007047d142017d00284fd005046d005047d009047d0118475101817500203f500e07ed00e017d00e03f5007817d0000ffd,0x403f6141817614181f640181762818166481816648182e6545016600030fd00a0bf900014fd0000df5101017900202f918201791c2016d,0x21017e00c017d00031fd00011fe00e817e012017e402815e282816e745016e8c2817601203e618283e600583e6b87037620181763818176,0x481f600482f601286e6012817601282f6203816e383816e00407ee1c2816e019016e014016e00028ee403816e022017e01d817e021817e,0x281017a481017ab41017a8c10172181816200583e25c181720c101720c101f25c182f24c381664c382e600486e64c28176004817600709f6,0x5c2817a141017ae81017a01a017ae41017a401015a881015a881017a203017a182817a403017a005817a0088bfa00582fa281016a2c5016a,0x4c101724c301725c3816a1c1016a1c101ea5c382ea017817abc2817a]
def fu10d4 := pageBank extraWords 8 97 34 #[0x230a11d40202037500e080dd4a1018175005080fd402820365012080d94054504650003827d40703816d01c0605d403c3017900f0e05b4000787ed00f0605d4000783f5,0xa0809e4048202790230809c4c10181612030405c4010182f10090805d4000484f50080e11b40383846d0006411b40014046d0003a11f40012047d00a0a11b40745046d,0x7bf4000686e50001a05d400070df50001a07d4000682f50006a05b4000035ed0007805b4e1010169007080ba4020304793050805e40005847900a0809a402c50469,0x220f980741816602406059806018175000620fd60141815601d2a0598001807ed000600fd4000a01790002847e4000a02f90141405a4050583e1000280f94000f0bf9,0x11160f8802c182e250304058a40c1016201516058aa28101620091005d8038481760001223d8040481760007a04f4000c087d0006205f4001e817d0003205d4000019f5,0x90c0588024101720090407c8094301620250405c80c81016a0280405a80008817a0180405e4060301798060a05680445016a406060588c141816280606058802c18162,0x261c10162]
def fu10d5 := pageBank extraWords 7 59 41 #[0x80c101b09828406058400058406c20141018261012080c1308001516118405450404c200024404750001c2423a8001d080d9400120406ca00074a846500038240ba8078606058400078902ea00000789f5,0x1a080b88000d0407c400068802ea0003868175000003447a800101a05d400002002ea000d41016900078080b48048608058402420202e200024202f10006410134800280809a400001108f20004450469,0xc44da800005205d400001910ea00000c8e7500032140ba80018100dd400003013ea000501816100028441f080014060b84000a9402c200000f01790003c280b48001e160f8400001e07ca0003430161,0x4880c058804048602c4000604067900032180b0800190405c400001905e200044181620180c0c0b0c030506050806018202e20005488162]
def fu10d6 := pageBank extraWords 6 19 34 #[0xc860a0587020303610005221d40781816101e2a0585a203016180d0c0584080301610200405c4001008754880c118404420361015221185e243016100f1a05d000078df4,0xa4301610290405c406440661]
def fu10d7 := pageBank extraWords 5 5 33 #[0xa440661001140b0820101987c68602c000100f74]
def fu10d8 := pageBank extraWords 4 1 28 #[0x8078660]
end CompactFront
end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d0
def R := chunk book fu9d0 fu9d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu9d1 i = some t → ¬Possible full target t) : SafeN fu9d0 i n := chunkSafe later ok
end Lu9d0
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d0
theorem c0 : R 0 1 0x52a956ab15229542a555a8c16b10528542fe50a9608ab51add6eb75ab3012a47ba9176a45da85da000080806048c815da06038219d = true := by decide +kernel
end Lu9d0
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d1
def R := chunk book fu9d1 fu9d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu9d2 i = some t → ¬Possible full target t) : SafeN fu9d1 i n := chunkSafe later ok
end Lu9d1
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d1
theorem c0 : R 0 4 0x2351a8d5a23556b646a511a904b03920cc46ac51ab846845289e86a511ad74825920ab4687528b45b2d128b446ad120a45503d6d055b3196cc65da356ac64a24198945baa14c945bc9d3e844eb01a0e873a11dd4cdc2e168b85fae162a10635d42bf5fafd70b10481956b48d2d16ab46b01168b55fb5a94bf82a913a9d4eb3dbedf62b15089343a1d9d8d5c235428d46a791a9446a41100a482ad1aa546b311a0b4a2d128cc5fcad28b446ab971044834d10a14a251288d48021200746a953d0d4f25d3c975dac40a8d58a5d289055a8dda9450a459c9450a1d3e844224924994ca112767da00968bf952d17f295aa99acab5a2fd68bf940064f265a46968b57fb59feb55a35969055dbdd3e9d4fb353e9f4cb8d190c43a1d9d = true := by decide +kernel
theorem c4 : R 4 4 0x44221549653a21228848a8510a35307122ab7fbb510a34b06522917524510a348a8510a348aad10ea542a150aa48add541a5433110c153b394e915229d48a75da5948915224542915da4542ce4621108845126db0d474d695cae6b35d76ae51a8c30a35735c2eab55d2d46a351ab9fccc663042cc16b34d76d376aed46bb4cb8d32c573b8590db74c013287676e170b45fafd70b150855a6b85f8517eb8822c542d75587d68b45a84daccc522fda6bb76b4d76924fa49bed07136db6d87c2490ecedc2e168b85fae162a10935956bf5fcad7eb8822c542d7082d234b45aad1acb45aafdacb45daed44cd4233dc4e270b8544a24221d9d = true := by decide +kernel
theorem c8 : R 8 4 0x8f47a5d209151a3d10a347a403c8844305108f572211eae4b2592c974425c40915324510915322110a600028180e093382aa60c29838d7c022d008b40201008040201008042a083c8045201148045201168546a011c8045a2d008047201009a42a090080402010a82402c9008540215008d01234068d05a34231b0a2342e190dc9104824122d049041209128240a0902824a25c408245a091c8248209028654205049440a09288947225148145209168144a0504814822112a744a05128140aa8020804aa81aaa07b7026aa0b2a8353652a956ab15229542a555bb546b10da8542fe50a9608ab752dd6eb75ab3182a47ba9176a45da85270c49a4ddca27c3e201004221d9d = true := by decide +kernel
end Lu9d1
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d2
def R := chunk book fu9d2 fu9d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu9d3 i = some t → ¬Possible full target t) : SafeN fu9d2 i n := chunkSafe later ok
end Lu9d2
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d2
theorem c0 : R 0 4 0x8542a150a8542a150a8240811048d42a2d0a9a46a150a854f2150a9c412050a8b46a150a8542a09028545a690ab642a090a824a215168242a091a85452092885452413e844ea11454c01ba1d084772110f43c0269009a40269009a4022d009e41241008d4026934804026900804d201008542a01008040201008242a013480402010a80402010a8042a15149f4fa7d3e9f4fa7d3e9971a32188743c91009a402790095402010095402012e804025d0a8140269008e40269009a41aa1028d402010080402552a8340a016480402010a80402010a8042ad906b64fa75deef4fbbd3e9f4cb8d188c43a1e639500a551ca14aa3946954728d3c884aa392a8e4aac804a85525548954aa55489e4aa912a954f2554c9150a85188c0033519017fb8d18dd53211ca = true := by decide +kernel
theorem c4 : R 4 4 0x42a150a8542a150a8541204148246a1516854d2151a8542a790a854e209028545a350a8542a15048142ad90a8242a091a85472090a8246a15148246a0d2c874fa1d3a844224924994ca112684424d9048241209048240a0c12814120538824d209048241205068246a2d04c641205048145209029c41269028240a2104814e2093486412053886472753a9d67b7dbec562a11268743a753b244d269349a4d269168a04241349a4d26934cb45a291aa55c269348b03a713c8e4d24146944a2510e9f43a7508844ca650893492499d8b45a2d168a47019148b47a2d168b45015148b46a711a8b46aad168f51a713c8b47a793a9d4eb3d8ac54224d0e874924982 = true := by decide +kernel
theorem c8 : R 8 4 0x42a690a9a42a150a8542a15048106a090a854d21534854d215348248215348246a410a8542a150481412350a8d42ad90a8242a09168541215048f42a0d0a874fd353acf67a4924994ca11268743cd9028840a29028143221028344205068840a3d029640835069541a591cb741a55028f45295069540a3d14a541a0d068141a041c83052051e8654219068654219228e04205208341a0d10885320d1083442214c834424518844226d36984c211097e40269008a40201008040201008045a281e854020134804d20134804d20c16804d201008040201148b41a052c80592010080428150080402156c8042ad9009d4eb3d9e9d67b7dbec562a11088743cd9008042a05048107205048540a350a804d205029640a01128059201048045a01048045a150a8542a05040c412151681412050481482c1128003a09028153a05028153a050e9f4221108844924932994221287 = true := by decide +kernel
theorem c12 : R 12 4 0x8140a05348144225028340a0d02904b04d068140a69029441a19508340a4106814820d108144a69129a41a69029a41a21288953a25068944a05068341a0d068841a2144ef4233d44a271389c2e1512890887a420502814b20510894b205069640a0d2c814820514810920d0ca841a05208340a41068840869069544a55069540a55068e40a5d2c1344a9d128344a9d129140a5d068341a59069641a212ca341a595000422115aad4c2610884b1a05028140a25028340a0d02904b041068d40a41028a40a0d0ca841a05208340a41068d40865068941a05068a47205028f452254e8941a25129444a39068341a35068a41a2914a877a119e8451371b0c274a11dc8443d57148a4aa85148e50a29228a472391c8a472281e094425548954aa55489e032551c8e4f2ed1c9e5da39768c4247638f9783c1088442211af = true := by decide +kernel
theorem c16 : R 16 4 0x40201009a402390080402010080472542a89402013480472011c80402011c80402390a860da0134804d225208946a010080472390a8940201128953a1512924fa49bed86c341c4db6db623c9243cd9148a4aa85148e50a292288472396e8e452951c8a52a502295522551c95522792a8e472792a9455a459acd424755afa64a61088442211af854d2151a8542a150a8542a090212412150a9a42a690a9a42a69048e42a51048d4e2150a9442a15388240a091a8546a156c8541215048541215048541a15449f5128908cf71389c2e15128908879b215348546a150a8542a150a8240845048542a690a9a42a690a9a41a390a8d42a153c8542a7104814123520855b2150485412150485412150685513bd088442275c4e270b8544a24221248 = true := by decide +kernel
theorem c20 : R 20 4 0x42a710a9c42a150a8542a1504820b2090a8546a151a8247a15288247a1538854e2710a854a209048242a690a854120904854121504b642a090a9971ba1d0994cb9dc2c86dba6009943c91048241271049041209128240a0928970ba0504824e209288248209028654205049440a0950894a2251a8147a09388144a05208840a09028944a9d128140a65c69962ba5d2e770b21b6e9872650f36452292a8e47285149150a291c14472294a8e4529528880e2552a8e4a8553c96472392291532514c918fc0536f956be95af24dbc536846be0134804d201008040201008040051048040269009a4022d008e42a710a8d40269348040269008042a151c8040201008542a01008242ad90a854927d380349249a0e26db6db0f84921e48 = true := by decide +kernel
theorem c24 : R 24 4 0x8045a01168040201008040201008546a09008a40229008a4022d0a8d40229008b45a01008e402013485412010080402150480592010a8042a01270c773b9269377289f0f880401088792209048245a0920824122504814120564824a209168247209208240a195081412510282542251c8945205148245a05208d40a25028240a41049044a9d12894120502aa46211088477211449b8f3521c8443d0f028140209021842a011a8241a0d06814020d148040a390a8346a01028a40a050c82402090a82402090a825820100854020100854020d18844221108845126db0d474c251e8f4ba4122a347a21468f48059108860a211eae4423d82964b2212e174b25d1091532454c914422204e34c3c13098963c9a8d44c211af = true := by decide +kernel
theorem c28 : R 28 4 0x22d168b45a29148a45a351e1c4722d148b65a35168a4722916cb46a41148b4a06d1a8a4927d248749249a0d06db6db0f860a09048241209028140a09028541235048241a150a8544a25020140811020d4084960144085902184ea01168045a01008040201008040215041a4022d168047201168045201168144201168045a0116804025500804d215048040201008541201648042a010a8046bbd08874227508a260341d0e74253a6c8f47a5d209151a3d10a347a2146ab48061108860a211eae4423d82964b2592e9647b5d22a648a4520a644221badd4221108844dbc5a8d442211ca = true := by decide +kernel
theorem c32 : R 32 1 0x42a150a9442a151a85432510a824a2150a8546a151a854120d2c8242a290c86482090a82432090a8648a192e020703d2e104b84d4e154b85dc1 = true := by decide +kernel
end Lu9d2
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d3
def R := chunk book fu9d3 fu9d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu9d4 i = some t → ¬Possible full target t) : SafeN fu9d3 i n := chunkSafe later ok
end Lu9d3
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d3
theorem c0 : R 0 4 0x10a8542a150a8542a14048142a09248560216a0df42a150a9c42a1504824f215a0df42a150a85412090a927d2150a8141319049242b410482412490ad040a490ad082601008e4023900804023900804a215048040229008040a09168040201008141241009540215009542a012e8c462c9bab28323202b28725d08e0c0201008040201008e41a01008040201008040a01008040201008000231188083a32028071a31ba814229900cd4041d00804aa010096402012c8046200028541a019a8083a019a80a7a019a805941a0c8666a0d5080592010080592012a804621500b2402010095402310a805420118b246201648679a390ca84323287 = true := by decide +kernel
theorem c4 : R 4 4 0x20100804001100804d20100804020d0080402090a80402190c874fa1d3a844221108994ca110892492870080402390080402091c8040201008001a01008542a0100854a201049042a15288042a15289e462123ac57821108844226d36ca40201008001a01008040271008242a01008042a1504854ea759ecf4eb3d8ac5422110e8749249318140a050282402050c8241209028241201128941a09028140a051e814180108844221160024c2610884422115e = true := by decide +kernel
theorem c8 : R 8 4 0x1028302a010a8042a010480412390485402710a8040a010a8040215009d4ea759edf6fb158a844221d0e84422bd028140a050282402050c8241209028244a25028340a05028140a41068c4221108844da6d30984221108845560d068341a15008140a01128940215008342a0106854020d148646212a31c7cbc1e08442211088442287008040201008a4020d148040201008045a01008b40a3d148040201000442a19008041a21068541a21288c4221108844c32508844da6daf = true := by decide +kernel
theorem c12 : R 12 4 0x8045a01008b4020116804022d008140201008a40201020540201008040205049040255008501a010a9e40235188442211091c7cb158a844238304804120904824121504824022d0482482090086402550085402690282408190a8242a091a8943200088541209228240a3108844221166b34c261d38140205028140201008040209008b40a0d048140a25128040a05068c4221108844da6d309842211088453201048103215008042a010a85402690080402150085452150a8042a01028143a7d0e9d4221124924ca6508844221170 = true := by decide +kernel
theorem c16 : R 16 4 0x41209048e41219208240a41048147a09048247a05069640a091a8147a090c8647205048147a350c9143219048140c1a0c844221108ad56b259284423b9008140a050280402010080412051e8142a0d048240a05128940c1e0e844221108a956a6130844221108a640205028140a050080402010280452050c8241205068944a059acd42211088456be9309842211088450e09048245a090c9041205208240a41048245a0902834b205048d40a080e814320504824e22d0c91432190c8840a05badd42211088453bc5850242211dc = true := by decide +kernel
theorem c20 : R 20 4 0x2150a854a2150a8d42a192885412510a8542a350a8d42a090696412152c86432410485412190485432450d02872618ac28126193537926108e0c1209048241205028142a091a8141209048342a150a8944c09c6984c26130984c4b1e4d46a261089d40201008e402011480402390086472010080452011480402011485418210080432210c80402150c8643246a50159be65af154ab552f259a11c180402010080402010080402290a8140201008041a0112858fc050a024da6d5aad56bc936f14da113a = true := by decide +kernel
theorem c24 : R 24 4 0x40205028304201008340a01028b4020502834020104854927d248749249b0d868341b6db6c479318241209048241209048341205048240a3d0482412190a8542a25128100a1108844221108a956a619284422ab008040215040740201008040201008540201008040201008a412010aef4221d0884422890ad8613a5095455609048241209048040a05028240a15049c41209068542a1512856eb7508844221108844dbc5a8d4422114c = true := by decide +kernel
theorem c28 : R 28 1 0x2091e8241209068140a3d048341205049c40a3d048141a05049c40a091a8141205060840a06aa8c4da11369b87bea1ef24da6d94 = true := by decide +kernel
end Lu9d3
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d4
def R := chunk book fu9d4 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), (fun _ => none) i = some t → ¬Possible full target t) : SafeN fu9d4 i n := chunkSafe later ok
end Lu9d4
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d4
theorem c0 : R 0 4 0x201008040201009a42a010a854121518844221108f0782110892491af0a8542a6d5afa7ca150a8656be50a9b7d22537034126d049256a6d5a7066a31008c40231008c46201068c66a010080402050081402010080ab200e9cd40201008040201008c66a0d008040231008046201188046201e68042a30f2 = true := by decide +kernel
theorem c4 : R 4 4 0x10a8542a150a8542a090a854120d008545a19badd4221109084221112f1ad408fb8040209048240201008342a01348540215049c43205028c42421088459a49309842211168040a050085402010081452190a804d201028041a321159ac55d8ac542212110841201008040201008040205008240a0d0a8c4221108844221130c975bace0 = true := by decide +kernel
theorem c8 : R 8 1 0x8142a0902854120904824120a3e8c75a11d69296bc55b5b56bc8ce = true := by decide +kernel
end Lu9d4
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0 noNext) (appendSafe (cs c4 noNext) (cs c8 noNext)))
end Lu9d4
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0 Lu9d4.safe) (cs c4 Lu9d4.safe)) (appendSafe (cs c8 Lu9d4.safe) (cs c12 Lu9d4.safe))) (appendSafe (appendSafe (cs c16 Lu9d4.safe) (cs c20 Lu9d4.safe)) (appendSafe (cs c24 Lu9d4.safe) (cs c28 Lu9d4.safe))))
end Lu9d3
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0 Lu9d3.safe) (cs c4 Lu9d3.safe)) (appendSafe (cs c8 Lu9d3.safe) (cs c12 Lu9d3.safe))) (appendSafe (appendSafe (cs c16 Lu9d3.safe) (cs c20 Lu9d3.safe)) (appendSafe (cs c24 Lu9d3.safe) (appendSafe (cs c28 Lu9d3.safe) (cs c32 Lu9d3.safe)))))
end Lu9d2
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0 Lu9d2.safe) (appendSafe (cs c4 Lu9d2.safe) (cs c8 Lu9d2.safe)))
end Lu9d1
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu9d0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0 Lu9d1.safe)
end Lu9d0
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d0
def R := chunk book fu10d0 fu10d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d1 i = some t → ¬Possible full target t) : SafeN fu10d0 i n := chunkSafe later ok
end Lu10d0
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d0
theorem c0 : R 0 1 0x7f0340e0c023b1eeec7682c1c060500eb80f84bb0200104c265d099700011090142632058cbdd0e9f43a7508a24924932994224d9d = true := by decide +kernel
end Lu10d0
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d1
def R := chunk book fu10d1 fu10d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d2 i = some t → ¬Possible full target t) : SafeN fu10d1 i n := chunkSafe later ok
end Lu10d1
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d1
theorem c0 : R 0 4 0x229148a45255148e50a294a8e45251100e452291ca158a3914a54a2211c8e4728514b547229280d4aa912a9e4aa39428a58ac6549455a59a69e4721d3e874ea1144924921d0e994ca112728db82548085200d42a450aec0e0a8801948a17f29240358681548b7aea916f05022ed480b5db390e9f43a7508a24924980c84224d9d8d46a351a9e46a511a904433920ab46a9556ec46a352894662511aae4428d42944a2511a906e241568d0da7a1a9e48a7920ab4f29156f748a5120ab4a28556ec43a7d0e874228924924ca65089343a1e7e8d46a351ab646a511a914429920ab46ac5982846a352891752511ad74822120ab46a9528b64a23554d3532da0ab648a9d20ab5b2912294482ad28a143a7d0e9d4221124924ca650893422125a = true := by decide +kernel
theorem c4 : R 4 4 0x22d168b58ad52a8b4522d1a970c22d168b58a2c448a47285148b5fa352e8a47229168d632296e8e5ba296e8b5aa3556c65d8707695522553c954f2290e9f43a7508a243a1d24924ca65089396a2d168b45a2d628b52ac5d89545a29168d4805916b5882291cb74522d708d48229e88a45a342a17452851ca15bbb114a145ae14b5e46aad20ab60ca52b104aa792a9e4521d3e874ea11088743a4924994ca11274cc72392a954aa911ca54aa392a8e4f245d4ce1d254289558a394295472852a8e19a7922b25aa396eb2472551ca76e25548b77ba55489552290169553a91769e53a1d3e874ea1144924924924994ca11273f472392a954729542954727922104abd12a8e50a55428e902551ca14f2452a8e4aadd641f4aa396c0f4aa9148034aa7976954aadd2aa44f2ad4ea6098e53c9543a1d0e9d42289249243a1d32994224e75 = true := by decide +kernel
theorem c8 : R 8 4 0x11ea547a952eb54809d22a3523b11ea54428d42ec47a951ec147a8d2e18480a5221047a8d10a647a8d10a3532404888440bd108f572211eae4b2592c974425c7a9103a4510917522110a600a1d0e874ea1144924926532844258d16b145ac5168b45a2de88b4522d1a2412a2948f450a29488b58a359c231322d6b10453d05c8a458d91a21453d1148b46875e8067a46c291b4521d3e844221d0e845124924994ca11272447a951ea547a3d2e9048a3d108f4423d5ca31fa416a9013221488850a21488f52a404288440b5108f5722146a1b02592c974425c789102a451091442210e8c422110e9d4228924924ca65088498f192ec65aa5c4ec64b83d2eaa4baa92e3d0f0f834a54b8982a170e836be2c6e25c68dc4b8f1b8a46e2dd54b7632d554dc5531954d35337008dc6e37154aa43a7d0e9d4221108a2492493299422126c = true := by decide +kernel
theorem c12 : R 12 4 0x14aa558ac5423050a95562f18c814aa17f295d4a55b8b942b51c3305aa158ba858ab5ba1d3e924921dc8847aa65328449b05028c322a0884946a60628c2c25073a862ce518dd9ca31fb3a5ece97a983c3e670299cce670e94ca601231088442211369b4c26108846b62d6a8b58a39488b52a29428b52a35568b52a2d4aa545a2c568e45a29168d47a8d168b45229628a45b2d1a8f45229148b46a5d1c09472511c944521d0e8743a1d0e845124924994ca112728c5a9516b14aa9116a54528516a54b299202745a2c568b58ad52a8b4522d1a9014a2d168a470c1148b5c235208a4aa29168d4ba5410954f2553c8a660010e8743a7508844934132e74224e51 = true := by decide +kernel
theorem c16 : R 16 1 0xcb65b2d96bf5c28596ae570dd7eb8508c94aa365ae06ca5940e15cae50ac5ae34558cd0e9f4ca650f214236524924224d82 = true := by decide +kernel
end Lu10d1
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
def R := chunk book fu10d2 fu10d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d3 i = some t → ¬Possible full target t) : SafeN fu10d2 i n := chunkSafe later ok
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
theorem c0 : R 0 4 0x452291c8e472297094440691cb2472296a8e452d52888472544a8e45278328e4728528915188c949448a1d0e874ea11448743b018e8449b71108c44299548c4b0394ea604829108c48a99fe07442312c0c48a4420914428d228851a450888172a150a85524554135421154be538194e9153845228453ae54cb948a45228448af54cbd48abd4caf9d6211888532a9189606a9c108846245fe8846245268c4429910844625816914883d228851a4510a348a1d10a5542a150aa48aa824a8422a90ea702a9d22a749a450ea761a99869148a450e9172a99ca9143a4e908d46bed1aa24fa356c8d4a235209601a35089f46a35289e022511ad7482592087468b528b64a23520aa46a1d44b6012d98cb64821d6cbc6325120874a37950875405e12 = true := by decide +kernel
theorem c4 : R 4 4 0x40a29028a43255061f41a211ca140a29068847285028a40a59028841a45062041a21221a40a21069140a21068848a0c3a8340a3d06811fa0d028f41a05208340a0d0c4741a0d108860a0d0688488150e8743a7508a24924980c842212e180452011c80402010080592010080428743c8047201648a52a011c80452152280472011c8e402016480402c90ab0402016480402156085400910ab043a7d088443a1d08a24924980c84224e5a8145205148140a0d068344205068141a051e8824a0d2a834720d1c8147a294a834720510835820d028f41a058c834423906814820d02834311906834420d06874621108874ea114492493019084424eb128644a290c1f44a191219432250c894311d4e48582290c8e582a16089432a112b01f2250c4644a3912a7452c5128e44a29128953a2512894b279128953a2512a743a7d0e9d4221108a24924984c84221287 = true := by decide +kernel
theorem c8 : R 8 4 0x452291c8e47285148e4525110c15312d1c24472294a8e4510d28884aa29628e452454e9448a1d3e874ea1144d168b098e8449b2954880e085221b442454c8854079228860a45544148a2092914b34d229648a9c909148a994c4b48a454c064621108844226d36a954a1108dc40255008e402291ca140229008e402290a9440229008a45201002240229008040215028840201008045a01008b42a05008045a01008543215008a42a0d0e8743a1d0e8742289249260321089398e011480472011c8e50a01148047201148648a0c3e8040089008e4aa011c80402011c85418810080402011480401010a83402011c80402150c85402390a864f0090e8743a7508844924980c84224e6c = true := by decide +kernel
theorem c12 : R 12 4 0x402190482432249c80402190c81432190c8940239008140229128916201008144a0d0a8944865028144a0512892921d0e874ea11088451249248743a65328442401028140a050c8840a0d108147a0d108140a0506884820d028f41a051e8341a0d10814ba0d0283409350c914320d0c9141a210290482ad068840a4120ab41a0d228c4221108844da6d08844c26108849d601028141209024d40205148040a1904824120100814022904804aa010081412050a8940a09049e40a09049e43a7d0e9d4221108a2492490e874ca6508847ba3d1e9748245468f48099108860a211eae4423d5c964b2592e884b93122a648a2122a6442214c074221108844da6d5aa94221194 = true := by decide +kernel
theorem c16 : R 16 4 0x10683432190c8e41a3d22a34320d208641a19108344244a8865821916834421906884320d10864420d108645a24588641a1906864b224a48648a394a8647219228e50a191c8648a4446864322110864821910864421d0e874ea1144a70aa4924994ca11099047a3d2e904428d1e901422110364423d5c8847ab92c274b25d109728a44309144244a0884429814844221108ad56a61308442329068344a19068f482192283432c10c8841a210c8841a210c8344219068843259069643259122b4320d0c8927a1922910da1922864421922915321922915321922864421922912a2190ca704a1108844226d36ad56a6130844258d068344a190c9141a290c9141a19608641a210c8841a210c834421906884320d0c96448a90c83432249c8648a443486432210c91432590c91432210c91489510c8653821589d562b12492562b192c94221287 = true := by decide +kernel
theorem c20 : R 20 4 0x209048241209049043209028240a091a902ca09048e40a0d2c8141235028246a19608141205068840a091a8144209288654219028640a06228c88d8d088488c4663629858508848da0920824120904904123d20a343241048148209049754205069640a091a814123502b040a0902822c240b2814420d109651a05108246a3dae81442091a8f6ba19508640a19508140a5918844221108844226d36984c211095ec0209048241209049742a08b08040209048942a1500804020102b040a09048140a19129140a15049e40a15049e5821d3e874ea1108844221d0e924926532844240100804020160b02b201008b40201148040201008640201008040201008040201008b402010024402150e9f422110e874228924924924932994224dd3 = true := by decide +kernel
theorem c24 : R 24 4 0x201008045a0116804020100804021504a74022d008b4022d00804025500804d215049440229008a40229008b42a35049740201008042a35048059201028040a010e9f43a1d08844228924924ca6508939fa09008241209049742a08b6824122d048240a250a8246a15048d41a01028041209208240a1912a740a15049e40a15049e4121560874fa1d0e844221d0e845124924994ca110916c120904904ba252e8240a5d0482410a50490410c9028619a05049440a09288144a050481412792e5a40a59129640a59049740a21049e4b971121c44a05125540a05548c42211088442211369b4c2610884a1e0904824125d0c97412052e82412090490410c5028344205049440a09288141a05048141279029641a5902964125d0288412792e5c432450c81432450281552310884422110884492493098422126c = true := by decide +kernel
theorem c28 : R 28 4 0x8040201148045a011c8040201008042a18548045a01648047201008047201008e42a19008e40229008a402290a8d448b1008e40201008544a012a9512a010a8042a010e8743a7580c04221124924ca650893a420904824ba0920824ba091297412052e824123d0490412410481432a102824a2054e824a22522894b2052c824ba051281412052e8844a9d128153a254e814ba052eaa46211088442211089b4da6130844250f0482402090a822f201048b402091c8143205048240a4104804122d0082412190a854020100804120560874fa11088743a1108845124924994ca1108ee41209048b4123d2ea3412092e834120504814820928972e209168248209048140a4102824a20520824a20916824ba0d1c81452051c8245a0502814120520824f20d2c8340a21068840a21029043a310e9d4221108a249249329942212e1 = true := by decide +kernel
theorem c32 : R 32 4 0x40201008042a08c08040201008040201008040a2900804020100874fa1108844221d0e845124924994ca1108af4022d008b4022d00804022d0080402010a8218a01168045a01148045201148045a151a8248201168040229008b40229009a42a090080402010a824022900854021500874fa1d0e8743a11449249265328449d210482402010a822fa01048b402091c8140a05048240a3d04824022d0080402010082412050c8142a0902855821d3e8442211088743a114492492653284423dd048f47a09048347a09028f41209208240a052e814127102824e23d5c82482086081442052e8860a0510824e23d5c8144209388f57205028141205045d41aa9068141aa902814423108844221108844da6d309842212ab = true := by decide +kernel
theorem c36 : R 36 4 0x209208b52a091686482394a8245a05208a52a0916824124104974121904814120504904120902831c205048d40a091a81432050481412183e8640a1902814b0010e8743a7508a2492493299422126c8045a01168040201008040201008541235206140239008a40229008b402390080402290080452050480402010081412011c8042a010a8043a7d088443a7508a249249329942212368217a092082412085282580a104811320902915822102914124102884118120614125d5081580dd028221205045f40ac1028240a08bcb00f2c102b02b205020c46211088442211089b4da613084424eb048045a09008b40201048045a09048045a01048045a01048248209049041209048258209028241205028140a09028541235048241a150a850eac1020b43a1d088443a1d08a24924932994221263 = true := by decide +kernel
theorem c40 : R 40 4 0x1008b45a95008045a2d00804020100854022d008b45a0100804020102824820100804023900804d215048040201008541200448042a010a8043a1d1afb43a1d08844924932994224e3f824823d468248219209151a091e8148221468247a090490412412e86482090290412090481418e9028246a05048d40a19028240a09288610a1902862ba05029600a581c8442211089b4da613084424eb048b47ac504904123d049043245048f40a21048f40a41108248209048b41241168243241048148209048240a0c728141235028246a050c81412050494430810c814324502814b00d2c0d4227508844db41d0e742212ab8b45a2d169545a29168847a8d168b45221828a45ae11a8f45255148b46a5d569552255109144229989f4227508844db41d0e74224da6 = true := by decide +kernel
theorem c44 : R 44 4 0x8247a3c688245a09168245a0d2a811c2051e8a52a09168247a091e82482091e81442047281442091e8147a21028240a3d048141271028340a09288141271028240a0cc68140a201e8743a49248772211ea994ca110955c022d008e40201008040201008042a0c6e8045a0116804520116854420114804720100b2402190080452290080472150c80402150c854021d3e8442249248743a11ea994ca11271b41209048b4122d048240a05028240a09388f32a09168245a05048147a09028f412052a8145205148245a050c8141279028f45205048141989028143a312492422110ee4423d5329942212518341a19068645a0c708641a1906864198d506443241068b432a906865420d0c8344a2d068a44a590c86449110c8331219148645a190c86482510c8643a7d249243b910884424c93299422125a = true := by decide +kernel
theorem c48 : R 48 4 0x201008040201008045201348040215028f441990080402691cb74022d008a470f5008340a0100804d20116804022d0a8140269008b40201068641a291a874fa65328790a11b29249249248449cc7148a472391ca1452391494440f11cb2472294a8e452d5288847229628e452787694470f5289143a7d0e9d4236524926030108936763c6a8f4ba3c663a443051eaa47a21828f4423dac961ba212e454423cca8848221506444220208c4da6d088442211309842211948045a01168045a011c8045201168344204708040201008e402291c8040215023940201008a4020d008040201008e42a05008042a0d0a804a0110e87492490ee44221133644224e36 = true := by decide +kernel
theorem c52 : R 52 4 0x2715c9c4e271288d442b9389446a20788f47a711a4247b188a8f4e32d109047a50ce8f44199468c64a61088442211369b4221194804d201348040201008040201008542909009a40269008b4022d0a9c40229009a40201648041201009a4d201008e42a15008042a150a8043a7d08844ca650e874236524924224e368b45a2d168a202296a8b468fc828a45a29428b5a2a98c8a5bac914a145ad11ac64522d68b61f235144343a7e4c1443a1d08d94924908936e2150a8542a15348546a150a8642a090a8a4a19d0a9442a690a9442a187683412150a9a46b2d0a8a42a350a8258111048545219148645a090c8246a3d048643a7d329943c850884423652492422126c = true := by decide +kernel
theorem c56 : R 56 4 0x2351a944a171288d55a211a9046a51289446a411eae482354a944f2211e8846a411e9046a21468843a310e9d4224d08a249249329969aa910552ba44a88848a991091532215056542218291443052288332a12cd348a59229648a99229153298969108a4d409d5034924b349249309872a3d1e904822110544423d5c8847a418c88442211eae4423d5c9629a211e8847a2146904428d208851a8c949043a1d0e9d652882c9349249329972a69349a4d269348b4727128454d2d1348b4d25d348b4d25d348b58a39389e4f1110e9f49249329943a1d09334224d70 = true := by decide +kernel
theorem c60 : R 60 4 0x9c5727138ae4e2511a88572711eae4e2351a6147a3d828f4e234be8f479951e9c65aa920904a220928851a3108844221108844da6da8d46e2ea513c5c4a278b49427945289726250b69430960b25e26aa0c8a74a19d4ea769a5d3c9753a5d3ca72429c268c4221108844221166b34c261c08542a350a944f2ad0a8546a510a864a215049442a153c854a215289e42a510a9e42a510c4e42a51049742a510a8546a151a854120cc68242a290c86482090a82432090a8623a192e1243a1d0e9d4221108a2492493299ad2150a8d42a150a8546a150a8642a090a854e2795c8542a3528854120d048542a711a8542a350a82419890485452190c8242a090c8242a188c8643a31088443a750884424d124924ca6648 = true := by decide +kernel
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
def R := chunk book fu10d3 fu10d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d4 i = some t → ¬Possible full target t) : SafeN fu10d3 i n := chunkSafe later ok
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
theorem c0 : R 0 4 0x20502fb40a593e8144a5902834b205068440a113e8140a0d0c0641a05208340a4106844090d068941a0506814ba057d3544815128344a9d068444b55068341a1106bd41a1106964b34e488542bed0aa24fa150a9e42a150a9f412180a854227d0a8542a1528854281d04864121d0a3b42a153c8542a09128543a8904854f2090e855e279788244a090e85472250e891bc5b02814b2052d2340a252c8141a59028142259028141a18068340a4106814820d0881212588a8344a0d028340a5d02be4b224028941a24088342225aa966aa0d06834220d7a965ea0d2c9669cb502814b206448144a05068141a052c8142259028141a18048340a4106814820d0e8145a59628344a0d028340a050e9644801128344a0d0e895e259788341a0d0e836f259bc834b25a3f = true := by decide +kernel
theorem c4 : R 4 4 0x2541e95472852a8e51a551ca34f2212a8e4aac92ab20eaa15495522552a95522792aa44aa5522bd9b2455ea457a0d188348a2518860721922950520d188648a55488346218188641a210c830ca19068843211063c4320d2c8641a19121b44a1112be4321922910e21908865ca457286432450c84432452241432bd22af9fa0d188348a19188606a19229504a0d18864aa0d188649a31069141a11188605a1906884320c308641a210c8741a290c834b219068644869128444a1d0c8649a45268643a19869161a190c934321d0c8e489010c8749d570a8542a16ca857aa7d0a8542a09060642a113e8542a15288543215048742af10a8542a153c8241a090e854aa150a82432150ef541215048742b790c87430e1f7 = true := by decide +kernel
theorem c8 : R 8 4 0x40a31188140255188146205008c40231268c40a11188341a0d0283402051c8441a110e8143a06cc86412090e80412110e814382d268761a05868772a05ca8749c012a114aa382a954728d2a8e51a791095082551c955508550aa4a8212a954a8814eb9852552a9e4aa9922af522bd008040255008e40231008e402011c80402390a864025500a84023100134020100800fac160804aa5414804aa012a804aa5548854f22572a75ca012a95522011880462012a9511225728c402010a804aa255e95a6601008040239008c40239008047201008e42a1900804023100124020100800f2c160804aa54128040255009342a2586a761a012a804620118804aa5444895ca31008042a012a8943a4e48 = true := by decide +kernel
theorem c12 : R 12 4 0x814520518814620510834620c2c8347205188349a31028840a11188340a0d108141a05268343a05868861a0d0c8340a5d068147a0d0e8145a0d0283430950c844321d068341a1d06e544395068749ceb029646231029544a592aa640a3106964aa91028c41a11188140a0d0c1741a05208340a4106812220d128340a0d029741a1102964483912834489106894b20d068341a5906af4b46d028c40a55129540a31069540a3106dd462052c8342231028c40a0506860b20d029041a05208340a2d068941a0506814ba0d08814b2241a8941a25268344a59068341a0d2c8343a4e3f814623102804aa3102814623102814004518814003d188341a0d028341205208441a117c815f2066e86412090882412117c815f03046845ca0572845ea057aaf40abe12 = true := by decide +kernel
theorem c16 : R 16 4 0x20918824ba092e8c462092e824823118824ba252e1f10a0918814bac83a824620904904124104814309902824a20508822ba25129640a090284412e92eba40a25028240a1104ba482e9121b44a0508897025dc081422057a975ed9f048c4125d0493462092e82462092e890f209188159209188242231048247209208240a184a8141251028246a25129340a0902844124d028940a09028441241121a44a05129740a052f2441a4d069144a4d0c24432452a2241a4d0c914aa910693432452aa441a4d0c234320d108641a210c834421940832b21906964320d0c8344a811287432450c86502190e9143a1922910e2190ca04330d22c3432810cbd48af6bd814422828814620518814421918830ba0d108e50a05188340a0d108141a051e834220572885ca0d0c8340a5d068147a0d08814ba0d0283430990c84432f9068341a1106bd442f506af442be5a = true := by decide +kernel
theorem c20 : R 20 4 0x205036740bcd028940a0d028343a0508f341a05209669a050283430e106814820d0e814820d028344a0d028343a050e8340a5d123744a0d0e895e20d128343a0dbc8341c370683432190c9341a2122364320e168641a190e955d20d94865821926836221906884320d108643a0d548649a246a8641a1906896520d0e8648b11888649a1922c462219268648a4464864321d0cc348b0d0c874339522e5af60d068643219070b4320d0c9341a2122364321d188342219608641a210c83442192683622190e8355219068641a1926891a225088343a19229118a190cc49c219268643a19868e433110c934321d0ce548b950c8749d571a8d4a0b128cc46a40562d4823528bb5b252248d6b241548d643d9288d6b318549046a41282e4821d8294542a167 = true := by decide +kernel
theorem c24 : R 24 4 0x8140a19068344205388344a0d028f41a052e8340a3d06861f20d028343135068841a21068344220a08341a21220a42211088454aa552a942211ca8140a19068344205348344a0d028f41a052e8340a3d06861ea0d02834313106834420d06884414106834424412ac4eab158ac562a58e8442383008342a0d0c4c40201068344a0d0086430fd0080432050a86432189c8643a1d0e9d4221108a243a1d84c742211678140a19068344a0d028f41a052e8340a3d06861ca0d0c8343129068344220968341a21220842211088454aa552a94221182 = true := by decide +kernel
theorem c28 : R 28 4 0x20d008a4020d008a4020d008a4020d068341a0d024740a0d0683430010e8743a7508a24924980c8422114c81418e9128941a25028f41a05068941a59068344a25128944a2512524483118844221108844226d36a954a1108b3c0201008040205068941205120b43a110ea249321085541a0d0c861d20d02832320d0c8643259068640a41068141a19029043218a28644a3108844221108844da6d52a94221179 = true := by decide +kernel
theorem c32 : R 32 4 0x1028141a0d068a40a2106814e20d1e8147a20a08344a0d028f41a052e8347a053883430fd068141a410c4e41a21068841a3d068f43a1d0e9d4228922316131d088482601008a40201008040201008041a0100804021d0e857da1d0e844224924c0642112686c1a05108341a0d108141a0d108141a0d068341a0d024940a0d06834194d068600a181c8442211089b4daa55284422e100814720d028341a0d108141a05068341a01068041a0d008124205068341a0d1083430150c0d4227508844da6d80c8422118b = true := by decide +kernel
theorem c36 : R 36 4 0x40a090c864120d068341a0d0c81442050286431510683432190c39432242084422b55a84422b55a984c21108af41209048240a05028240a15048d41209068542a1512894083d08844221108844da6d5aa9422113180402011680402290080402690a831ea010095402290080402550a83402011685430fd008042a190a8643a1d0e9d6030108846031d08936e201008044a24a4804020116804020d008040201008043a7d088443a1d08a268b4584c74224d28 = true := by decide +kernel
theorem c40 : R 40 4 0x81412190c864120d068341a0d0c8347a050c81442050286431610683432190c3e432242684422b55a844226d36984c21108c5c0a090c8643209068341a0d068340a05028143218b083432190c3d4322424ac4eab158ac5626d36c964a1108af41209048541235048342a150a3a2aa0518844221108844226d36984c211087941209048240a0d028240a15048d41209068542a15128940845088442211088456ab530984221131 = true := by decide +kernel
theorem c44 : R 44 4 0x8241209048241209048140a05048142a091a82412150a8540a05028c42211088442211369b4c261088453209088c41231048f41208888347a09028f4120908825f20508814bae572814220938fc7e20508824e2bd5e824820902814ba05049c40a09388f572050281412050457418f1068141959028196a010e8042201008b402010080402010a8221a010e8043a010e805e2010e806f2050e8248201008b402012a80402690a8d4120100804021504801da010a8042a0200804120d0c584020d168041a0d068343201168043201168040a190c3f43a1d0e9d448bd08a2492493299422115e = true := by decide +kernel
theorem c48 : R 48 4 0x20d028141a05048340a0d028243205068348205048141a091a864626d368442211088442261308442287048241209048241209028140a090285412350481412050a8542a05028146211088442211089b4da613084422bd048241209048241209028140a090285412350481412050a8542a050281462110884422110892492613084422bd0482412090482412091e8240a05028240a15048d41209068542a15128940a3108844221108844da6d30984221167 = true := by decide +kernel
theorem c52 : R 52 4 0x1048141a0d068241205048140a052e8344a25028141a0d068646211089b4da11088442261308442275048f412091e8241a05028f41205028147a0902824e20506814125102824e20504814196902814405510274221108844c261088467609048f41a05028f41209048f40a05028f41205049c40a0d02824a205049c40a0902832ca0502880a22052844221108984c21108cec12091e824123d028140a09028247a09048b40a05028f41205049c40a0d02824a205049c40a09028340a050e87440a10ee4423d5329942211c1 = true := by decide +kernel
theorem c56 : R 56 4 0x8041a1906862da01068a4020d068941a010c8045a01008640a150c8643a7d0e9d4221108d94924980c0422115e814123d04814123d028140a3d048140a05028140a09068240a0c06830ba6d36844221108984c21108a1c02091e8141209048140a09028140a05008140205028241a0902830320c2c9b4da11c884423a1ce8442299028247a01028045a01028045a01028140a050682418090e87492490ee4423d53299422111f = true := by decide +kernel
theorem c60 : R 60 4 0x824125d0080402008e824022d008241209048124209029741209028142a15028242a150a5d412093c810c21d0e8115a1d0e846ca49248442383004744975125e41201028644a25008945a0102894b209128940225009a44a090a8943a7d602a43a1d0884423652492422118b8040201008045201008042a051e882e20100804022d008045a1502804022d008041a19068343a7d0e9d42365a2d16031d089365205028641a0d108141a21028344a0d028f41a052e8340a3d06814820d02834316d068344220b88341a21228c4221108844da6d52a942211b8 = true := by decide +kernel
theorem c64 : R 64 4 0x201008040201008045a010a824f25cbe804020114804d205048045201008a402690a8240201348144a1d3e8d1721d0e8499b45a28449b5f0a8542a150a8542a09048240215168544a150a834020112824621108984c21108844226d368442275049741209044624a052e8240a0902884127902824f2052c8940a3d049e40a093c814127902892f20502974b97c328c550b5088442211369b42211d38040201008b40201008b402048e804020100802420100804020100804281d0e87428b10e874221124924224d5e = true := by decide +kernel
theorem c68 : R 68 4 0x40a090c8f40a05068340a1906824320d0c8341a1898834320d028140975068246a0906860d21d0e874ea1108845124924c264329028141a090c8f40a0d028341205028144a0d06874621108874ea1108849a24924c26422d0a9442a15288542a150c8342a790a8242a090a9541215048541241068242a3904863025d189b4db25928442211088442305008341a18c08942a0104854020900864d2010486482190a8543a7d24924ca650e874221109684221143 = true := by decide +kernel
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
theorem c72 : R 72 4 0x9747944a6882823d10a347a58a49647b5d10972fa5920ab4424038935027540d27eb4552c74a271388d46a3d1e5047a71968d4f23d1e8f4e2fd204f47a711eae4421d0e874eb29443249b018e98c123d048247a09068140a3d048147a0902814b205049c47b5d028247a0512814127102824f205048d40a09108c42211088442211369bb4ab5c18941a19208343259068626a0d0c9141a25069644a59128641a590c892f2190c91482ad0c86482190c9143218368c4221108844221124eb61309ca = true := by decide +kernel
theorem c76 : R 76 4 0x8141a150a8641a0d04834120d068643205208643218b082432090c86431350c86432450c890fa1108844221108b359ab55a984c33b028343219068341a090683432050486431610486432189882432243c844221108844224924ac5632592a641209048242a0904824120d0a8540a090a824a2090a86412150a8e40a31088442211088459bad08844c261558542a15288542a350a864a2150a8546a151a854120d2c8242a290c86482090a82432090a8648a192e1d4221108844221166b361309a6 = true := by decide +kernel
theorem c80 : R 80 4 0x1048341a18b0854120d1e8241a0d0683432051e82432051e8240a050c86432189e8743a1d3a891832944891aa4924994cb05048342a19288541209068341a0d0a834e2190c8141205048540a190c86431390e8743a7508844228912344924932995e6150a854a2150a8d42a09288542a151a8546a1504832d2090a8a43218a88242a090c8242a1894864b885088442211088456aa5309869a05028641a0d108141a25068147a0d028f41a051e8343151068641a05068841a0d108825a0d22205027540d2488cd52ad4c26194 = true := by decide +kernel
theorem c84 : R 84 4 0x106814420d068344205068344205068344205068341a0d068340a05028341a0d0653430110c245027540d2492cd24924c2618b8141955128944a0d128147a0d028340a0d068944a25128944a24a42349a8140a050281409259a4924984c2ab0683432190c5541a05068341a19068640a41068141a050c864314512935027540a05028124b349249309855605028641a0d10814e20d108141a25068147a0d028f41a051e8343161068141a05068841a21068841a0d10882820d22225027540d2488d924924c261dc = true := by decide +kernel
theorem c88 : R 88 4 0x42a150a8542a510a8542a150a8542a090c8042a2d048542a350a8241a192282402151c894123108844221108844221166b34c2619d8542a150a8346a15048d42a150a8d42a350a8240a41048545a0d0c8242a09028242a0d2c834823108844221108849d4ea7339652151a8542a150a8d42a35068d42a091a8542a15288240a41048545a0d128242a09028f4121516834b20d208c42211088442212636b985a9b88542a150a8542a15288542a150a8543201128240a090a8241a191082402151c894123108844221108844221166b34c26182 = true := by decide +kernel
theorem c92 : R 92 4 0x10a8542a150a8542a150a8546a09048242a150a8942a1504834120112824621108844221108844226d36984c2bd0a8542a150a8542a150a8d4120d048542a150a8541a0112894123108844221108844221166b34c261438542a150a8542a150a8542a350c8042a150a8d42a151a85412190696412010a8a41225048c42211088442211088459acd3098652150a8542a51029442a09288542a151a8542a09048d41215148542a510282482090a82412090a81482052e8c4221108844221166b34c261b8 = true := by decide +kernel
theorem c96 : R 96 4 0x8141215069c41209028140a0d028541a05068141a050a8240a090483418950e87492490ee44221109324ca655e8241215048142a0d388240a1504824321d1892492110887722110884b6265327dc2a350a8542a151a8541a350a8246a15068147a090a854a21504814ba090a8b4120d048541a5906904621108844221108b375a6130d342a150a8542a15128240a090a8542a0500894123108844221108844221166eb4c2610d = true := by decide +kernel
theorem c100 : R 100 4 0x4022900804020114804022d00834520100804022d00832da05008b4022d008b40215126041a0d1a8541a5118984c211088442211089259b71048f41209048340a051e8240a3d048141205108240a3d105c4120512814127102824f205048d40a09109364a6158ac562b166b359acdaf854e2150a9c42a15388540a09049c42a150a9c41215049c42a090497412150483412151c8242a3d189b4da1108844221108d46a33b025940a19028346a05069040a0d2c8141a05388348205069640a19029743241068343181068341a0c4c8c59bad08844221108844c261af = true := by decide +kernel
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
def R := chunk book fu10d4 fu10d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d5 i = some t → ¬Possible full target t) : SafeN fu10d4 i n := chunkSafe later ok
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
theorem c0 : R 0 4 0x8341a0e46834220d06814235506d543205088641a5906be41a117a835ea0d06964120e44834220d06875e20d788640a1d00834521d06876f20dbc83419af0c8691a190c8642219060141a11128648a190cbe432190c02423550cd5432110686442190c914c61a4486432190886418010687402191c8643a190c875e219788643a010c8a4321904 = true := by decide +kernel
theorem c4 : R 4 4 0x9fb8b653e8501a113e8542a1d0085b82150e80428bd0a876ca150ebc42af10e294120ede834fa0d08844fa0d02846aa1902844320d7d6e422f5088341a58e0fb4327d0c864fa11089f4180d068444a190cbe9aa190c91423550cd543211068443219228fc321ada8643219408641a0d06a044a19228643a190ca05e21978864300940bc432f140bd432f531 = true := by decide +kernel
theorem c8 : R 8 4 0x462010081402110e8749b0d003140201008045201008a40201148541a010006402010080062251280472011880402391c0d432e51880402390a86482455c8657a399d8040201008a402011480402290a83402000a8040201000b44a25008046201008e470350cb946201009342a191c915c2190e9365201008040229008045201008a42a0d0080022010080400251289402011c8e05219728e402011c86482455c8657a3970 = true := by decide +kernel
theorem c12 : R 12 4 0x20100804020100804720d0080b92010080402050080402f66caf401af0c8c462010c80472310c8047231088c41821062a432190886432181e86432190c2d43a191f8c40219008e4620118dd46219088c4620c0e80402190c844324d0c934324d00861621d268fc620118804020506845f2f81cb915abc7d = true := by decide +kernel
theorem c16 : R 16 4 0x8c40201008040201008e46201008e46231008008a3119759da011280400190089402bd008fc6201008040201008c40231188040045188cba2011280400152689402bd267940201008040201008e41a01013740201008040a0100b9852015e8035e01008040201008040239008040200208341dce768044a010004402e5128057a0104 = true := by decide +kernel
theorem c20 : R 20 4 0x41a01148c41a31188041a01148c89a31068141a19028641c4d068357a0ce980462310080465d9188389a31188349a0d0c804020e268341a1d266bc0201008a40201008b42a06148040201008b40201168540a21008040200268643201008540229068745299008045201008045201008045a05730a40201008045a01008b42a05208040201001243219008042a01148357a2167 = true := by decide +kernel
theorem c24 : R 24 4 0x2310c81462310c83462310c8640031188640255188341a0c2a8418a19029040a110e8143a19088741a1d08c34330d0886430d9948c4024d1886462190c8005a31008c42231008341851028649a4d268449a1908834320d0c354a205008a46231028c04205008a4620d048242209022e41c510482422090415422f902810b21172815cabd02af57a01188c40a300e8140229189346205088c41a0926874020516838a209048740208288443a4d029343b0d02c343a4d70 = true := by decide +kernel
theorem c28 : R 28 4 0x8040201008c40201008040229188040045008040231008640200188042b9912e6402012a8c7323100a1c0201008c40201009346201001149a31008640200168940232788c401c10080472011c80402011c80402510a8240201148040205048a40201008040a0920804aa010a804aa057b7755605268144219268307a0d108e06a05268344239428149a0c1c8340a3d06810b20d408119a0d029041a050ca0432e906a041ae910ba41a810688440dddc = true := by decide +kernel
theorem c32 : R 32 4 0x1268049a01008040a810e874383986bd1f601008040229008045201008a42a0d008008a010080402251280472012680472010cba49a011c8e06a010a8670245c08540239948040239008e402010013402012885412010010402010282452010080402050490400250089734290a804baab00804020114804022900804521506804004100804020112894023900865d239008e47029008670245c0854023967 = true := by decide +kernel
theorem c36 : R 36 4 0x1008a4020100804520106b94020100804022d008045a061e8a4020100800ba1502804020d068842a3506a641a00248c4620d048c4620d028c4620d068047231048141a11c0837020502864221908ba412e908ba40ae908bd41af579804623100934620d188340231088c49a050683402050c824224d0881419d30c9349a010c804724d0c804724d0c804724d589341a0d0638432b10c86432190c0f432191f = true := by decide +kernel
theorem c40 : R 40 4 0x10a854286d028546a15028246a0502814187102834b205028341a0507124120a7af64107902814ba1d02815561436890f2243e8544a350a8344a46248944b21ec8544a15388240a26f57941a250e8944a3f00804520100804520106b99220100804022d008045a15030f4020100800c21502804020d068842a3506a64020114804020100804022907244020100804022d008045a1502d840201008042a05008041a0d1085bc20d55 = true := by decide +kernel
theorem c44 : R 44 4 0x106861221d088041a0d8887402191d1543a010c8610a1d788643b790cde9fb10fb8542a150a8546a1504814ba58408242a15288542cf90a9c412050ac77b2150a9c41a250485412f91e8541a0d5e81408683a834b205061940a0d228941cf9029741a052e8154bd906814ba0d121f41a0506834b25840835025906834b20d828542a350a8542a350a830da090a85be5ed0a1c4121624859ebd90a8543a08f2 = true := by decide +kernel
theorem c48 : R 48 4 0x40a050c8341a2102835d311068941a051e8340a3d06814ba0d0c8340a1902af41a21102541a0e2e8a41a0d10af40a05068341a4d028f440a106818b20d0e8e57a05948344a0d26816d20d029741a1d029741a4d0c2741a050cca40a1d06886d369069341a1d06be442f9e58140a0d068340c59069340a3d102841a1d188141a2506814ba0d26816d20d029741a050693430990c8143a0db48349a0d06be4420d0e936e20d0c24bea1d94806220d06874121921154021d0086433298886430890ebc432f10ede4337928 = true := by decide +kernel
theorem c52 : R 52 4 0x1f69f433cd0e8479a0d0c91418a50e834321d0e8643af10d254321d067040a050c8341a21030b41a2102835d24d068941a051e8340a3d06814ba0d028340a1902af41a21102841a0d07174520d068862e4d070b40329268349b11068341a250cc46224d0cc46224d94936520d0c8613a010c86c9a0e168c4224d888341a0d13386224d88934224d268441a190c2640218e9 = true := by decide +kernel
theorem c56 : R 56 4 0x8742201008943a1d0e805e2f10e8043a0d0080402005e8540200ce811923108844226e808414209028140a190283418c1068343011088454aa5088454aa5088433afcf343a11e68141a5906875e20d0c8740a1d0e8343b78b4 = true := by decide +kernel
theorem c60 : R 60 4 0x8042a05063440a0102864120d008240a1d0e874ea184284513098e84421d3048141a15028143205068241a0c688341a180c84422a55284422a55284421e5048141a010281432050483418d1068343015589d562b158ac54b1d08843a611188c408a90281422f908825cae50882408b9088257abd068241209028f410c5028119a0528 = true := by decide +kernel
theorem c64 : R 64 4 0x10884412090482422f908d5422f5088541235048642dfd0a8544a24d7844220904824120908be42219aad542215f8fc42215048d41209028641a590285412350285412350a8944aab02814320c5a83442515c8141a12308315a0d028f41a045c8340a3d0681482190283430d9068441a210683442206e8341a218b8040201002c4022934b840202828041a05108040201008b40201168540a01008b402010a861aa010e804520d068841a0d82 = true := by decide +kernel
theorem c68 : R 68 4 0x4120100004386d0ed949210598242a14728c0d21108844da10628241209208243241048148209048240a0d2c8141235028246a050c81412050494432450c81432450281532111882462310482422190a8557a090c8542a091a85150e0bc = true := by decide +kernel
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
theorem c72 : R 72 4 0x824120d028143205049c40a092881418c1028344029409d50349102554ab4f28240a0502814320d063041a0d0c094221108844221206a961308ce824120874010407508844da1062804120906030387108844da1062 = true := by decide +kernel
theorem c76 : R 76 4 0x2150281418d1008540a710a8140a1906824e215048241a0d0e8743a750c22652890c276031d288540a0d008542a05028640a0d04854120d068743a1d3a84422114486133098e7dc1205068040a05028641a0c688241a0d068606211088442211090354b09847941205068040a05028641a0c688241a0d0c0b4221108844221158ac61308e9 = true := by decide +kernel
theorem c80 : R 80 4 0x814123d028140a3d048140a3d048140a05028140a08748141809060f5027540d27eb4552c74a209023243219028641271028240a050c864303926a05028140a0503f5a2a9639f7028141a0c648141204728340a0d048d40a090c935027540a050281fad154b1cfb824120d028147a09348143205049c40a092881418d1028240a3d028f44035409d50349102854b1d3a = true := by decide +kernel
theorem c84 : R 84 4 0x84462310a8542e010a8542a110aba5d21508845d2110ce07021100fc5ea150a8542a350c80410c53aa049a4d023840a0502a043a8104ba5d28104c37028104fc7e20d0482412090281408cd16c926a05028166924c08b048141a05028140a050683418c10c10502750c23502b152ad4c260d7 = true := by decide +kernel
theorem c88 : R 88 4 0x41205068340a0502814320d048d4120d0c8c42211088442211249281c0ce98140a1504814120902824120d06134185d08844221108844c260ce8142a0902814120902824120d06124186108844221108844c260ce8240a0d068140a05028141a090683418d10c11502750c24502b124924c260f2 = true := by decide +kernel
theorem c92 : R 92 4 0x42a510a85428e474824a2150485412410a8e412410c824e2151c8242a382c934b88158d256349a2fd50e190a82432150483432190c82432410a86432151c860aa31121f42211088442211249245a150c82400510e1e43a11b29218a09048340a051e8240a3d048143205049c40a0928814123502824424d418150349a2d181b1d28 = true := by decide +kernel
theorem c96 : R 96 1 0x20d068042a19008542a0d028541a350c8c4924930c942211088442210e0 = true := by decide +kernel
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d5
def R := chunk book fu10d5 fu10d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d6 i = some t → ¬Possible full target t) : SafeN fu10d5 i n := chunkSafe later ok
end Lu10d5
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d5
theorem c0 : R 0 4 0x43219aa8608e0d078241a0d06a041a0404a04320d10835d20d414241d09408141a3ce08243009aa860086b00805e00023 = true := by decide +kernel
theorem c4 : R 4 4 0x46201009308e01008040201188040011188041a01048646abd0050c020100804620100044620106934021934af49931008040201008001a010083402090c8d57a008f = true := by decide +kernel
theorem c8 : R 8 4 0x201008040201000449a4d0083464f1188543268988040201008b40201168540a010003402010c8641abd148346a21966bc020100804020006804020106e6402150c9a23e011880068142c = true := by decide +kernel
theorem c12 : R 12 4 0x20d26934020d008a49a0d008a49ab126810283906ac41a0d0683081af268049a010082502e974ba078c500804020116804022d0a81402000880402190c8045201268343a4d0a8346a21968240201008040200088040201068046399188543268a1 = true := by decide +kernel
theorem c16 : R 16 4 0x100804050d00804020d0081400c5008040201cd4340201008341205003a40201008040201268049a0d00800221900434020100804020100834020006e6432007d = true := by decide +kernel
theorem c20 : R 20 4 0x1008040201cc80402015a8041a05063a41201169349a09260541201169340a15588541049031442ab10a855621d58874121d0d8046231001140a150e87618b3008240a4c23 = true := by decide +kernel
theorem c24 : R 24 4 0x8542a140011d11048204849902834120952814101d02810428102812060100804039a4880402015a8340a0c74 = true := by decide +kernel
theorem c28 : R 28 4 0x105444301d0c8640a1911844360dec8641251028640a810c5e412050c814285902814081814010d615028142a0c2c = true := by decide +kernel
theorem c32 : R 32 4 0x4020d748040a050c83442be8c834182e2e83419310283062150eca403690c8742a0d1b154021d008341b29b4874120d387040205060c43a010cda4020d151543e1d008041a2e7eda2ce0904090520520824082104814421903864125105857b205049440a0903454820504 = true := by decide +kernel
theorem c36 : R 36 4 0x49a062c806524d02936d2050c8641b69b4936524d94815f20cc59340c5918936d2050c866d24d269340af90647c1209068140a1d888143205049440a09288141a0d04af40d1d1e674020d06ba40205028641a215f4641a0c191741a0ca1 = true := by decide +kernel
theorem c40 : R 40 4 0x215048107847180d40838238692823048241a05028f4124d028749a050c814125102824a2050483412bd0281a3a3cfb = true := by decide +kernel
theorem c44 : R 44 4 0x402190e8043c510080400a1088206a09088542a050a854284504820910d068342a71091840835028341a0d06830820c8f804026a82834020100814020c62 = true := by decide +kernel
theorem c48 : R 48 4 0x1409349a081c824128174a042a1d0ea042a08248142a150a5e49a8140a068d0035874238022814286b0a824120904834180d409d4182d40d254aa48f = true := by decide +kernel
theorem c52 : R 52 4 0x209048340841028f4532d048150521020f40a09388141049028246a0d0481502051e86c120f128341a0134848c205028108a0d048d4120d08832ce0d02814026a3081412090682408d70a8240a0104824120d028541811409d4183140d254e20b3 = true := by decide +kernel
theorem c56 : R 56 3 0x10a85428080a0a69349fa284024c12d2562b1fa1f4983811 = true := by decide +kernel
end Lu10d5
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d6
def R := chunk book fu10d6 fu10d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d7 i = some t → ¬Possible full target t) : SafeN fu10d6 i n := chunkSafe later ok
end Lu10d6
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d6
theorem c0 : R 0 4 0x8040201008040a15068b1421507250084700400 = true := by decide +kernel
theorem c4 : R 4 4 0x1028504600017009340010238040201008049a4d028541a2c62 = true := by decide +kernel
theorem c8 : R 8 4 0x100874020d068147abe92814080c6b824120804010b214089048142e290485a2a084a = true := by decide +kernel
theorem c12 : R 12 4 0x2010a08c981011801c020500874020d068147abe928240a707d = true := by decide +kernel
theorem c16 : R 16 3 0xac428110aa0402090080142090008c0a05009a56521040440a0459 = true := by decide +kernel
end Lu10d6
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d7
def R := chunk book fu10d7 fu10d8 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d8 i = some t → ¬Possible full target t) : SafeN fu10d7 i n := chunkSafe later ok
end Lu10d7
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d7
theorem c0 : R 0 4 0x4021d008108c0000000 = true := by decide +kernel
theorem c4 : R 4 1 0x0 = true := by decide +kernel
end Lu10d7
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d8
def R := chunk book fu10d8 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), (fun _ => none) i = some t → ¬Possible full target t) : SafeN fu10d8 i n := chunkSafe later ok
end Lu10d8
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d8
theorem c0 : R 0 1 0x0 = true := by decide +kernel
end Lu10d8
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0 noNext)
end Lu10d8
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0 Lu10d8.safe) (cs c4 Lu10d8.safe))
end Lu10d7
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0 Lu10d7.safe) (cs c4 Lu10d7.safe)) (appendSafe (cs c8 Lu10d7.safe) (appendSafe (cs c12 Lu10d7.safe) (cs c16 Lu10d7.safe))))
end Lu10d6
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0 Lu10d6.safe) (appendSafe (cs c4 Lu10d6.safe) (cs c8 Lu10d6.safe))) (appendSafe (appendSafe (cs c12 Lu10d6.safe) (cs c16 Lu10d6.safe)) (appendSafe (cs c20 Lu10d6.safe) (cs c24 Lu10d6.safe)))) (appendSafe (appendSafe (appendSafe (cs c28 Lu10d6.safe) (cs c32 Lu10d6.safe)) (appendSafe (cs c36 Lu10d6.safe) (cs c40 Lu10d6.safe))) (appendSafe (appendSafe (cs c44 Lu10d6.safe) (cs c48 Lu10d6.safe)) (appendSafe (cs c52 Lu10d6.safe) (cs c56 Lu10d6.safe)))))
end Lu10d5
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu10d5.safe) (appendSafe (cs c4 Lu10d5.safe) (cs c8 Lu10d5.safe))) (appendSafe (cs c12 Lu10d5.safe) (appendSafe (cs c16 Lu10d5.safe) (cs c20 Lu10d5.safe)))) (appendSafe (appendSafe (cs c24 Lu10d5.safe) (appendSafe (cs c28 Lu10d5.safe) (cs c32 Lu10d5.safe))) (appendSafe (cs c36 Lu10d5.safe) (appendSafe (cs c40 Lu10d5.safe) (cs c44 Lu10d5.safe))))) (appendSafe (appendSafe (appendSafe (cs c48 Lu10d5.safe) (appendSafe (cs c52 Lu10d5.safe) (cs c56 Lu10d5.safe))) (appendSafe (cs c60 Lu10d5.safe) (appendSafe (cs c64 Lu10d5.safe) (cs c68 Lu10d5.safe)))) (appendSafe (appendSafe (cs c72 Lu10d5.safe) (appendSafe (cs c76 Lu10d5.safe) (cs c80 Lu10d5.safe))) (appendSafe (appendSafe (cs c84 Lu10d5.safe) (cs c88 Lu10d5.safe)) (appendSafe (cs c92 Lu10d5.safe) (cs c96 Lu10d5.safe))))))
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu10d4.safe) (appendSafe (cs c4 Lu10d4.safe) (cs c8 Lu10d4.safe))) (appendSafe (cs c12 Lu10d4.safe) (appendSafe (cs c16 Lu10d4.safe) (cs c20 Lu10d4.safe)))) (appendSafe (appendSafe (cs c24 Lu10d4.safe) (appendSafe (cs c28 Lu10d4.safe) (cs c32 Lu10d4.safe))) (appendSafe (appendSafe (cs c36 Lu10d4.safe) (cs c40 Lu10d4.safe)) (appendSafe (cs c44 Lu10d4.safe) (cs c48 Lu10d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c52 Lu10d4.safe) (appendSafe (cs c56 Lu10d4.safe) (cs c60 Lu10d4.safe))) (appendSafe (cs c64 Lu10d4.safe) (appendSafe (cs c68 Lu10d4.safe) (cs c72 Lu10d4.safe)))) (appendSafe (appendSafe (cs c76 Lu10d4.safe) (appendSafe (cs c80 Lu10d4.safe) (cs c84 Lu10d4.safe))) (appendSafe (appendSafe (cs c88 Lu10d4.safe) (cs c92 Lu10d4.safe)) (appendSafe (cs c96 Lu10d4.safe) (cs c100 Lu10d4.safe))))))
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu10d3.safe) (cs c4 Lu10d3.safe)) (appendSafe (cs c8 Lu10d3.safe) (cs c12 Lu10d3.safe))) (appendSafe (appendSafe (cs c16 Lu10d3.safe) (cs c20 Lu10d3.safe)) (appendSafe (cs c24 Lu10d3.safe) (cs c28 Lu10d3.safe)))) (appendSafe (appendSafe (appendSafe (cs c32 Lu10d3.safe) (cs c36 Lu10d3.safe)) (appendSafe (cs c40 Lu10d3.safe) (cs c44 Lu10d3.safe))) (appendSafe (appendSafe (cs c48 Lu10d3.safe) (cs c52 Lu10d3.safe)) (appendSafe (cs c56 Lu10d3.safe) (cs c60 Lu10d3.safe)))))
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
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

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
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

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
theorem final9 : ¬Possible full target (MorningSuffix.rootState 9 3) := Lu9d0.safe 0 _ (by decide +kernel)
theorem final10 : ¬Possible full target (MorningSuffix.rootState 10 2) := Lu10d0.safe 0 _ (by decide +kernel)
end CompactFront
theorem lower : ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374756002296048255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 13 ≤ s := MorningSuffix.exactLower CompactFront.final9 CompactFront.final10

end PEqualNP.Outside.V_meta_127413__k13
namespace PEqualNP.Outside.V_meta_127413__k13
namespace Upper

def fn (x : Fin 6 → Bool) : Bool :=
  (18374756002296048255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [5, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [12, 17]⟩], 18⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper13 : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end Upper
end PEqualNP.Outside.V_meta_127413__k13
theorem PEqualNP.Outside.V_meta_127413__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374756002296048255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374756002296048255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127413__k13.Upper.upper13, PEqualNP.Outside.V_meta_127413__k13.lower⟩

