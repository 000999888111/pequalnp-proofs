import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127472__k13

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
def target : Nat := 14723674968864011135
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
private theorem rootCert : Matrix.binateClique roots [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720] 8 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720] (rootState 8 u).bin = true := rootCert
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [18, 22, 23]) run (by decide)
    have drops : successiveDrops target 0 [18, 22, 23] = 2 := by decide
    rw [drops] at bound
    by_contra! small
    have power : (2 : Nat)^u ≤ 2^(1 : Nat) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
theorem exactLower
    (case0 : ¬Possible full target (rootState 9 3))
    (case1 : ¬Possible full target (rootState 10 2))
    (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  have fit : (b ≤ 9 ∧ u ≤ 3) ∨ (b ≤ 10 ∧ u ≤ 2) := by omega
  rcases fit with fit | fit
  · exact case0 ⟨b,u,fit.1,fit.2,run⟩
  · exact case1 ⟨b,u,fit.1,fit.2,run⟩
end MorningSuffix
end PEqualNP.Outside.V_meta_127472__k13
namespace PEqualNP.Outside.V_meta_127472__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Budget0
def book : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x33,0x37,0x3b,0x3f,0x43,0x47,0x4b,0x53,0x57,0x5b,0x5f,0x63,0x67,0x6b,0x73,0x83,0x87,0x8b,0x93,0x97,0x9b,0x9f,0xa3,0xa7,0xab,0xb3,0xc3,0xc7,0xcb,0xcf,0xd3,0xe3,0xe7,0xeb,0xf3,0x103,0x107,0x10b,0x113,0x117,0x11b,0x123,0x127,0x12b,0x133,0x143,0x147,0x163,0x167,0x183,0x187,0x18b,0x1a3,0x1ab,0x1b3,0x1c3,0x203,0x207,0x20b,0x213,0x223,0x243,0x263,0x283,0x303,0x323,0x343,0x403,0x708a22,0x708a62,0x709242,0x709a62,0x70cb26,0x70d346,0x70f3ca,0x716582,0x716586,0x716592,0x718e32,0x718e62,0x78f3ca,0xa09242,0xa09252,0xa22882,0xb0c712,0xb0c716,0xb0c71a,0xb0c752,0xb0d346,0xb26986,0xe18706,0xe1870e,0xe18716,0xe18746,0xe79a62,0xf7d346,0xf7d752,0xf7d75a,0x1208a22,0x1208a32,0x1218716,0x130c712,0x130c716,0x130c71a,0x130cb26,0x1347182,0x13471c2,0x1759202,0x175920a,0x1759242,0x175928a,0x1779a22,0x1779a62,0x1a78e1a,0x1aeaa8a,0x1b7d712,0x1b7d752,0x1b7d75a,0x251470a,0x251471a,0x2582822,0x2587146,0x278f3ca,0x2820a0a,0x2924b0e,0x2986516,0x2986592,0x2c92506,0x3186592,0x31c3862,0x33c9202,0x33c920a,0x33c9242,0x355575a]⟩
def extraWords : Array Nat := #[0x3f3f3f3f,0xffffffff,0xf0f00000f0f,0xcccc0000cccc,0xf0f00000f0f0,0xffff0000ffff,0xff00ff00ff00ff,0xf0f00000f0f0000,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff,0x3333333333333333,0x3333ffff3333ffff,0x3f3f3f3f3f3f3f3f,0x5555555555555555,0xc0c0c0c0c0c0c0c0,0xcccc0000cccc0000,0xf0f00000f0f00000,0xf0f0fffff0f0ffff,0xffff0f0fffff0f0f,0xffff3333ffff3333,0xfffff0f0fffff0f0,0xffffffff0000cccc,0xffffffffc0c0c0c0]
def page0 := pageBank extraWords 12 1 8 #[0xff]
def page1 := pageBank extraWords 11 13 13 #[0x11ffaffc3fdffe27e37f1af8fbc9fe4f72ff97ecefa]
def page2 := pageBank extraWords 10 45 20 #[0x789ee809ee488ee989eea8bfe80bf6014fe78bf6586fd88bf6a8bf6a0bf688efaa8efa80efa78efa,0x5fe012fe004fe786be305be906be304be887dea87de807de787de889eea89ee809fe008fe013fe,0xafe003fea90bf00cfe0177f00dfe8827ea827e8027e7827e886bea86be806be]
def page3 := pageBank extraWords 9 22 27 #[0x170c7c02c18faa403cf00b875ea90135c01827f404045f00b896e809115c0160ff6a405db00b8b7601217fa00033f6a4075d00b8e7a,0x401df00a8cbe00002fd52008f804885f000167e]
namespace Layer3
def R := chunk book page3 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x8321a8c21a8c21aa0a308c23086a30962fe8023080a3087a1a8321aa0a0086a3080a008c21c8020c8721a8320686a2080a3087a008023081a028020081a067ce0c83a0c8320c86a1a86a0c84a1a8321a8a20c8420c832648c21ab521a8320e83a1a8720c86a2887a1a86a1a8321a8321286a648320a8c20c8c20c8c2208c21e86a1a86a2087a1a84a1a84a5780a0c8321a80a1a80a589621a81a068c2c48c2cca0ae28c2da8c2c88c2c68c2e840e0280a0280a028420286a0c81a1080a0280a0280a0a86a0281a0280a0282a3080a0680a3281a1a81a028420680a20b1220b0a5eb8a20c3246c2a20c59df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x21a80a5886a1a802008020680200832088c20296312a0aae962e0962fc962de96316962ba4861a8c21a8c21a86a0ca0a30802309630080a3081a308821a8028280a1a8c20686a8280a3087a02832068c2208c23080a0286a0687a1a8c2288320c8c21a8c22886a0c84a1a8c2288e6068320c86a1a8322083258832008321a80a008c2ee8c300a0aea8c2f48c2d48c2c88c2e848600802008020083a008020e8021a8320080200802088020086a0080200822008022086a008020e8020286a028021ebda1eaca5cc0a1ec221cc2a46c59df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x2008320c86a0086a0c8821a8c2588321a86a068c2b88c2baa0aae8c2f48c2fc8c2da8c2e8486028021a86a3081a1a86a308c21a8c2fc80a0280a3081a30962d486a0086a1aa0a0686a1a8c2008c200832308a2068c220832068c21a8320c8c21a8c20c88230832208461a81a1a9621a832008c23086a1a80a0086a0682a06962e4a0ad6962dc96318962d4962c6962ec4d60681a0681a1a8320c84a068321281a0681a1a81a0c81a0c81a0a8c206832068820c81a0a8320686a068321283228c3a28ada64b6246c2228c3220c59df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x802008021c802008020087200832008020083a00802008020e83206802008021c8020287a06802008320080a008d2e696b148cab68cab28cac28831677e008020080200802008020c8720080200802008020083a0c81a00802008020281a008020c8020e832008d2e6992f28cafa8caa68cb04882e87060080200802008020896200802009625880ad680ab0802ae802ea8029a802e2a0ae843600802008220080200802088020c8020080208802008020083200802008020e802028420080200832008323680210b5a10c520eb6232c0a0eb8a5ec59df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x802008020082200802008020c8020080208802008020081202802008020083a0080a0682200802308c2028020883ae683ad683b0e96af683ac48831677e00802008020880200802008020080a30802e6802d6802b8802ee802b8802c48c2e84360286a0c86a5886a0680a0680a0681a308c258b9a82a7258c5a58aea58bfa58b5258b311780a1080a0280a0280a0c81a0680a0280a0280a0c8420281a0280a028320281a028220680a0680a0680a20b9220bb25ebc220be228c7220c41c1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 2 0x21a86a069621a962308020c8c23080a02802068c258b9a82ac258aea58c0258b5258b3230ba12b8020c8321a8021a8021c86a028325886a0686a0680a30ae230b5282a6a30bf230b5230b1a30ba135 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe noNext c0) (appendSafe (chunkSafe noNext c4) (chunkSafe noNext c8))) (appendSafe (chunkSafe noNext c12) (appendSafe (chunkSafe noNext c16) (chunkSafe noNext c20))))
end Layer3
namespace Layer2
def R := chunk book page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x20280a0280a0280a02842028423086a0680a0280a028421e8c20281a0280a02842028420282a5880a0680a5a81a0281a0287a068820287a0684a0282a0680a36aaa36a9288a8a36af236b1a74b2236ba27f80a0a80a1080a0280a0280a0282a1a8320680a0282a028421a8a20282a068421285a02842029720280a1087a1a00a0281a0280a02a0a0281a0296a0684a0281a0281a02882c4882ca882d0a22a2882cab22c8882e8a9e0c8420c8320c86a1a86a0c84a1a8a20c8421a8320c832648c21a00a0c8421086a0c8421a86a1a8321a9920c82a1a8325e8c20c8c2208c21e86a3086a1a86a1286a1091aaa91acca32a2b2abc91ac891ac691ae8a760681a0681a0687a068c21a8321281a10880008320681a0681a0684a3081a0c882068420c81a0681a3e962068321281a34832069723087a1e832068820c81a0c84a0687a3eaaa3ea928aa8a3eb2a74b223ec423eba2a7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x21a8721a8ca1a86a308c23091a1a8a23086a3091a1a8a23091a1a8a21aa321aa325896a30b523091a74bfa1a87a1c8aa308ca1a8723091a329221a88246bb2308c230a321a8a23086a288c24686a888c28c86a8a9623486a349621a8c23e9623696274960068c2348c21e8c2468db1c8c24691a508c23e8c2288c2468c2468c2468fa508c246918051060080200802008020083a0083a008023086a008020083a1c802008c2008020083a0083a00822008020e8c2008021c802028020083a0082202842008720280234bba34c1a86baa34afa34bfa32b2274ba27f802088020e802008020080200822008021a832008220083a0083a1c8aa008221a8a20083a0096a008020e872008021a8020e80200802008221a80200802028020e80a0087aee87b0087ad4a1aea87af4872c8baae8a9e008220e8520083a0083a0080200802008020083206802088020e8021c8020e8021c802088020083a008020e8021c8020c83a1080200802008220c8020080202802028021ebba1ec721ec7286baa1eafa1cb2228baaa7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x8320c8321a8321a8320c86a1a86a288020c8221a8c2468321a86a2880a0c8428286a1a86a3002a0086a0286a10a0a008321a80a0086a0e8020680a1a842008020681a30bba3003230b5298baa30bd230b2289832128320c8321a86a1a8a20c83a1a8321a832128320c992308680a86a288321a8a20c8421a86a1a9920c8221a8321286a0c8c21c8c21c8c20c86a3086a0e86a0e8321083a1a86a46bba46bfa8cbab00afa46bfa46b2246ba2c580a0a8421680a1080a1080a0280a0280a0c81a0680a0282a028420287a028420c8422881a2080a0a80a028420280a108321080a1081a2080a0280a0c80a0680a0881a0281a0281a02882e4882e8882eca22f0882be8a2ea882c8b3e008020080200872008020e8020e87008802008c21a802008020083a008720083a0080230802008023e8020e80232802008fa30802008720080a1e8c21e8021c8020e8c21e8720280234bba34b5286baa34c2232c0232b2274ba2cf = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x20c8320c8323086a1a83a0c84a280421a8321a8820c8320c8c20c86a288320e86a0c86a0c84a588321a83a0c8ca1a8323e86a0c84a1a832308720c87a1a8a20c8220c87a1c86a2886a46ab246ada8caba74c2246afa46b2a3eba2cf8020880200802008020e8021c8020e8020080a1a8020096a0083a088020e8023003a1a802008025a802088020083a0286a00802308020083a00822308a2308823080234ab234b0286aba32afa32aea32af316ba29d8320c8320c8c21a86a0c86a0c86a1083212832648323003a0c86a0c83212842828321a8321286a0c84a1a8420c8221a8321a8321a8a20c8721a8a21a86a1086a0e91aac91ad2a32aeafabe91abc8fb168fabaa4e068220683a0681a0681a1a8320c81a0c81a0a81a0881a1286a1c81a0e8322881a0881a0686a0683206832128423081a0c81a0a83206832068321281a0c83228ab228bea28ada8aaba46afa28b2a20ba27f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x2068220683a0681a0681a1a8320c81a0c81a0a81a0881a1286a1c81a08832128a22e81a08832128a20697a068681681a0c81a0c84a0684a8281a0c81a0a83206832068321281a0c83228ae228aea28b4a8aabaf4bd228b2a20ba2cf81a0086a1a8c20686a1a8c23086a3005a0681a0c8c25804a1a8021aa0a0686a1a86a308020c8c22881a30882308023086a0c81a30832208c20687a3086a58ab258c6a98aba58c025805258b2a6181a0681a0681a068c21a832068321281a1081a5e81a068ca0684a3004a068320681a0684a8281a0c81a108321281a0a832068322881a0684212832068322081a1e83212832128faa88fad2a2a9a8fabac62fe8fac68daecaee0282a028420280a0280a0280a0a86a0c81a0280a0a80a1080a1087a1a8a202842068820282a0280a02842028421a80a0680a0280a3080a0680a0881a1280a0680a0680a20ab220ba220bb288aba20aea46baa20b2aa7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x20082200822008020080208802008020080a008021c802088020883a22802088326480208802088220006a0080200832008220083a008020080a0080200832008325e80210a6a10aba10b3a0eabaeabaa0ea8a88ba2a78020880200802008020e8021c802088020080a008020006a00822088020e802309d200802008020e802088020080a00802008c2008020e802088c2288c26c8c26c80234a6a34a72aeaba32baa32a6a32a8a8cba29d8020080208802008020083a008220e0620080202802008020e802008020e802088020086a0080208822008720080a1e802008021a8020083a0082202842008a21a9920087a9a87ace872ae96aea872d6872a2a2ae8a9e0681a0681a068220684a3086a0c81a0c81a0681a3081a0c81a0c8ca0684206822068225881a0c81a10832068420c8a2068720c83a0682206842128320683206832208323eab23ead28aaba3eaea74afa3eaf236ba2a7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0x80a0280a0287a0280a0280a1a80a068420283a0280a0280a0280a1e86a0c81a1e80a0880a3480a0280a0c84a1080a0286a0281a1e80a1c81a0281a1080a0e97ae6a1ace972b6972d4972a48fae88d2ec9fe0681a06822068220681a588c20c81a0c81a068220684a0681a20a0a068320687a0c8da068323281a088320e81a08832068323e81a0c84a1083206832369620c83264b9a8ab3a64b4a64ad2d4b5264a9236bb2938320c8320c8c21a86a0c86a1c8321a8420c8723e0720c832308321a8322086a0c97a1a8a20c8221a8321a8321a8323686a1e8320886a0c8c21c87a1a87a1a86a1086a0e9b2e6a32ce9b2b69d2d49b2a48fae88faeca9e008020080200822008220080200802028020082208802008020083200802008020e80202842008020e802088020e8020880a108020880200832008325e80210a6a10a820eaba0ea6a5abaa0ea8a88ba27f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x81a0681a0681a0684a3086a0c81a0c84a068420681a06882068823081a0c81a068422081a0696206832068420c84a068d20c8a2068320683206832208c22883220832128faa88faeca2a9a8fafa9d2ea8fac6882e8a9e0280a0280a0282a028420280a3086a0680a029720280a1e8d2028d2028423008a0281a0280a1080a0a80a028428280a0680a0e81a2080a1e81a1280a0a81a0281a2080a0680a36aa236bb288a6a36c5a36ae806bfa36b1abb81a0e81a0681a0681a1a8320c81a0c84a06842200820681a2081a068821a8820683a0c8720681a1083a0681a1a81a0c81a108321281a3483206832068322081a1e8320683220832128faa88faeca2a9a8faba91b1c8fac6882eab3e008020082200802008020e8021c8c81e8020080a0080200872008020087200822008021c86a0c80208822008ca0080a34832008021a8020083a008220287a1a8fa028025cb9a84b3a5aada5ab525aad25aa923eba2a7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x200802008020e802008020e802088020086a008020083a008020083a00822008020880a008020883a008720080a0c8da00802589620083a00822028421a84a2885a028021cb9a1ca6a1cab284bba1cae21caaa3eba2a78020080200802088021c80200802008320080200882008720082200802008021c832068020080232802028d2068d2008ca0083a0083a00822068d236802008320080a00972e6a12a096ab496a9e96b0696aa48dae8a9e06822068220681a0681a128c21a832068320681a0881a208c21c81a088322083a2281a08832208d20681a8281a0c81a108322081a0c8a206832068322081a2083206832208c20c8323eae23ebb28ab3a3eb4ad4b523eb4220ba2cf86a1a8c2308c21a8a2308721a8723086a308821a8c2308c21a8c26c86a088c21a8a23086a649621a96232962089621a9625808a308c2308fa3087a3083a308223087a1c8c2208c274b9a90a731ab0274bfa74b5274b3246ba2c5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x81a0681a0681a1c81a3086a0c81a0c84a0e852068420681a0681a128c206832068322081a1081a068fa5881a0c81a3e8321281a10832308721c8322881a0c8821e832068c2208720c8820c84a3eae23ead28ab5a3eafa74c023ec423eba2ed802008020882200802008020c80200802088020880208802008020081202802008020083a0080a068020e802088020e8020880a1081a20802009625880a0083ae683a9a83aac83aa8a12ee83aaa8dae89fe00822008220087200822008220e8e2008220c8fa0082200822008020882200092008020083200802008020080200812028020083a008020080a1081a00802308c2028020eab20eae20ea6a0eae2eebba0eb1220ba2a7802008720080024802088220083a008c20088200802008020087200822008020e80a00802008020e802088020080a1a802008c2468c20083a00822308fa3091a0280232b9a32a6aacab232bba32aa232aaa46ba29d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x81a0681a0681a0684a3086a0c81a0c84a068420697a0681a208ca068c02a81a0c81a068421c81a06a0a06832068420c84a069720c8a2068320681a1e8820c81a0c882308a20c8820c84a2085a3eab23ebb28aaba3eae80cc023eb2a20ba2ed80a0c8321a80a1a81a1e9620c86a0681a30092300aa8206a3005a3002a300a2300090d8320e8320c8321a86a1a8321286a0c86a28832108320c992308682886a0c83a0e86a1c8321a8a21e86a1a86a0c86a0c84a1a9920c82a3083230832308823087a1a86a1a8821e86a1286a1291aa891ad4a329a052ba91afe91ac691ae8b8e0280a0280a028420286a0c81a1080a0280a0280a0a86a0281a0280a0282a3080a0680a2081a1a81a1280a0680a2009a2007a5e062200424602220001df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 1 0x81a0681a0681a068c21a832068321281a1081a0681a0684a208c20683206832208ca0681a1296206832068420c84a0682a0c81a0c8a206832208a20c81a0c882068420c84a0c84a3eaa23ea7a8aa6a3eaea74bfa3eb1a36ba2c5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (appendSafe (chunkSafe Layer3.safe c4) (chunkSafe Layer3.safe c8))) (appendSafe (chunkSafe Layer3.safe c12) (appendSafe (chunkSafe Layer3.safe c16) (chunkSafe Layer3.safe c20)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c24) (appendSafe (chunkSafe Layer3.safe c28) (chunkSafe Layer3.safe c32))) (appendSafe (chunkSafe Layer3.safe c36) (appendSafe (chunkSafe Layer3.safe c40) (chunkSafe Layer3.safe c44)))))
end Layer2
namespace Layer1
def R := chunk book page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x8521488a229222a8aa148b22e982600722a8aa14068189da409021489a429124888a50922508aa54ab2baada7cababeafa52af316ba1ad8a2288fa3e91a4691a508a22e91a2891a508a22ea2a8a9d016918148a22e91a2891a508a0129b26c9b27a8a2449b22891246942649e2740423e922748fa469427492a46922468aa4693a468ba80bb80eb5296bab18afa80b22c58521488a228aa2a8aa149422e982600300a8aa1494008902409021489a509da4888a509224a8aa54bbafeb527cbab00afa52b22eaba1ad85a16892248b22c9422e8ba1698a620180400a2e8ba1690a429ea448ba3a9300092a2e92a2e92a56aaac6a927ea8acaaf2c8b2256ba1ad = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x84a1484a2e84a128822091a288a2128a22e84a1684a6a84a6a8d84488042918408822a8a22a84a1488220a32288a21285a289aa1298a3e8da3e84a3e0fa360f23e8823e0ea46942288ba288ba50aa28ea6b1aae80ebfa50b1ac58521488a229222a8aa148b22e88a229ba2a8aa14862709a8388e240850360d240888329222c8aa54b9a72b3ab4adad4b5252a92ecba1ad8521488a229222a8aa148b2220c02e0b22a8aa149c26a0aa389021490a38902229ea48942568aa54a6a9ab3aaeabaeabaa52a8a7eba1ad882208da208da228822e9d2468fa208fa2e8822ca22208d82888026092208fa208f822880208da3888244a4a5e9922090a3e9122090a3e07a369223e9423688a3e8da3e93a369423e93a3e8ba7aab31aad294abb18c027ab2ac5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x80a0a80a1080a0280a0280a0282a1a8320680a0282a028421a8a20282a06842208b20282a029720280a1087a1a1520281a0280a02a0a0281a028220684a0281a0281a028804a8805688042a202e880260580a88004a9e0c8420c8320c86a1a86a0c84a1a8a20c8421a8320c832648c21a1520c8421086a208321a86a1a8321a9920c82a1a832128c20c8c2208c21e8c20c86a1a86a1286a109184891840a302c0901c918149185291802a760681a0681a0687a068c21a8321281a10880508320681a0681a0684a3081a0c882068420c81a0681a3e962068321281a34832068fa3087a1e8322881a0c81a0c882068423e11a3e0e28a0aa3e07a740423e13a3e002a7852141304a122408aa149422e88a609ba608aa148f22c8b84698266852689126688a80a02508aaa8b9a72a6aacab2eebba72aaa56ba1ad = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 1 0x20280a0280a0280a02842028423086a0680a0280a028421e8c20281a0280a02842028420282a5880a0680a0e81a0281a2080a068820287a0684a0282a0680a3613236112880c2360a236162740323601a7f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer2.safe c0) (chunkSafe Layer2.safe c4)) (appendSafe (chunkSafe Layer2.safe c8) (chunkSafe Layer2.safe c12)))
end Layer1
namespace Layer0
def R := chunk book page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 0x85a16892248b22c9422e8ba1698a62060160522e8ba1690a429ea44912168981292a4e8924e8b2560400e0327e028080180400a56001ad = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 9 3) :=
  Layer0.safe 0 _ (by decide +kernel)
end Budget0
namespace Budget1
def book : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x3b,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x5f,0x63,0x67,0x6b,0x73,0x77,0x7b,0x83,0x87,0x8b,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xbb,0xc3,0xc7,0xcb,0xcf,0xd3,0xdb,0xe3,0xeb,0xf3,0x103,0x107,0x10b,0x10f,0x113,0x11b,0x123,0x12b,0x133,0x143,0x153,0x163,0x183,0x187,0x18b,0x193,0x19b,0x1a3,0x1ab,0x1b3,0x1c3,0x203,0x20b,0x213,0x223,0x233,0x243,0x2a3,0x303,0x313,0x323,0x343,0x403,0x708a22,0x709242,0x70a822,0x70ca22,0x716582,0x718a22,0x719202,0x71920a,0x719212,0x719242,0x782822,0xa08716,0xa09242,0xa0c712,0xa18706,0xa22882,0xb0c712,0xb0c716,0xb0c71a,0xe18706,0xe1870e,0xe18716,0xe18746,0xe19306,0xe7975a,0xf7d75a,0x1208a22,0x130c712,0x130ca22,0x1347182,0x1756582,0x1759202,0x175920a,0x1759212,0x1759222,0x1759242,0x1778a22,0x1a78712,0x1a78e12,0x1a78e1a,0x1a7a882,0x1aea882,0x1aeb8c2,0x1b7d752,0x251470a,0x2582822,0x25871c2,0x2592822,0x2820a0a,0x2882516,0x2886512,0x2892506,0x290c712,0x2984712,0x2986512,0x2986516,0x2986592,0x2c18706,0x2c92506,0x2c92586,0x3186512,0x31c1202,0x31c120a,0x31c1242,0x33c9202,0x33c920a,0x33c9212,0x33c9242,0x33c9282,0x355575a,0x38c3106,0x39ef3ca]⟩
def extraWords : Array Nat := #[0xf0f0f0f,0xf0fffff,0x3333ffff,0x3f3f3f3f,0xffff0f0fffff,0xffff3333ffff,0x55005500550055,0x3030f0f03030f0f,0x303ffff0303ffff,0x3030f0f03030f0f0,0x333333333333ffff,0x333333333f3f3f3f,0x33333f3f33333f3f,0x3333ffff3333ffff,0x3333ffff3f3fffff,0x5555555555555555,0x7777777777777777,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaaaaa0a0aaaaa0a0,0xaaaaaaaa80808080,0xaaaaaaaa88888888,0xaaaaaaaaa0a0a0a0,0xaaaaaaaabfbfbfbf,0xc0c00000c0c00000,0xc0c0c0c0c0c0c0c0,0xcc000000cc000000,0xcc00cc00cc00cc00,0xcccc0000c0c00000,0xcccc0000cccc0000,0xccccc0c0ccccc0c0,0xcccccccc00000000,0xccccccccc0c0c0c0,0xcccccccccc00cc00,0xcccccccccccc0000,0xf0f00000f0f00000,0xf0f0c0c0f0f0c0c0,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f0f00000,0xf3f3fffff3f3ffff,0xfcfc0000fcfc0000,0xfcfcf0f0fcfcf0f0,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00ff00cc00cc00,0xff00ff00ff0fff0f,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffff0000cccc0000,0xffff0000f0f00000,0xffffa0a0ffffa0a0,0xffffc0c0ffffc0c0,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xfffffff0fffffff0,0xffffffff3333ffff,0xffffffffc0c00000,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffcccccccc,0xfffffffff0f00000,0xfffffffff0f0f0f0,0xffffffffff000000,0xffffffffff00ff00,0xffffffffffff0000]
def page0 := pageBank extraWords 12 1 8 #[0xfe]
def page1 := pageBank extraWords 11 20 15 #[0x7ffcb3f9c7f24fe6ffc7bf9b7f31fe39fcc3f97fd1afe57fc4ff897f10fd,0x89fd0ffa0ff20fe]
def page2 := pageBank extraWords 10 75 22 #[0x6e6bb8f1afe0067f8035fe626bb979afa00a7f9213ee3c4ff8034fe344fb8011fd4843f5b90fd3c43f4d10fd,0xe7f98a4ee627bfa21cfe8273f9f9cf600f7f9b9cfe006ff97a4fa6ebfe979efa001fe403cfe7869f803c7e,0x6eb2f9ba4ee6e92fa19efe827bf9f9ef600fbf9c1ebe487bf9b9efe6e7af8f19fe547bf8f0efd003bf4025fe,0x9bb8016fa82fdf8042fe82b3f9620fe7eb3f9c20fe7ee3f8040fe82dfb9ba0fe7edff9b9ffe6e53e8014fa,0x27fe008ff8022fe00cff8021fe005fe8001fd00cbf8032be00b778026fe]
def page3 := pageBank extraWords 9 79 29 #[0xf023e8078ddb801a29d401e1e7e6e78d5700343bf400076fc01e316e00f17bd00341fe400013fa0098efd00d0f5f00784db9b9e217a01e107d,0xcce7f003807f60bf38ed05b9cee7edce7b00826ff803f37ec01b9bbe6ebcf5d005e3be40240ff201b87f900783fc800013f403c4cdc01e157a,0xecf3f006e7af801e11fadcf0ebd006477e80543bf40283dfa0218efd010477e8000ebf40241dfa01b8efd003857e80503bf40393d7c0188efd,0x7ca7d416eb2b9bac417cfdbacbe0090a7500667af80003bfc00f01fd82fcf3b00000ff5fb83d6c00f14fa82dcf573f6e7ad9b9e297400f14ba,0x2ff40000bfa0000cfd000177e80001bf40320d7a0003c7e00fd9bf005887f802c03fb05fac7e000017e806e87ba0bf6edc01b8dfd]
def page4 := pageBank extraWords 8 24 36 #[0xdd41ead000198ebd0000a0ef90000e05fd00fd99c7682fdb9c660000d81fd0105f9b760105b9bae00fdb9bb600dcf07b90001e18790001e146a00f1b9e2e0001e0e7d0001e0779,0x160cfd0000a0df900dd621ae82fdbac2e000000ffd82fdb9e260078a0eb90001d8e7d]
def page5 := pageBank extraWords 7 2 36 #[0xa0f14a982fdb9b26]
namespace Layer5
def R := chunk book page5 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 2 0x20e83a388e21c8720a83a06166f2ac2bab5aaeb403b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer5
namespace Layer4
def R := chunk book page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x20280a0280a0e81a0682a0280a0283a1280a0680a1c80a0680a1e81a0285ac085aba8fad68b30285b045260281a0e83a0e80a0e81a1281a3881a1cb021cb9260b5a1cc0a1cb521cc58ef8721c83a1c872028720e872d4802008021c80a0e9820e9820281a1c81a1c85a0281a0281a064ae0280a0280a028b2028720e81a2c80a0280a0280a3c8720281a0280a028f23880a028ea2c81a1c81a028b20687167 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x2eeaaabab5ab0abad0116b0abab4b5aeeabad01160283a0e9820287202982608721c81a0680a1c2560280a0280a0284a028720e81a128220280a0280a0a8720281a0280a0282a3880a0680a2481a1c81a1680a1c80967 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x20ec7aa4bdaa6c2b1cc504f83a0e002f2b8b0cba2b6b831418ef481aee81a0281a0e8384fbd31eaead6c331cb2045 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x20e83a1c8723884a1c8e0029820e8721c82a0e8189f80200872108e2028020e80210802008020280a0e83a028721c80a06808e58021c83a0e872029821c8720087a1c8e200802008721c80a60982028720680a1c84a0680a0681935bda0681a0680a0683845 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x20e8720e8e2028720e8721c80a0e83a0e80a1c81a1c80a0680a06818db81a0281a0a81a0e81a0681a0681a0681a0a0020283af283ae283ae8b82d683ad483ac845e1c87200872068726098260982608e2008e21e8e2068e23800a388e2248023881a384361c83a1c80a1c83a1c84200802008720283a0e98202872068721680a0680a0681903 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x2f083a0e83a020c60e83a1c80a60872008e20087202802609821c80a1c8020680a1c84a0081a0281a0643602b02b2b5aaeac2f0b404f80800bcab0aead6abab0c5859 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (appendSafe (chunkSafe Layer5.safe c4) (chunkSafe Layer5.safe c8))) (appendSafe (chunkSafe Layer5.safe c12) (appendSafe (chunkSafe Layer5.safe c16) (chunkSafe Layer5.safe c20))))
end Layer4
namespace Layer3
def R := chunk book page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x80a0e83a1c8721c80a1c81a209820e87206872068e2c08e2e8a2ad68e2ee8e2e28e2d48e32e4ae0681a0681a1c83a0e85a0683a1681a0681a1c81a0e85a0683a0682a3881a0e81a2483a068f20e81a0e8722cb022caea6cb5a4ec0a2ccba2cc41cb81a1c87238872388723881a3883a3e87238872068828aa2a1c8e28a8e20e83a388e2388e2388e2388e2388e2388e17181a0681a0681a2481a388720e8920684a0e8920684a0681a0681a168e20683a2481a1283a2481a1281a0685a6081a0e9a2069120e93a069920e8e20e8922ccba068820e8920688224b820e8920693a0e93a068829d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x802008022480200802008920083a068020080200802008ea0e802008920083a00802008ea388020283a44b0264aea4400264b6a44c1a44c09c181a0681a0681a2081a388720e85a068b24e0020e81a0681a0681a688e20683a4e81a1283a0681a069a26081a0e85a068f2069924e8e2208820e81a4e83a3883a1683a4486e068420681a0681a068720e83a0683a1681a1281a068920681a24872068220e8420683a2484a0681a1c81a0e81a1283a1681a0a8e20683a0683a2481a2083a0683a248721283a1683a16936008721c8e21c83a3881a388e238802008e2008ea1c87238b523880a1c8728aa2a068e23880a0e81a388921c8720e80a0e83a0e8e22483a1c891cb = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x80a0e83a1c0121c80a028720e892029820e81a068e2c08e2e4a2aa28e2e28e2d48e2f08e2c84ae0081a1c8721c8e0028e2068e21c8e2d4802008e20e8e22c8023880a1ca2a1c83a1ca2a0683a068e20e8e22c8e20e80a1c8720e872248e2388820e839df80a0280a0280a028720e81a0280a0280a0282a1c80a0680a0280a0a8e20281a028920680a0685a0281a02892aa892a49a2a2892c293afa892c872e0280a0282a0280a0a80a0e81a0682a0280a0282a0280a0e80a0680a0e80a0685a028e20281a028ea0680a16b0216aea16c6a68c0244c0a16c21cb = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x81a2481a0881a0881a0881a24822c081a248e2788724e83a24842c081a0881a0681a0685a3881a0e81a0e8920684a0681a169820683a069120e892069920e8e20e8b20683a2481a208924883a068e24e8e24e83a2483a2489008b3e0282a0280a0a80a0280a0e81a0682a0280a0282a0e80a0682a1601a0280a3c80a0e0120281a029820281a028ea0680a16b0216c3a16ba268b5ae2c0a16c59f381a0681a068720e83a0682a1601a0e81a0681a1c8920683a1681a0e81a3881a0e81a0e81a3c83a0683a068b2aa8b2e89b2a293ae28b2f08b2cc72e1c8720e872028721c83a1c0120280a0683a609820283a0681a02872128720680a38b0238ca28ab5a38c3a38c0a3800a38c598f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x20e84a0e83a0e8721c8720e85a1c8b20e85a1c83a0e83a6c8e21c02a0e84a128720e8b21ca2a1c83a1c9b20e82a0e9a22c8e20e8e24e8e220872388721c8b21c85a1c8b21b81a2481a0881a0881a0881a1e82206892389121c93a0e842068220684a0881a0681a0685a3881a0e81a0e8920684a0681a169820683a069120e85a068f20e8e20e8b20683a2481a0a87a0e81a38892388b20e8920e85a2486ac580a0280a028720e81a1280a0280a0280a0a8720281a0280a0282a3880a0680a2481a1c81a1680a0680a24b0224aea68b5a24c4a4ec0a24c59c180a0280a0280a1280a1c83a0280a0280a0a8720281a0280a0282a3880a0680a2481a1c81a1680a0687224b0224aea68b5a24c3a4ec0a24c61c1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x20081a0683a00842608020283a6083a0280a1cb021cba21c02a8ab6a1cbb21cb8a1cb491781a0881a0681a0681a0e83a0e81a0a83a1681a0a81a1681a0681a688720eb4a0e81a088220e85a128720683a1681a0e85a068120ea2a0e81a0e9a2068121c81a1c9121c8420e84a1290e0280a0280a0280a0284a0284a388720680a0280a0284a208e20281a0280a029920284a0282a6080a0298a2081a0281a028820693a028820685a0282a068e1f380a0a80a1280a0280a0280a0282a1c83a0680a0282a029921c8b20282a0684a1686a0284a029920280a128821c02a0281a0284a0280a8a80a0298a1281a6880a0680a0687225 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0x80a06052068700cb8ae0ba2e8b9aeeb82c822e0e80a0e0420203a0280012aaabab5b0eb8ae0b209f81a0681a068181081a060320281a0eb8a0eb820eba20ea8b1cb0a0eb820eb20f9e032609826098206982aeb028aad28ab5a8abba8aac28aaba8ab40d5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x1680a028720e80a02802aaa9018b9ac2b8ae0b209a81a0080238982f48e206982248e200bb81281a6083a6081a069821c83a609120e81a608926083a009821c83a6081a208720e85a1c982448721c9824477e1c05a028721c8721c8721c050108721c8721c87238bd238c7b20aea38ada38c3238c7238c512b8701480a028700e802eeaaae8ba2e6b8ae0b2095 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x8e21c8723881a1c83a388e23880a0280a3881a1c87238b521ca2a068728a8e2388e22483a068720e83a0e8e21c59e3883a1c8723880a388e2608ea1c8e2d480206982389820e83a1c8728a80a388e21e8720e8e2388e22481a0281a065c6028721283a0e8720287206882609821c81a38b7238ba28aab238bba38b8a38b5238b21178020e83a0e83a1c80a0e8721cb521c8721c802008021c80a1c8722c83a3883a1c8e2e080a0e82a1c83a8aa2a028720680a1c84a0680a06819c1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x8721c0720e83a0e8e20e8721c9b20e8721c8b202872128021c8720e873308723893a028720e872d4802008021c80a0e83ae080a1c81a1c85a0281a0281a067ce0284a1280a0a80a0a80a2080a1283a128b20685a0282a0284a0280a0280a0283a0685a0680a0280a0280a0e81a0680a0280a0e80a0680a0a81a0281a0281a027f6388721c8723880a388723887a00802008e2028721c83a1ca2a028e2068e22480a388020e87a1c83a068721680a388820680a06819a383a0e8721c83a0e8720283a1c8720e8723806a0e8723893a8a8721c8e21e8e200872388721c8e20ea2a028720680a1c84a0680a06819ad = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x8e21c8721c8e0208e2068e21c8e21e802008023880a1c8720e8728a81a3883a388b23883a028721c8e2388820e839718e20e83a1c8723880a3883a1c8e2d48e23880206982389820e8721ca2a028720e8e20e8e238892388e2028e22081a0281a0663e3883a1c8723880a388e2608f21c8e01e80a069820e83a1ca2a02872388e2248e2388921c83a3880a388823881a025c60e83a6c83a1c83a1c83a1c83a0e8722c80a0e82a0083a0e81a0e80a0e872008020083a0281a0e80a0680a0680a068197b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 4 0x21c83a1c80a1c83a1c84a0280a0683a6080a0e81a02872128720680a38aaa38ca28aa8a38b0a38bea3808238b216780a0e83a1c80a1c81a209820e8720681a38b0238ba28ab5a38bba38b8a38b5238b210d8e21c8723881a1c83a388e23881a0e9821c982248728a81a1c8728a8e2388e22c81a388e21c8720e81a388e2208e21c5ee1c8721c8e21c8e21c8e20e8e26008a389823ea2a8a8728aa2a388e23887a388e2388e01e8e238892388e2388e167 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 4 0x20283a128720e8720e80a0e81a0e0920e83a0e81a1203a06872ee872aa872e8b82d6872e2872d4872c85260e83a0e83a0283a0a81a0e0920683a0e81a120320681a1cb8a1cb821cba2e0b5a1cbba1cb521cb213f80a1c83a0e80a1c8e202982608720681a38b0238ba28ab5a38bba38b8a38b5238b390d80a0280a0284a0280a1281a1c81a0280a0281a029826081a028ea068920281a248e20680a0680a068e23eb7268b5a3ebba3eb8822b523eb39c1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c52 : R 52 4 0x20e80a0e84a0e8720e83a0e83a0e83a068382481a060420683a0e872f48732487328c8ad68730c87330872c8576068422481a0681a0681a248722c83a0e81a0684a2481a0681a068720e83a0683a2481a0a8420681a1c81a0e81a1683a1681a0a83a0683a0683a2481a2083a06872248722c83a1683a169360681a0681a0281a0a83a0683a0681a0283ae283ae083ae883aea872d883ad483ac8436028720e83a1c80a608721c80a208720280a068726080a60872068721680a0680a38aaa38ba28aa8a38bba38b8a3806a38b318f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c56 : R 56 4 0x80a0280a0280a0282a1c83a0680a0280a1c8820281a0280a028e20281a028ea0685a0281a0281a02892aa892a49a2a2892f893ae2892b86de0280a1c84a028720283a0284a0280a0283a1281a0e80a0e80a1c87238aaa38bfae0b5a38b6238b8a3807238b216783a1c83a02872128720e8720e83a0283a0680a1c82a1c81a028e2aa8e2a4b82a28e2c28e2e28e0268e2c854e068020087238bd23881a388921c8023887238bba0681a0e8e20e8e22c8701281a1c8720e83a068e2248e20e802388720e81a3883a24872388b21c872388b1f3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 4 0x20e83a1c80a60872028e20287238882029823880a608720281a1c85a0280a0680a38aaa38ba28aa8a38bba38b8a380b238b318f80a020aa028082880a028000e80206bba06aaa06aea06b5a06abab0ac206b40f980ac0ad2d6abaeeac2aeb405980a0280a0280828032b0abab4b5aaebbab0b4095 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c64 : R 64 4 0x2068920681a0681a0881a388724e83a0681a128220681a0681a168e20683a0683a2481a0a81a0685a6081a0e81a1283a1681a0a83a0683a2c81a0e8920682a0e81a0e892388b20e85a0e85a5780a0683a0283a0a83a0e83a1c8b02a8720e87206872c0872e4872e8b82a2872e2872f0872c84ae0281a0a81a0685a0681a0683a0681a0281a0681a0681a0683a160a206838240520283af283ae283b0e83ae8b82d683ae283b166661c83a0e83a1c80a0e8721c8021c8221c8e02c83a1c8e22ca2a1c872388021c80a1c84a8a83a1c80a1c8020680a1c84a0680a06819a3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c68 : R 68 4 0x83a0e83a0e83a0e81a0e83a1c84a0683a1683a1c8181681a0e8732a872a4872f6c8afc8730e873248731654e020aa0e83a0283aaaba2a2b830eb882eb208b81a0680200bd2028020681a0681aee81a0281a0281a0281a0681a1604a0683a0281a1281a0e85a0281a6483a028020683a0681a06829ad808288181081af4c92bab5b22c3b24c5881 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 4 0x80a0280a0a80a1280a0284a0280a0e81a0680a0282a0284a0280a1280a0283a0281a0280a1280a0a83a4480a1681a3e80a3a82a0c80a0284a0e9120281a028ea0680a0680a0680a3981a1081a1e81a0681a068720e83a0683a1681a1281a6881a2481a3a81a248724e83a0883a1081a0883a2484a0681a1c81a0e81a1683a1681a0a83a0683a0683a2481a2083a06872248722c83a1683a169fe068420687a0681a0681a1c83a0e81a0e8920684a069a206892068ea068921c93a0e8420e842068220681a1c81a0e81a1683a2481a6483a0683a0683a2481a2083a068722c8722c83a2483a249860280a0280a0284a028720e81a1280a0280a0280a0a8720281a0280a0282a3880a0680a2481a1c81a1680a0680a24b0224aea68b5a24c3a4ec0a24c59df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c76 : R 76 3 0x20e8420e83a0e8721c8720e85a1c83a1c8b20e84a0e83a388721c83a108720e8722c83a0a8721c8720e8720e85a1c8b20e82a3883a3883a1c892388821c8721c8922087216872168e60681a1e81a0681a068e21cbda0e81a0e85a0684a0681a2481a0685a248e2fe81a0e81a0e8921281a068581881a0e81a1283a1681a0a83a0683a2c81a0e8922c81a0a83a0683a248e22c83a1683a169d61c872388723887a1c8e21c8b24e8e21c8e22c9e21c8482e87238872f08e21c8e21c8e24e872128e21c9126087260872448e2449823c8e23887a3893a388e2248e20a8e2388e224882388923885a6b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c4)) (appendSafe (chunkSafe Layer4.safe c8) (appendSafe (chunkSafe Layer4.safe c12) (chunkSafe Layer4.safe c16)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c20) (chunkSafe Layer4.safe c24)) (appendSafe (chunkSafe Layer4.safe c28) (appendSafe (chunkSafe Layer4.safe c32) (chunkSafe Layer4.safe c36))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c40) (chunkSafe Layer4.safe c44)) (appendSafe (chunkSafe Layer4.safe c48) (appendSafe (chunkSafe Layer4.safe c52) (chunkSafe Layer4.safe c56)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c60) (chunkSafe Layer4.safe c64)) (appendSafe (chunkSafe Layer4.safe c68) (appendSafe (chunkSafe Layer4.safe c72) (chunkSafe Layer4.safe c76))))))
end Layer3
namespace Layer2
def R := chunk book page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x81a0681a0681a0681a2481a249823883a3e81a2083a3e81a2081a0681a248fa6081a0e8fa068820e8fa068820681a2481a2481a16a2a0683a8e81a2083a3e81a8c83a0683a3e9132e81a3c83a3e81a3c8fae083a4481a3e83a3e8b24a81a3c85a2883a3e8b23281a3c85a4283a3e81a3c83a3e81a3ceae0685a068920681a0681a0681a168e21c83a2481a1283a2481a1281a1681a248e24e81a1683a249125681a1285a1a83a248b23281a128923081a8e81a068923e8e00281a0e8920684a0e8920684a0681aa081a0ea3a0684a0e89206a320e8b20683a2481a2083a2481a2083a2481a2083a2481a20e861c8921c8721c8e2388e21c8b23893a1c8923893a1c8b23893a1c8b21c872949823800a1c892248e24e912568722c8e24e8722c892308e2388e21c8e294872168e2948722c8e24e872909821c982449823e9832e872448e24e982e08e24e8e24e8e24e8e24e8e24e8b2328e24e892308e24e8b2328e24e89230f260e83a0e83a0e8fa0e982388722c83a24910008724483a248724483a2483a0e83a0e8b26083a1c9120e8921c9120e8921c9120e8920e83a72a2a0e8722c83a688729083a728727883a8e9823e8fa1c9124ecba0e8fa1c9120e8fa44b821c9120e9e21c9e20e8fa1c9124495a0e8fa248c21c9122c8ca0e8fa3e94bd3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x81a1c8723881a388720e8e2388e20681a3883a3e8721c8e006a2a068721ca2a3883a388b2068e2008721c83a068720e85a3881a20982aa982e8a82a2982ee982e2980089832e9832290e0282a0284a0280a0280a0280a0a8720e81a0280a0a80a1280a128821a80a128722c80a0a81a128923080a0a80a6480a0284a2080a1c01a0281a128920280a02a2a0281a028220685a0281a0281a02892c0892e8892e8a3aa2892eeb8ae28932ec060e83a0e83a388721c83a168b0048722c83a1c8920e83a0e8e20e8722c83a1c8b20e8720e85a6083a1c83a1c83a448720e9a21c83a1c8e22087a1c83a248221c83a248921a93aaa93ae8a52a29e2e293af093b2e93b10ac624892448fa3e8924e8b24495a249123289230a3a8e8fa2493a2c9122491232892308fa249ca2c9b22c92a4e92a689f2448fa448fa4495a3e94a4493a308ba4e8ca309125695a2f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x81a0681a1281a0681a1c83a0e81a0a9101083a0681a0685a0681a1c81a0e85a0683a068720684a0e8b2069820683a1681a0e81a6483a0683a069caaaa42e89cb1aa42ac9cae29caf09cac895e0280a0280a0280a02842028720e81a0a80a249100e80a0280a0280a029921c80a069120282202912028720281a3e80a0480a029926080a0682a028ea1c842109caaaa3ae89c80ca3aa89cb069cae29cb22a260285a0280a0280a0a80a1280a0283a0681a0280a028820280a2083a0284a068920280a0a80a0a80a0283a0281a0284202882028820e8b2028820685a0282a3880a0680a0680a3eaaa3eba28ea8a3e02a3eb0a44b8a3eb22bb81a0681a0681a0685a388720e8920683a0681a068e20683a2481a0e81a128920681a6081a0e81a1283a069920e8b20683a068820883a068822486a0e81a0e81a44aaa44a9290a8a44c8a78b8a44cba44b1289 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x20684a0681a0681a068720e83a0682a160720e81a0681a168720684a0e85a2c06a0681a6881a1c05a0683a168920683a06a2a0683a0683a069920e81a0e81a2cb022cb922cba290a8ae2b8a2cbc22cb227f81a028723881a1c87238062388723805a0681a3883a388b20e8728aa2a068720e8720e80a0e8e238892388e20e8921c8e22c83a068721c982aa982e8a82a29830e982e29801498322982c895e0681a0681a0681a388720e85a0684a2404a0e81a0681a0681a168923881a0e81a0681a169820683a1681a0a83a069120e8e20e8b20683a0683a1681a12912aa912a4a42a2912c29e2e291322912c89d60282a0284a0280a0280a0280a0e81a0680a0282a0284a028820284a0e8b20284a068920282a029920280a2080a0e8b20281a0280a0283a0281a028220680a0680a0680a24b0224ba224ba28ea8a24bba2cb8a24b22a7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x21a86a288a2308c25a8ca3286a6a9a82a0a0268ca3286a489f28292a4295236032528ca528ca5a4d60284a0284a0282a0284a0284a208ca0284a1c93a0e85a0684a248c20282a0284a0284a0293a0284a0284a2080a128722483a2c81a2480a1280a0280a0282a1c80a0680a0280a0a8e20281a02892068720685a0281a0289024892e0892bab82d68930e93ae2892c8cf60681a0681a06892068e21c83a2481a0681a0681a168e20683a2481a1283a0681a069126081a0e892069120e81a448e2248920e8b20683a0683a2481a20912c0912baa42d69130e9e30291322913169d61284a6484a2008a1293a2c8902084a6484a208481c06212892128821204278912689100e8924e89004882249381eb0328aeb22b5b22c3b24c0800c59df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x83a0e83a0e870348720e0ca1c8b20e82a1c83a0e83a6ca2a8a0c21c83a1c83a1ca2a1c83a1c83a68a2a0e87216a2a20a2a0e8721c872168726c84a18b82aaa52e8a52a2c8ac2a52e2a52e0a52c89ae0080200802008020080200822008221c83a00802008020082210872008021080200822008121c802008026280208802049820080a0080a4480210882aa882a48802aa32a8882bc883229cae29860081200822008020080200802008020483a06802088222680204802048026283a1680204802088020098a00802088420e0ba008020083a0080200a2a0080a6480212b0212ba212ba2120a28caa212bb2e2b8a9381a0881a0681a0681a0e83a0e81a0a83a1681a0a81a1681a0681a688720e0ba06822088720683a1681a0e85a068120ea2a0e81a0e9a2068121c81a1c9121c8422caaa2cba22c09a90aa322af22cb8a2c0b289 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0x3e83a3883a4483a6083a388724480a0e84a388724483a028e21c872380ea1c80a38848380d2028e20280a3881a028e2128e2068e202842600f260aaae8aea60b9a60c3a60b8a60b8260b225381a2481a068920685a388920683a2481a068fa0681a0a81a0e8703a83a1681a0e81a0681a380da0e0ca0683a0683a3883a068820e8e23881a0e83a24912e2912e0ba2e8912e6c72c2912e0912c89ae0282a0282a0282a0a86a0282a0284a0284a0e9120685a0685a0282a0282a0280a0a82a0280a0284a0e85a0681a0280a0280a0283a0281a0280a0283a0681a028120680a0680a0680a16b8216b8216ba216b9a24b6244b8a16b22cf83a0e808380da1c80a0ea2a8a8724483a8a8724480a8a84a8a9827883a8a8e21ca2a8aa283080a0280a8aa2a0680a06a2a02842e0b02a0ba2a0ba2a0b9aa0bbaa0b8aa0b82a0b2239 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x80a0a84a1a80a1280a0280a0280a0282a1c83a0680a1c84a2c8c20282a0684a248c20282a029920280a1280a1c10a0281a0280a02a2a0281a0298a0685a0281a0281a02892aa892e8892e8a3aac892eeb8ae2892c8a9e0280a0280a0280a0280a0a8720e81a0280a0284a0280a1c80a0680a1c80a068920280a1280a6080a0680a6281a1680a0680a0680a24aaa24a9224b628eab224be298b8a24afa2f80a0e83a0e83a1c80a0e8721c10a1c8721c80a0281a1c8722c83a1c8722c80a1c84a3883a1c83a8a80a8a872068721680a0680a38aaa38ba238c8aa0ab238bba38b8a3810238b223983a0e9120e9820e8720e83a1c9120283a0a8720e83a0e80a0683a0283a0280a0281a0680a0683a028221cba21cb721cba21cb9a60b0a1cb8a1cb821cb21e9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x23883a0e8721c8e2028e20e87238172388e20281a6083a1ca2a028721c83a3883a388e2388920680a60aaa60ba2a0a8a6016a60bba60b8a6015260b21df8724e8721c872388e2388722c8e24e8722c8e21c8e24e8722c8721ca52608e0588722c8b2389e21c8e24e9e2568e2388e21c8e294872908e21c8b238a521ca42608726015a601526087260b826014a388e23893a4eb823893a3893a3893a3893b018b22e8b2441424e13a4e8b33093a2c93a5a8b04ca4290b504a122d493a2c8ca2e93a508b24e96a52a5040a522ca522c0b294b8290908149100891046b804494a4e93a4eb832c93a3293a3295e0280a0280a028820280a1280a128e21c81a0280a0280a0284a028820284a3880a0680a0280a1280a1280a129820281a028420680a2081a2480a0689202882068920282a0680a3eaaa3eba28ea8a3ec3a3ec8a78b8a3eb22bb = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x2388721c8723880a38872388820280a068721c83a8a80a1c81a028e2208e23880a0e882068e22480a0e8821c83a0680a60aaa60ba2a0a8a60b0a60c8a60b8a6012a60b221b83a0e8721c83a0e8720283a1c8720e872381a20ea2a1c8723888202872388728a80a0e872068721680a0680a38b0238ba238ba2a0a8a38bba38b8a3812238b21fd872128723887238870668e21c19238872388728a870428e21c84a3818a3e1821c8e21ca2a1ca2830a2a8a8702e8e0168e238892248e2388e2388e2388e2e0b02e8ba2e0b5b22bbae2b8858b5002b22758e21c8e2068721c8e05e8e21c8e22481a0683a1ca2a068720e872388e2248e20e81a1c87260aaa60ba2a0a8a60b0a60b8a6015a60c8a60b21c1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x8721c1d20e83a0e8e20e872381ca0283a128721c9b20e80a1c8720e8706e87202872128720e8706680a0281a0e0d20283a0680a1c84a1c81a028e0708e2aa8e2e8b82d68e30e8e2e28e04e8e2c89ae0685a0684a0685a068721681a0e85a0681a0a85a1a81a0681a0e8386e83a1685a0683a0681a061aa1c8386483a1681a0e83a0e0ca0683a0682a1c8721c81a0e83a2cb8a2cb822cba2e0a8b22b0a2ccc22cb229380a1284a3080a0a80a0a80a0a80a2080a1283a2c81a1681a1680a0a80a1284a0280a0280a0284a0e85a0681a0280a0280a0283a0681a0280a0283a0281a0282a0680a0680a0680a241b224b8224ba2e0a8a24b0a2cb8a24b22c583a1283a0e83a1c8721c8386a8720e8720e8e21c10a1c83a128722483a1c8721c83a1c9b20e8720e9a23883a388e23883a1c8721c872e0aaa94ba294bab22b6294b8a94b5294b2239 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 4 0x20280a0280a0280a028087c1e87881a0280a029928a80a069920280a02a2a0281a0298a0288202a283080a0680a6281a6880a0680a0680aaeb028ead28eb5a8eaba8ebbab0ac28eb424380a0280a0280a0280a0282a1c83a0680a0280a128720281a128907680a0280a1c8820281a0280a028e20281a028220685a0281a0281a02892c0892c2892b4a3aa2892f893ae2892c890e0280a0280a0280a0280a1c83a0680a0280a1c80a068820280a0280a2080a1c80a0680a1081a2080a0680a068920281a0281a028fac08fab4a3ad68fb228faae93ab08fad08960e83a6c83a1c83a1c83a0e8726c80a0e82a1c83a0283a0e81a0e80a0e8720280a0683a0281a0680a0680a1cb821cb821cba21cb8238b621cb8a1c1421cb21f3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 4 0x83a0284a0680a0a83a0284a0283a0284a0283a0284a0283a0684a0281a0e85a0683a068388283a0681a0e83a0e85a0683a1c8b2061e20e83a0e870640da0683a1cb8a1cb821cba21cba2e0a8a1cbba1cb8a1cb229d8720e83a0e8720283a1c80a1c82a1c8e07e83a8a8721c8e2028723817202a2a8a80a0e8720281a1c85a0281a028e2c08e2e88e2e8a82a28e2ee8e2e28e0808e2c881e0284a0284a0280a0280a0280a0a8720e81a0280a3c80a128707e80a1280a6480a0284a208706280a0680a0280a8a80a0680a6281a1680a0680a0680a24b0224ba224ba28ea8a24bbae2b8a24b326b84a12882128821286a4e8b22484a6484a201da121a06084a2484a2084a788f23e8f2508901a882248822488256aaae8ba27ea8a56bbae2b8a56b31d5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c52 : R 52 4 0x81a0284a0680a1281a0284a0281a0282a0281a0284a0281a0684a0281a0685a0681a0e81a068720e81a0e85a0683a0681a0681a0e1aa0680a0eb8a0eb820eba20eba20ebaa1cb0a0eb8a0eb226180a1280a0a80a0a80a0a80a2080a128724e80a1281a1680a0a80a1280a0280a0284a028720e8b20680a0280a0280a0a8720281a0280a0282a3880a0680a0881a0281a1680a0680a2421a24b7a24a92e0a8a24b0a4eb8a24b22c580a0a82a1a80a0282a0a80a0280a0e2120281a0a80a0282a0a80a0280a0280a0e8188281a0280a0282a0e80a0682a1686a028087c80a0e19a0281a020e20281a028120680a16bba16aaa16ba216ba2e0b5ae2b8a16b22b183a0e83a0e81a0e8721c83a1c8722c80a0e84a1c8e24e8387a8721c8e21c80a1c80a0e8720680a1c84a0680a38b0238ba238ba2e0a8a38bba38b8a38b8238b21fd = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c56 : R 56 4 0x20280a0280a0280a0a80a028488c80a0281a6480a0280a028088880a0280a021f2028020280a028283480a0680202822068188a81aaa81aba81ad681ae081b0eb8ae281ac88960e83a0681a0e8387a83a0283a0281a1c8721c83a0e8722c80a0e82a1c81a0e85a0680a0680a1caaa1cba21ca8a1cb8322b0a1cb8a1cb821cb21cb81a029920281a0282a0281a0282a0680a1281a029920281a069920281a068188881a0681a061e20681a0283a0e81a0e0ca0683a0281a0a83ae283ae083ae883aa283ae0c8ac283ae283ac895e0e83a0681a388721c83a0e8722c80a0e82a1c83a0e83a1c83a0283a0281a0680a0680a1caaa1cba21cba21cbaa38b0a1cb8a1cb821cb21b7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 4 0x84a12892128821208a2c85a2484a6484a2084a2c84a2484a2084a4485a4485a2889224892208922c96ac0ba2e8b82a2c8ac696ae296ac86de1284a2484a2084a2c85a2484a6484a2084a2c84a2484a2084a4485a3e85a2889220892208922c95ac0ba2e89faa295ac296ae295aca6b60e84a2c2420e8388e83a3883a1c8b24e83a1c8b20e83a2c83a388b20e8722c8820e8722c8388883a1c838828706e83a1c83a1c83a248e03a83a3883a248721c8722c8721c8724ebd24ec9328aeb22b5a4ec3a4ec924ec5abb80a0a80a0a80a0a80a0a80a1280a1283a4480a1281a1680a0a80a0a80a0282a0280a0283a0681a0280a0280a0283a0281a0280a0283a0281a028120680a0680a0680a16b8216b8216ba216a8a24b0a44b8a16b229d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c64 : R 64 4 0x20284a0284a0282a0284a0280a0280a0e81a0680a029920284a028820284a0e8b20684a068920284a0282a0282a028820284a0e8b20685a0685a0282a0280a0e80a0680a0a81a0281a0281a02892aa892e889094a3aa2892c28b2e2892c8bb61284a2484a2084a2c85a2484a6484a2084a2c85a2484a2084a4485a3e85a2889220892208922c95aaa24ad49faa295ac296ae295ac86b60a82a0a82a1284a2c85a1682a0a82a2084a2c84a1682a1284a4485a1682a0c89220892208b2208caaa8cae89c2e0c8ac296ae28cac86b60280a0280a028820284a2080a1280a12880908e21c81a0280a0280a2080a1280a2080a128e20281a0280a2080a1280a1280a129820281a02912068923888206892028820689238892068920282a0680a3eb023eba28ea8a3ec9a3ec8a78b8a3eb230b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c68 : R 68 4 0x20280a1280a0a80a1280a0280a028720e23a0680a0280a1280a0282a128707480a0680a0282a0282a028820282a1286a1c1ca0284a0685a0282a0280a0a0fa0281a028220680a0685a0281a02892aa892a48909ab82a2892c2b8ae2892c8bb61c87238872388821c8e21c8b24e8e22c87212938908e21c2321c8e21c21238872381ca1c84a3887238872449821c98244872169821c912388e2208e2248e2208e24e8e2388e2388923884a78aaae8ba2e0a8a78c3a78b8a7826278b22e384a128821288212912248921299212882129b21289212882129123c8fa1289a24882248822488256aaae8ba27ea8a56bba82b8a56b31ad892248fa248fa2695a249e24ebd244892248c24022a248fa24bb870892448924495a24b823e8924a0f2689b2249224492a6825a448fa4496a3e8fa2889a448fa4495a7896a4495a448ca568da61 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 3 0x20280a0280a0280a1280a1280a128e21c81a0280a0280a0284a028820282a3880a0680a0280a1280a1280a0a9820281a02842068920281a2480a06892028820685a0282a0680a3eb023ea928ea8a3eb0a3ec8a78b8a3eb22bb83a1283a0e83a1c8721c83a168722c83a128720e83a0e8e21c8720e84a1c8b20e82a1c83a1c8721c83a1c9120e82a1c83a168e20e8e22483a208e20e8721c872168721293aaa93ae8a52a29e2c293ae29389c93ac8a9e0e83a0e84a0e8721c8720e8921c8b20e82a1c83a0e83a388721c83a1c9b20e82a1c83a1c8721c83a128724483a0a8720e8fa3883a1c85a0e8823883a1c8721c85a1c84a72aaa94ba272b9a78b0a72b8a72b8272b22a7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (chunkSafe Layer3.safe c4)) (appendSafe (chunkSafe Layer3.safe c8) (chunkSafe Layer3.safe c12))) (appendSafe (appendSafe (chunkSafe Layer3.safe c16) (chunkSafe Layer3.safe c20)) (appendSafe (chunkSafe Layer3.safe c24) (appendSafe (chunkSafe Layer3.safe c28) (chunkSafe Layer3.safe c32))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c36) (chunkSafe Layer3.safe c40)) (appendSafe (chunkSafe Layer3.safe c44) (appendSafe (chunkSafe Layer3.safe c48) (chunkSafe Layer3.safe c52)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c56) (chunkSafe Layer3.safe c60)) (appendSafe (chunkSafe Layer3.safe c64) (appendSafe (chunkSafe Layer3.safe c68) (chunkSafe Layer3.safe c72))))))
end Layer2
namespace Layer1
def R := chunk book page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x882208f2208f228882308f220912248fa20a32208f0128821a8f220912208fa20992428821a992209b2249a22091a3e8ca3c8a27894a528fa3c8fa3c9faaaba2e8a6aa29fae29fac2a0ae29fac89ae248923e8923e892329e24e91256892448ca248c28e8923e0422403a24912568924492a240323e892989a26c892489124a9a27c9100a8fa3e94a269123e912568fa52a0aaaba2e8a72a2a0aeeb8ae2a0b2ea0b22a7624892448fa3e8924e8b24495a249123289230a3a8e8fa2493a2c9122491232892328fa249ca2c9b22c92a6c92a2c92a448fa448fa4495a3e94a4e8c22ea0aaaba2e8a72a2a0ac2a22e2a0b16a08089d6328ca4a92a5695a8896a5a97a328da5a97a328da92a48060100296a5a97a328da5a97a328da749d29e9da76a1a329325a97a70a00009fa82cba4a9625a97a7eb8282c5a569725a97a7eb8257 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x9b0389b248912720da72910349ca5a910329ca44a4290a6030a5244a502ea421a9ca449ca989b24a922729b27ea626c9ca70a6252a626c9ca729ca4a9ca828c234b82aaba2e8a7ae6c8ac2a7ae2a7ae0a7ac8a4e1685a1686a168c2248f22c8f22c85a2c85a169aa168c28ca3272a322c85a2c85a6494a1686a2c95a1686a649926c92a489a21690a72892688922c8b276aaae8ba276b8a9aa8a9ab0a76b8a76b226b8320c8320c852228622692a288320c99a660b02a0a22891a0c92a0c9027a9fa4205246932aaba2e893026a02a8c8abcb8ae263e24892788923e94a249e24e91232890240882091224a3a248fa240781c8924406a24062448923e9c816a6272912709ca7ca42720527894a529100a8fa449e24495a3e8c2e0aaae8ba2e0a8b22c3ae2b8b22c8800b22a7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x84a1a84a3084a1288212882121a86819a2484a8c90a120f86496a1286a2418a561821286a8c17a128805c1684c12a1289212882120c28ca3a120aa2407a208922089220b82c0ba2e8ba2e8b82a2c8aeeb8ae2012c8a9e2c8c22c910589385693a2c1524e96a2c14a4e8b290a40501384c12a2c8ca3093a568b2940ea948b2940ba9090a948b028072441201a11a5203a4493a4e93a3293a30b82aaba2e8b82a2c8ac2b8ae21104200ac8a761286a128ca1284a2484a2084a2c85a2484a3e9aa128c2201021286a2495a1286a8c84a2084a2c8ca30892128821291216912128a224882248822c8825aaaa5ab8ae8ba296a8b22b0a5ab8a5ab226b84a1284a1a84a3088212882128a2729122484a1286a120fa8c84a200f2120ea12892129ca5a84a1a8925684a1a9924890a98992689927a9c816882248822488274aaae8ba274c8a9aab274bbae2b8a74b2289 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x85a322188485a328fa329a88285a3093a322007e85a308b2329587c85a1a85a4a85a248922c8b07a8b2328ca2c858721ba4e19a2c152168b216912449103485a4485a2893a2493a248b22c96ae296ae0ba2e8b82a2c8ac296ae296ac8b8e0a82a0a82a0a8a20a1e2121d8741ca1682a0a9aa6aa328c17a90a321682a12a3290a321682a6684a6ea3248a402ea324a85a4a82a6686a2aa3a8ca3a0aa3a12b82aaa4ae8a4aa2a4ae0c8ac2b8ae2a4ac8a260a86a0a86a0a82a0a82a12848701ba1682a2094a120fa9096a128c21692a0a86a0a9aa6a88212a405084a1682a1284a90a321682a66892208920aa3a12b82aaa4ae8a4ae8a4aeac8ac2b8ae2a4ac89d6208823c8823c8823c8c2201b27893a3e8828c882201705a13a208fa208f2200f23c9ba2090a989ca8e8802c8fa3c8f8108f23e06a3c95a3e92a3c8a23e8f2e0aaae8a92e0a8b22b0b22c8ae2b8806b227f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x82a6a82a1a8809484a308b09284a3285a3282a1a82a1a86a0a82a1284a2c85a1682a0a82a2084a2c84a1682a128483885a1682a0c892208920a892128cae88cadc8cae8b82a2c8ac2b8ae28cac89ae0a9aa0a86a12922128c244242128c21692a0a86a0a82a0a8a22884a129122485a0a82a0a882121621285a0a84a129123c85a0a88a248822482a3e84a4ab824ab82e8ba24ab8256b62e2b8a4ab226b8488e84a308f24284a309388c84a30892309588a84a1a84a1288212882308c24e8b07a892121da12882121a85684a2484a2084a280da3c8fa1289a24882248ca20892209588895aaaba2bab82d695b0eb8ae295ac8a9e2c8b2449124e93a2c8ca3293a2c1d0709e06893a2c93a5a8b21a93a2c9ca729ca2c93a5a9b2429ca2c92a789124e8ca7894a789124e93a4e8ca4e8c288aaae8ba2e0a8b22b0a88b8a88b8288b226b = true := by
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
theorem c0 : R 0 1 0x9302696024970220801e97a360701a060160501297a36a10100380ca1a4c028080180496002972e0aaae8ba2e0a8b22b0ae2b8800b21ad = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 10 2) :=
  Layer0.safe 0 _ (by decide +kernel)
end Budget1
end CompactFront
theorem lower : ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14723674968864011135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 13 ≤ s := MorningSuffix.exactLower CompactFront.Budget0.final CompactFront.Budget1.final
end PEqualNP.Outside.V_meta_127472__k13
namespace PEqualNP.Outside.V_meta_127472__k13
namespace Upper

def fn (x : Fin 6 → Bool) : Bool :=
  (14723674968864011135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [13, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [17, 16]⟩], 18⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper13 : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end Upper
end PEqualNP.Outside.V_meta_127472__k13
theorem PEqualNP.Outside.V_meta_127472__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14723674968864011135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14723674968864011135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127472__k13.Upper.upper13, PEqualNP.Outside.V_meta_127472__k13.lower⟩

