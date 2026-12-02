import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_129862__k13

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
def target : Nat := 10326252514968836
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
  · have bound := checked_chain_bound (r := 2) (xs := [3, 35, 51]) run (by decide)
    have drops : successiveDrops target 2 [3, 35, 51] = 2 := by decide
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
end PEqualNP.Outside.V_meta_129862__k13
namespace PEqualNP.Outside.V_meta_129862__k13
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Budget0
def book : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x15,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x3b,0x3f,0x43,0x47,0x4b,0x4f,0x51,0x53,0x57,0x5b,0x63,0x67,0x6b,0x6f,0x73,0x7b,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xab,0xaf,0xb3,0xbb,0xc3,0xd3,0xe3,0x103,0x107,0x109,0x10b,0x10f,0x113,0x117,0x11b,0x11f,0x123,0x127,0x12b,0x133,0x137,0x13b,0x143,0x147,0x14b,0x14f,0x153,0x15b,0x163,0x167,0x16b,0x173,0x17b,0x203,0x207,0x20b,0x213,0x21b,0x223,0x22b,0x233,0x243,0x24b,0x253,0x263,0x283,0x28b,0x293,0x2a3,0x2c3,0x403,0x12000a,0x308022,0x38e48a,0x38e68a,0x408022,0x42000a,0x59648a,0x5964a2,0x608022,0x6a384a,0x79e68a,0x79eca2,0x92000a,0x9238ca,0x9a6ca2,0xb2baca,0xc2000a,0xca3862,0xd9e68a,0xdb6ca2,0x134b8a2,0x14638a2,0x196388a,0x19638a2,0x218c30a,0x218c40a,0x218c60a,0x219430a,0x219440a,0x2194422,0x21a4922,0x248c30a,0x24a3862,0x268b862,0x268c30a,0x26a2496,0x26a384a,0x26a38ca,0x26abaca,0x2c8c30a,0x2c8d34a,0x2ca0922,0x2ca1962,0x2ca384a,0x2ca3862,0x2ca38ca,0x2cabaca,0x2eabaca,0x338c122,0x338c30a,0x338c322,0x338c60a,0x338c622,0x338c922,0x338e196,0x338e48a,0x338e68a,0x339430a,0x3394522,0x33d534a,0x33d544a,0x33d5462,0x34cb8a2,0x36cb38e,0x36cb822,0x36cb8a2,0x379648a,0x379c60a,0x379c622,0x379cc22,0x379e68a,0x379eca2,0x37d5162,0x37d534a,0x37d544a,0x37d5462,0x37d5962,0x37d74ca,0x38cb38e,0x39a490a,0x39a4922,0x39a4c22,0x39a6ca2,0x3acb38e,0x3db6ca2]⟩
def extraWords : Array Nat := #[0x55ffff5555ffff,0x55ffffffffffff,0x505050505050505,0x507050705070507,0x537053705370537,0x5555555555555555,0x55555555ffffffff,0x5557555755575557,0x5577557755775577,0xa0a0a0a000000000,0xa0a0a0a0a0a0a0a0,0xa8a8a8a8a8a8a8a8,0xaa88aa88aa88aa88,0xaaa8aaa8aaa8aaa8,0xaaaaaaaa00000000,0xeeeeeeeeeeeeeeee,0xf0c0f0c0f0c0f0c0,0xf0f0f0f000000000,0xfac8fac8fac8fac8,0xfaf8faf8faf8faf8,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff00ff0000000000,0xff88ff88aa88aa88,0xffa0ffa000000000,0xffa0ffa0a0a0a0a0,0xffa0ffa0ffa0ffa0,0xffaa000000000000,0xffaa0000aaaa0000,0xffaa0000ffaa0000,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffcc000000000000,0xffcc0000ffcc0000,0xffccffcc00000000,0xffccffccffccffcc,0xfff0fff000000000,0xfff0fff0f0f0f0f0,0xfff0fff0ff00ff00,0xfff0fff0fff0fff0,0xfff8fff8fff8fff8,0xfffcfffc00000000,0xfffcfffcfffcfffc,0xffff000000000000]
def page0 := pageBank extraWords 12 1 8 #[0xfe]
def page1 := pageBank extraWords 11 13 14 #[0x2ebe5ff92fe3ffaafe9bfa6f68bf96fe2ff95fe43f86fd]
def page2 := pageBank extraWords 10 64 21 #[0xa8af74c57fa62becb15ee001fedc42fae0d7ab86fd4837e9e1be6a0dfb306fd9837ac41be560dfaa86f9,0xb8b5f2e5bf961ffc02dfe98b7b0033fae177cb8bfe0057f4c2ffa617ec01bfeb8adf2e57f9525dca8ffa,0xb935b4c97da62fad312f6987fb4c92da623ed6a6f6986fb549b5ae457c01ffe00fbf445f7803d7d322d6,0x147f0083f8053fd70f3e5c7bf0087f800ffb72abe013ff545f7aa1ffd726be98bef4c3ff80497d526de]
def page3 := pageBank extraWords 9 162 28 #[0x88b86d900f06b999106d1b8b06bd5cb06fd58786f901686fd98b06f500606f9b8a86b95ca86f954906e9a8a86e998a86f998a86f158a86e9,0x98786f901206bda9306ddb9306b599286f598b86d598906f598786f199206b598886f5b5306f598686f1a9306d5b9106b900f86f900f8679,0x1503ed01303fd01303f500b03ed01406fd01006f901486fdb8786395c7867901086f9b9506bd01386fda8b86dda8786f9b9306bd98b86dd,0x98b95d698a92e698a8ff299215b601313f6b5315e6a9315c6b8b15ae5cb15ee58a8fea01695ee98b15e601703bd00b83fd00903ed00783f9,0x1415ee01495eeb8a8f3a5ca8f7a00a87f9b9515ae01395eea8b95cea8a8feab9315be98b95de98a8ffa01215bea9315ceb9315b699295f6,0x100bfa0001afeb930bbe98b8bde0120bbeb930bb69928bf698b8bd60130af69920bb69888be69868bf20171bbe00019fe00d97de0131bd6,0xf9c3e0001cbeb9322960131fd60131f560131e96b8b0f3e5cb0f7e00b07fd0172dbe01697de0168ffeb9316b698b0ff601216b60130cf6,0x130ef60130ef2b930db698b8dd69878df20168df601314f601314e601309f5b952696013a6d6a9325d6a930fd6a932496a930dd60171f3e,0x9928f7698b8f5601321d601307f501323b699217969920fb6b9311b698b91d69888ff6b96a6b60162676016a5f6b5317d6b530ff6016a4b6,0x17073d00b877db950f3e0138f7ea8b8f5e01507fdb930f3e98b8f5e01307fdb95269ea930fde015249e01426d601320d6014a6d6b930f36,0x1dbe0140f7e]
def page4 := pageBank extraWords 8 225 35 #[0xb93150d733172a1b640485435cd498a86c9b93150d633252a1bc662e54368cc54906e1992150d62026261bc6d4c54370d498a86c1b8b150d52b962a1ba405a54374cc58a86e1,0x131f0ca20263c1a46e2c3c31cae58786790172d0d7a02d2e1b7405a3c37cdc98b06b598b0f0de20242c1ad404c3037880a0a86e9014950dd372a2a1aa404e54374d45ca86c9,0xb930d0d633171a1b4405a343788098a06f1013140dc372a4c1a5404e9836ad499286d5a930f0da3526481a56a4c3436880b8f863900f9c0c72000381ae6e4c883488098f86d1,0x9928f0ce33171e194404c843688099186b5992170d2b3241e1ac6e4c4435acc5c886d59888f0de372d4c1ad40589833a80b5286f5b53170dab6a61e1bc405a9035a8098706f1,0x2d07da0262c0f940007435c80a078679b950f0c720271e19e6a2e3c32cdc987863998b8f0cb372a4c1a76a4c3c36c80a92069d014260daa026401b440529836adc9878631,0x1726077a0262e0f7404c3c1fc8001203bd01526079a02e4c0ed404c941fa8098b83d50131207ca0261e0fc404c901da80b5303e501526078a02e2c0eb402e581f68058783e9,0x5cb151ed40162a1fa405cb4ad700b4b95ce016951fd57262c569a62c547f10090b15a60002807da000520fb405c3c19c805c783790172a075a0004e0fb40545c1e680a8783e9,0x992172b2d3242a3ec805c989db0098b93d6013131fe40004c17d6e5a98ad300b131566016a52bcd6a62e571ad4c547f100b5215a6013151dc5526485618054989e35c58a8f2a,0x1726372c0004c675805c5439c805ca8779b95151e555172a3d28054543f4dc98a8f3a98b951eb40262a1fe405490ac75c98a8f32992951ee53172a3d4804c543f88099195b6,0x26392c02e2c1cf402e583be80b968f3e016971ebc0005a1ff6e4c5879b0098b07f50132017a40004c6b5804c8c5db4c90b8b96b9311174d317222f1ae4c345d94c5c68bd2,0x2d13eb72a4c3c5804e987ab549928f56015260faa0274c9258054991cb549920f96b95261b2c0274c375aa4c3c6e900a9314c60152613aa0003e08f40000015e8098f9c16,0x14261bac0004c635ae4c3c6994c5c78d520130d0fe202e5a36d805a5c6eb00b478df20002609ea02b4c531804c507710098a04e50002609ca02e4c26d404c5c4ea8098789f1,0x992171e2c026481ed404c808eb5c9888f3698b911eac026221fd405a9906b5cb530f36016a51eed6a62e3d5805a983fa80016a3b6016a42f2c02d483ed80009847a8098708f1,0x280efa02e541cf40009c3be80a8b875d017260e7a0262e1d76e549878f00a9307dd000263b2c0284c3d5805c9839a809928775013170eaa0284c925804c9104b009918f36,0x1bd]
def page5 := pageBank extraWords 7 160 42 #[0xb93161e18c405490a8689013232a1ac66485ca869101726261ac404c5c986d1b96a62a1a8405898a8661016a52a1b86d4c5ca86c1016a42a1a86a4c90a86810172d2a1aa405a5ca86c9b93162a1a8404858a86a1,0x172d1a1ac405a5c686d1015a6281b06e549878611013a61e1946a4c9478651013a6481a540549918695a93241e1a46e549868691013a61a1b4405498a06c10131f38184400098e06910172d1e18e405a5c78659,0x1426481a5404c9100691013231e18c66485c7861101320221b46e4c447863198b911e194405a99006d1b96a61e18c405a9478671b53171e1944000b5186b5016a42e1a5405a90786b1014261a1b4400098c06d1,0x16a62e0f1405a98783e10002d480e9400098703e101526480e1405c587832900b961e0da4000b9683ad0002d2e0f34000b4783e9017262c0e9404c58783e1000242c0e96e549878619000263a1a440509878651,0xb93162a3c8804c58a87e10172a1e0ca40545c78349017261e0ce404c5c783590002a480e3405c9878331013251e0dc404c5c7835100026460ed404c90b8395013241e0ec405cb5303a50002c4c0d94000b5283e5,0x262e175400098785f1b96a62a3c8805a94a8f62b53172a3d0805a98a87e10002d46569805a90b9586016a42a3e8800098a88e10002a4c171405c58a872900b962a1da405cb4a8f2a016972a3d28000b4a87e9,0x1320222f0800098c0bd20172a2a1ca40545ca8749017262a1ce404c5ca8759017262a1cc404c94a8771013172a1d4404c8ca8f32992172a3c4804c90a87b101726263cc804c5c98f5200026261fc4000b9305b5,0x13a6483c580549918f1601526481e56e549878d12013a61e354805498687d10002a4c131405ca930995000274c275405498789d1000263e085400001302950002e5a1cf4000b4b875d017262c1cd404c9100b92,0x17261a1cc404c5c68751000005a6358000b4687f100026282384000ad304c5000261c1384000a1309d5017261e24c404c5c789510002e5a26d4000b4b89d50002d1e27c405ca930715000274c1d540549928755,0x172a4c1c740000130195000284c1d540509920f1600026461cd404c90b871501726221cd404c5c887550172d4c1cd4000b528775016a62e1d54000b5220960002d463cd805a90b8f160002d481ed40509878d52]
def page6 := pageBank extraWords 6 46 42 #[0xb53171e0d04000b5183a5016a42e0e1405a90783a10172d1e0ca405a5c78349b93161e0c8684c9078611016a4401a4405a8c78631b52171e1844000b4c06d19d3241e1846a4c8c78611016a32a1a86d485ca8681,0x1317261d4405c9878531013171e1546e5a98a8721016a52a1d86d4c5ca8741016a32a3c8ad485ca8f02016a42a1e8405cb4a8729016972a1d26e4c58a8721013231e0cc66485c78311b96a61e0c8405a9478361,0x1426481c54000b518735016a42e1c540509868751014261e254404e992071501526461c56e549868711013a61a1d46e549878911013a61e254404c8ca8731992172a1c4405c9898731]
def page7 := pageBank extraWords 5 4 42 #[0x16a32a1c86d485ca8701016a31e0c86d485c78301]
namespace Layer7
def R := chunk book page7 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x0 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer7
namespace Layer6
def R := chunk book page6 page7 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x10001200000000 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x1004018103a002000260080013 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x2080240042404800 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x1090130020020000b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0xa2202e220268480b801 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x3008064040480084809 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0xc0148080cb92cecd00201831b930ab700001031 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x10940409c2404c2404e8080c = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0xd110192220321280813 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x44404c1004c1004800 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x8014100480088809 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 2 0x111013802 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer7.safe c0) (appendSafe (chunkSafe Layer7.safe c4) (chunkSafe Layer7.safe c8))) (appendSafe (chunkSafe Layer7.safe c12) (appendSafe (chunkSafe Layer7.safe c16) (chunkSafe Layer7.safe c20)))) (appendSafe (appendSafe (chunkSafe Layer7.safe c24) (appendSafe (chunkSafe Layer7.safe c28) (chunkSafe Layer7.safe c32))) (appendSafe (chunkSafe Layer7.safe c36) (appendSafe (chunkSafe Layer7.safe c40) (chunkSafe Layer7.safe c44)))))
end Layer6
namespace Layer5
def R := chunk book page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x40501026002128001384a12822088fa0084a1284859 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x801848008081d88802002f28fa3e8fa3e8fa3e8fa3e1de2288a228fa008fa2288a2288863 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x20084a020760284a020761200a02076128fa1284a1288a0884a1284863 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x2228201388a228023e8fa2288a2288859800028022209e000020288827 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x2008020081a008020082206802008020880a168020080a028523e8f8db80200802008220285a0081a0080200822008020080a0281a22888d1822088201d82009 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x60120080020802088220809e0082208822080c6088220880a3e80a00822088220e84a088208b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0x10400d00411094010440d09411094010940109425094010017b20884a0008340101411114441a4802008222288834 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x200800138000804e088220886a0880a0889a3e80a088220e84a088209f8200482200802088221284a1284a1284a0080095 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x2a0003a02003160d700a8020008608822088202780a0080a0280a0080a060220882202c0881 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x2080322282027c8200d8200a88a0880031c8020080802c5835 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x8020080a0809e128220a8082784a088020a8083184a008080e8021280808c0859 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 4 0x420080a0888a220da0280a0080a0680a028080e80a0080a068020280a02c08b3c8220880a000120884b3a8020019ea0882202042008220684a02cea008007b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 4 0x21284a088223e8220284a121663e848138020080206802008020880a16802068020080208802008020280a0688a223be08042088220884a0884a1284a1284a008008b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c52 : R 52 4 0x28025a080520808a50901d284a2284822 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c56 : R 56 4 0x445114451f47d0144511445110c71102c094250444511445110b348880e820168201d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 4 0x8481e06a1209e28482007818848378881c068188fa3e8fa3e8fa3e8fa3e1de1284a128fa128fa1284a0080063 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c64 : R 64 4 0x98240622208e120881c8482784a3e84a1284a2284a1284a1218e00700f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c68 : R 68 4 0x260822288a1288837922207a2284a1286a2288a0288a2288a22888919a00072228082d920006a228082d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 4 0x11102d04444090634822128882288a228fa2280a2288a22888599a228002288a1284a1a88a2288a2288a2288891 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c76 : R 76 4 0x84ad2c5b54c58120a045a21288a1208e088001684a0884a2286a1282208820778201484a0882031 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c80 : R 80 4 0xaa2203e0280ad2c5b5405b160b04fcbaeeb7814c582a0eec8082a80823 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 4 0xc830c8ae4c2b340602e12e1284a128fa128fa0884a028086384a1284a228fa0280200822028006d8882c0a20280a2288a2288859 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c88 : R 88 4 0x3080a12c2b16c5adc078341578848360d02e80837cab8b9b0ecd01c00841c2b8b9b0acd81a00041 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c92 : R 92 4 0xea1280819f03a84819ca0284acec5b16cd0220e055cb2abab24cd0200d841 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 4 0x4250159d8b6a81e6402009f094058562d6e0759007c27c00fa1280824f21280819 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c100 : R 100 4 0x851107c1a405094250943511445114443f65115c9676a813640220978445726156e0499008425c41082e88824 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c104 : R 104 4 0x2228882c888280c6a84a220662445000801c425094250d44511445110fd103688a128882e = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 4 0x2c8c12e4ccb16c083bb2304c0b32c5b020ee02802020b20280a1288a1a80a02820778082a84a0282031 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c112 : R 112 4 0x822088202c09e000a81388a088882809ec8b9304ccb16c083b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c116 : R 116 4 0x8d004050104920460420280a0280a1283a028220e80a0280a128ca088220e85a3e8fa0880a12832023e60280a0280a128ca088220e85a0280a1280a0883a0288a228220284a0c808ef = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 4 0x208bf2dcc5b16128461166095044110405d04411044011f4010440101405044110410322028081a = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c124 : R 124 4 0x401115b9725f98b00c2809f116a97259d8b0082708b404e822228882e822ced5316c584c12045 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c128 : R 128 4 0x10240809c10274110040104411094242642509435094050113f040a10041109411044250042425405094250d425004050117b3a08822228202e = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 4 0x8220880204802088084882212802028008182208812008220214a008220684a0280202800958120004e0480013 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c136 : R 136 4 0x1094250947d0947d044250140431c11044110d411004111247d0041100411014250441054c25094251f4251f42509401000c74a028081a = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c140 : R 140 4 0x82208802048204c8221288a0885a021de08822048205480a0884a0088a0885a0220600b030ac5b30c580811604812008f827 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 4 0x657259daa62c060b020c00185c9855b98b0142b09f60568082e8f82e822c6b7316c585414845 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c148 : R 148 4 0x4102c445044081c07762000d81a8205688a08810340ee00802c0b930acdb160384f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c152 : R 152 4 0xb104411004042741109089014043556822088085a80a0884a0010a028087484a088881d84a088881d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 4 0x8fa1288a2209e0280a0280a128ca088220e80a0280a1280a0883a0288a228220284a0c808ef8205a822088220884a121521284a1a84a028089588adcb92c6c581016845 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c0) (chunkSafe Layer6.safe c4)) (appendSafe (chunkSafe Layer6.safe c8) (appendSafe (chunkSafe Layer6.safe c12) (chunkSafe Layer6.safe c16)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c20) (chunkSafe Layer6.safe c24)) (appendSafe (chunkSafe Layer6.safe c28) (appendSafe (chunkSafe Layer6.safe c32) (chunkSafe Layer6.safe c36))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c40) (chunkSafe Layer6.safe c44)) (appendSafe (chunkSafe Layer6.safe c48) (appendSafe (chunkSafe Layer6.safe c52) (chunkSafe Layer6.safe c56)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c60) (chunkSafe Layer6.safe c64)) (appendSafe (chunkSafe Layer6.safe c68) (appendSafe (chunkSafe Layer6.safe c72) (chunkSafe Layer6.safe c76)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c80) (chunkSafe Layer6.safe c84)) (appendSafe (chunkSafe Layer6.safe c88) (appendSafe (chunkSafe Layer6.safe c92) (chunkSafe Layer6.safe c96)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c100) (chunkSafe Layer6.safe c104)) (appendSafe (chunkSafe Layer6.safe c108) (appendSafe (chunkSafe Layer6.safe c112) (chunkSafe Layer6.safe c116))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c120) (chunkSafe Layer6.safe c124)) (appendSafe (chunkSafe Layer6.safe c128) (appendSafe (chunkSafe Layer6.safe c132) (chunkSafe Layer6.safe c136)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c140) (chunkSafe Layer6.safe c144)) (appendSafe (chunkSafe Layer6.safe c148) (appendSafe (chunkSafe Layer6.safe c152) (chunkSafe Layer6.safe c156)))))))
end Layer5
namespace Layer4
def R := chunk book page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x4051f445114451100c0140101419114051140111445111670100911425094001de80a228c804972f89725c9725c80a0e972029725c9725c970c0a1288a22be2129700088a229725c88a1288a5c84a228022281a5c88a5c970f1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x681880200972f8972009725c02a5c802009725c80200972069725c0225c9725c9725c44ac0a401004b97c4b92e401004b92e425004012e40d2e4b97d4b9004b91142d014012e4b88e4a12888100380cbe25c9725c02a5c9722285a5c84a5c9725c9725c9725c3aa0886a088221a82222822128221286a08822088880882212822128225c972128320884a4682222bea0884a2284a1a8697b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x2228023e81a0088a228881a88a0080016800128020084a0684a1286a2288a2288a22436008881a8000e88a0080212802221b6228023e81a0088a228881888a00800148000c8020284a0e84a1286a2288a2288a224362288a2280222972229725c84a1284a1a88a2288a22888b3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x8022288a0001a0088a008000218e008000482212802008884f88a008022288a008021284a12802009723e0725c8020088a2288a2200222888f988a1288a128222288a3e072128225c802129725c88a2288a1284a2288a12848f9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x20280a0280a0280a5c80a0280a1288a1a80a028209f80a0280a0280a028020080a0601a0280a0080a1288a1a80a02820d180a0280a0288a0280a0280a1280a0284a1286a02820a980a0280a0280a000120280a1288a1a80a0282095 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x7a228fa2282200802228020017a2288a0088a0084a0084a0284a5c8fa008020280222802228022288a220022288b168891788a2288a008025c88a008022280200972128020088a4080a2288a0088a0688a228020045e0280a0080a0280a0080a0080a0684a0280a0084a1286a02820c7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0x1040450041104401044000362d004003bc1004010400994401000971410104110440104401000abe80222822228020080a228020880002c5886 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x81a1081a0609a068320c83a0e81a068520c86a1081a1485a2c85a328c8e581a068182481a4081a2c85a068a206902408b2068324083a1695a5636e088223e802008202207a12822128221284a3e8fa3e8fa3e8020034608fa0082023 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x20080200802008020880a0e80200802008020080a0281a0080200802068302682200802008220280a005260080200802008020880a0e80200802008020080a0281a0080200802068302480a00802008220280a00526008020081a0684200802008220285a0081a008020681824802008020280a0680206802008020881a008020081a0881a0e88a226660081a068420081a0081a0081a008520083a0886a0285a0081a008020681824802008020280a0081a00802008220680200802068220e80a22889cb = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x2128483884a120d83484a22802080ba008020884a008220684a128020084a12802128321284a008013fc8300ba00c5a008225c8225c8020881a5c84a468023e9725c8025c80200972029725c9723e0225c8fb1697159b02a80200c5a089720080208972008025c9025c84a4688a5c8220080212970289722286a00801318020c8020680200802008020080a0281a0080200802008020880a06802008020081a0c84208802008020880a0280171 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x80a1680a0280a0285a0288a028221680a0290a0280a1680a0880a0880a5c9720880a088483a8221a80a2285a1259e1284a220e20084a0084a0c8203082200802028020884a008220684a1286a008482c802128021284a1286a1284a1a8497b84a128fa1284a220da0084a0084a0c820328020080a008221284a088220e84a1286a088482a802128021284a1286a1284a1a849998f83480030822008220084a00802028022288895 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 4 0x822008020882208822008003e822000b2008020881a128020088a0885b168020040e08802008220882208802000f20880042802028204084a028022282216c5a0080103fa220f2009825c97200972088325c8025c9025c802009725c97200800e188a228020088a0288a5c88a008020880a5c8022297200802129020884a120a22288a228022288a1688949 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 4 0x11109500410234450041100079000a1010198b12b3a221304a8204488a0082200802001d23e1204611200c5a00972009720097200972029725c802009724080a5c90a009725c9700a9725cc5a5c5262288a22802228025c88a008020280222822009720084a00802229020288a168022288a2285a2288a1688a0080167 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c52 : R 52 4 0xa82941109411004b9154010040435444274010409111401044001f401004040962c4ac452e44500401014011144500445004451f4011f4010940100445124051142d0044511444084451162d112a732001220082200802008080ec986a = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c56 : R 56 4 0x822088221216200822008220611a0880208802088020280a0217a0080a081720284a0e80b3206316ce949822088205a822081620884a001120080208822008082e802008220684a5c8033a8020045ea40109411004059967500445014043a52802128205680b32cea0088a0280874 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 4 0x2088220816a08132008220884a2c822088b2228020881a12800348020881a1288b3a8020048608162088222c8221282212822128205212a12822128b20884a2218212822068b21084a32822268fa3e8fa3ecea0881a066160081a00802068020081a06842008020082202802068020081a068a2008020080a0280206802008020881a008020081a0883a0088a226b6088221216a0082200822061220880208802088020280a020c2008020881a0284a0e8033206b16ce93f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c64 : R 64 4 0x84a1284a128886080212802128320817a088020080a00822128220883a1284a1a8221210a0084a0084a1284a1a84a1286a1263e0285a0280a0280a0689a1080a2280a0885a0285a021720280a068986280a0880a0880a0680840808561420883a0288a0283a0883a0e88b02889cb84a1284a12802128020897200802028020884a128020881a1284a1a802129720084a0084a1284a1a84a1286a1259e0816a088222c82212822128220684a088185413a12822128b20884a220e2128222c84a328223e8fa3e8fb3a822068197b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c68 : R 68 4 0x21284a12820208221284a1a88a128220084a0c88a0884a3ecfa1284a1284a0080103c90047d09401094450044511401004050011192228fa3e84a0080200802001823e8fa008fa009723e8025c8023e8023e80a3e8fa3e8fa3e0723e8fb168fa008020280117 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 4 0x20882208822008022208a128221282208822221903884a088221280a00800ef82200822088020881a1280a2288836802008221280a008020031e080820884a22802028221280a008007784a128ca0884a12822008023e08a228221284a1a8486484a2284a228481ecea1284a1284a0080135 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c76 : R 76 4 0xe104445190dd2e0d92e4b92e4b9094352e4112e4b92e4b92e189aa1288a221a2129706688a22972229721288a5c88a229722280a229725c3b200832008020080200802008220283a0080200802008020280a06802008020081a0c18a02802008020880a0280167822088220884a0282222888608221280a0080095 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c80 : R 80 4 0x20886a088221a822228221286a0884a08822088887682212822128225c9721291a0884a0e822228221286a2284a1a8697b8222288a3e1d222888701aa2284a028222280a2288a222ce081c86e88a128483b88a221d072822228fa221b06888a128222288a22888a9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 4 0x88a2288a228025c88a5c88a1284a1a88a2288a2288a2288a2231e228889023a228f88c88a228fa0021a221f22284a1286a2288a2288a2288a22889038a2225c21a028025c9707a972009725c972028025c97076972029720e8025c9725c9725c971298484a22208801f87c9725c9707a9725c88878972129725c9725c9725c970ed = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c88 : R 88 4 0x22284a2284a0888a228f89284a08972129725c80a2288a2284a1284a1288a223e62288a228f89080a0088a0622a2280a00212228021284a1a88a0288a0e8022288a2288a228892b8888e8008a2022288a1280a0088a021de2288a228f88c80a0088a062222280a001fa228021284a1a88a0288a0e80a2288a2288a228892b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c92 : R 92 4 0x96802221c208802228086a80a001ae52001ba0884a0288a028005796888948886c822221a04d88a2288a028021284a1280a009723e24a5c80a0088a2219a2288a2288a02802228890d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 4 0x208822088489a82208800708221280a0884a2286a1280a0882208346088220888a0884a2c8220884a0884a0884a1286a08820b38220884898822081ba0880a1288a1a84a088220827e088209a822088b2088209884a081b20884a0884a2286a1282208820db = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c100 : R 100 4 0x2088220884a2c80a088020884a0884a028221284a1a80a08820c782208822088225c822128221288a1a84a088220827e08822088223e8221282212822068220826a122589084a0884a088fa3e1d2128ca08822268b23e822128fa128b22c5c608822082623e2508c82212822088b23e822128087284a0282208820db = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c104 : R 104 4 0x2920228a0280b24c3316d506cc58a01d67a12802bac431ad531a1a8021867a1288a12c930cc5b54c58682706b84a12822088fa0082222ae222c325caf222b322219a22000bd = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 4 0x28a22c32b6c5b161cb162985788a222a0a680a2288a228fa222809c80a2280a2288a22888bd808a480a02aeb12c6b561c31a0186da2aeb2ebbb581bb1a0104d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c112 : R 112 4 0x84a1284a3e84a3e8221288aba88b0a9731a88b3488878888ac31e2288a228fa008fa2288a3eb225ccf23eb923ebf23e1da3e020c784a1284a22802128fa0082222b2222bf25ccf222c5a222aa22be8d1888a427a028222288a3eb4b16bc23ec5a3e1d23ec5a3e2a0bd = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c116 : R 116 4 0x2e0b2c932cbb324cd08003857848b62c20284abac2b1ac6b361f80c1deea122e0b62ba0284b24c2b16c5b341f0b4226222c8b02ba3e8fa3e8fa3e8fb22ae25cb9a5cc2a5ccd25c1ea5c028db = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 4 0x318c484a02d030ac5b542f3163086bc02fa5c2f2028025c972028025c9720088a029725c2aa5c80a5c83a009725c80a5c80a0280129848ba2ca0284abac3b1ac6b34210121de128fa1284a1288a0884a22c2a22aea3ec6a22cd22220a22040c7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c124 : R 124 4 0x800ca2c20288ac8b930ac5888c58181df30ca2ba22d02e4c2b5421b163206bc68021280ac8c3b16d50c0c58161af120284a02b230ac5b162fb160506b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c128 : R 128 4 0x330b888a1288b0ac5b40d508ec80d01d72a22310b680a1284a1286a2288a3ec2b16b923eb723e2323ec823e338e388a22348d088a3e33a0088a2288a228f8c8888c22d21284a1286a2288a2288a2240e00330b280222b22e4c3b5422b1606877 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 4 0x28a1288b0cc7ae225320c58d41875a2235222888a08889c1362288a008fa2288a228fac2972b68faf48f8928fabe8f81c2f73222800c62ea1284a1286a2288a3eb3b16b923ed523e2423ec823e348e3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c136 : R 136 4 0x202802022920880a1288a1a82208b4a08c8208c5a0826b16b9208368db808a284a08d2a08bba08c5a0826316b92083609580a0236a0280a2680a023620280a0880a022820280a0284a2286a0280a083be22888a48889eb4b16d5096c831635877 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c140 : R 140 4 0x20088a0080200802008020082202b2202c3a02b9202d5202c5a22cc8db802008020088a0080200802008020282202d0202c2a02b9202c5a02c5a22cc8f980a0280a0281a0280a3e80a0880a0280a02808da820d634a0880a3e80a0889a2c8fa3e2a20880a268223e54e0280a02808d88f8d433a0880a0280a0289a3e82202820a6808c7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 4 0x80200b230eb9354c5b32c5859de80200b230ab9316c5b32c586180200b230ec5b54c5b32c5859dc80200b230ac5b16c5b32c5861 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c148 : R 148 4 0x84a22848e088a00370de80a0888ac888b04c0ae488b3288b1688b0236e008022280200802008020080a0880ac880b0a80ae480b1680b1688b3239600802c8b930ed5316ccb161660038200b22e4c2b16c5b32c5863 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c152 : R 152 4 0xa2d331eb8b1ec58203904de6820e482208822002825c8006188a088889eb4b16d5316c581e3886de288a3e88a0888a0080a088009c97075 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 4 0x20080200802088b202802068020080208802008020280a0c88a2283ac883ae4838e8c5b168b0244d6088223e80200820e638a12822128221284a3e8f8a88fa3e8fa02808dbe48fa082982582208820a4b4b16d5316c58223986d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c160 : R 160 4 0xf03b8ec80a008225c80a008225c9720880a5c90a0088a5c8020084a029722280a5c90a1280a024ce0280a0280a0280a128ca088221689a0280a0280a0e858ea84a028220280a0284a0882202822028220284a148096780a0280a0280a0284a328220885a2680a0280a0283a163a20880a0880a0280a128220880a0880a0880a1283a0259e008020081a00802008220680200802088b2028020080a028323e8fa0eb920eb2a0e3ab16c82460993f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c164 : R 164 4 0xf880208b22fed5316c582c3c061f680a0882340bf316c5b160a8ee1afe0f682200b82fcd5316c58f43b06b82208822028fa02802088220284a0882212b2212bf212cf25cc5a123ca120a0f9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 4 0x2128490484a124090084a0084a1288a083ea02802088221284a1a802123d2028021284a1a84a1286a0080a025760080200800fe802008020080a008022280b4080b1680ae480afc80b160cb503e6003f20080200802008020088a02b2202d5202b9202bfa02c5830d40dbfe3f20088a00b8354b92fcc582e3e875 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c172 : R 172 4 0x42a224210680a5c97202972009725c972009725c8025c972029720680a023ba083f2088020082208822123e21284a1a84a22b3a22d5316b9222c5a220e22241103820fe8020884a088220082206848f680a1284a1a8021288afc88adcc5ae488b1688836889024aff20880222bf354c5ae0c58344006b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c176 : R 176 4 0x200852008020080214802008520088a008024080200852008020080a00802009725c802008520285a2288a2285167822088490e80a008220880a0042a0080208808f08020881a0284a0e8033280a0081a0280a024ae0882212432028020882202801088020082202442028220e80a1283a02cca028020680a028092b8220843a08822084320884a008220841a0080208808ec8020881a129720080a028010d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 4 0x22288a228022280a00972228020080a0088a5c88a0080212848f288a0288a0e8022288a2280a0080a2288953822088221a82202822268fa028220284a0882212aea12bf212c725cc6a12452120e90d84a1284a3e84a3e8221288aba88b0a9731a88b34889128891631e2288a228022288a029722280200822029725c9725c802128491488a0888a1a88a228891288a2288a2285953 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c184 : R 184 4 0x8220847a08822084720880208822128220846208800f4822128022282216972028010d81200b034ec5b54c583e428598111ab0348c5b16c583c4205981204ce348c5b54c591841859 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c188 : R 188 4 0x12082208b22fcc5b16c58424406280a0080a0880a0080a0646a008220237208b2208c2a08c5a08cdb16c5a08100f98220880204800f88220888a0885a0884ace84b1684b54c5b208491e8490e3be0882204801208020881a02822228221682212c2a12c5a12b7316c82124721243103 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 4 0x4010040092401004009416101581015c9016150162d0162c2366468c9924800ae80338b930ad5316111221da2288a22802228025c88a008020280222972008220084a00802229020288a0e8022288a222b22288a0280a025762288a22802228025c88a008020280222972009720084a00802229020288a168022288a2245a2288a1688953 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c196 : R 196 4 0x93171a362da06a98b098960b10424911445024005b6158b62d6e62c2525445cba224b12a8212288a0880118802022d25c22a008012680200802002ca02b0202b9202c3a02d5202c5848cc8c7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c200 : R 200 4 0x10941100445855c96e6418b0a4980db324c20884a0880a0088a028006284a0080928802128491ab230ac5b16cdb16140958212688a22810bab3b16c5b54c584e4b881 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 4 0x124822088093880a0880208818ca84ae484b0a84adcc5b20848588493439208822084da0882134822008220884922822028020880a023ea0880a1283a003225c802028092b80200808de80ac8c2ae4cdb16c58561de1282222b3ae4d5320c58544c863 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c208 : R 208 4 0x4109a4110445904425044250442504260954248e41109411094449d4250444d16425194110347d1f19d1f47d0941d072f700401004009c40100401014010040111405644058b405724057e4058b0bda81f301405004050340504404944050040503401011c104591045c9046150466d8b62d040b88bc9a0882200808fc8220833212b9212b3a12d5316c821216a124d8d0 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c212 : R 212 4 0x2008020081a00802008222c80a0081a0080200822008020080a028322288a0eb220eb920e4f316c5a2c18953821388220882208822124821284a1a84a22b1a22b7316b9222c5a22182224e8f982136822088b20884a0884a0881a12822064c92e8491e82212822128890484a088b2128ca088fa3e34a3e8fa1283a0e5ee08822084da084b20882212802088222c88a00822128010082212800d088a0280903 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 4 0x425094650442509411004011f1cd0944519411094249f4251142511424711ad0942509425014049ac2509425041c909411094450941104425114010947c6a4250942509405011df1f42511445696a98b62d8b0c89f0db3e88a3e8fa1284a228022288a0280076 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c220 : R 220 4 0x822088220282212822228893a80a0889a1280a0227e0882208822008022239a128221282208822224f90484a0880a0836a1280a023e6088020882202822128022288902802028222684a0080a02808c7820e48221288a0280202820d884a0280881 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c224 : R 224 1 0x20280a0280a0280a128ca088221680a0280a0280a0e8593c822028220280a0284a0882202822028220284a0e80967 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (appendSafe (chunkSafe Layer5.safe c4) (chunkSafe Layer5.safe c8))) (appendSafe (appendSafe (chunkSafe Layer5.safe c12) (chunkSafe Layer5.safe c16)) (appendSafe (chunkSafe Layer5.safe c20) (chunkSafe Layer5.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c28) (appendSafe (chunkSafe Layer5.safe c32) (chunkSafe Layer5.safe c36))) (appendSafe (appendSafe (chunkSafe Layer5.safe c40) (chunkSafe Layer5.safe c44)) (appendSafe (chunkSafe Layer5.safe c48) (chunkSafe Layer5.safe c52))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c56) (appendSafe (chunkSafe Layer5.safe c60) (chunkSafe Layer5.safe c64))) (appendSafe (appendSafe (chunkSafe Layer5.safe c68) (chunkSafe Layer5.safe c72)) (appendSafe (chunkSafe Layer5.safe c76) (chunkSafe Layer5.safe c80)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c84) (appendSafe (chunkSafe Layer5.safe c88) (chunkSafe Layer5.safe c92))) (appendSafe (appendSafe (chunkSafe Layer5.safe c96) (chunkSafe Layer5.safe c100)) (appendSafe (chunkSafe Layer5.safe c104) (chunkSafe Layer5.safe c108)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c112) (appendSafe (chunkSafe Layer5.safe c116) (chunkSafe Layer5.safe c120))) (appendSafe (appendSafe (chunkSafe Layer5.safe c124) (chunkSafe Layer5.safe c128)) (appendSafe (chunkSafe Layer5.safe c132) (chunkSafe Layer5.safe c136)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c140) (appendSafe (chunkSafe Layer5.safe c144) (chunkSafe Layer5.safe c148))) (appendSafe (appendSafe (chunkSafe Layer5.safe c152) (chunkSafe Layer5.safe c156)) (appendSafe (chunkSafe Layer5.safe c160) (chunkSafe Layer5.safe c164))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c168) (appendSafe (chunkSafe Layer5.safe c172) (chunkSafe Layer5.safe c176))) (appendSafe (appendSafe (chunkSafe Layer5.safe c180) (chunkSafe Layer5.safe c184)) (appendSafe (chunkSafe Layer5.safe c188) (chunkSafe Layer5.safe c192)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c196) (chunkSafe Layer5.safe c200)) (appendSafe (chunkSafe Layer5.safe c204) (chunkSafe Layer5.safe c208))) (appendSafe (appendSafe (chunkSafe Layer5.safe c212) (chunkSafe Layer5.safe c216)) (appendSafe (chunkSafe Layer5.safe c220) (chunkSafe Layer5.safe c224)))))))
end Layer4
namespace Layer3
def R := chunk book page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x1010490140411405010410140501521014117c40501405014c5014050152101411014050344d084054852001411314050b4050344d01411484dc0c011044051352101411314cd0452121fa228081c80200a429088af888a9006a02a42008029088a908fa7a802028323ea429000a0888a008022283290a40188fa3e8fa908020c8fa0081a90a4290a429000290a423ea4234888168881488a3e04a228fa0688a068f81088a3ebe222a400e88a3e9ea228fa0688a068fa228fa22a400c88a06a429002a3ea423e81a2281a6e9123e88a6e9b8088fa7a8fa3e9ea7a8fa7a8fa7a9ae2201a22012228fa7a88a3e88a3e9ea228faf888a9088a3e88a3e88a3e9ea228fa22a429000a3e88a3ea40008fa228fa2489a1c8fa3e9ea3e89a3e9ea148fa3e9ea7a8fa3e9ea2f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x8222c82208822088223e822128b20881a128220682208822088fa0884a148220684a088220884a900aa128320897a1283a088fa3e84a2c822248b21c84a32822268fa148fa248fa3e97a0881a069ae0280a0281a428420281a0289a028fa028222680a2680a0280a0680a0680a028fa028220280a0680a0c80a020920807816822028fa1480a0c822268b23e8f8068222680a268223e8e60280a028020281a0080a0280a0280a00802008020283202808208f81c04a088020281a0280a0e80a02808288223e88a32822028020080a0801202809df80a2680a0280a0280a068fa028222680a0280a0280a0280a3e80a0880a0280a0280826822900420880a3e80a0889a2c8fa3e9ea0889a0289a088f9d5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x2080e2000d23e802028222288a0088a0288a088020880004c5a00800db8fa3e0e838822088fa3e97200822088fa00802080c82e802008fa128b2008220c84a0884a128fa008fa248fa3e8023e892008fa00801adda088fa5682034a40328031680208a421a82290a4200802028029084a2c802088329084a1a8020881a908020080a0084a90a429000a90a4316a4200a425e802028029097a21c2228fa3e8202e8031680222a402c8fa088220080202802088fa1aa423e84a908fa7a8029080222852088fa90a42008023e97a028fa62802908f82a8020881a9084a2c8023e89290a429000290a4316a4285 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x200832008020c80206802008020082202832008320080200802008020080a0280200832008020c8220c83a0080200802068321e8220283a008020880a02801f3830448320c8325e832148321a83a0c8321497a148321683a1497a14832449203c85a0c8525e99a6285a1454e0610a0681a06818408403e81a5e85a2c85a069120681a449103c81a0c85a0e85a069120697a5e8b24481a5e81a448b21e87a7a9e9a3822088fa3e9703a8023e8023e892088223e8020080a00820360c200802028023e84a2c802088323e84a1a8020881a1284a3e8fa3e01a3e8fb168fa008fa24802028023ec5a25 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x8485484a1214a121421288a128884e84a0c88b1684a0c84a1a84a901321288a1288a5e84a0c88a6284a0ca4266a42229ba1297a1a912229ba3294a1297a908ca90a404a84a5e88a6ea425e88a6e88a6e8c80888a6e8cb1688a6eb3e008320c1220081a008320080200802008220283a008320c1120081a0080200802008020280a06802248020c802148020c8220c83a008020080206830428220c8020c802008220280a00936008320c122008320083200832009020083a00852008320886a0283a008320c1120081a0080200802008020280a0081a00832008920081a00852008320883a0281a0080200802068304082200802008220280a00a760c11a0c8320c8520e8520c85a0e8320c9020e8520c86a0e85a248520c8621c0fa1a832149024690a1685153 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x208822081e2088207682290822121d20881a12c5a0881a90a406284a668220684a66822068226682212a42128320898a1283a0898a12a404c84a0c8220699a4484a0e9ba4a82206a4332a400ea4316a433aa2790e148425040dd0062d00521484250440100405004450952100521005214846509411484cd00401484bd01521314014852199521485214867500425065211f4f50147d13521044c5206c88a3e1aa081a06619200c5a00822908b208a429018a908020080a00a423e1820082206a42128b20088a1488a12a429016a00a4200a425ea42008029097a02a426280290a429002a90a4316a42688205e822088220817208a420884a0c8220684b168220899a088226682212822128320881a1282290a405a84a1a8220684a9012a128320881a66912129ba0881a12832901626615a90c5a908220681a75 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0x82208822088223e822121fa0082200822068220882078822088020080a001a2088020881a0884a2c802088222c8221288a0084a0c8020881a0284a0e8020881850802008220680a1283a00cc814c5b3a9fe088b208822088fa0884a2c9307c8220684a2c822068b21882076822088b20884a0884a0c8220684a0e822061c0668485c8220684a2c8220684a2221a128320889a2c2121283a3287a0889a3ecca3e04a3ec5a3eceaa78fa3e8fa088fa3e8023e802908fa1282200802028029084a90a42008fa0088a1288a2220a008023e97a028fa268023e8fa3e0423e8fb168fa3e8fb328fa0889a3e84a2c8fa3ecea398222c8b080822081fa088222c9187c8223e8222c84a4c8220682074822088b20884a0884a0c8220684a081b86484a0c8220684a2c822128884e84a0c822068b07a84a328223ecca3e8923e8fb3a8220681a89 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x84a122421284a32822128488e84a12822228021284a328221284a08802008f83280222852008220c84a1286a1222a1288a0080212832228482ea4200cea0084a0c802128321284a008024d84a3284a1284a3e84a2284a228ca12832228ca128321284a2288a2284a1a88a1484a1a88a1684a1a88a902222284a6688a1484a0c88a1684a0c88a3e0b23ecca3e06a3ec5a3ecea22852228522285a22852898c88a3e88a1222a00c5a0084a3ea408888a128020080a00a42128ca2288a90a420084a0ca42228ca0088a22a423e9ea00a42008fa2488a90a42908f818a423ec5a908022297a0088a5e80a2298a0088a5ea1e08822088b2088fa0884a2c930808220684a2c822068b21882078822088b20884a0884a0c8220684a0e822061c86c8485e8220684a2c8220684a22152128320881a2c10a1283a3287a0881a3ecca3e05a3ec5a3eceaa7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x822088221224a008220082206822008020280034822008220c8221286a00822228fa32802128320280a0282226822028202082212c5a028020080a0077e088209682208252088220824a0884a008220882200802220ca0884a2c8020881a1282208822222284e8021283200822088020881a1280a0080200801df84a0884a12822128889080212802128321284a328221284a088020080a008f83684a228ca008220c84a1286a0084a0c2321288a00802128320288a16802120c33207b16cea0084a0c802128320284a0e802128329d84a0884a0884a2223a0084a0084a0c84a1284a088020080a000d212802088321284a1a8022284a2282200822128b20288a16822128fb320731ecfa0084a0c802128320284a0e802128324d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x822088221a82208822228221282212822088209284a129188e1f2128220c86a128ca08822082621284a4684a088321a8ba128ca0883a220e212822128233a88a0884a228220681a398020c802008320c8ba0081a008320c80200802008020880a008320c9220081a0080200802008020280a008920081a00852008320883a0081a0080200802068307a82200832008020880a0280261822088220884896802088020881a08822088220080202802220da0884a2c802088320884a1a80208852088222223054802128320080a0082226822028202482212c5a028020080a0090e08822088223e82212252008220082206822088020080a00822088220888a22822128b2028220e8221286a028221688a2214a00802028020880a0808a0884b1680a00802028022f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x208822088220884898802088020881a08822088020080a008220888a22822128b2028220e8221286a028221682222888868020080a00822028202882212c5a028020080a008960283a0280a0c83a2e80a0680a0280a0284a028220e80a0e80a0c8389a80a0680a0280a0284a028220281a0281a02832028920283a12852028320883a0e80a028220889a2c2120883a0284a228230680a0884a93822088220882200822008220882200802028020882222a420884a2c802088320884a1a802088520888a9020a0084a0c802028020889a0880a0809a0884b1680a00802028022586a1a8b21a95a1a8ca1a8423286a108b0968c8902023286a3286a560ea4c91a4c91b3a95a2c8ca5686a108415d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 4 0x20831a08820c48220830a08a4208848c082212822088220899a08a420884a0884a08a429027a1299a328221283a0886a12a426e2d8a684a328221283a088b29082212a421299a668e6fa22820bca4290888ba80a0088a902e208a429088a028023ea429027a3e8229084a668022283290a40b68fa3e8fa028fa1680290a429027290a4290a42908fa028fa0e8029083290a424b888b4888b288a3e2c2228f8ae88a3e2b2228fa0e88a06a40aa88a3e9ea228fa228fa228fa0e88a06a42902a29088a3e9ea9081a3e88a6e9b8a68fa3e9ea3e83a7a87a3e81a3e9ea7a8fa3e9ea7a8fa7a9ea89888a4888a288a3e9ea228fa7a88a3e282228fa22a42228fa228fa7a88a3e88a3e88a90a409e8fa902723e88a3e88a3e9ea328fa3e85a3e8b23e9ea3e8fa168fa7a8fa7a9ea25 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 4 0x208822088b2088fa0884a2c930ca8221283a0881a2c84208822088223e822128221283a0881a08820c6848be2d2128221283a088323e8f8a484a2c8ca08822268b23e8221285a3e852128b22c986088220882208848c880a00822068220880a008220830a3e2f0b08220284a0e802088220833a128fa228ca128220284a0e80a08838a28221280a0880a00822087f6088b208822088fa0884a2c822128220682208822088fa0884a0884a088220833212a40ae84a0884a088fa3e9ea128b2328220889a2c8fa0884a3e84a2c8b1f38222c8b0ca82208322088222c8222c8fa0884a4c8220682208822088fa0884a0884a0882208302122e8ac84a0884a088fa3e282128b2328220889a2c8fa0884a3e84a2c8b225 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c52 : R 52 4 0x808de3622284a12802bac32c4c6b1a28b1a0109588a22380de80a2288a22358d280a228222288a3ec923ec3316ada3ec5a3e2823ec5a3e37121da80a228c8d8970d69725c9725c80a0e9720885a5c9725cc92baa430ca431aa4356a409ea431aa400251f521288a2234a12970d088a229725c88a2288a5c84a228022281a5c88b24aea90c3290c6a90d5290c6a90272900016f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c56 : R 56 4 0xfa3e2008025c3da5c972008025c9720080200972069725c38a5c8025c88a16822229725cd02c8a430aa4316a4354a40f4a4316a400c6afca12888f03b8ec3aa5c9725c3a25c9722285a5c888e69725c9725c97324aea90c2a90c6a90c6a90cd2902a2900296f8221a8220886a0888a0884a0884a1a82208822223920884a0884a089725c84a0c8221291a08888e28222282232b2232bf26ecf316b923229a32021d580a3e88a228f8e0888da3520080a0c88a0888a0088a3eaea3ec4b1ab123ec6a3e2923ec6a3e01935 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 4 0x4450047d03401114451f2087f445004007c40076401014250742509435114451147d6447d8562d7247d8b47c5847d8b47c0931f1144511401114b9114b92e425094250d445114451f6811f615485d11f6ad1f15d1f6351f02095c4511210834451f20900445114447e4447b1d50942509435114451147da047d8562d7247daa47c5647d8b47c812cf003fa008025c3f25c8025c970e8972008025c972008025c81a5c970e49725c97340b2290b9290c2a90d52902aa90c5a900398e = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c64 : R 64 4 0x88a008022288a008021284a12802009723e42a5c8020088a223422288a3eb223ec3290ada3e2e23ec5a3eb323e0697188a1288a128222288a3e42a128225c802129725c88a2288a1284a1284a3eb423ec3290d5a3ec5a3e2da3ec5a3e0617188a008fa068022288a3e4210088a00800fa800f28020084a0684a1286a2288a228fac88fb0ec5ae48fb548f8b48fb168f81663e0088906402003ba228020084a0088b40c2b16d03542cb16050c7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c68 : R 68 4 0x4050122d01405134050122901405011ad01411014251143504411a0411864118b4118b4106062d66410892a70022111445001b500445004006a5918962daa17d8b62c0f17b0021d001b10442500401115918663d8f1798f62c0e153108890e88a2235a2234b40c3316d50bac5b164309e = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 4 0x20289a2646a028091880a0280a0689a0289a0289a3e80a0889a4680a0280a0280a028fa028220280a0280a0244a0843102822028fa02822268b23e8f8dc8222680a268223e8960280a0280a0845a028020080a0636a028220080a1288a1a82208b2208c4a08c5a08c5a0831b16b52080915380a0280a0288a028222680a0284a028221284a1a823408230c8231a822c4820c488ad4820224ae0280a028211480a003620280a1288a1a82208b2208d2a08ada08c5a0830b16afa0808117 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c76 : R 76 4 0x80a028020280a0889a0080a0080a0684a028220084a1286a08b2208c3208c5a08ada0833a22b32080a14980a0280a0280a02972028220284a2286a08822d08230c8231a8231a820cca42d48202645e0280a0280a0680a028fa028220280a0280a0245a0844108822028fa028fa3e382088b2028fa0291ad2c5af0918ca91b20c5ae49191a6b60280a02809148f90e4120280a0280a0289a3e808de82208c3208ada08c5a0832208c8316b92084613f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c80 : R 80 4 0x802008020880200802008020080208802008020047a0280a02b2202c4a02c5a02c5a02c5a02b3208cc9498020080200802088020080200802008020082202802004720280b4080b0c80b1680ab680b1680acc8233254e00802088020080200802008020c80a0280ac880b4c80ab680b1680b1680acc823324360047a00802008011c8020080222802009020080206802008020284a0081a008021a8025c86a0080200832228020688a2286b40b2262c2a62b9262d5262c5a7acca07 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 4 0x44511445114b911405004b92e405004251140500445204451147da047d855217247daa47d8b47d9947d8b2a72a4a25c8025c9725c80a0097240972029725c972028025c9025c97340b2290b9290c2a90d5290c5a90cca90c5966932492e4b92e4b9004b92e4b9004b90d4b9114011140da059148615485c9486a94862d486654862c9f489209725c9725c972009725c972009721a88a5c9722285340b2290c2a90c5a90d5290c5a90cca90c5948 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c88 : R 88 4 0x88a228021280a128fa5c80a0088a1488a2288a02802228523eb223ec3290ada3ec5a3eb323ecca3ec594988a3e88a004aa2280a004992280a0084a2280a008891e88a228fac88fb0ec5ae48fb548fb168fb328fb1654e224aa0088a0280200d030ac5b40d5316ccb16256228fa228012888a0280124482028021288a224ba02802224b22288a3eb223ec2b16b923ec5a3ec5a3ecca3ec5967 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c92 : R 92 4 0x20280a0280a0080a228892e80a08b2208c2208cca08b1208c5a22b5208c18ef80200802088020080200802008020082202802004b20280ac880b0c80b1680ab680b1680acc823324fe2288a2280a0080202802c8c4b16d5316c5b32c589f8022280202802c8c331ec7b1ec5b32c7881 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 4 0x10040100400994010042900401004010040d0040100445004010040100445001a901591016210162d016a90162d0162c18664c7cca228fa228222280a0088a0034a00d030cc5b54c5b160b93031a008520080200802008020088a008020080200832008020284a008024080200892028022280222888d089ac089b0c98ab689acc89b160b3327062288a0088a009722280a0088a5c80a0084a0088a02802229022288a228022281a3eb223ec2a90c5a3ed523ec5a3e0aa3ed498f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c100 : R 100 4 0x11f47c9e275044111f47d0047d1f4b9044111f405004109a26101401094111f4250d4010440d094251f47c6e47d1f4f50047d014011f44901404e5c010040d00401002710040103401004010041103401004006d40501591016250162d016a90162d0162c1b664aec01004010026d004010040100401001b10140564405a64058f4058f4058f4058b0699922f3882136822088220035a0080b40c3316d5316c58324d0b2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c104 : R 104 4 0x40d0840d03281034190641d0740d03429064350840d0a42d1644d194650f6150f5c9a15958b6411d07ca4c0d0340c9f40d2040d1642d03451034812048d034192041d134ad2b68164495724957b62d8b4b01e27f044111f401004109c2650941109411094251f47c7047d1f47d2e5a58b5e12e62d2e62d2e62d2e0752e278a9cda3e8020837b0cadb16c5b16c58384e880 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 4 0x8020080200802008221a80a0080200802008020280a06802008020081a0c50208802008020880a0280216b6a1651216adb16c5a16b321a119c18020080200802008221a80a0080200802008020280a06802008020081a0c4fa02802008020880a0280216b221650a16adb16c5a16b321a111c1802008020681a1080200802088b202802068020081a064fa008020080a0281a0081a008020082206802008020688a2283ac883b0e83ae483b18c5b168b0427ce0081a068420081a0081a0081a008520083a088b20281a0081a00802068193e802008020280a0081a00802008220680200802068220285a2288a0ed020ec2a0eb920ecdb16c5a2c10243 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c112 : R 112 4 0x425092b909424ad2b10940109410a840500411044250041103424a540500425094350940109419115c1115f9116a98b5c91162d1109d112ace0c00aa40100401002a500401002a1004010340120401034012e4010340112401204b900401004052e4b92e1c9a0591316a9315c9315f93162c266a0ead394c52a028020897202802089725c822028025c90222972008025c88a0284a5c52340b2290bf290d5290c5a90c5a9012a90519988020c8020680200802008020080a0281a0080200802008020886a02802008020081a0c84208802008020880a0280216c4a16b6a16adb16c5a16b321a121e9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c116 : R 116 4 0x20859208822088216282290822125820884a0e82206822668220899a0884a0884a0884a0e82206a429057a1282206832128b21684a9051a128220699a1e84a0e9ba1e82206a4332a429098a5e9120889a1283a0ea76008320080200802008495c8020081a0080152802008020680a008020680212802068020c8014e8021284a1a85ac885afe85b54c5ae485b161535075600832008320089200802008321256a008020680200552008020080a0080206802008020c84a0883a00832005320084a1286a16d0216bf216c5b16b9216c5852d420780200802248020080158802008020054a00802008020081a0080200802008020080a0088a02d0202bf202d5202c5a02d0202c5850d41ad = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 4 0x411042f504411042f10440104411042e100400a54010440d044b9114110b4110440d09681096150962d096a98b62d092ed092c0ccdd2225c97080a5c97202972009720097200972409725c80a5cce2c0a4348a4316a4354a4316a405aa415e54a2288a008022280a229722280200822029720088a5c8020084a40822128494888a2288a1488a2288a228fac88fb0aa43168fb548f96e8fb168f8587560285a0280a0280a1680a2280a0885a0280a4280a0285a0282202822029725c82202822125b20880a168896a88a2caea2cc2a66c6a2ccd16859a2c159df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c124 : R 124 4 0x88a2288a0088a00972228020080a0088a5c802088021280a0088a4080a0088a4088a22888e688a2288a168fac88fb0aa43168fb548fb168f8608f98277e008520080200802148020080222802009020080214802008020280200852009720080200832028024088a225aa26b2226c2a62c5a26d5226c5980cc9df822088497a80a008220880a005d2008014e8020881a02802088192280a228221684ac884b0e84b1684b54c5b168485e8496463e08822125e202802088220280172802005fa028220e80a028217c4820288a0885a12b2212c2a12c5a12c5b16c5a12172125898f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c128 : R 128 4 0x40100401004010031d004010031100401004010040101401001dd016810168d0162d01681016a90162c34664aec01004010a40100319004010340100400c3401004450a40100400b9400c91d901591016150162d0162d0162d0162c33664c2e42226398c8218488a228017080a003aa00d030ac5b16d53161918a36a0089200801888020061a0080200612009724080200902008020080a5c8020090202802409725c3a338b0262b9262c2a62d5262c5862cc9b7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 4 0x10040100400cb40100401004010040100419004010040ccd249014450159101615015c90162d0162d0162c38664b3e619682212822009722280a00d030ab9354c5b161b9942ca008021480200801908020081a0080200622008022285200802005d200800f280ac880b0e80b1680b1680b5480b161b33261600852008024080200852008020080a008020080214802008022280200852008fa0080200832028022488a223c226c2a26b2242c5a26d5226c586acc9df = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c136 : R 136 4 0x2008020081a0080200821a080200801888220080206802008020280a008015280a008192a4020eb220eb920ec3a0ed5316c5878cc9a3802008020680206802008219e80200801868220080206802008020280a00801a480a02689283fa0eb220eb920ec2a0ec5b16c5876cc9ad82208821a08220867a08802086120880a0082202809508220280208818fc9720084b4084ae484b0a84b54c5b16848748499c63e00802008019880200802008020080200832008020081a0049a0288a02b2202c3a02b9202d5202c5a02c5872cc967 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c140 : R 140 4 0x208822086820863a0882200822088222c88a00822008220656208802088190688a12c2a12c5a12d0212d5316c82121fa126a18f8219e822088b20884a0884a0884a086598c849788221282212889ac84a0889a2c84a0881a2c8423e8f9048fa3e9330ac5ae4932dcc5b209307c931a677e0081a00802068020081a06842008020082202802068020081a068a2008020080a0280206802008020881a008020081a088020688a2283ad883b0a83ae483b1e98b168b07a896088b22c6aa08821a8822088b24669a088fa088b212822068b2128b24c8219c822088b20884a0884a0884a0e822066518a849768221283a0881a128895684a088b21283a3287a0881a3e8f9028fb168fa2484a0e83aa7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 4 0x200832008020c802008020083200849ac8020081a00801a4802008020680a0080206802128220e8020c8017e8021284a1a85ac885afc85b16c5ae485b1621b507f60285a0280a0280a0689a1080a2280a0885a2c80a0268a0280a06899ae80a0880a0880a068097c8099a64a0883a0288a0283a224ba228b2c88b30ac5ae48b336c5b168b08489600832008020c80200832008020084a008020680200902008020080a0080206802008020c84a0081a00832009720084a1286a16b6216bf216d5262b9216c5882d4207821a0822088b20884a0884a0881a1282206661908497a82212822128895c84a088b2128222c8fa3e4223e8fa4cb3b16b924cd5316c824c2024c6a9d5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c148 : R 148 4 0x109424db42509465044250936909425044010942511425094650442509411014011f2690944519411014250b40109418d842511425014450b401092608652100425094050941d0042506405014c30040100400d940100401124010040100401064010040100401004450040111405004056d40580405aa4058b4058b4058b119ad333b288a3e8fa128022280a2280202802e2c3354c5b16c588a6c0c6802008022480200802008023e8020080200802408fa008020080200892028fa00802248fa3e42a0280242b0a62ada42bd242c5a42b3088d69c1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c152 : R 152 4 0x821368220888a02802028211482212d3212ada12c5a12c5b16b921224a126e0f9822086f208821ba82208821b8822008220884a088220880a008893484a088221286a008220682208889b055a1280a008222680a0844a0884b168020280202809fd84a128ca0884a12822008023e4e21288a3282222821b284a2284a12849324421284a1284a22b4a22c5a22d5316c8222c5a22242226d9ad84a1284a084da128220888a128220884a0084a0c84a3e43a1284a1284a22c3222c7a22b8b1ec8222c5a2223a226d171 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 4 0x21a86a2c86a5686a3286a108ca1a8422c6f2326d9aa8ca1a8ca1a9593c9324646a4c91a568b23295a3287a1e576088220886a088220888a0884a0884a08822086e21284a466d1a684a0886a128ca0883208821be84a1291a128220e86a128ca08832224ea128211884a0888a0884a2284a0e83a2f8220882208802008893884a0884a0882208889b25721284a028211682212b4a12c5a12c5a12c5b16b921225a126f171822008220880a088020881a228895a80202822268020880a12c3212c5a12ada12c5a3eb9212252126e949 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c160 : R 160 2 0x8020c8020080200802008020886a0280200802008020080a0281a008020080206831ae80a00802008220280a0085ac8859c085ab6c5b1685acc8689a77e088220880a088220888a226b2028222682212b5a12c5a12ada12c5a3eb9212262126f917 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c4)) (appendSafe (chunkSafe Layer4.safe c8) (appendSafe (chunkSafe Layer4.safe c12) (chunkSafe Layer4.safe c16)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c20) (chunkSafe Layer4.safe c24)) (appendSafe (chunkSafe Layer4.safe c28) (appendSafe (chunkSafe Layer4.safe c32) (chunkSafe Layer4.safe c36))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c40) (chunkSafe Layer4.safe c44)) (appendSafe (chunkSafe Layer4.safe c48) (appendSafe (chunkSafe Layer4.safe c52) (chunkSafe Layer4.safe c56)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c60) (chunkSafe Layer4.safe c64)) (appendSafe (chunkSafe Layer4.safe c68) (appendSafe (chunkSafe Layer4.safe c72) (chunkSafe Layer4.safe c76)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c80) (chunkSafe Layer4.safe c84)) (appendSafe (chunkSafe Layer4.safe c88) (appendSafe (chunkSafe Layer4.safe c92) (chunkSafe Layer4.safe c96)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c100) (chunkSafe Layer4.safe c104)) (appendSafe (chunkSafe Layer4.safe c108) (appendSafe (chunkSafe Layer4.safe c112) (chunkSafe Layer4.safe c116))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c120) (chunkSafe Layer4.safe c124)) (appendSafe (chunkSafe Layer4.safe c128) (appendSafe (chunkSafe Layer4.safe c132) (chunkSafe Layer4.safe c136)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c140) (appendSafe (chunkSafe Layer4.safe c144) (chunkSafe Layer4.safe c148))) (appendSafe (chunkSafe Layer4.safe c152) (appendSafe (chunkSafe Layer4.safe c156) (chunkSafe Layer4.safe c160)))))))
end Layer3
namespace Layer2
def R := chunk book page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x22c0e22c0da2c918348b0328b24c0c22c8624cc5a2c862960ba2c91a828b24c8b24c9a22c8624c9aa2c8602c0aa9a0a22c9924ca0a969924ca80269322e91a64a081a93230a1a5491a64aa332aa002aa316aa33aa760c0920c830228b820832108301e8329283a148321a83a0c9a2680720c8420c8321483a148321683a929f20c9a2148d20c9a21a8c21e85a928520c9926806a1a8c20c8c214a4a96a5216852578f8188f8168fa5caa23e86a5c8fa5caa23e970148fa24973168fa24aca3e9721a8fa1a9723e972a88fa5ca4a3e8925ca523e892b286ab204a5caca5cac810972928fa92972948fa92972a89300e9724086a2e972a88ca749724091a289724c9325caa25caa2a80025caa2a8c5a5caa25c902a89f25ca4a5c90a5ca4aa8c5bf18980c8980a89a42842268424202226aa22691af889a9489a42842268424289aa889a4689a42842949a242a5006a580400a9689aa88d2948ba469fa82aa2a8002469fa429fa96aa239 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x20891a08822088221a91a5c8221291a0881a1291a0881a0882208822088b20886a5c8221291a0881a1291a0881a08822088b20814a12ac83284a0c8229284a0e822269725c84a46822429180884a46933168224297256972a884a46933328224286a3084a468ca3a8224291b3a972408229284a4297292ed61a8ea3a1421a8684e86a4686a3a95a1a8ca5a86a1086a1a8b21a95a1a8ca3a86a108ca1a8b0448c83e0c2328721a1323286a560524ccca468a24c91b3a95a348b2348ca5686a10842438204a822081220886a0811a0882208aca08848448220684b16822068221a8221a8229682208822b282212a4a0881a12a520881ab295ab204a12a5a4ca0a08a4a1a9a212a5a329d208a4a2c9c20891a4684ab2a803a09a128324c9a208a4a1283a08a4a469fab2aca12a5a08a529601a12a5a9ac5a08a52b2a4a08a4a12a52b2a4c058484284a128ca1286a1210212aca1288a9a84a2c8883e84a0c88b1684a0c84a32a683c84a1a84a9a84a2284a22a6a128b222852128322285a12832b2aa2b204a22a6a56a1a128321a9a222a6a329d2128323287222ac83a88a4c95a22852128324c9a22285a569ca1283222a6ab2042b2ccab2012b2c5ab2cea228529a9a2228524c9a22285a4c9aa228529a9a469 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x22c19a2c1922c918628b2a88b24c1822c9321e8b210a5a2c91a2caa22c9322c9321e8b21091a9617a9a1705a93296a6a1e8b268aa2a81624ca0a8691a469fa82aa296a6a36aa23493282a0a57802008020080214892348020680214802088b200802008020080214802068020080a0280200802068020c80200832028020089200832008020880a228521489ac889b1289ab6c5b1689b1689ae48b3329fe1a86a4686a5686a328ea5a1421a842328ea1a8423a8821a86a2c86a5686a328ea1a842328ea1a8422c12a32108388ca1c868248ca1e86a1e95818933329180c9331691b3a95a348b3328ca3695b169d60886a088221a86a08822228221286a3213a0881a1286a0881a1a842088220886a0886a0882222822128520881a1285a0881a088204684a12918400d212832088321a07a1283a3287a08832088b20815a128ca1291a328ea12832328720883a1a1521283a3287a0883a1a87a2205a12cca0802a12c5a08cea22852088521285a228540f = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 0x8089480a0224a028089080a0280a9080a0823a0280a0280a6280a0280a9080a0880a0281a2684202a42901aa0898a2c80a0281a2680a08a426e210728222c80a9080a9080b40b2296c3296c5a96c5a9617b16b529601ab18c88a0222a0080290a422222222a408680a9080200a4222a423e9ea0080a0c8fa90a406a8fa028020088a0ca42902123e8fa3ea42008323e80206a4290a4068a4290a423ed02c8acb0cacb16acb54ac85cacb16acb16ac804b0e2220a22202228f87e88a3e81a2281a3e1f2228f87a88a901e2228fa7a88a3e81a2281a3e88a3e88a901da2281a90a4074a42228fa0688a069ba448fa229ba6e1ca3e8fa7a8fa7a9eb40b22a8c2b16b92a8d52a816aa8c5aa800acf888708886e88a3e9ea228fa228fa7a88a3e1b222a42228fa228fa228fa7a88a3e88a90a406a8fa228fa901a23e88a3e892268723e8fa7a8b23e8fa7a8523e8fa7a8fb24aeaa8c331ab12a8c6aa8162a8c6aa80029d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : R 16 4 0x80a0280a0690a1080a0680a2680a3e80a0889a4626a0280a0280a0680a0680a028fa028220280a0680a0c80a022520823082822028fa1480a0c8fa3e1c20889a2c8fa0291ac891b12c5ab69186691b16c5acc9180ca9e0280a028020281a0080a028209880a02802008020080a0c80a022423e2287e80a0080a0680a0283a0280a0227a088fa228ca0880a008006e80a08822c88230c822b6823168206482316c5acc8200a9d60289a0280a0280a0281a3e80a0889a0280a0280a0280a028fa028220280a0280a0227208a407c822028fa028fa3e9ea0889a2c80a3e80a46d0246c331ab124618a46c6aa8b52460224380a268989a80a022620280a0281a2680a2680a268fa0280a0280a0280a028fa028220280a0280a0223a082207a822028fa028fa3e1b20889a2c80a3e80a46d0246c3316ada4618246c5b16b324625a75 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20 : R 20 4 0x2088b20882208822088b23e8221282208822088223e822128221285a0881a0882212a40ae84a0884a0e8225e8fa3e84a0889a2c8fa088fa168fa24933409330cc5ab693316aa2cc9333293316986ea22820b8a4222a420088a902da08a429088a02802908fa7aa42908fa7a822028fa168029097a908fa3e8fa028029097a90a4290a42908fa02a420e8029097b40b22b2c32b2c5ab2d52b2c5ab2c5ab2ccab2c5a9b888b4888b288a3e2c2228fa228fa228f8ae88a06a40ac88a3e9ea228fa228fa228fa0e88a06a40aaa42902a222a420ea425e8fa229ba3e8fa7a8fa0e8fa5e9e8a08fa7a9eb40b22a8c2b16b92a8d52a8c5aa8ccaa8c5ab1800a6802002920081a0028a008020080200822008020c802068025e80200802008020280a008920081a008520097a088b2008320085a008020097a5e2820883a00802008220298a0280340b2294c3294c5a94c5a94c5a94b3296ccad9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 4 0x20031a008021480200892008022480206802003120080214978c2802008920080206802068020080a0080206892108025e8022483200a427a8020081a248025e8020097a028025ea40c080206a42901a340b2294c3294c5a94d5294c5a94c5810ccb0b8222c82208822088223e822128220684a2c8220682208822088fa0884a0884a16822068220884a90302128320884a0e8225e8fa3e84a0889a2c84a2c822248b21c8fa3e89a3e85a3e8924cb224cc3316ada4cc5aa8b324c03a4cd52d982208822088fa0884a4c822128b20881a08822088223e822128221285a0881a08822122e8b484a0884a0e820a68fa3e822268b23e8223e85a3e8924cb224cc4b16ada4cc5b16b324ccca4cc5a618220882212822008220880a008223e2e0b0822028020828a08822128fa228ca1280a082fa0284a0e802082f2028220280212b2212c3212ada12c5a12c5b16b3212cca12c5a25 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c28 : R 28 4 0x2008020081a0081a0080200892008f8d2802008020081a0081a00802008920080a0080206800cc802008020031a028023e8b200832008320c8fa3e1c20289a0090ac890b12c5ab690b1690b1690b1606332a2600802008020081a00800d08020080200802008020032a0080200892008020081a008021480200802008021480a2282200802001ba0280ac880b0c80ab680b1680b1680b1680b1605b329363e8f8d2342088223e8fa008fa088223e80a00820c831202802128223e84a2c802088321284a3e8f86c8fa008fa248fa028fa268025cd025cc3316ada5cc5a5cc5a5cc5a5c0525c33a43800cc8020081a248d20081a0032a00802008025e800c88020081a5e8420081a0097a00802008025e802028029097a2c8620083200802008025e80a008020c80290a406a80a6280340b2294c3294c5a94d5294c5a94c5812ccac5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : R 32 4 0x830de8320c8321483a148321683a0c8324083a148321a83a168921483218870d686a0c8524091a4285a1493b0cd72da93ab6c5b1693acc9482072e00832008020c8020680200802008221a80a008320080200802008020080a0280200832008020c802008020081a0c87a0885202802008220280a0085ac885b4485ac485b14c531485ab48681e9860c3720c8320c97a0c8520c86a0e8320c8525e8520c85a0e8525e8520c91248352168321497a6698a1685340b2272c3272adb16c5a72b3274071cb818da81a0681a063621035a0697a168b21681a4481a0691244352068321683a1681a4481a5e97a6687a0697a069127a9eb40b226ac2a6ab926ac6316c5a82069fd = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x820fa82208822083e208a4208848f68221283a0881a0899a088226682212822128221283a0881a90a40f48220683212a40e284a0881a6687a1283a0881a66912902a29084a0ea40f2998f0d02c8a6b0aa6b16a6b54c5b16a6828a68eeb8e0c3b20c830ea830e883214830e68320c8420c978e483214832628325e9125e9ba5e9125e8725e38a5e9ba6e1cb40b2272bf272d5316b9272c5826d41df8020c830e0802068020c80200802008020886a028020c830dc8020680200802008020080a0281a00892008320085200832008020080206830da8220c852008020880a0280216b2216c4a16d5216bc316c5a16b321a092b18020c830e08020c8020c8020c802408020e802148020c8221a80a0c8020c830dc8020680200802008020080a02802068020c8022480206802148020c8221a80a0e802008020081a0c36208802008020880a0280216d0216c3216d7216adb16c5a16b321a08b29 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c40 : R 40 4 0x8222c8b1208220847a088222c9191c8223e8222c822068b20844a088222c82212822128221283a088190c40a123da0884a0e8220684a2239a128222c84a0e822068b11a8fa3e1ea3e2ba3e8924cd024cc2b16b924cd5316c5a4c0c24c462ed81a068191681a064520697a0644a0697a5e4026681a06912068325e83a628325e3920e81a442b078d02c89aae49ab0a9ab54c5b160bb326de0044200802008010e8020097a008020c80206432008025e8020097a00802008020c8020680a008021483290802008025e97a1c8020c8020697a4480a0097a902aa9080a0ea427ad02c8a530aa52e4a5354a5316a53160b332b160042a008021489108802068010680200412008020040a008020697a18802068025e979008020097a008020080a00a425e3f8fc8020680214832903d2008020097a028025ea42901d340b2294c2a94c5a94c5a94d5294c582accacf = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c44 : R 44 4 0x81a0681a1881a2481a2c482068191681a06862068320683a064410a3ea06832143b20e818da2d0828c2c88c30ec5ae48c354c5b160e3326de0081a008020681a0081a0081a00892008211e8020081a0080206819168020680206802008020280200801068220081a0081a068620081a00832008520283a0081a00800e880a00818b22020ed020ec2a0ec5a0ed020ed5316c5836ccae381a1881a0681a2481a2c472068191481a06862068320683a06439043e2068321449a0e899242c07e8c2c88c30ac5ae48c316c5b160d3326de0089200802248020089200802068923e8020097a008022480200802008320081a028020097a008020c8025ea42008020085200832008521448a028025e8fa3e1f23e2ba3e89a42d0242c2a94b9242d5242c5a42c5832ccabb = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 4 0x8020c8020080206802008020c802068493080200832008020c80200802008320081a0280200800ca84a0083200802148020c8520081a028222c8020c802242e08a80a0e8020c85ac885b0c85b1e85b1ec7b1e85b1610332aee128493284a128ca0884a124c21284a088021284a128ca0884a12822028023e3221288a328220288a16802088312a84a2284a02802128321231088a420084a1280a1283a0084a0c88b4088b0c88b1688b54c5b1688b168883e8892eb660c8720c8320c8920c8520c8ca0c8320c852148520c8421686a14979288520c9121683214890c22d88685a148dac88db0c9cab6c5b168dacc0f332756004b20080214802008920080200802148020c4aa008020c802008925e4a20080200802148020c80a008025e8321c80200852148025ea42008320085214802909ea00802148025ea42902120298a0097b5cb6a94c3294d5294c5a94c5a94c583ad6b0b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c52 : R 52 4 0x20081a0081a00802068020081a0089200821388020081a0081a008020080200802028020081a0081a0081a0081a0085200852088b20283a008020080214850ea80a00802008220224a028020ed020ec320ec5a0eada0ec5a26b3048ccae3802068020080206802008020082136802008020081a00802008020080a008020032a088020c8020680200802148921c80a0e80a00802088089080a0083ac883b4c83ab683b1683b16c5acc11b329ae088213a822084e208822084da0880208822088220280222322128220884a2c8020881a08822224a8e684a0284a0e802028208e822008220680a0084b4084b0c84b1684b1684b16c5acc84844849349d6008320081a0083200802008020c8020684932802008320c8720081a0083200802008020c8020680a0080224800cc84a328020c802004b2008321480a008320083200318ba2320283a0083216b2216c4a16c5a16d5316c5a16c5842ccae3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c56 : R 56 4 0x822088221a82208822228221282212822088213684a1291930472128221a84a088321a822085021284a4684a0883a1a84a088321a8ba22342128209884a0888a0888a088cb0c8cab68cb16c5b20c5ae48c84e8c93ca9e00832008020c8322e802068020c832008020080200822028020c832488020680200802008020080a028022480206802148020c8221a8020c802008020081a0c46a0883a00802008220280a0085ada85b0c85b5485af0a531685acc8684cbb61a8ea3a4fa1a8693c86a4686a3a95a1a8ca1a8423a8ca3a96a1a86a2c86a5686a3286a328ea1a8422c4d2324b9188ca1a8ca1e86a1e958ce9324625a4cc5a468a2568b2328da568d23287a1e9860081a0081a0081a0080200802008213a8020081a0081a0081a008020081a00802028020085200332088b2008320081a06802008512c3b20283a008020082202252028020eb220ec4a0ec5a0ec5a0ec5b16b304accaa7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 4 0x20081a00802068020680200802068020080208502008020680206802008020081a00802028020081a0081a0085200852088b20283a0081a00802008521449a0280200802088089e80a0083ac883b0c83b1683ab683b1689acc15b32b660283a0280a0c83a2e80a0680a0280a0284a028220e86a0280a0c8394280a0680a0280a0284a028220281a0281a02832028920283a12852028320280a08822268b1248220e80a1288a082fa0284a0286ac886b0c86b5c86ac4c5b168cad486854c060081a008020680206802068020080200802088020081a0081a0081a00802008020080a008020680206802148025e8222c8020c8020680200802149792280a0e80200802088089c80a0083ada83b0c83b1683b1683b16a52cc14b32b661a86a2c86a5686a3286a108ca1a8422c4ea324c9208ca1a8ca1a958d29324626a4c91a568b2568b25ab4b16bc316c8316b925a1425a4f9b7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (chunkSafe Layer3.safe c4)) (appendSafe (chunkSafe Layer3.safe c8) (chunkSafe Layer3.safe c12))) (appendSafe (appendSafe (chunkSafe Layer3.safe c16) (chunkSafe Layer3.safe c20)) (appendSafe (chunkSafe Layer3.safe c24) (chunkSafe Layer3.safe c28)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c32) (chunkSafe Layer3.safe c36)) (appendSafe (chunkSafe Layer3.safe c40) (chunkSafe Layer3.safe c44))) (appendSafe (appendSafe (chunkSafe Layer3.safe c48) (chunkSafe Layer3.safe c52)) (appendSafe (chunkSafe Layer3.safe c56) (chunkSafe Layer3.safe c60)))))
end Layer2
namespace Layer1
def R := chunk book page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x8b0328b0308b2468b2a88b24c8b24c0ba2c842968b2468b2a88b24c8b24c8da2c84246a5a9a0b02a932969321ea5828aa2a891a7ea0aa8a5aa88daa89f340b22aec3316adaaec5b16b32aeccaaec5a75898268982489a42842268424208a26aa2269182089a9489a42842268424289aa889a4689a42842949a242a501ea581c06a46a52a88d2948baa8aa01891a7ea0aa8a5340b22acc3316adaac05aacc5b16b32ac0029d850148521485292852248d21484224a1a148b214852148923289234852108921489a16892928921885268892149a226852929f2148ba56a4a96a52568da36d02c8a8b0ca8ab6c5b16a8b16a8ae4a93329fe3a04a3a0423a03a3aac23a9680c8ea2096b168ea20a7a3a9623aac23a96a8c8ea2096a8c8ea20ab00aa980801a5a9da9e012a69e23a9e2b000aaeccaac002aec5aacceab0a22a4ccaa6a2ab0c5a6b = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : R 4 4 0x20c1a20c8321c832108306683292832149a20c860648320c8726818a0c8420c9a20c8520c852688321885a0ca4a7ca4838a6a868326885292182148ba3485a0c9a2149a2920d82c072169aa149a340b229cc329cc5a9cd5316c5a9cc5808ccaf78605e8605c8622816a181621815a189905486228942188ba189aa181485013a648ba7013230990400a81ad02c8a130ac5ae4a1354c5b1601b3272e0c12a0c830488b84683210830448329283a148321a83a0c9a26810a0c8420c8321483a148321683a929f20c9a2148d20c9a216a4a14832649a04086a308ea14a4a96a521685340b229cc329cd529cbc316c5a9cb329e012bb8903e8903c892409f22484240892409f2240ea24a4a249021089210902249027c8929489292842920e240a4a40a4836a5292aa0349022e9022e8baa8aa01890a7ea4b40b22aac3316adaaac5aaac5aaac5802cca9d = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : R 8 4 0x2068420681a108420681a1481a1a1da0681a0681a1081a1081a068520685a0681a061b20c832281985a83a0c11206862061fa0c8720c8a21c8820e87a0e1f2140f030092168521eb221ec321eada1ec5b16c5b16b3010ccabb81a2881a0681a06842289020691a0681a0681a0681a1881a109020691a0681a0681a188187a832921620ea4a409024690822902349027c9182e90a3090a9292b4092b0cc5ab692b1692b16aaacc03b329fe1a8ea3a1e21a8687686a4686a3a95a1a86a108ea1a86a2c86a5686a3286a328ea1a8422c1aa32190568ca1a8ca1e868749583a932460824c0ba468a2568b2568da2c8d25ad025ac3316adb16c5b16b325a0325a1caa78187081a061ba06842061b20681a06a4a061aa0681a1081a1081a6481a0681a9281a9481a928d2920e296a0a929a2068a228832929c0601320e9aa92a4a92a5a9407a94a4b40b2298c3298c5a98c5a98c5b16b300accab1 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 1 0x21084228842348423a1e21084210862108d2108ea10860708706817a1e12a340f83209a360523cb223cc4b16adb16c5b16b3012cc9a3 = true := by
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
theorem c0 : R 0 1 0x2200622005a2005220a222004a209b2208e220a2220a3220a00109d80e0327802a88020060128a00b40b228ec3316adb16c5b16b3000cc9b7 = true := by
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
theorem lower : ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10326252514968836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 13 ≤ s := MorningSuffix.exactLower CompactFront.Budget0.final
end PEqualNP.Outside.V_meta_129862__k13
namespace PEqualNP.Outside.V_meta_129862__k13
namespace Upper

def fn (x : Fin 6 → Bool) : Bool :=
  (10326252514968836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [15, 9]⟩, ⟨.and, [17, 16]⟩], 18⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper13 : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end Upper
end PEqualNP.Outside.V_meta_129862__k13
theorem PEqualNP.Outside.V_meta_129862__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10326252514968836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10326252514968836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129862__k13.Upper.upper13, PEqualNP.Outside.V_meta_129862__k13.lower⟩

