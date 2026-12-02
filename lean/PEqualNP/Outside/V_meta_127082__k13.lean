import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127082__k13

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
def target : Nat := 12934892033285289983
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
def rootClique : List Nat := roots.take 4 ++ roots.drop 5
private theorem rootBinCut : Matrix.matrixClique roots rootClique 8 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.matrixClique (rootState 8 u).words rootClique (rootState 8 u).bin = true := rootBinCut
    exact Matrix.matrixClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 32) (xs := [33,41,43]) run (by decide)
    have two : successiveDrops target 32 [33,41,43] = 2 := by decide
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
    if code < 512 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-512]?.getD 0) && edges book next width ts tail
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
  | k+1, v => if v == 0 then [] else dictionary[v % 512-1]?.getD 0 :: extras dictionary k (v/512)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ extras dict 6 (code/256)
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
namespace Upper
def fn (x : Fin 6 → Bool) : Bool :=
  (12934892033285289983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 1]⟩, ⟨.not, [11]⟩, ⟨.or, [16, 17]⟩], 18⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper13 : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
end Upper
open SixInputPrefix SixInputCompact
namespace CompactFront
def book : Codebook := ⟨[], #[0xb,0x7,0x13,0x23,0x43,0x369a402,0x2ba6102,0x83,0x259e30a,0xf,0x2b,0x31c320a,0x1b,0x2b26102,0x4b,0x27,0x17,0x53,0x369a482,0x33,0x2182412,0x2ba6182,0x2ba6106,0x103,0x1f,0x47,0x369a412,0x2b26106,0x3ba6102,0x230cb22,0x1a28b06,0xb29a42,0x2482106,0x2b26182,0x8b,0x93,0x34c320a,0x3e3a402,0x63,0x1b7de12,0x259e38a,0x1b26102,0xb29a4a,0x238b242,0x359e30a,0xc3,0xb26102,0x1b7de1a,0x3b,0x3be6102,0x1a28b0e,0x87,0x259e30e,0xa3,0xb26182,0x1e38b0a,0x230cb2a,0x6b,0x1a28b26,0x259e302,0x253cb0a,0x3249a22,0x238b24a,0x1e38b06,0x2326102,0x73,0x2326182,0x67,0x3182412,0x318320a,0x238b2c2,0xb26106,0x3367142,0x2f,0xb29a62,0xb0e38a,0x259e102,0x239e516,0x3282106,0x4f,0x239a412,0x31c328a,0x37,0x23a6102,0x2326106,0x3eb2402,0x238a402,0xb06182,0x3659a22,0x230cb26,0x1b7de32,0x249e30a,0xcb,0x2ba2402,0x1e7db46,0x23a6182,0x35df61a,0x3e32402,0x3eba402,0x31c1a0a,0x21c320a,0x3b26102,0x369a102,0x2534b0a,0x3161a0a,0x1e3cb06,0x1e38b0e,0x31,0x1b7de52,0x2124b2a,0x363a402,0x3f,0x19,0x239a402,0x218324a,0x10b,0x1e38b02,0x2ba2102,0x3be7146,0x2b9a402,0x23a6106,0x369a422,0x29,0x31c3452,0x1b7de3a,0x33df61a,0x2b9e30a,0x33df69a,0x1e38b26,0x3482106,0x369a30a,0x71,0x1e32402,0x1e3a402,0x1b3de12,0x353cb0a,0x5b,0x2ba2482,0x1e59a0a,0x1e38b22,0x238a482,0x3e38b0a,0x3b67146,0x1b7de5a,0x34c328a,0x2b24b0a,0x2516102,0x3e32412,0x183,0x1a4b282,0x369a106,0x3282412,0x328a30e,0xe3,0x32c3146,0x3228b26,0x33671c2,0x2ba630a,0x2104b22,0x1b7da0a,0x3ef2402,0x253cb02,0x218320a,0x3b26106,0x3534b0a,0xd3,0x1e5b69a,0x2124b0a,0x34c2106,0x369a182,0xc7,0x1b66102,0x318b24a,0x2514b0a,0x248324a,0x2b29a62,0x57,0x3ba6106,0x2104b2a,0x3b26182,0x34c3146,0x1b24b0a,0x15,0x337de1a,0x3b67142,0x2b3cb0a,0x31c3202,0x3aa2402,0x3659a2a,0x1e3cb0e,0x2329a4a,0x3161a2a,0x1b26106,0x2534b22,0x318324a,0x3a28b26,0x1e61a0a,0x51,0x69,0x1e7db4e,0x61,0x1e3cb0a,0x2582106,0xb29a02,0x3638b0e,0x238a412,0x1b61a0a,0x3632402,0x35c320a,0x7b,0x3249a62,0x2514b2a,0x59,0x2ba2412,0x230cb06,0x359e30e,0x1b7da02,0x259f61a,0x3e3a412,0x2582412,0x3582106,0x338b24a,0x3b7de3a,0x3326182,0x3326102,0x2516402,0xb0e102,0x239a482,0x2b9a482,0xb3de12,0x2104b0a,0x3366102,0x33e6102,0x1e59a22,0x248320a,0x3ea2402,0x1ba6102,0x2524b0a,0x239a102,0x3326106,0x9b,0x3249a2a,0x113,0x1e3a482,0x32c3452,0x36df146,0x3367146,0x3eb2412,0x1e59a2a,0x3be6106,0x2b06182,0x230cb02,0x253cb2a,0x3659e3a,0x3b7de1a,0x25,0xb29a22,0x2514b22,0x34c1a0a,0x3638b0a,0x1b4da0a,0x32c2106,0x359e302,0x1e59a02,0x25a6102,0x2b22402,0xb26122,0x2181a0a,0x250cb22,0x358b24a,0xd,0x344328a,0x31c324a,0x3ae3442,0xb29a52,0x1a28b16,0x3249a42,0x2534b2a,0x31c2412,0x369a30e,0x34c324a,0x339a412,0x238b282,0x1b29a42,0x1b29a62,0x359e38a,0x338b2c2,0x253cb22,0x1b24b2a,0x2524b2a,0x34c2102,0x338b202,0x3ea6102,0xa9,0x2baa30a,0x2ba8b0a,0x2b22412,0x1e71a0a,0x31c2102,0x2baa402,0x3e9e30a,0x1a4b28a,0x368a402,0x49,0xb22402,0x339a482,0xb3de1a,0x2b22482,0x33e7142,0x1b25a0a,0x1b49a22,0x359e102,0x3e61a0a,0x339a402,0x143,0x123,0x3659e32,0x3659a62,0x65,0x3effaaaba6106,0x3ef3aaaba6106,0x3ef369a482106,0x1e32482,0x33df452,0x2b29a4a,0x3514b2a,0x35df20a,0x1b7da22,0x1b7da42,0x35,0x3e7da28b26106,0x3e32482,0x1b29a4a,0x3b29a62,0x2b0e38a,0x3632482,0x33df65a,0x3e73452,0x253cb0e,0x1d,0x3a28b0e,0x338b282,0x3329a4a,0x2514b02,0x5f,0xab,0x2ba2182,0x1b65a0a,0x3ab2402,0x2526102,0x3ba2102,0x3bdf61a,0xb21a4a,0xb22482,0x249a30a,0x3e38b22,0x2329a42,0x2b26122,0x2182402,0x2182422,0x2536102,0x3ae2402,0x2536402,0x1b67102,0x3bc1a0a,0x2b22102,0x3461a0a,0x319e30a,0x239a182,0x2b26112,0x1e32412,0x230b2c2,0x2125a0a,0x243cb0a,0x2516302,0x3561a0a,0x314328a,0x3141a2a,0x3ef3452,0x3be71c369a412,0x3be73df69a412,0x2b9e516,0x2ba6516,0x39,0x3b671c369a412,0x339e516,0x3e71a28b26106,0x1b67146,0x3a4b282,0x363a422,0x1b67182,0x3e3a482,0x3471e3a,0x219e30e,0x33df20a,0x259e402,0x359a30a,0x3b29a22,0x3b29a4a,0x338b242,0x3228b0e,0x1b29a22,0x1e73452,0x6f,0xa7,0x8f,0x2ba2106,0x2b9a412,0x21a630a,0x2ba4b0a,0x1b4cb22,0x1e71a22,0x2b9e102,0x2b9e302,0x2bb2402,0x3e3cb0a,0xb0da0a,0x25b2402,0x2b9e38a,0x3aa6106,0x1e28b06,0xb22412,0x2ba6412,0x1b67142,0x2322412,0x324b69a,0x210cb22,0x230e102,0x3165a0a,0x3af2402,0xb2630a,0x21c1a0a,0x3141a22,0x1e49a22,0x2ba638a,0x2389a22,0x1b4da22,0x353cb02,0x34c3202,0x359a102,0x3e3a102,0x233a402,0x232a402,0x2b2a402,0x3a22402,0x2532402,0x1b0da0a,0x348320a,0x3141a0a,0x1b0da4a,0x3e9e30e,0x1e59a4a,0x2b9e30e,0x2321a4a,0x3a26106,0x3626102,0x3e73442,0x1e73442,0x2322402,0x3663442,0x2322482,0x239a106,0x320cb22,0x3e26106,0x2122412,0x3632102,0x359f61a,0xba6106,0xba6182,0x239f61a,0x233a412,0x1e34b06,0xb35e12,0x2534b02,0x3161a02,0x2b25a0a,0x2b3a402,0x2121a0a,0x2161a0a,0x364b28a,0x258b24a,0x348324a,0x2181a4a,0x339a102,0x3226182,0x328a402,0x3226102,0x1e26106,0x3e9a402,0x33c1a0a,0x1b671c2,0x3aa6102,0x3121a4a,0x3626106,0x1e26182,0x35c1a0a]⟩
def extraWords : Array Nat := #[0xffffffffff00ff00,0xffccffccffccffcc,0x3333333333333333,0xfafafafafafafafa,0xa0a0a0a0a0a0a0a0,0x33003300330033,0xc0c0c0c0c0c0c0c0,0xcccc0000cccc0000,0xb3b3b3b3b3b3b3b3,0xcccccccccc00cc00,0xfff0fff0fff0fff0,0xffffaaaaffffaaaa,0xffccffccff00ff00,0xff00ff00ff00ff,0xcccc8888cccc8888,0x5555555555555555,0xaaaaaaaaaa00aa00,0x8888888888888888,0xf0f0f0f0f0f0f0f,0xeeeeaaaaeeeeaaaa,0xfcfcfcfcfcfcfcfc,0xf0f0f0f0f000f000,0xcc00cc00cc00cc00,0x33003300ff00ff,0xf0f0f0f000000000,0xffff0000ff000000,0x3333333333ff33ff,0x5555000055550000,0xfafafafafa00fa00,0xff00ff00000000,0xff33ff33ff33ff33,0xff00ff,0x3030303030303030,0xbbbbbbbbbbbbbbbb,0xf0c0f0c0f0c0f0c0,0xffcc0000ffcc0000,0xffffffffcc00cc00,0xbabababababababa,0xffff0000ffff,0xf5f5f5f5f5f5f5f5,0xb0b0b0b0b0b0b0b0,0x3333777733337777,0x505050505050505,0xf3f3f3f3f3f3f3f3,0xffff3333ffff3333,0xa0a0a0a0a0a0a0a,0xaaaa0000aaaa0000,0xcccccccc00000000,0x3300330033003300,0x33003300000000,0xaa88aa88aa88aa88,0xa0a0a0a0a000a000,0xafafafafafafafaf,0x5050505050505050,0xffffa0a0ffffa0a0,0xfffcfffcfffcfffc,0x3232323232323232,0xffeeaaaaffeeaaaa,0x32003200320032,0xcc00cc00cc00cc,0xffffffff,0xfafafafaaaaaaaaa,0xfafafafafaf0faf0,0xfafafafafaaafaaa,0x505050505ff05ff,0xffaaffaaffaaffaa,0x5f5f5f5f5f5f5f5f,0xaaaaffffaaaaffff,0xff00ff0000000000,0x3333333300000000,0x8080808080808080,0xfff0fff0ff00ff00,0xc0c0c0c0c000c000,0x3330333033303330,0x3333333333003300,0x3f3f3f3f3f3f3f3f,0xff30ff30ff30ff30,0x4c4c4c4c4c4c4c4c,0xffc0ffc0ffc0ffc0,0x3f003f003f003f,0xaabaaabaaabaaaba,0xb3b3b3b3b3ffb3ff,0xb3b3f7f7b3b3f7f7,0xffa0ffa0ffa0ffa0,0xffccffcc00000000,0xffccffcccccccccc,0xa0b0a0b0a0b0a0b0,0xcfcfcfcfcfcfcfcf,0xff00ff00ffffffff,0xfa00fa00fa00fa00,0xffff0033ffff0033,0xa080a080a080a080,0xb3b3b3b3b333b333,0xf000f000f000f,0x8888cccc8888cccc,0xaa00aa00aa00aa00,0x33333333ffffffff,0xecececececececec,0xccc0ccc0ccc0ccc0,0xfaf0faf0faf0faf0,0xffffffffaa00aa00,0xf000f00ff00ff,0x30003000300030,0xaabbaabbaabbaabb,0xf0f3f0f3f0f3f0f3,0x1313131313131313,0xa2a2a2a2a2a2a2a2,0x333f333f333f333f,0xfeccfeccfeccfecc,0xa0b3a0b3a0b3a0b3,0xffb0ffb0ffb0ffb0,0xffffb3b3ffffb3b3,0x3333ffff3333ffff,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xeeee0000eeee0000,0xfcccfcccfcccfccc,0xfffffffff000f000,0x33003333333333,0x330033ffffffff,0xaa88aa88aa00aa00,0xcccc0000cc000000,0xfffcfffcfff0fff0,0xa0b3a0b3a0ffa0ff,0xaaa0aaa0aaa0aaa0,0xaaaaaaaaa0a0a0a0,0xeaeaeaeaeaeaeaea,0xc8c8c8c8c8c8c8c8,0xfcfcf0f0fcfcf0f0,0xffccff00ffccff00,0xcccccccc88888888,0xccccccccc0c0c0c0,0xfaaafaaafaaafaaa,0x3300ff003300ff,0xbbaabbaabbaabbaa,0x3737373737373737,0xfac8fac8fac8fac8,0xffc8ffc8ffc8ffc8,0xa0a2a0a2a0a2a0a2,0x37003700370037,0x133013301330133,0x537053705370537,0x88bb88bb88bb88bb,0xb300b300b300b300,0xffb3ffb3ffb3ffb3,0xb3b3b3b3b300b300,0xb3b3b3b3b3a0b3a0,0x333033303330333,0x333333333f3f3f3f,0x3333333377777777,0xfffcfff0fffcfff0,0xaabbaabbaaffaaff,0xf0f3f0f3f0fff0ff,0x32323232fafafafa,0x33303330fff0fff0,0xa0b0a0b0a0f0a0f0]
def fu9d0 := pageBank extraWords 12 1 8 #[0xff]
def fu9d1 := pageBank extraWords 11 17 14 #[0x2ffc2ff13fc8bf1ffc5ff43e90fe0fd83fe4fb93fe3b78efe9efbd7e,0x17f]
def fu9d2 := pageBank extraWords 10 97 24 #[0x780ede0006fe005efe4e013e4e0bbe4e02be4e04be4e07be4e05be7a0b7e7a027e7a047e7a083e7a077e7a057e00207e,0x2bfe1c015e1c0bde1c02de1c04de1c04fe1c089e1c08be1c07de1c07fe1c05de1c05fe1c03fd001e7e3c0e5e003cfe,0x4203f626016e260bee2602ee2604ee26017e2602feb013ee2608ae2608be2607ee6a13ee2605ee2603fd002efe5c13ee,0x71be0601761603f60602f63e03f60803f606017e0003fd1603fe0803fe1003b60e03f60a03f60a03fe2003fd0021fe,0x20017a200bfa2002fa2004fa5010fa2008ba2007fa20017e2002fe2007fe2005fa001cbe3810ba0036fe6c10fa004cfe,0x1ffe00597e08017f0802ff0028fe0058fe10013f1608bf1607ef0e04ef0e017f0035fe0044be0a017f0a02ff0043fe,0x4015f]
def fu9d3 := pageBank extraWords 9 170 33 #[0x4e0b03d72703812b9381c027c9c0a013e4e05015f3d02009f9e82c107cf416076e7a0702373d02809f8008004bc0040047e0020041f001001df800800afc0040037d,0x3c01fabc0701379e0380bbc00781e5e000600af000001bf4001809fc000c05fe0010037e800981bf40178117c00bc07ee005e01fea701004793810027c9c0802be,0x4c077e8e0180574701007fa380a03fd0021077e800f011f80078107c003c077e001e02bf000f00df4f03808bc781c081e3c0e03af1e070157800f009fc007805fe,0x5c1301770015805f800ac05fc005607ee002b01fe800f83b74701002bc380802de1c08008f0e0582278702c0f9c380e04ce1c0702770e0380578701402bc380a02de,0x260800971305822b89820027c4c0e016e6a1300b7350980bb8981402dc4c0a02ee2603017a9301805f49820076a005c017e002e017f002c0bbb800b807fab826016e,0xa03017b1f0280fd8280c02fc000a03fd004301fe900180bd4800c02fa003803bd003601fe8010805f9080c02ec4c04014e260400b7130200bb8980802bd6026016e,0x80300bb040180bd8f81007ec0006017d000b01fe8401805f8001007fa005003fd1003009b0b0400ed8581c07cc1c0803e60e0300bb000480fd800d407fa14060176,0x3810009d1c0800ae8e0400f74006c017e0036017f3608005e9b04005f400004efe004c05f70026013b8013002fc00e2013e007105df030100558000c05ea009a03f6,0x501000bd280800be880200274401608ba200b03f51003813a8801c02f44004015e200700bf1002805e8801405f4003804ba00280e5d000e004f80070057c003807be,0x5903bf0000027f800d402fc006a02fe0044009f002200af801100f7c1404015f001f02ff002c815f80000bf7c0086017e0043017f100100568801002f4400802fa,0x110097400004dfe080200af800f813f8016408fc0050017e0028017f002c005f80164107c1c08016f]
def fu9d4 := pageBank extraWords 8 113 41 #[0x36037e801303005740000b80dfa00005606fd00bc0801dace04010047a703810025d381404011e004004012f002003811b801001404bc008006025500400401be80200280df40000ac40fa000040065d,0x210f3ebc0e038113801e01007ea00f00a03f500781e022f003c0f0157800001802ba001808015e000006027e80001401bf40000d40dfa00180a015e00000602fe80002181bf400801802ba00003806bd,0x560300be802b0380f940001341dba007c1c04dd380e0400a7000007027f400f8380bba01301c015d38080300ae9c05018057401083802ba00003e1e5d003c070237000026079f400f01006fa00780a037d,0x6c03017a803601805f400013807ea981004014ed4260200a72605010053930180802aa9820060135005c0200af005817005b801700c05ea00b806017db8260200a7002b010057801581c02dc00ac0602f5,0x803017a80280180bd400200c02fa00a006017d1c080300b3000901805d801a80c05ea00d406017d14060200ab00050180bd400280c02fa010c0602f500860300bea003010055400e00c056a007006013d,0x400a0200ad001c02004e800e010057400a038013a00501c015d001c010047800e01c027ce04004011a702007009d0036010057b60800802b400009c02f600004e00bf004c02005b800180802aa200c040156,0x8804015d0028010057802c81c08dc00001202f600001f04fb000004805f800000013fa00d404015e008802008f004403804f800017c09740000be013e00860200af2004010056a80800802b4801c08016a,0x11008013a]
def fu9d5 := pageBank extraWords 7 41 42 #[0x28030057400d40c015d00060280574010c0c015d001c030047400d80c015d00002701bd400b80c015d002b0300574000040097d400401809550014060255002b100097400ac40076d0020030117400800c055d,0x50030100555a80c0401550a030100556180c04015538030100455b00c040155004e01805d5700c04015556030100555581c060165000e0480574007c3c045d00000f025f4007c3c055d00001e027d4001808015d,0x2201004011a0009010055800001202f5000004805f4017c08013a38040100469407004011a004e0100558200c040155]
def fu9d6 := pageBank extraWords 6 3 33 #[0x90100556701802aa80120255]
def fu10d0 := pageBank extraWords 12 1 8 #[0xfe]
def fu10d1 := pageBank extraWords 11 24 15 #[0x8bfc57f827f19fee7fdcbf987f08be11fc5ff83ff2ffec1fc17f897f03fd,0x197c05f80ff75fee9fc2ff817f42fe]
def fu10d2 := pageBank extraWords 10 160 25 #[0x1901feb980ff4c007ea1003bd1701fe8380ff48807fa5e03fd6001fe8280ff44807fa0046fd3101fe9080ff4000dfa0c02fd,0x30fe8180bd430077a5a03bd0300be81807f5d407fae803fd0b01fe8180bf50807fa3e03fd4501fe8a80ff41007fa5803fd,0x500ff0280bf9500bfc8a05fe1902f731017f8c00bfc1005be1702ff2104be84809f424017e12017f09022f8480ffc0047fe,0x407f17813e8bc02fc5e02fe2f03ff001fff8cc05fcc008be6003ff02813e82c0bdc2a05ee05027706016f8dc0b7c0a017e,0x700ff3a01ff82c0ffc0e02fe4f03ff2101ff9140ffc0e04fe1903f74081ff8200f7c2e07fe1100bd00047e84402fc0011fe,0x15045f41822f820097c3208be73045f0018ff98c17fc2e02de170aff0b813f85c117d0404fe0b03f703813b8300f7c0e017e,0x437f00217f8c002fc600bfe30027f0003ef820027c1001be75045f04005f82c117c1608fe08015f42022f908117c8a08be,0x43ff2d013f85802dc2c017e1900bf0c80bf80047fc4602fe7200bf3902ff800297c0076be0a00bb0002bd82802fc000afe,0x2b7f00157f890057c004ffe42065f0a805f85405fc8415fe003bff06012f81002fc0801fe04017f22813f8007dfc0064fe,0x200af0100778001bbc18013e003c3f00095f800cafc34013e0c05df05805f80091fc1802be0200bf1c00bf82c05fc000dfe]
def fu10d3 := pageBank extraWords 9 393 34 #[0x60200bf400d206fd000c81bf4004606fd000401af4002e06dd000381bf400d006fd001781bf4006606fd0003017f4180a02fd000901bf4000032fd003381bf4000066fd,0x1e7f4000018dd000c03774000018fd000300574000c01dd060100574003e06dd000601af400b606bd0003005f4007006fd000581bf4004806bd000a81bf4000c04fd,0x1888bf4c406015d310200ff4c40a03fd00000e7f4007204fd210180bd48406017d210280fb4006221fd0035017f4000096fd0000143f400a007fd0044022f400007afd,0x190280fb4c00a03f5080280ef45c0a03fd120200fe4480602f51201805f4481003b5002380ff40096017d0023005f4008c0bfd0023013f4008c05fd000012bf400940bfd,0x3f80ff4cc0602f5003580ff4140602f50b0280fb4540a03ed050200fb4300a03bd370280ef4b40a03bd0501805f4140601fd050180bf5500a03fd1f0280ff5140a03fd,0x701805f4200e03b5220180bd48806017d004480ff4004c03fd000480ff4005203ed001480ff444060179000880fe44406017d000880ff4010003fd2f0180bd4bc06017d,0x500fd4010c03f5004280fd4c0060175300580fd4c00803f5000780ed4200602b50801804f42c1003bd080200ef45c0602d5170200ff41c0602f50b0380fb41c0803ed,0x2d0200ef41006017d0401807f4100602fd1f0200ff5140803fd001f00ff400c803fd004380ff5680803fd2c01805f45806016d1601805f46406017d000a00ef428060175,0x2c0200fb40c04015d0c01804f4b406013d003c00df4004a037d003280df46806013d0c0580ef4b41603bd0b01805f4009003fd420600ef4009a03fd1501805f4300803bd,0x2d0180ad40c040175000180bd4e00602f50b0180bd4001a03f5002b00fd400aa03f5240180ad4540602f5003b80fd4100602f52c0180bd4640602f5230180bd4b01603ed,0x30813f400c205fd0000263f4000097fd000d805f400001bfd1b05005d400360af5220200fe4011203f9001300fe40c040155030100754001a03d51f0180b54300602b5,0x120200be8002812ba1204012e8480e04ea120100578481002b61204004f8480e017e120401ed8008e017e002380bf8011404fd00001b3f400d80bfd00000aaf400c20bfd,0x3002805f8001e05be0b04016b8541005ae0802804f8200a02be170a817b85c0a02de1704016f8001205fd1102805e80068017e340b005b8d022017a002e00bf84808017a,0x1a02804f8300a02be370280af81404017e0006817f800ac05fe002a817f8900a02be1602805b8640a016e190280bb9880a017e0a02805d8001405f60a02805f8001405fe,0x620280bd82c0a016e0024017b8e00a02ee0b0280bb8540a016e150280bb81408016e050200bb81404015e050100778001a05de540280b78300a013e3702804f8004a057e,0x8822e8440e017a110100578440e017e2f02005e8bc0802fa2f0100578bc0e017e330200be8cc04015e001988ff800f60dde0c02812a81408017a050200be8002805ba,0x781ed82c1007ae0803812b8200e013e1703813b85c1007b60024805f9242c016e4905005d800920af6001608bf4000009fd1101005684408017a3f08805e84410013a,0x1f01fb800c807ee5a03813b81c04015e4f0380578300e013e001281df800ca077e1a03804f81c08017e1603805b8640e016e000a01efa040e017e0a03805d8001407f6,0x6305822d85c0802de000b852f85c1004be8202005f8301607ae0b03805b8001607ee002401fb8300e04ae0702005b81c0801ee0003813b81c0802ee4f03813b9140e04ee,0xb04004f8009008be1504004fa0c10013e0802004f8200802be0032022f85810012e1604004f86410013e0a04004d8001408b6003e004f9f0140136003e02ad800c608b6,0xa02005f8001404fe3002005f8001e02b60007804f8001e0bbe002103ef8001e04be150400ad800ee08b608010047a1010011e003c020f8004a083e0032820f8013208be,0x11813b88c0802ee2301005780046017e000a004f800280bbe000a00af8002a14be003b004f800ec0bbe0a0100558001402d60d0500558001a0ad60a02005d8001404f6,0x46013f8009e04fe0036813f8007e017e0020005f8003a017e001f005f8007c02fe0045813f96808015e1601005385808016e400b005b85804015e19010057800460bee,0x240100478009e015e001d00af85404015e040100578100401de0006813783008013e0012811f86808013e0c0200af81004017e0006813f800ac04fe002a813f8900802be,0x3004011e0012809786804011e3801005782c04015e002400b78001a015e003e83778001a0bde]
def fu10d4 := pageBank extraWords 8 445 42 #[0x1203013e400480c015d00120401ad400008e06fd000019005740000640d5d000019013f400006405fd000019061740000003bfd00001d813f4019c0c015d006703017b40000cc08bd00003301fb40000cc05ed,0x1503017b400180a04ed0006028057400180a01dd0c05010057401500c05dd001f030177400300c05bd003703016f4016c0c05bd000602805f400900c05bd001903017b400200c05bd001703017740000b806fd,0x170301374001c0c04ed0007030057401a00c015d00002881bf400440c01590011030057400bc0c015d003303013e400cc0c015d00003701bf40000ae06ed00002b81bf400011a06fd003803017b4002c0c05ed,0x5b03012f4001808017d002403012f400007c06fd0069030057400580c014d0016030057400640c015d002303013b4008c0c015d00000a01af400280c015500000501b5400001e06b50008030047400200c04bd,0xc0300474016c0c011d0000128197400680c011d00380300574002c0c015d00002401b7400900c011d00002681b7400007406bd00150300574001808015d00060200774301004015d001f030137400300c04bd,0x3e863740000300bdd00000c0137400601a04dd00000c013f400013618dd001805005540000300ad500004d063740000f618dd00000c0177400601a05dd00000c017f401a00c04f900002881be401a40c04ed,0x6a0280bd401a80a017d000048013f4000082017d000047813f40000a0015d000028013f401400e04ed0050038057400011c04fd008804004740000f404fd00003d017f40000f204fd00003c817f4000030015d,0x3111013e400c444015d000018827f5881006015d620501805740000009cfd00001c832f4000072017d003902005f400007205ed000010827b5080c04015542050180b95081406016d0031108057400c44205ed,0x24030100554902006013500470180bd4011c06017d004b0100554012c08017d000025829d4012c0a017d004602005f400008c0a75004602805f40000009dfd00002500bd40000940cbd000025005f400009405ed,0x140501805d400280a03f5600501805d4003c0a03b510050180ad4401406013d2e050180b548814060179003401805f5a05806016d681101805e401700602f524040180bc400502403b1240401805e490200803b1,0x550280fd520140602b532050180b94581406016d00480280fb401340a03ed2a0501805b4281006016d0a030100574601406013d6e0501804f5681406013d00250280df4d01406013d2c0501805b4c81406016d,0x70050180b9458140602e52a050180b9428100602e50a030100554280c0401d5000d0280f56a0140602d53e050180b5460140602b56e050180ad568140602b50a0301005d400140602f5000d0280fd401580a03f5,0x2901805b401bc5203ed002901805f4880c040151220401805e5f84406017922030100555780c04015566040180bc5980c040155007b0680f5401ac0602f5006b01805f460140803a900140280ee400980a03e9,0x100401804f4b8100602d50e040180b94380c04015500140380ed4381006016d16080380e94401c0803a5100701804d5100c04015500260180bd4009806017d00090180bd4002406017d00290180b9400a40602f5,0x4001805f4007406017d003e01805f6d01006015d2c0401805b6005806016d001401804f45010060175000a0200fd58010060175000f01804d4003c1603b500420780ed4003c0803b51003010045440100602b5,0x6d0200fd400f80602f558030100554b00c0401452c030100554c80c04015546040180b95180c04015500140180ad5601006016d08030100574601006013d5a0401804f4009408037d340401804f400fc06017d,0x4803010045401340602d5003a0180ad4a80c04015508030100554200c0401d5000d0200f54f8100602d518040180ad568100602b5080301005d400100602f5000d0200fd401580803f500550200fd520100602b5,0x440401805e400980602f1002601805e400a44c03e958040180b94600c0401155a030100454000c04015500250180954d00c04011570030100554580c04015500480180b540034060155007d0680f5400341603d5,0x210aaf400005404bd000015016f4006c04015500000d80b54006c1a015500000d83754006c08017d00000d813f4d828080175001b05013d4006c0a017d00000d817f4d8280a0175001b05017d510100602f1,0x68110100568017004015e000000247f4901004015a001409004e8902008013a240702005a89020040116240803804d8011c04015e008a02005f40000d808b5006c05822d400005402b5000015004f40000540bbd,0x48050100478b01404014e320501005385014040156000a0280b5868280a0156000d0501758003c0a02b6000f02804f8a8200a012e1005010047800240a02f5000902805f4881404015a00340100579a05804014e,0xa04010056800542805aa001402804e800500a02ba000f02812a8005c2805bac4050100559c01404014e16050100538a81404014e0a040100538601404011e6e05010047800940a025e3405010047800340a015e,0x4822f400002e09fd000049027f400005209ed22040100569f84404015a220702005a9f8440e016a5e040100569981004015a003311813a800cc46015e00003700bf4601408012a18050200aa800e80a02ba,0xa827b400001204ed000038026f400001809bd00001b826f400005a09bd000004805f400001201fd000000027f400001202fd000049827f40000a809fd00000f827f400008a09fd00000c827b400006009f5,0x1403804f8501c080166000a0381398003c1607a6000f03804d8401c08012e00170a01ed8b8200e04a6004902005b8012480016e920a020059801241404e6002c1100bd400b044017d00000480bd400001609ed,0xf0100458003c0802b6000f02004f8a82004011610040100478381004014e9e070200538601c08012e000702005b800940e046e340702004b800fc0e016e004003805b800740e016e003e03805bad01c08014e,0x1d010057800003a1a3e003e0100578022c08015e2c04010053a005804014e46040100538008c08016e00140100478005428013e1404010055800280802d61a0a020055800341404d600000e829d800003a0a7e,0xb04404e900150a00ad800e804011e18040100478009408025e34040100478003408015e48040100478023008015e004f020057801b408015e003f0100578010004015e]
def fu10d5 := pageBank extraWords 7 280 51 #[0x2e01802ba002406020056400481006008a800011c0c015d00001901002ba000032068117400000032052a80000c80a015d0000190340aba0000320c011740000641802ae800000076015d0000000ec197a00003b02005740000003b02f680338180a014d,0xc03014023a006e060280474016c0c05008e80000940c055d001a03014023a004806028047400580c0500a6800c8180a014d000a0301402aa00000a030175400001e0602da80040180a011d00110301402b2000034030057400d02c0600a6801a0440c0159,0x3f0881802b200660602005640000dc0600ae800015ca206e900002b818029a00006f2b81b340000ae0600ae80002340c015d000c03014095200003a03016e40000280602dc80001440c05e9003803014029a001606028053400540c0500a6800301408014d,0x1f81802ba000040030057400003a0600ae80000f80c015d001603010029a0080160300534008c0c0400a680000500c011d000a0301002aa00000a030135400001e06008a800003c0c04b5000803010023a000e0602005340000a20600ae8008818080159,0x180501002aa00001805013540000007e0c6e80000013c18cd00000c01402ba00300a02805540000300a02ea803401808015900002881802b200d206020053400007406008e800601808011d005b03010023a000025030117400680c04008e801201808011d,0x1082405ca00002104805b50814060200a280188840a014d006a0280802aa00009002005740000820200ae8000000821a3d00000010414ea00000020829f40000820700b6800023c08015d00002801002ba00a007020053400011c0400ae800006008015d,0x470180802aa00960401005540000960a023a80258140401550000258280aea00004605011d400008c0a02ba80001280401550000001281f6a00004a02805b400c4440400ac80000c412015d00001c830027a0000001c83ed40000720c02d480000e40a016d,0x250280c04aa680a03010045400340a0300aaa40280c0401152c0501808028a640a030100514003c0a03009a880280c04011522050180802a20068030100555a058060200a2b40880c040151005c0180802aa48080301005440050240300989204010060131,0x18050200c05420074050180ac400500a0301588c0281006012900140280c0272001e050200e8400980a0301708013014060169700501808028a2c0a030100514a814060200a2850200c040145180501808022adc0a03010045568140602008a800280c040155,0xe868067a00001d0500dd4003c0803009a880200c0401150e0401808028a00280701804d4401c08030092801300c04015500090180802aa005203010051401bc52030162801480c04015522040180802a2fc220301005459810060200a8803580c040155,0x180401808022ab4080301004540010060200aa8012810060255340401808022a001a04018055520100602008a8036810060155003f0180802aa00800301005540074060200aa801f00c0401552c0401808028b002c0301005151810060200a2800a00c040115,0x1b0200802aa00001b0200b54006c1a0400aa800006c1a04d500000007436fa00001d0d829d4006c0a0200aa800006c0a02d5001b0681402aa00001b06817551010060200a8801300c04015100291300c05c200522601805a56010060200a2801d00c040115,0x3700802ba300a04010042800e80a02008d000a8500a012a0014028080234001e050200a88003c0a040095000781404011600090280802aa000000488057400005402008a80000a80802b5000015010027a00002a02812a400005405015a80000a80a013d,0x502402ea00000005027d40000600900ba80000241002b5000004820027a0000170480b540000009500be8000000ba017d00002e85802da0000004a005f40001240900ae80000a41202e500001482402da00001104805e40000ba1100bc8000000fc0ddd,0x582402da00000024027b40000006f04f680000009a09ed00000a82402da00000902005b40000120200ae80001c012013d000006024027a00003704804f400005a09009e800000012017d00000009412fa00001a04804f400002c0900b6800006412016d,0x480803aa000000068275400012609016a80001501202d500000f82405aa0000700480ad400001809015a80000dc1202b5000016824056a00000901005d400000009017a80000001a09f500000015813ea0000002a827d400004809015a80000641202e5,0xe83414ac001e04010045800003a1a0397000007414076600002487414cc00582201005540000000029de8000000a4017d000000000a5fa00005205005d400000052057a80000e01202e500000582405ca0000150480b940000120401728000024040155,0x2c1101005c200582202005a400001809025480000002809b900000009813d2002a14010045800003a1a010f0000074140256]
def fu10d6 := pageBank extraWords 6 80 57 #[0x3a0a032a80001e0602004540005728818029200c030140801090000e80c05008c8000280602804640000f030140942000288180a014900003c0c05008a80000032050115400000001f864ba000000c8140555000000760c008e800000001d83ed4000001d8300b52000000ec0a014d,0x1d0140602008880500a03010044401e050200c02420260280c040141000000720f009a8000720c02804a4000001c83c0b4200010824040145000000821a010e800000410500954000002083414aa0000010434072d000000820a03b2800000492082994000000e86014aa0000007434061d,0xba0200aa8000ba160100514000004a00802aa00014824040145000044120200a88000ba11010054401e05020080204000150100401150000a80a0401508000540502004a40002a02808022a000000743602550000003a1b06aa80a44c0301005040001d0d00c042b8050200c040101,0x2c120200a280002a0901005140000902008028a000380240401150000301202008a80006e0901004540002d04808022a000000240401550000004a09012a800034090100454000000682402aa00012024040115000058120200a28000320901005140000904008022a00000254040155,0x16088080200a08000000029812a40000c048100542000000e81202b1000000280901588000180902004a4000000a0240272000000981202e10000004c0900b4800000002980ad4000000014c027a000001480401550000000052016a80000052068055400000001481baa0001c024040145]
def fu10d7 := pageBank extraWords 5 13 50 #[0x14c0802a100005302004a4c04810040101007409010044400a024040111004c09010050400014c040115a80a04010040401c83c0a01213c0c0502004040000ec1e011500760c02804240000ec1e05a1]
def fu10d8 := pageBank extraWords 4 2 42 #[0xa6040100405d83c0a0101]
namespace Lu9d6
def R := chunk book fu9d6 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu9d6 i n := chunkSafe noNext ok
theorem c0 : R 0 3 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Lu9d6
namespace Lu9d5
def R := chunk book fu9d5 fu9d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu9d5 i n := chunkSafe Lu9d6.safe ok
theorem c0 : R 0 4 0x80005401358148080540560814 = true := by decide +kernel
theorem c4 : R 4 4 0x80005566005e71b028afc0540400014 = true := by decide +kernel
theorem c8 : R 8 4 0x409024090240981c093760500645020780010030000a = true := by decide +kernel
theorem c12 : R 12 4 0x2000140020099c0a40800814 = true := by decide +kernel
theorem c16 : R 16 4 0x2008020203d00401ab81e0010000a = true := by decide +kernel
theorem c20 : R 20 4 0x800054015b014802028000f000 = true := by decide +kernel
theorem c24 : R 24 4 0x20380e0380e0380e25c0b038032280c3c000822010290000a = true := by decide +kernel
theorem c28 : R 28 4 0x200014002000080a40700014 = true := by decide +kernel
theorem c32 : R 32 4 0x236c0ea3b83039001e587c841b2a5956e03c8dab800614880020793400a = true := by decide +kernel
theorem c36 : R 36 4 0x8aaa78520d88019400a2900a2583414635c8c9d91d854103c = true := by decide +kernel
theorem c40 : R 40 1 0x567ab437c957d0683c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (appendSafe (cs c24) (cs c28))) (appendSafe (cs c32) (appendSafe (cs c36) (cs c40)))))
end Lu9d5
namespace Lu9d4
def R := chunk book fu9d4 fu9d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu9d4 i n := chunkSafe Lu9d5.safe ok
theorem c0 : R 0 4 0x31dace02016f39462880a36a421294621105144055980979c5110ca3144420306e8123a80e21e1a0300e21802038329580c028ea0484a0380e038860080e218ea038860323101405014470140f0142301c0508c0701423014040000301c0501c0508c0f01405c2e3f01c0508c0703c0703c2301c0708986 = true := by decide +kernel
theorem c4 : R 4 4 0x200a700100e420174f8342848d3c8054846d0941a11a008029c002210129b90a0d0b50142701405014090142701c0509c0701427014050240501f0f7e407014260200b01c0501c0509c07024070242701c0709986 = true := by decide +kernel
theorem c8 : R 8 4 0x8020082214be2018e21485208852d9c82458220180208822028020f1b9000514e4557b6a35f51d0685a9ae4692af4c6350bd60d0a1004074e4553dd7d5a4910685a = true := by decide +kernel
theorem c12 : R 12 4 0x546302c0d0282c80a028520280a02802028531680a0280a0080a14bfa14adefe85202802da98c0803a0280891440118db10340b03040f7cc350b42d00035 = true := by decide +kernel
theorem c16 : R 16 4 0x36008c60081a0881a020959024630140c04c010304a8120481204882048020481e20aa204aa20481c0b80204882cc0280f8823281200897528ca2080a042810240805c0902c4903c0d0246f0340b0240b1240164c0b0340b50409500e6 = true := by decide +kernel
theorem c20 : R 20 4 0x108c60081a058181bfc017cc2d02c2d10040e8c6db86a0605900400004550a54f100190685a = true := by decide +kernel
theorem c24 : R 24 4 0xc52d6bee38b5afa05023405014058a4291c5ad7ddf4090648020a8020082a008020a8020482a0080a0a802008020083a008120082a028020a802000341080a0081200802258f202810c340000c5403d6f53d9906850 = true := by decide +kernel
theorem c28 : R 28 4 0x20280a0580202832028160080b538360280a4cb22059320580e0283202814785a52cc710ecb302c2411af182e0803d0141008c1704032 = true := by decide +kernel
theorem c32 : R 32 4 0x22b876978927da5afa08d0140502c0117c0502c0106c05304ad3ec053edfd02cc102c070140a3722c80a080520b82202816248160b8083c459014070440409411644170440a09878 = true := by decide +kernel
theorem c36 : R 36 4 0x26d80abf9b60281602c8605afe3c8081010536c0501e2b644db8ac790282a0686e80a0280a0280a0580a1d80a028160080a0c80ac1b2205b06008160380a0c80a0520900401004010041d004090041501401004010041102c05004050040b004000902901401024010140150c050015e = true := by decide +kernel
theorem c40 : R 40 4 0x8027992a97c86dea020d0a1504e00af2388e20080a040460081439ca008761d8030106f01405014050140b0143b0140502c0160cad6f4056f5bd02f110040b01c05014150290e = true := by decide +kernel
theorem c44 : R 44 4 0x8d2c005eda8001686a008d20086e1b800415a028ca04812008ca0086b8981204d26048523280052c3b02c01016a70ec7b004010ecb102c3b1ec3b0343b004d7034c434a91ec3b00023 = true := by decide +kernel
theorem c48 : R 48 4 0x100c853dc290a43706c8e1420100ef601e5405e4783428403380057a52e0b48f0dc1a16af6bc090046900037 = true := by decide +kernel
theorem c52 : R 52 4 0x100c85240110a03123ca8142369ee148ba149361b08d880200a7e0b82e00083004530003112f151741705c0106c0b06882 = true := by decide +kernel
theorem c56 : R 56 4 0x2429ee148524086e0d08d00c0310cf70a42923c290685a80a0280a1480a0280a0080a14c5a0280a0280214adeda98e0280214adeb78501807a02808914012240100401004112245f0040704403224fb224fb3ec896cd6b5141100c010441101118 = true := by decide +kernel
theorem c60 : R 60 4 0x3516449044020b6088a41a89624816088060d8143266048060881204822078220b812038220181a3781208822049320482e08e2e0682c84c03216a35bca95bc3706850 = true := by decide +kernel
theorem c64 : R 64 4 0x806048a41c896018341982e008343740701c0701c4101c0101c071055101d5101c080dc0101c41aa4070044ba9441660340fea9104050194080e2480e0306e248b2248220382208892058920580e37802c980c6940902449024090240b124070203702c0f374cb12411414cb02c491640904411124019140b32c0b4240942154 = true := by decide +kernel
theorem c68 : R 68 4 0x20009c04afaa7852200720d0b5d8b2008220b8220009825c11004520ec4b0445d05c110684a1bb900c0700c0305c050004b = true := by decide +kernel
theorem c72 : R 72 4 0x5218c6420b4491241a11a01806018a23e9b61406634094327a2c8520182016c111483d6d5b76dc030443506864 = true := by decide +kernel
theorem c76 : R 76 4 0x1045905c11124160e3f1a401004111a594106088a6000822582e088020d8920582e0d105005af5183f42c010443702c690dd9565082 = true := by decide +kernel
theorem c80 : R 80 4 0x202086018862b81614066200943256d1b6a16f48f12437068508020c80200832008020c802038320080a0c80200832008020080e00832028020c8020080e0080a258f01d082028020280cc340002d7d5382f5bd9906850 = true := by decide +kernel
theorem c84 : R 84 4 0x203802128ea4ea624e816200b521490054800d44106846a6eb48821b8820d95023430ac3e04c3b0a43c1304c = true := by decide +kernel
theorem c88 : R 88 4 0x8a00802128ca3a8161e8caca0c101c0701c0701c0611c0700c0310c6d0201706c89020370dc411745c372039ae0084a05912249964e8ac3240701c0701c070184501c754dc41195470dc411043706c41100c8 = true := by decide +kernel
theorem c92 : R 92 4 0x2018069bad22091e208820d0b500401004010004700cd70040154d53335174b49d0d4a14171932c56372381200aa637a2e1e94237c6c30401004010040011401004250949d1d40b02c9d0d5314c5b96e0c8 = true := by decide +kernel
theorem c96 : R 96 4 0x203086429200c8501c8820d0b51c03a7d1d6648f0dd9906856804228eab488247952209502d4d7095eb404371243706850 = true := by decide +kernel
theorem c100 : R 100 4 0x80e0380e0380e030a2038dadf8ab8e8ba448ab568ba0d91e2019101cd70048da6c896ec5702c40192481204b2f55c030085a4eb2ecb8aa2ac923712501c0701c0701c0612403016ab8d647c6e47225bb6143727509420d2 = true := by decide +kernel
theorem c104 : R 104 4 0x806288a811aca1481a320a10084f00c000347c0ac290441b1006e96048120181a0781a1c8121c8120309a0581a0b8120681206816378120682e0b8160622921490074280f41b2a046 = true := by decide +kernel
theorem c108 : R 108 4 0x2881204c7a2ac7216c6f4c9d030403a5d1c07c1b2383f1005091a0584a95d3a57848234f25c55044710a40d1904c = true := by decide +kernel
theorem c112 : R 112 1 0x40100401004001440535c041248d8f4578e54751c57c7c7d6eccb330dc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (appendSafe (cs c12) (cs c16)) (appendSafe (cs c20) (cs c24)))) (appendSafe (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))) (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (cs c52))))) (appendSafe (appendSafe (appendSafe (cs c56) (appendSafe (cs c60) (cs c64))) (appendSafe (appendSafe (cs c68) (cs c72)) (appendSafe (cs c76) (cs c80)))) (appendSafe (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (cs c96))) (appendSafe (appendSafe (cs c100) (cs c104)) (appendSafe (cs c108) (cs c112))))))
end Lu9d4
namespace Lu9d3
def R := chunk book fu9d3 fu9d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu9d3 i n := chunkSafe Lu9d4.safe ok
theorem c0 : R 0 4 0x200802008020e8020083a028020083e0e80200802008120380a0083a07802028020e81203846028020e80a0483a129e6219fe238a2218da1284a12814f0401004010040100401004010041500c01004000340100407014050040110c8d094f310c6d014a310c430942510c1a5ca0480e03802038320380c0580a0080a0380e0280e0380e0080e0380a038864684a798862100a2884a12886218860d2e501405014050145111c51014a303c0508c0710c0559c2359c07014230140501451014270880901c0501c251ade7014430149708c0528c051400401c0710c05094070142303ca30145101c510142301c2503c4301c0f08c0710c0708ada = true := by decide +kernel
theorem c4 : R 4 4 0x21781e078006d8020081e0780e1591a1284a95a564b92e158561284a15818784070040701c0100401234970942b25c250ac0c25a0082a00802008020e802048020a80a0082a0080204802028020a802000140780a0082a04802028020a80a0482a42a72110024290a1101342a6e21834f0401004070140501401014190000f0040500401014040340501c050140501443234253cc0600c431080714425094430697c = true := by decide +kernel
theorem c8 : R 8 4 0x880e03802038020080e468aa4a87e2aad21f8184d4050040103c05234970952b0ac970940c20a008020e80200802048020280200802018020480aa6a9a1284a158564b8a2158561284a128149640100401004010040301d132354d534250949725d1344c25095132e8dc = true := by decide +kernel
theorem c12 : R 12 4 0x80200802008020080e0487e46c4b1292a4a8aa2a87e8fc465e9765d1b93004010040f03c0f01c0f03d070fc8d254953b5e9154550fd1f3b4bd0340c3d200802008020080200802008020082a00800098020380a028006691a468aeaf8ae7b8fa3e8ae2ba3a9a8360d2bd01c0701c0700407018110140101c0501c070040701c0501c0709c8d2345757c573dc7d1f51d4d45715c1b0695e = true := by decide +kernel
theorem c16 : R 16 4 0x80a0282e0286a02802008080b82e0286af780af780a00852f882e0286af78023882e14852608520286a14852008520b98202982608020b82e1a80e0281e0286a1a80a0282913401054010041500401054010241500405054010040102401014150040100010054050040900405054010140833d394e689154913de895f5ed5a41b069e080a0080a0280a02802028320002a00802028000980a0380a0280a021c24691a2babe8ea3a2bd0e3e8fa8ebd60d834b954010040f0140437c8d154953b4d9154bd03090 = true := by decide +kernel
theorem c20 : R 20 4 0x204810118ca2080a008121681e32af604af60481c1080216be604be63481e208ca0280216812329a80f05a16816208ca04802058d2058ca3285a208821680a16816048150e4050101d17c29014010140d0a45f014050140103463014630a45f4ec0501401034050a45f0a45f0345f17c350a429014010d4160682b0d40d0d4050d40d0140c7fa008020180601806018020480601802018021980a008060080e02a9a1a8761a89e0202e028fa1a8ea1a814aa401004010040300c0300c0700c010240553429894290a4290a42917efd89dab2e904 = true := by decide +kernel
theorem c24 : R 24 4 0x20082a008020a8020082a008120a8020282a00802008020e802048020a80a0082a00800140620280204802008260980a04844008462a03a14846a70462082a0d3fd0040100401054140cc01004010040500405054010340100401004010740102401054050340118c1518c01004010441d004050040103415004000982f0140d0040b024010040b0440502c0903262c401004030040125c550e81917c113540c21e9004050040900401014971543b0a411190250309b = true := by decide +kernel
theorem c28 : R 28 4 0x20280a028e20284e0280a0380a0380a0384e028220280a0280a0480a1380e0284e038220282e0280a0380a038163880a02832380701d80e0280e0b80a0880e0480e0b80a0880e08815226e028020184a4a9665a8e2808182c0e7a80a0180a0080a1292a148e23a876060a443c050140511c0503c0508c070140701405010340dc07014070140f014070141301c0501c0501c0709df78a5f70a4711c5ad6b4257d422121b8 = true := by decide +kernel
theorem c32 : R 32 4 0x80a0280a0280a0207a0380e028120380e0280e02876d2876148e2388761d966598160584a1225903c090240502427024070240f03c090103501c0901c2701c070eda50ec291c4712ccb30ec3b02c0b0942455200802018561f8761689c1d8fe060dd00405004010042b0fc3b0a0390f40d03082 = true := by decide +kernel
theorem c36 : R 36 4 0x8120380e0080e0c80e0480a0080e0c80a0380e0280e0480e0080a028122b8161d86a1408208816208160584a572d101405014050141111c590141703c0508c0702c0506423184070140501405044470440509c070140702c050542212405054230141701410100430183f0140b01c0503c170141101c4d0141101c0b03c4d01c0501c2301c0aaf20280a0480e0380a0280e0280e0207a038120306e1db4a599661d876388e259966058161284896405014050140f02407014070142f0140711c0501c0503c091ac070140701407014070143b224711c43b0ecb32cc0b02c2509190 = true := by decide +kernel
theorem c40 : R 40 4 0x876028082580a0580a0307e068763d80a028160080a0c81a318765880a1d8f61d8161d876008082d80a4cb220680205932068020580e028320281a0680a0680a058150940100407014050040101c01014010040500047014070140715c0b0ec350d435280430440b4b4252b940802008022280200802028020083e0e80200802008120380a0081e0080a00812038460280202802058761a912238b2238fa0593a12848d740100401004010040100403004010004701407014050040515c0b0ec350a40505c041140b104252b940 = true := by decide +kernel
theorem c44 : R 44 4 0x87602808289f2028160280c2281a1d8f60280a05802068c61d9f2fd9f2028763d87605bf6fd8021d876609f27c80a7c81a7c9f2008166081a008160380a0680a0282a0681606461014230140508c0501423014db03c230140708c0502c0708c7101405014db11cdb0157f03c0508c0702c0506423184070140536c058a84c13c0612c0502c070140f5fc0536c0736c05075f91e40702c0f134070140708c220cc0702ada9c2182202bc638822388e02c82e0880a0580a008920582c1d8220205e051d930410440501d79044711c4051c0530459103c17040390440a1540501027028f6 = true := by decide +kernel
theorem c48 : R 48 4 0x2b08e018021292a978927ca0030401004010040100401014010040100401000570140301c0501403004213ccf30155f0d429014db0105102c4102c1a5ca0380e0380e03802038120480e03802038320380a03812038020280a029e679812af86a1409a6d81620816058160d2e500c0100c0300c01004252543b0a4711d43b03096 = true := by decide +kernel
theorem c52 : R 52 4 0x8020e8020083a008020e8020483a0080a0e88e00802008020480e0280207802028021981203846028021980a009e67986a1488e6d88e3e8163a816053c100c030140300c1300c0300c0300c030040300c0300c03094252c43b9e4b55e68b00c7d2c47502c0a5020180a018060180601802018021284b3d92a58852bcb4efd9f2588ea05974784020f40300c0300c0500c0300c250943b254b32cc711c43b3e4b34040b030f0 = true := by decide +kernel
theorem c56 : R 56 4 0x2f81e3481e1680a008d2178d2d78ca0785ab181eb180a008d03086a1680a0081e070ba348ca0785a1a81e1a81e0781e0083a3480a348d20081e0e86a1681e1681e3280a1685a0281e0a495004010043b0040b0040100401014010141508849004010ec011ec0100401074010240105405004010ec012c4010440b0147b0043b014150ec0100052164050040900405004c54f4050024e80a028020280a0280a038020080e0280a008020280a0c8002b80a0380a009e67980eaf86a1a86a5009e6d816808160d2f900c0100c0300c252543b2ccb51c50103082 = true := by decide +kernel
theorem c60 : R 60 4 0xce038060380e02806159b22f96a2f9360685849405014050140500c0701405004021940100c050486301407004050140100c050140600c37474350d4372805f1a43723c3706990ca028120280201a56760325989c3087a061118c0103c0902403024030240702409bfc090240f4ac2d7a52f2cc0e1742d17c2d0f42d0311e = true := by decide +kernel
theorem c64 : R 64 4 0x3780a0180a02802018561f0361d89c3585a16125b40903c0f024090240702401024016c42ba4691a3e8f6c5b14fd3f26c9b0b42c4034a7e0782e0781a028020085e2282e0781e0687207872028020782a9f82c358160680a0082f46a7e9f81e9f81a9fb620581e9f81e0b82f4680a0b82e0081e0a8160681e0680a058160281a064bd01c0701c0701c030240701c0100c07048670140100c061b40500c010046d1b4293dc290a4290a49b26c1b06c8f23972 = true := by decide +kernel
theorem c68 : R 68 4 0x80a0b80a020e62f852028020080a0c82e148be0280a028021482e148be608be0b9821a82e02982608020b82e148be1a80a02802148be2f8503512602808f540501429014170140506c05004298b4010107105c0506c5301453014010a5fd05c05010730d4076d41b0140105c290a4c13ecfb0a4fb06cfb174350a42905cc1014c13040105c170d41a1a091014350d40506c1aa7a00800388022f80214802008020080e0080a2280208802148022f802008020080e0280a0880219802148022f802148022f80e2f80a1480200b6602ad64580a088023380e0080a228020880e0880e234ed01405014050140301c050140100c0504c041bc0100c0501405004050140100c4310c1b15c0b02c1b0a06905c3723c370d986 = true := by decide +kernel
theorem c72 : R 72 4 0x80e0380e0180e0381201806030ee018020180203802008da368527b85214852149364d9364d8360d281dc0700c0101c2b3645f2d45f26c3d0307e80e0380e0380603812038060180e090ea018060280e019c20380e0380e36886149ee14852148524786e148520d834b97501c0301c0301c0300c2b0fc290a4290f4290309c = true := by decide +kernel
theorem c76 : R 76 4 0x80609806018260180609806028260180601826018060980601802008060180a008060184200802048127f9fe4485244912449124d9361a814e140100c010040304c0100c0100c0100401004010040501c4f0ac4f13cb52d45f17d1f47c350f4350294080201802008020080601802008020080600802018020480e00806028020180e038da2186a1a808388ba3e86a4e2d10040100403004010040300c010040300c0104c030140301c0300c017fc431b4293dc290a4290a4290a4370dc1b06972 = true := by decide +kernel
theorem c80 : R 80 4 0x20280a0180a0280a018060380a0280602826000f2018020280e0280a0280a2188650d0e50942509427d9f64d9360d834be7901403004050142b3645f2d44f17c9b03088802008020180200802018020180600802008060080200806008003a0f200804371a22190a0d9220203a020e61b91cb94010040300401004030041300c0100403004010040304c01007001b4431b4293dc290a41b174290a49b26c1b06968 = true := by decide +kernel
theorem c84 : R 84 4 0xfa07822028020781a0885e0882e078120081a1c81e1c8203f80a008160682e078920881e3781a0581e0582e0881208822008061981e378160681a0281a05812054090040100401004030040100403004130040100c0100cd700c03004050041310c4306c570104b06c5d014110dc4106c1a5f20280a0280a028060280a008060282603802009ea018020080602826288a2088fa089b60b9f6348d2028360b82cb440304c0300c1300c0304c0300c1300c0504c0300c1300c0304c0300c0304c0100c0300c050040300c05000661dc85214293dc290a4290a4a90dc1b069e0 = true := by decide +kernel
theorem c88 : R 88 4 0x4381e0782e028020781a0185e3382e07812178b60081a1c81e1c8120b112028020581a0b806078663781e0781e0681e068160b8060781c3d8020b82e0781e0581a0780a0a81a0781920c071a4070188519441014011a4076bc491957b01d7b01c0820c0101c491a4411244119469194071a469004491240b1a441194050040b01c653507e274651040501a08812048123481220812008121b8d2078d224882a8812a8812071020086ec0812c08d203810428823280a00816078961b89234883170f84c86e0588224882988d234812348d2008922481698a621b8822086e0286e0581205579024082042f0240f16c091240f0240f0240f16c0902c0f03c0f1240820c0f0240f0240f02c090342f1242f1642f0bc6f03c2f0bc0d0bc0b03c4903c5903c5b0441103c490241564c0f02c0f0340f02c0f2ac5b2aa9e = true := by decide +kernel
theorem c92 : R 92 4 0x23c030040300c03000d925c55044710a4642240c27600812018046b8a22a072b28523282e0610500c010108f01c0335c0300400350051f04d0a440218aa8b03c0f044050040f034110bc1105c0f0240103c150343903c3902410234050040b034170440f0446f03c0d03c0d02c170440f05c17004110440b0340d0140d03c0e34a19 = true := by decide +kernel
theorem c96 : R 96 4 0x2008020080600802018060080200806008020c8084b80a01806018060194651c423e82e6d82e1482e0b892208020d2e52a048060181201806048260481203806011ae0181210806048120481201806008a2288222a8223882e1481c3d8d23281c6931b2207822008020781a0885e0882e048020781a1c81e1c820498020086a0682e148520881e148520781a1ab6edb81201866008220882e0886a0286a068120686a0640b00c0300c0300c0300c0300c0304c0300c0300c0100c033d40025451144111f41136c170a469104170588b0695e = true := by decide +kernel
theorem c100 : R 100 4 0x100c1f00c0307c0300c1f00c0507c0300c0300c0307c0300c0508c0100c0300c030140100c0307c0104c130140314451044da1c4890447d1a5310740a782018060180601806018060286601806018060080601806288a20002e08d16008be088aa348ca00814a040100401004010140300c0300ca325e21154170a41769c1717c49194012e8f09700409024090040502403004030252125e31154491c40e1744917c493540f03101 = true := by decide +kernel
theorem c104 : R 104 4 0x20080200802088020680200822008220b80206872008720b8020b82200822048020080a0e81a0081a7ea2a088020581a0b8020b8220481a058020582e08816063fd00c01000a10140100c010089700403000071f04e17cfb8b8be9b0040103c1103c0d004010442f044171bc0f0343903c39004010409f02c0d05c0105c110041103c050740d0040d05c0f124111bc0f0340b03c0b03c1705c1102c0d03c0c88e64010040f03c6903c2d0042f054011a42f1a4491940f0b56303d6300401024682740b0b40f0041d1a4010446503c2d0142d02c0102c491a40f1a46503c2d03c2d02c41125951a40b0b4411025f = true := by decide +kernel
theorem c108 : R 108 4 0x40300c0300c0300c0300c0300c0300c0304c030040500c0300c0300c51144111f41136c691a4173ec691a09b06968a100c0100c0900c97154111c06117cd50308980201802288a81daca348be6a81837401054010041500401054010440905401014150041b0040100401004110741100417024010540506c0114c1514c0100401044010641428c050040502c2312c0106c0105c010408a26c0506c0102c0905c010440502c0906abc = true := by decide +kernel
theorem c112 : R 112 4 0x200802008020082a0080e0080a0080200802038020180a2a8563e8fa3e8fa2aa3e2a8aa16b1e06814a04010640100419004010640101c190040506401004190040100407004190140106401004070040506418238a101401014070980909d7d09d4e1cc28214410541a7fa008020083200822008020c830518020080a0080a00802088322c8020b802008020080e00832028020c8020b8020880e0b8020880a05822008020280202816008304613e028020280d2240100c010040300c010040100c0300c05004010056d00c51144111541705c1169c1717c691940103140 = true := by decide +kernel
theorem c116 : R 116 4 0x100401004010040100405004010040517d1347d1f17c5f3e4f917c5f0b43d2ecba412940103c0902401004090269302405004050245f0ad1f47cf93e45f17c5f17c2d0b40d0311f80200802008020180200802018020080202832018060014a0080a008020280a218860d8ae020a20d8520282e1b8820d834c34010540100415004070540101415004010040100415014010142300401004070140500409004050641901c0709c431b47d1f47d2247d1f43740c5d029e0 = true := by decide +kernel
theorem c120 : R 120 4 0x15a02812028061587c0f8764d0fe1e8183fc05014050140500c0701c05008ab004033d6950040500c25094414d4411048f26c411a43706c370d940ab0140901403094bd194750f4650343c1fe9c090240100c0f0240503c2700c062a40100c09024090240500c0900c0100c2b0ac0d0fc0b0ec0d0a40e1ec2d0f40e34983 = true := by decide +kernel
theorem c124 : R 124 4 0x1014270140909c0501c270140709c050140501c062c40701407010af01407010b901c0501c0501c27024250949d1d49dc0d314c40b02c41101c280e0280e031620780a0380a0380e1380f418105b80e1e84a328ca3a8ea1e87a328ca05816208809b5781e0480a0480e03d020381e0781e0381e0283a0381e1e84a3a8ea1e87a328ca1e87a05816208809ec05014050140500c0701405008ad004033d4070040500c010044310c1b15c0b02c1b2687d044371041b06954 = true := by decide +kernel
theorem c128 : R 128 4 0x401000b9004010041d0040f00405004010040100415010b70140103c0103c0107405004050740f0f4251d47502c0b0f43d194656e5b86ba0284e028121380a0384e0280e1380a0280a0380c5a80e0280e021660280e0217a0380a0380a0384e0480a098261284a058161a850408920593a0d8acf040701407018b503c0501c0501c0709c0701c082ec0700c03094250202102c7b0d4290208302c3d0343e52acc0f024050240701c0501c0f03d0703c0703c050540703c0300c250940b1ec350a42f1240d0340b0f40d0f95b = true := by decide +kernel
theorem c132 : R 132 4 0x4022cc06304f501401014010951d02c371243625a0280a0280a0180a0380a0180a0980e0217e018060280e0080a018020084a128829a8822086e1b882208822086e0d2e57e028060280a018060184ab48ca3a87a3287a0613b004002f401004010040f004050040100401004042ec050040f004050041303d07004050041d0141d03ce954d1745c7f0f4358cc6f1bc0d0f9c2 = true := by decide +kernel
theorem c136 : R 136 4 0x100c0300c0900c0900c010f4252f4bd89e271d475194650f43d0b4ba373040303c0903d0700c0302409024090047f094bd2f5014047f0f4d53542d0b42d0310b8060180601806018060180457806018060180610e0a019ea028021284a20a6a208824786e20882208821b834af40701c0701c0700c0700c070240700c0708407020b500c0700c07008be310ac3740700c0700e97a14377b40808c372a40821190 = true := by decide +kernel
theorem c140 : R 140 4 0x4010040300401004030041300c05004042e40300c0030c0300c01a540100425094414d4411048f23c8f0dc411a4370d97cc3004022dc0300c01004252f4651d42d0f4650b09d8060f8060183e018060f8060383e01806018060183e018060f80201806018060180e0280e0180e1380a1284a4e8ea4e93698a6220a0605814e140300c0300c0307c0300c0301c0300c0300c050143d094751d4751d43d0f4651958f63c0b0292c = true := by decide +kernel
theorem c144 : R 144 4 0x31c0501c0501403000a90ac3e0943b0a0890f40c276018420180610806018420180610806038420180610806018060183e0180c5880601806038060180455186038069ba6e20ad2208824786e208821b834f040100403004010040300c05004042f40300413008c500c03004043040100401094250ddeb4b5010dc8f0dc9b8bc690dc1a61b14002ec0300c09004252f4d54043d26cd503093 = true := by decide +kernel
theorem c148 : R 148 4 0x80604802018061587e060a6148221e818414070140500c0504c0500403014070040301413014010140500caf2342502c25094af2bc9714425094af2b95480e031920780e0480e0480e0480e048120480e0480e0480e0781e0781c6581e07812048260481213b2f1ac0300b2ecb8aa2a85a4e9565537101405014050140301c050140709c03010c7004030140101405018a700c050144310c1b15c0b02c1b0a08705c371041b06986 = true := by decide +kernel
theorem c152 : R 152 4 0x1014270140909c0501c270140709c050140501c0633c0701407010cd0140701407010e1020c9014070148d23457a6c572247d6ec1b02c37101c280e0280e0319e0780a038122680a0380a038106f80e1f91a2a8aa4ac721f87e2ad3206816168809b6681e0480a0480e0380a0381e07a0e0781e0280e0780a0a87e4692a4a87f1b8aa2a87e1f81a0585a2028f00c02028100a074238be3185a = true := by decide +kernel
theorem c156 : R 156 4 0x8060180601806018060180601806018046d80a0095e4684a0584a1295e5792f4e95e5784a12259aa04812018060780a0181209812031b20180604812028120c806048120280a0280a0281e4b81e2a0aa3881e1481e0881e0681e32343014050140500c0501c0500c043440300dff0140701c010140310c4306c570d43506c282441106c1b0dc3655344050240500c2b0f82b0ec4e24c0d0f07f = true := by decide +kernel
theorem c160 : R 160 4 0x3740100c0300c01004253b02d2cc0d0b09d0f093806018060180601806018260180601806018060180601806708060282601886218362b86a1a836148360d8020b86e472f900c0300c0300c030040300c0300c3300c0300c0100c0300c0300c070140900c07014150940b094252bcff25e3b2bcaf0942464301215862258a43003f = true := by decide +kernel
theorem c164 : R 164 4 0x80407028180c83c140620a100c0300c2b0fc0c1642d13c111f86e8060180a00802018060180602806011b60080a0095e4684a0584a12e129595e5792e2884a122590040100c010040100c0104c03014010040300c003740300c0101401004010042509437c1c0b02c3706c37238991a43710186 = true := by decide +kernel
theorem c168 : R 168 2 0x802001c2008020080207802028020080200802021be02802078020284e0081e83802028460081c658021fc7a4a92a1685a1f87e2a8aa069d0e140300c0300c0300c0300c0300c0300c0100c0300c033842b0ac0d0fdef0d40016c0d13c010442d0f140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (cs c24)) (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))))) (appendSafe (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (appendSafe (cs c52) (cs c56)))) (appendSafe (appendSafe (cs c60) (appendSafe (cs c64) (cs c68))) (appendSafe (cs c72) (appendSafe (cs c76) (cs c80)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (appendSafe (cs c96) (cs c100)))) (appendSafe (appendSafe (cs c104) (appendSafe (cs c108) (cs c112))) (appendSafe (cs c116) (appendSafe (cs c120) (cs c124))))) (appendSafe (appendSafe (appendSafe (cs c128) (cs c132)) (appendSafe (cs c136) (appendSafe (cs c140) (cs c144)))) (appendSafe (appendSafe (cs c148) (appendSafe (cs c152) (cs c156))) (appendSafe (cs c160) (appendSafe (cs c164) (cs c168)))))))
end Lu9d3
namespace Lu9d2
def R := chunk book fu9d2 fu9d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu9d2 i n := chunkSafe Lu9d3.safe ok
theorem c0 : R 0 4 0x8880988a0e88a0e88e0e88e0e286739ce229cf3acee239ce9488a2388a2d8d6a588e2288e2284a128567f92e288561584a1284a053490040100401004e700401054010642f00445014010040004401004010540105405004050013f004190542f0b80f014011142f004050042f1ac2f08c0509c01074050042b234250942b0ac9725c2b0ac250942b0329e80e0380e038133a80e0480e358122680e0c8d6308120380e0389a0401a0480e0484e038320480c9685e038d60388e35812038d60480e048d61783a0485e048120484e0484e1591a1284a158564b8a21284a158561581959419064190641c01c19134191842706461064190541402c27064190c460014180080909c191844d074270746109c4d18443234253cc431b0011442509443069f4 = true := by decide +kernel
theorem c4 : R 4 4 0x20380c0c80e3580e1780e0480e0484e038320480e0380e268100b812038121380e0c8120385e038d60388e3581203812038123585e0e8123580e0481235812138123589a4187e4692a4a87e1f8aa2a9da9a87e1f81a0656500419004190040100401000130040700419014010041d0041901c4d00419014270041900419064010040500405004130001100407134050140101c0101401014010ac8d5354d094250ac2b25c51094250ac0ca52008320a8c20083200802008020083a008120082a028020088a008320489a008320284e0082a008020082a0e80a0080a1180210802000180a80a008120080a0080a008564692e4b84a128561592e4b84a128560653d0140501419014190140501e770140711c0511c070140506405064050140605407014070114b0bc1d0141901c27014190b80f0140711c6b01c0501c47014070bc0701c2b234250952b4ac2b0ac97144250942b0329e = true := by decide +kernel
theorem c8 : R 8 4 0x20083200832008020c802008020080a0080a008020e8020c80e268020c80a138020c8020c8320080202802028020003e0080e2680a0280203802028320080a038461f91a4a92a4a92a1f9b22a8aa7697a068194a401054010640100415050250040100401014010140100445004190244d004190141509c610041900401004150740500405004010001608405004090040505401014084d43f23455154952543f36455154ed2f40d032a880a0204602832028320280a1780a0380a0380a02832028320280a030420380a0380a1783a028320384e028321703a0280e238d60380a0388e0280e2380a0380e2388ca987e4692a4a9da7687e6c8aa2a9da5e81a065510040006c0111401004010041d0041901401014010040007c010040105401054050040500401064150bc2e074050042f00405114010bc6b0bc2301427004150142e4cc3f234952543f0fc551543f0fced2f40d0329e = true := by decide +kernel
theorem c12 : R 12 4 0x20280a0280a0280a0380a03846350720280e0c80a0c80a0280a2380a0780a1180e0280e0c80a0980a020741e80e0280e0c80a0981e0280a0c8420380a038320283e1284a1d92a1d96a388e2598ea0581a110e94a401004010041505037004010040101401014150041300401004010041d0040900415014190041305431004010041307401014010042105401000300cc050740104c090040104c13014190242708c9708c5508c3a0b45f08c100bc650540cbba00802008020c802008020080a0080a0c80209802008020080015802038020c80a0c8020980209826008020080a0080209826000520080e2680a008260980e0080a0c8021980a0c80e1184ea6dea4a86a1d86a2704e0b86a3a86a065b5064610641d18419134610642718419064190541409427064270601b0601808c270644d074271841d09c4c4dc8d2345757c573dc7d1f51d4d41b069d6 = true := by decide +kernel
theorem c16 : R 16 4 0x20280a028e202846110ba0280a02846028220380a0384602816038463509a0282a028e202bc60280a02822238220282e0780a1180e0580a0c8463080e1180a0a80a3880abc80a0888e0880a138e23880ef180a3880e058e23880a0a8443a80a0b80a080b02d80c2b80a0580e2380a0a81e0b80a0880e118981f80a0e8220880e0581e2680e1180a0e80e118441a80e11816059250641906419070530644d0646109c19064190547305427064190c460144181385509c191341d08c1909c1520c5702c3b0d4281341102c41094ae7321384e23092138b6139062684e2684c2384c220962684e2684e2d88e35072138d61389a1189a11876d2876148e238966598160584a1235d004010041500415004010040101401014150041300401004010041d004090041501419004130040100413004150140100421054010004010c050540104c09004050640107c2b0ac0d0fc0b0ec0d13c220fc2d0f40d032b2 = true := by decide +kernel
theorem c20 : R 20 4 0x8060180609806018060182601826018060208e00806018060980601826018260180609802018060982601804348020c80601806028020183e01842008320082a008061284a1d92a1d852388e21d876598ea058194f401004001940100401004041440300c0300401004010040300c010086b004010040304c010041500c030040019c010141d00c0100c07014010141500c010840100c2509405254350a40505c0417c0b1d280806018060f806018060180601842018260408a038060180619806018060f8060f8060983e18802018060183e018420f8020e806018060183e018241d80e00806008320484e1284a1d92a1d852388e2598ea1d876058195940701c0618c070140101c0813c0500c030240701c0101c1901c0500c0700c1f0206100c03014030840101c1901c0501c070244d01407000410140701c070141901c050642509409254350a0590440b1d40b02a94 = true := by decide +kernel
theorem c24 : R 24 4 0x201806018260182601806018060180603096028060980609806018060f80601842018420080601826018260384e01826010d2018061083e00806018420107a028020184a128764a966598765a8e238966808160653d014050107300401014061540100c030040101c050140500401014190040304c0300c061c40300c0100405014190040104867014070140101043004050142509407254350d4352d05b0440b402628260982609826098420f88c2483a09826098261983e0c83a338262388a1983eb08322288e1984a128765a8e2388761d9663a816053490041d0041d0706f004010040100401014010141d118530041f004130006d004450041d004130041d014470041f004010040102407014450041f03c010141d004330240708c05074010cc05074010cc25094352d447044471f40b1d2da = true := by decide +kernel
theorem c28 : R 28 4 0x20280a028083e80a0281e0280e0280e0c80a0980a0280a0280e3580a038460284603832028260280a030f60380a0383202826070f20280e1189a0280a0e846038460280e0c81e1980e1184635a56169da1a9661689c3b8d21687a168197241918419064610641d18419134610642718483064190706f0644d0646109c18194181887309c191341d08c1924c27054f33cc8357c350a05d36c0b1040b069f480601806098060980601806018060180a13802018260182601806010da01806018420280601826018260183e01826028420c804358060183e0180a10806108060180a008020084a12cf64a9621dcf25aaf2d39623a816065790040100415004130040100401014010142300421004130543100413004010041d00409004150140100413004130241f004130141508c01000601c40500409004050540105405004250943b2543b0ec3b2d4711c4b31d40b032c6 = true := by decide +kernel
theorem c32 : R 32 4 0x20380e0380c4981e03812038121080e098122680e0380e048b6038120389a0483e03826268620480e041220480e04842038260480e13812038122681e0981207b520489a0489a0489a26856158521f852148521485a1e8521481a065b501405014042340517c050a40511c0505c070140711c050340711c0505405014050a40517c05115e422c0505c2f0144701c0d0143911c3901c2301415014290145f014170108f01c0501c350140d01c230141d014170a429014c117c5f0bc290bc5f01c0d17c5f014350a4290bc17014c101c47304c10144505c1701c350bc0d0b8830b8c301c470d43501c470340d1d20280a028084480a1180a0780a0380a03832028260280a0280a038d60280e1180a1180e0c80a098461880a0284e0310e0380a03832028260780a1180e1180a1180a0e846038460280e0c81e0f8561581a1f8161d81a271060b85a1685a165dd01c0701c062040f01c0901c09134070241901c1301c070245b01c09134071340901c090640704c4d0c4081fc0901c0901c270241901c130244d01c09038850242703c13024150544f0acd9364b52d45f17c9b26c0d0342d0b2c6 = true := by decide +kernel
theorem c36 : R 36 4 0x8260913e098260982610826238260982609826108260c83a338262388a1983eb0832228b62d89e7f96a5a8be2fa3e8f9361e86a053490040026c011140104c010040100405004051140107c0104c0027401004010040500405074010cc01114011140104c011140916c071ac2f004051140119c0901c470141d004670246b0246b0ac2b0d43b7908b034550d43caf200802008004c80200802098020980a0080a0e802008020088a00802098020981e0083a0280200802008260082602802028020f81e0080a138021981e2681e108021983a0781f3e856158521f85214852148522f85a1e81a0658d01c0701c0625c0f01c090540704c0901c0901c0701c0916c070241f01c13024071340901c082540904c070640901c0901c090cc070640901c091340f024150544f0acd9364b52d45f17c9b26c9b0f40d0328a = true := by decide +kernel
theorem c40 : R 40 4 0x20280a028085380a0c80a0981e0280e0280e0280a0280a0980a0980e3580a03846028460380a02826028320314a0380a0380a0782602832038462680e1180a038460780e1180e1189e159b26c96a5a89e278be2f9364d81a0658d00419004010640104c010640101c19004050640104c010040104c0104c0026c0101c01064050640104c0104c0106401000a3014010141900413000990041901893010a701c010141900145018890193b10c4306c570d434234170dc8eb92008020080051802018020180200832008060180200802018020083a008020c80e0080202832018020f80600802008020180200120528020110c9c8561581a1f8081686a1d8084785a1e49d0040100400284010740104c010040500405004010040104c450c40104c011140103c01074050040104c010540100405004050040f0741f0c4010640f00405066f70388503c4f0acd9364b52d45f17c5f17c9b0f40d032b2 = true := by decide +kernel
theorem c44 : R 44 4 0x80a0280a021560280a0380a0380a03846028260280a0280a0780a1180e028460383202826118620280a0380a0380a03832021c207b1a0780a098320381e038320786611926288a2088aa088e20b8be348ca2381a0b82d594130c41304c3104c1f0c41309c3104c1304c1227c1307c130c41904c13048a9084130641907c13098a0200971b46d0a4f70a4290a42926c9b06c1a75a008020083200826008020c8020080a0080a008020980209802008004e802038020c80a00802098020c80e0f8020c80a0c8320080202802028320083203802028320080e1380e278566c9b22789e5a96a2f8bf7d87a068195e40300c0304c0304c0300c13048a900c0300c030140300c1304c3100c1300c0300c1300c0300c130040300c1f00c13014270041500ef904c0300c010040300c050007e2544f0acd93645f17cb52d45f17c9b0f40d032a8 = true := by decide +kernel
theorem c48 : R 48 4 0x40300c03008c100c3300c0300c030840304c0f00c0300c0300c0300c3300c1f00c130cc31004030cc0300c1f00c0300c2100c13000bd00c330cc0f634030040300419038c514451044550447105c291a46505c162e40cacaec0f03c030140103c0500c2f19c0303c090040f054070140f08c09008bf014010192f03c0303c3303c0f03c0f41c0500c0303c030cc0103c1501c0701c050640f0393d0bc970bc54164710bc290bc650b8b6a4604812048105985e0481e2d8123481e328122081e118120a81e2d812168120481e0481e34a52348122481e32812bd8b6bd81e2da50588120a81e16812b18b6b181e0781e348105a81e208123281e118120a81e058121685e2485e3485e3285e6a85c5785c6885e1685e0581e208922081e328d23281e2d8d23481e0e8922481e058ca3281e168822081e168461681e058b60592500401004002b4010040100405004050740104c0100401004011140103c01074050640104c1d0c40100401004050040506400544010740104c0f41c0f03c010041304c050640f08c1d24c2b0ac0d0f8570ec0d17c470442d0f40d032da = true := by decide +kernel
theorem c52 : R 52 4 0x1004010040100c0100c0100403000cd00c010040300413004010540300413024010040507403004130040100c01004030040032c030240100c0104c0300c010140525c051540409c055e40517c0f19276d50040103c0303c010040100c2f19c0303c0f0140103c1d00401008dd0114d03c01054030041303c05074010041303c0e3240303c0f03c0103c1d03c030cc030140503c1d0bc970bc5416c710b8770bc5f0bcd4a6e0f83c678ce0f8660f8660f8460f864668660f8660f8460a866338ce3388e228661990e0a86218846198a228822381162f8222a8d23297205385004010040031c0107401004150041301401014010040100401004130041303c01074050041d0040032c0104c0106405004050040f038c9014230041303c3303c1f0041304c0503ca325e21154171c4170a41705c4919445032c6 = true := by decide +kernel
theorem c56 : R 56 4 0x802008020c802098020c8020c8020080a0080a008020980209802008020080e00832028020c8020e8020980a0f802098020080a0080a0c8305e1b6028020280e288a2088aa1307e08aca0b8be348ca0a8194540300c03008df00c1300c1300c0300c0303c0300c0300c1300c1300c0300c3300c33004030cc0304c0304c0300c0300c0036c0f08c0304c030cc3303c030cc0100c331445104455044711a46905c5f1a4d434c0ca7a0082a008020a8020082a008260482a0080a0a8020980200802008020f83867802098120082a0282a008260a8620080200826008320a1ca0280202832118c2008420018e008245d1aa0215a008260483e0083e0282a0484e11002118fa110b846850598819041505415050d911415074730541108c1508c730540d0541507415074112e4110541716c151cc23034150e4730e41c35c1d0441438c230542302c150344505c45040b834c470344502c5b05c1d0442302c5b03294 = true := by decide +kernel
theorem c60 : R 60 4 0x82a0a1d22282a0e82a1182a1182a0e1ce0e82a1182a1182a2288a3588e2382a2d83a118c23089a269062a8563e8762aa3e2a8aa16b1e06814e14130c41304c3104c1f0c41309c3104c1304c1304c1f04c31054130c41304c2104c1918418300de2ac130541f144510447d044db05c291a4683641a75a0180601826018260180609806018060180a01806098060980601806018060182600806098060f8060980a11806098060982601806008020183e0180a0182600806288a2088aa0b82e08b4e0b8be348c86b8194a401004010640104c0100419060e5004010140101401004130643100413004010040101c0106405004190041d0041301c1f004130141906401004050040506401060be374050040501c2725c2715427044271c08f178b519415032d0 = true := by decide +kernel
theorem c64 : R 64 4 0x21384c7f88e138b61389a1389a13846118987e89a1389a131f6238d62320e2688e26846269062d87a128ea3a87a1e8ca32816058822035d01405014043e4050140f01407014070640504c0501405014071ac0501c0508c0709c0504c05014063dc07014070640504c0f6340501c4d0141d01c0501c27014330141d0742b0ac0d0fc0b0ec0d268af0442d0f40d032b280a0280a021ea0280a0780a0380a03832028260280a0280a038d60280e3580a0384e028260280a031e60380a038320282607b1a0280b3f8320380a0384e028661e84a5e97a3a8ea1e87a328ca1681a1e8794540100401000eb0041d0040100405004050540104c0100401004011140103c01074050640104c01000ef004010140101419004210040104c1903c0e3b4050742303c01014190640f08c0f09c2b0ac0d0f85f0ec0d17c4705c2d0f40d032e4 = true := by decide +kernel
theorem c68 : R 68 4 0x80e0280e0322201806008060280e1380a0480e0180e1080e042060181e0280e0384e0180a0980e0384e0180a0980e048060180201214901eca380e0180e0184a1285a76810178165985a4d8105a4d90f03c090140300c0100c2f01c0503c0303c3303c2e404030240701c0300c0100c0501c0f03c0e4540f03d8d03c0f00c0f00c0f01c2303c050540f01c2703c05074250942d3b40b2cc2d0b42f1242d0b27e80a0280a0221a028460281e0280e1080a0980e0280a0280a0280e3580a0384e0282611862038d60280a0284e0321603842028260380a0780a1180e2680a0e80e1181e0f80e0280a0e83a1e84a20a6a3a8ea1e87a328ca1e87a168196d4270990511c2716c27134271342708c23131031342713426404471ac464244d11c4d08c4d20c5b09c310c4250940b1ec350a0b11240b0f40d0f9cc = true := by decide +kernel
theorem c72 : R 72 4 0x802008020023e00826008260083a0081e0080a00802008020988a18802098020080a238020283a2320e0080209802098020082a0223a028020786600826078020e80b3f8320283a0087a1297a5e8ea3a85a1687a1e8ca3285a165a107c1e46c6707c3307c3307c1d07c324643307c3307c1d07c6719c3319c6b11c4d0cc4d20c230f4251d4750f43d1946563d8f02c0a69201806018048980619806018060183e01826008060180601806018ce01806108060981c7d806018048b806018061080610802018074084207b1a0781e0181e1381e0e87a1297a5e8ea3a87a1e8ca3287a1e85a0653d014270140509c05024270140709c0504c0709c0504c0501405014071340501c270141309c3101c2713105014130140501c06444070840504c07064050490f014064340448c063e4045240709c0507c0709c0507c25094374740b02c37268b31a302 = true := by decide +kernel
theorem c76 : R 76 4 0x20986209826188260f8620984e1882609826098260f2360984c7f82609826108409283209226091e88f84e0f84a128829a8822091e4d8823486e0d3ad00c0300c1300c1300c0304c0300c0300c0100c0304c0304c0300c0300c02464030142300c0307c0304c0508c0304c0304c1300c03004030091700c0500415014030f4252f4bd1d4751d4750f43d194650b40ca5201806018420182601806108409280601806018020180609842188060980601806018060f806031fa01806198060980e1380609806018074183e00806018047923a038061e84a5e97a328ca3a8ea1e87a328ca1681954401004010012300413004130040103c01014010040100413004130040101447004050744642401004130041300401011210140103c1f004130141d08c0e454010141d0041d0141d0047f094bd2f5014047f0f42d26cd53542d032d0 = true := by decide +kernel
theorem c80 : R 80 4 0x21384c9b88e138b61389a1389a13846118989a89a1389a13266238d6138d6232a62d2561189a1187e4692a4a87e1f8aa2a81a0585a2035d01405014050140301c0501403014130113100403014010140500c0600c060640618c06248ba30406434064a15e9880a0180a02806018040602c180c04817c8524c4f4050140501129014230140f01407014070640504c0501405014071ac0501c0508c0709c6b20c0504c05014270192701c0501c190141303c0508c070141d08c0708c4d01c05038f10141301c2308c2b0ac0d0fc0b0ec0d0a0b705c2d0f40d032f8 = true := by decide +kernel
theorem c84 : R 84 4 0x20180601806018060180a000220003e00052000d600196001de0422c6e5040303c090240300c09024050380f0381c1986903879038c9038ed039143ba018060180601806018060180601806018060184201804a080a00800028000d800328004c800638007521c892bd01405014044ec050140f014070840504c070140501405014071ac0501c270141301c0508c05014064e4070840504c070140f9f40501c2313407134050740708c0504c070142b0ac0d0fc350ec0d138c30440d0342d0f2b2 = true := by decide +kernel
theorem c88 : R 88 4 0x20080200800a480209802098020e802078020280200802008262286200826008020288e0080a0e8020e80209802098020082a0228e0280207866008260283a1181e0083a0283a0083a0283a0084a1285a768165985a0685a161a23485a1e5dd00c0300c025140300c030cc0304c0300c0100c0300c0300c0304c6724c0304c0319c0303c030cc0300c0304c0307c0300c0100c030cc3300c3300c1303da903c0f0cc270c40304c0f00c2b0ac0d0fc350ec0d13c0d0344505c2d0f2da8060f8060183e018060f8060383e01806018060183e018060f80201806018060180e028120180e0282a0e00e0e0dc4d13e0e19e0e1d226234e140300c0300c0307c0300c0301c0300c0300c070040004c000ac001b400274003340039c064612c = true := by decide +kernel
theorem c92 : R 92 4 0x20180601842018260184201842018060180600806018260182601806018060183e0180e01842018660182601842108020a80609806018061080610802018060125ca680e018561581a1f81a068283a81a2782a0885a1e56504c1304c1304c130794304c2704c3104c13084210641304c13084a5084190493f0492c52c2707caf2342502c25094af2bc9714425091ae8020080600802008060180a008020180209804a7806012820080a008080480811808398083e808531a86f808912d14f0040300c0900014080321c07a290dc4808a = true := by decide +kernel
theorem c96 : R 96 1 0x4030840300c2100c030840300c2100c070840300c2100c0300c0307c0301c030840300c0700c030093053c0700c1402c14094140d8a22a41439110491e0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20)))) (appendSafe (appendSafe (cs c24) (appendSafe (cs c28) (cs c32))) (appendSafe (cs c36) (appendSafe (cs c40) (cs c44))))) (appendSafe (appendSafe (appendSafe (cs c48) (appendSafe (cs c52) (cs c56))) (appendSafe (cs c60) (appendSafe (cs c64) (cs c68)))) (appendSafe (appendSafe (cs c72) (appendSafe (cs c76) (cs c80))) (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (cs c96))))))
end Lu9d2
namespace Lu9d1
def R := chunk book fu9d1 fu9d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu9d1 i n := chunkSafe Lu9d2.safe ok
theorem c0 : R 0 4 0x218862188624f8625294a41046308621893c19862438626f8c21805e180541b8c23090e4f03e889063984a128764a8765a8e2389663a816063850641906461064611803d064190741909c1909c612082506431064310643106419070310644d0646109c6106431064310603b054730503909c83064600b4180a03509d11064311341d088210649309c61054a50942520c950d4b409c1102c74be2308c00cbc230972309063090630a200b8e40a9063090630022f001c0990630a665c906d197241a645387e4692a4a87e6c8aa2a9da5e81a0638518461444612e00718533185a320c614400d1c80b20c6120c602f0057800202483785332e4832e4831cc2b234250942b0ac97144250942b031c2 = true := by decide +kernel
theorem c4 : R 4 4 0x218862188603e93e1894a1890618862189261890e189be398626f9243d94a188c03b0cc3a0be4f8e6438a2288222a8223882e2f8d2320e20638505415054141cc450541d1cc150c423054231cc150c4150541d0541d21cb81ac150c45b0547308c73054311ccdf0706f074930507908c1508c61050bf110691149e1906d118611149f16c870748708c7316c8352c9752c5409c701145e18c64be218862188602e93e1894a18906188621893c27862438626f8c2189242c94a188c23090e4f904280802489e159b26c96a5a8be2f9361e81a06385064190641815419444190c4450642706427444190c419064190c4190c444134191ac1944427184190c4190c41816c1414c27064271841924c4412c194446a11c4615c6b11427444442d46a10c6a2a42b0ac0d0fc350e84505c2d0f2da = true := by decide +kernel
theorem c8 : R 8 4 0x201806018045580619806018060183e01826008060180601806018ce01806108060981e01866018045780601806108061080201806098420781c5681e0181e1181e0a8880288808058178882588834888401184953d01405014042940508c0503c0501c0501c1901413014050140501c6b014070142301c270141308c310140509c0628c07014070640504c0f014230141d08c070140708c0f07c6a00c6a038280ac6a1186419c6a22c6a282b2862188621813e4f862438623086218862498624312a18904438624913a52136308604993c4112e4190e1e84a5e97a3a8ea1e87a328ca16818e142709c270989111c2716c27134a509c311346109c3109c2708c271353309c4d20c270c48337c4d20d32224270c42308c4c23c4d294270c44d184270c08d11c6a22c462646a214462dc4d20c2321c4d20c2321c250942d3b40b2cc2d268631a2f8 = true := by decide +kernel
theorem c12 : R 12 4 0x20180601826018260180609806018060180201806098060980601806018045880602806098060f8060980a13806098060982601806008060115e0180a13802028060c01a0c02e0c0360c0760c0b4370f6111394a40300c030840304c0300c21080c100c0300c030040300c130843100c1300c0300c0300c1f00c0700c2100c3300c1301c2700c1300c0300c2107c0100c03008a22e40700c1402c1405414074140e052164141e08e26aa880200802001760082600826008020780202802008020082600826008020288e0080a0e8020e8020980209802008085c80a0081e0f8020981c568020283a1180a0e80223012230241a06e2307e230ac360ea231314f41f078b319c1f0cc1f0cc1f0741f0c8b10cc1f0cc1f0741f19c670cc671ac4716c33134231ccb8018300c84c13cb81acb81fd32251a4 = true := by decide +kernel
theorem c16 : R 16 1 0x104c3104c130c41307c3104c270c41304c1304c13078b304c2704c3104c130842030419048ab048a42ec2707c6000460064600f054170721f090279d6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16))))
end Lu9d1
namespace Lu9d0
def R := chunk book fu9d0 fu9d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu9d0 i n := chunkSafe Lu9d1.safe ok
theorem c0 : R 0 1 0x10c4310c4300849f0c4870c4610c4310c4930c4860643120c3137c9207ca4074610c0172781406c8321da2005a200804018080280c03810049c2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu9d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Lu9d0
namespace Lu10d8
def R := chunk book fu10d8 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu10d8 i n := chunkSafe noNext ok
theorem c0 : R 0 2 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Lu10d8
namespace Lu10d7
def R := chunk book fu10d7 fu10d8 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu10d7 i n := chunkSafe Lu10d8.safe ok
theorem c0 : R 0 4 0x10080a = true := by decide +kernel
theorem c4 : R 4 4 0x10030030080a = true := by decide +kernel
theorem c8 : R 8 4 0x100200000000 = true := by decide +kernel
theorem c12 : R 12 1 0x801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12)))
end Lu10d7
namespace Lu10d6
def R := chunk book fu10d6 fu10d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu10d6 i n := chunkSafe Lu10d7.safe ok
theorem c0 : R 0 4 0x8010190010301680100815801 = true := by decide +kernel
theorem c4 : R 4 4 0x3a900640002800401ab814 = true := by decide +kernel
theorem c8 : R 8 4 0x15200ac008040b000 = true := by decide +kernel
theorem c12 : R 12 4 0x2000150060300060080c = true := by decide +kernel
theorem c16 : R 16 4 0x2019c00a4033801480005000 = true := by decide +kernel
theorem c20 : R 20 4 0x40202a010153800a = true := by decide +kernel
theorem c24 : R 24 4 0x24520364020364073ac071dfd78340501c12177803 = true := by decide +kernel
theorem c28 : R 28 4 0x90090012402037803 = true := by decide +kernel
theorem c32 : R 32 4 0xe00c005004 = true := by decide +kernel
theorem c36 : R 36 4 0x503006d02c06d01806800 = true := by decide +kernel
theorem c40 : R 40 4 0xfb803fb405900197d802814 = true := by decide +kernel
theorem c44 : R 44 4 0x40002b803 = true := by decide +kernel
theorem c48 : R 48 4 0x2002000 = true := by decide +kernel
theorem c52 : R 52 4 0x800054804 = true := by decide +kernel
theorem c56 : R 56 4 0xa00800000000 = true := by decide +kernel
theorem c60 : R 60 4 0x80005000a0090000a = true := by decide +kernel
theorem c64 : R 64 4 0x10000a0010000a = true := by decide +kernel
theorem c68 : R 68 4 0x1c01e03006e02c06800 = true := by decide +kernel
theorem c72 : R 72 4 0x40048040a8040f441a03b803 = true := by decide +kernel
theorem c76 : R 76 4 0x3ef015701c07010195740701c0d5705ea804074804 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (cs c24)) (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))))) (appendSafe (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (appendSafe (cs c52) (cs c56)))) (appendSafe (appendSafe (cs c60) (cs c64)) (appendSafe (cs c68) (appendSafe (cs c72) (cs c76))))))
end Lu10d6
namespace Lu10d5
def R := chunk book fu10d5 fu10d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu10d5 i n := chunkSafe Lu10d6.safe ok
theorem c0 : R 0 4 0x60140c00c0b0303400181a0102b1e0110001e = true := by decide +kernel
theorem c4 : R 4 4 0x200012008001440402a02c300503d00401004010040001c01000010040112d4300096 = true := by decide +kernel
theorem c8 : R 8 4 0x680006e80006c010040107401024010540500415004000200d0140102401004dd50c05020f0900401ec821 = true := by decide +kernel
theorem c12 : R 12 4 0x802008000f4010040207a048120481204802a4803748020482a04c2e0281287155004010101e = true := by decide +kernel
theorem c16 : R 16 4 0x20099e0003d004ce0520099c0a40133814 = true := by decide +kernel
theorem c20 : R 20 4 0x120099c0bc802ad02fe000261c8220206b524ce0540101032 = true := by decide +kernel
theorem c24 : R 24 4 0x802670297004ce062008026703d0000a = true := by decide +kernel
theorem c28 : R 28 4 0x1c0ca900bd4802a00a900a4011e014 = true := by decide +kernel
theorem c32 : R 32 4 0x2a401580000e = true := by decide +kernel
theorem c36 : R 36 4 0x300987001800165c0d00018a8220680011446301018 = true := by decide +kernel
theorem c40 : R 40 4 0x2008020080200802008020099e018f00dda846000802678000f4010040133828 = true := by decide +kernel
theorem c44 : R 44 4 0x2000150000a8020099c0f6c6301018 = true := by decide +kernel
theorem c48 : R 48 4 0x80200802000510044a0520080200022000650000a = true := by decide +kernel
theorem c52 : R 52 4 0x3c068000c4000340007a0082a008020a8020482a0080a0a802008000703a0280204812008270b812041f5c010130e022 = true := by decide +kernel
theorem c56 : R 56 4 0x2000150000a800054090240902409520150240105401026e93750f020a0 = true := by decide +kernel
theorem c60 : R 60 4 0x100400052008000a400f8020080016c0100014 = true := by decide +kernel
theorem c64 : R 64 4 0x10000a80005420001f0000a = true := by decide +kernel
theorem c68 : R 68 4 0x802008020080200802008000d80201dd600119004000520380e0380e0380e0082a0002e03a168780c46700606018 = true := by decide +kernel
theorem c72 : R 72 4 0x200b040a4802c102f200c040bc0100014 = true := by decide +kernel
theorem c76 : R 76 4 0x44068000cc000340007a01016018069e06500c0500c0300c038653d0085a = true := by decide +kernel
theorem c80 : R 80 4 0x2000150000a8000540300014 = true := by decide +kernel
theorem c84 : R 84 4 0x4071d4040ac03014120947501c05014036188c80e0305a048041380a010a1404e019c011cd100014 = true := by decide +kernel
theorem c88 : R 88 4 0x4001c014800055e0405a0104701c75016d60bc030102961c070140561882 = true := by decide +kernel
theorem c92 : R 92 4 0x62b61200ce04701fc0620203350c070101e = true := by decide +kernel
theorem c96 : R 96 4 0x1b8362506a058341bee04872048120406606812048ee06c1a0681206137a80e038101980e5d80e3bcba3b80a0382443c760d41b00028 = true := by decide +kernel
theorem c100 : R 100 4 0x8020081a00812068024c81a4c81a009d44166f00edb000288036c029004041c01e = true := by decide +kernel
theorem c104 : R 104 4 0x80201dd80f40100014803760290040100401004010040100c4b00c0100082 = true := by decide +kernel
theorem c108 : R 108 4 0x802000e00f403ed014802018000f40300c0018028 = true := by decide +kernel
theorem c112 : R 112 4 0x2008003803c00201806018060181201f6e080b50000a = true := by decide +kernel
theorem c116 : R 116 4 0x2008002b03d0005e052000b80a40015014 = true := by decide +kernel
theorem c120 : R 120 4 0x802000cc0f40019014ec53164590102df40018819 = true := by decide +kernel
theorem c124 : R 124 4 0x4001b8148003602900c001a81efc001a019 = true := by decide +kernel
theorem c128 : R 128 4 0x803b021d006a1e000e40f4001c014 = true := by decide +kernel
theorem c132 : R 132 4 0x2011000a4021f814f803401e810 = true := by decide +kernel
theorem c136 : R 136 4 0x1e9ba2c836011241bf60481203c920481204066048b206baa0281209137c8220b12011c593283901c162383c = true := by decide +kernel
theorem c140 : R 140 4 0x4100c110589a0bbf1640226023f4110089608fb06841ee4580d5a02504b = true := by decide +kernel
theorem c144 : R 144 4 0x2680153400addc05401004001c028 = true := by decide +kernel
theorem c148 : R 148 4 0x2000e6638081806501405014050140501405014051e0441608282eb6029004001c01e = true := by decide +kernel
theorem c152 : R 152 4 0x101cdd0081e9ba0102900401344040e032 = true := by decide +kernel
theorem c156 : R 156 4 0x22c994219ba248160b8b82845914c0942c110040b170508001b0760d051004016781e = true := by decide +kernel
theorem c160 : R 160 4 0x9a0054d002b7701501c0701c0701c0101c4b4383d30cc3004c301896 = true := by decide +kernel
theorem c164 : R 164 4 0x9a200029344000521812688020005d0000a = true := by decide +kernel
theorem c168 : R 168 4 0x8668021024033401e800054d100014 = true := by decide +kernel
theorem c172 : R 172 4 0xf782002943fba052680153180a = true := by decide +kernel
theorem c176 : R 176 4 0x8a0882c48049164ca114070588e0f3028004f03d01405014050140130c010144b4383f01082 = true := by decide +kernel
theorem c180 : R 180 4 0x2018004203d00082052638004f03d00401004010040100401004d1006ea1167100096 = true := by decide +kernel
theorem c184 : R 184 4 0xc7424c3fdfde22e0791445211d0b1440187c0bbc45c192001100a40021814 = true := by decide +kernel
theorem c188 : R 188 4 0x24afc08401bc8148e01afc0d401bc814 = true := by decide +kernel
theorem c192 : R 192 4 0x80028b0be109a3e07934090240613d5d024090261b0355d024082709297e080027118174a1361a22824 = true := by decide +kernel
theorem c196 : R 196 4 0x3a00d0140501405014090140500c0300c4b010828020c802008320080e0c80202832008020080e0280a0cf88250a2028020380c7d513955c13824 = true := by decide +kernel
theorem c200 : R 200 4 0x270f900a9128107ae008d4d5204c7b4b04f77042a770f8e9607426bb8215300c4203c8812c412004c = true := by decide +kernel
theorem c204 : R 204 4 0x2ab9022503d4c4377819f384170042b7e8102e1407fe607938519f2c2940c5997046 = true := by decide +kernel
theorem c208 : R 208 4 0x8a42c800470511485712c1a0a2290aa2583414401744a702828 = true := by decide +kernel
theorem c212 : R 212 4 0x2290ba25834144051485b12c1a0ca018003803d656c2401a = true := by decide +kernel
theorem c216 : R 216 4 0xc66e83629124176e01a290c2258341445217c4b06828 = true := by decide +kernel
theorem c220 : R 220 4 0x80a290d625834194030e40702c0c0ca000d40a6225810 = true := by decide +kernel
theorem c224 : R 224 4 0xbb0379ba060511486d12c1a0a2290ce258341465f4010 = true := by decide +kernel
theorem c228 : R 228 4 0x80a2e0ee258a44a814234011487542c1a0ca290e601994144521c44b06828 = true := by decide +kernel
theorem c232 : R 232 4 0x7d06810941ec0105825c6e08943e900174001e40314828 = true := by decide +kernel
theorem c236 : R 236 4 0x2000fc0a4017f814802b60295b00a = true := by decide +kernel
theorem c240 : R 240 4 0x40602b413008657f810 = true := by decide +kernel
theorem c244 : R 244 4 0x3900dfc4a043800dac050281a = true := by decide +kernel
theorem c248 : R 248 4 0x7900010ee001340d7500010 = true := by decide +kernel
theorem c252 : R 252 4 0x2030c80a6b01c090240701c0502c071bc061aa0b0150580a = true := by decide +kernel
theorem c256 : R 256 4 0xfe00021f006f44d82c0d6c1a866168561a0781d88112cc61651a1e888 = true := by decide +kernel
theorem c260 : R 260 4 0x43821c0c07a028a4428960d06500c3820c0b030328100011 = true := by decide +kernel
theorem c264 : R 264 4 0x4570282587c1b0d83cfa43813c0f45812048120311a039ca04812048104e81a72812048a858c522244b06828 = true := by decide +kernel
theorem c268 : R 268 4 0xae0110562e08e54079008531b01d2a526144a814373814148922e91c1e4570282787c1b0d83c = true := by decide +kernel
theorem c272 : R 272 4 0x11e038120380c4882e0682e020c300ce110d4949d272a580143ea040179002186c1e4900782d068492a03c = true := by decide +kernel
theorem c276 : R 276 4 0x27c160467c030081b9501c0700c0904c0b01c0426cc901c0101c1302c1629e4c090240625c0902409034090340302c0b00093 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (cs c28)))) (appendSafe (appendSafe (appendSafe (cs c32) (cs c36)) (appendSafe (cs c40) (cs c44))) (appendSafe (appendSafe (cs c48) (cs c52)) (appendSafe (cs c56) (appendSafe (cs c60) (cs c64)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c68) (cs c72)) (appendSafe (cs c76) (cs c80))) (appendSafe (appendSafe (cs c84) (cs c88)) (appendSafe (cs c92) (appendSafe (cs c96) (cs c100))))) (appendSafe (appendSafe (appendSafe (cs c104) (cs c108)) (appendSafe (cs c112) (cs c116))) (appendSafe (appendSafe (cs c120) (cs c124)) (appendSafe (cs c128) (appendSafe (cs c132) (cs c136))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c140) (cs c144)) (appendSafe (cs c148) (cs c152))) (appendSafe (appendSafe (cs c156) (cs c160)) (appendSafe (cs c164) (cs c168)))) (appendSafe (appendSafe (appendSafe (cs c172) (cs c176)) (appendSafe (cs c180) (cs c184))) (appendSafe (appendSafe (cs c188) (cs c192)) (appendSafe (cs c196) (appendSafe (cs c200) (cs c204)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c208) (cs c212)) (appendSafe (cs c216) (cs c220))) (appendSafe (appendSafe (cs c224) (cs c228)) (appendSafe (cs c232) (appendSafe (cs c236) (cs c240))))) (appendSafe (appendSafe (appendSafe (cs c244) (cs c248)) (appendSafe (cs c252) (cs c256))) (appendSafe (appendSafe (cs c260) (cs c264)) (appendSafe (cs c268) (appendSafe (cs c272) (cs c276))))))))
end Lu10d5
namespace Lu10d4
def R := chunk book fu10d4 fu10d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu10d4 i n := chunkSafe Lu10d5.safe ok
theorem c0 : R 0 4 0x8c6c58202480e000790ec010040b0140b3fc3b0ec7b0343b0040902c0b3fc0b00c010cc0502c0302c0c4136780200d9a02802008767f802068760180e019fe06155b3c0701ecdd4c0901c070ecff0343b01c09034073f8aa = true := by decide +kernel
theorem c4 : R 4 4 0x80a0280a2380a0780a1180e028460380a1180a020140680e0280e0281e0280e1180a9e80a0eeaa0381e0381caf401000090040d0000703463004630040d0040000c0d02c0102c0102c7702c0d0040c43a8c6058181040501405014050140101405014050040505404006d1014011e4011e4790140418c0423918 = true := by decide +kernel
theorem c8 : R 8 4 0x8020a8020082a008020a838098020482a00802008020e802048020a80a0082a008000802e028020480200896a180a042f900415004010040107401024010540500415004010041507013004090040106c1500400038150140102401007570540502186b8c60081a058181b4401004630040d1dc0d01054 = true := by decide +kernel
theorem c12 : R 12 4 0x3a008c60099a0006d024090240902401024090381b0240900409054080701900401d644b31c05024086310e812040360081200822068120082206803358020482a04a8a0281a04820736401004630040d01040 = true := by decide +kernel
theorem c16 : R 16 4 0x188c6c5802068081bd200822068202580202816030bfc802088026205bf0040118c01034010104a = true := by decide +kernel
theorem c20 : R 20 4 0x1e8c60081a0881a02083d802008c62c8c60208300556114050045d0441b0105ad04d004630040d0440d01055 = true := by decide +kernel
theorem c24 : R 24 4 0x35005ce1181f004810044b0699e1a600c22ad818144010055a07be0ac0d0004f0341102c0b0105f = true := by decide +kernel
theorem c28 : R 28 4 0x8608eb606808174013d4000c0d01038d8320b82609400040280fc090003d0503a10d1a100000640133ccf12c790105a3fed0003101400044013384b = true := by decide +kernel
theorem c32 : R 32 4 0x29802318020680a088020680830510040150401004070440502c041aa3da6068081245b4c0d01024 = true := by decide +kernel
theorem c36 : R 36 4 0xba31802668181740902409024090040903c0902401024150205c07c01204010240112cc7014812040843ad802028020080e080850040015c0103401004010346300463044001540d0041100c10164010340d018fa = true := by decide +kernel
theorem c40 : R 40 4 0x31802008c6000920280206802060d5004150040105401004150040505401004010041d004090041501401054010002017c05004090040112c79014085a20481204802e181207812008120a812008120a810130c0120fe0480204802258f202812028109640902409024090040903e550140946c09004090044b1e405020c8 = true := by decide +kernel
theorem c44 : R 44 4 0x428026203794630040b0302e80200802008020080200802008020099e000ca028966303204896008947340902409024010240903c09004090540902053000570009102401004091e6d501104 = true := by decide +kernel
theorem c48 : R 48 4 0x80200802008020082a028020282a1102600802008020e802048020a80a0082a00800160da028020480200816e680a042f900401054141ac0100401004090040505401004010041d0040501c0103415004000a8690140d004090240104d4502409031868020e8020083a008020e8020783a0080a0e8020080267802000503380a0081c0d802009ba8781e070e2008660e9260281cc3670040102c0b004010304c = true := by decide +kernel
theorem c52 : R 52 4 0x398c6008160605d004010040100401004010040100401000730159f0040007c0767c0112cc7308fa812040e204816078220781a048b02581a058120082a0581a0081a04cd6058220581a0481891401054010041500409054010141508813004010040107401024010540500415004000b86f01401024010044b1e4050217c = true := by decide +kernel
theorem c56 : R 56 4 0x802008020080200802008020080200802000a20080046da2029ba3c1b9004150040105401024150040505401004010041d00409004150140105401000221d405004090040112c79014085a200802928020080200802008020080200802000643b80a00802000483e80a008963c21d00401004010040100401004010003100401004041e4050040b1e0d2 = true := by decide +kernel
theorem c60 : R 60 4 0x8700463504620beab802008020d8160d08d02318020681606073e463004010340b03042 = true := by decide +kernel
theorem c64 : R 64 4 0xda008000b8001740b9e00800390ba00836618960d0d70000a881a40c01c0a13c0b0304d = true := by decide +kernel
theorem c68 : R 68 4 0x100401004010053b0040d0040162c0d004c55689680e03116038160380e0082a0581a0081a088120680c2681a0580e058220581a0381887401004010040100401004010540133c0133c010040900405004cf00043004cf12c7843a087b000761b86005c01000674688821c01000050100900065468402301d12c782410b = true := by decide +kernel
theorem c72 : R 72 4 0x802008020080200802008020a8020080200812009020280023902008963c1e1004010040100401004010040100401d7401004090045d01401000451740112c78412008020aa4a008020080200a760081a00802c581a008163c17d004150040105401004150040905401014150040100401074010240622c0173c15004000d08101401024010050b1e40502186 = true := by decide +kernel
theorem c76 : R 76 4 0x20082a008020a8020082a008120a8020282a00802008020a83835802028020a8020007c4480a008120480285ebe04810be40105401004150040105401024150040505401004010041d0040900415004000e88701401024010041385c05021688020a8020082a008020a8020482a0080a0a802008020083a008120082a028020a802000704280a00812008026e8f202810c34010540100415004090540101415004010040107401024010540500415004000d88301401024010044b1e40502168 = true := by decide +kernel
theorem c80 : R 80 4 0x12e008c6018060081a2881a020c322318020080017c010008f0040d0040103463004632dc010340100059034030041300cb70040c3ea3541004010002f = true := by decide +kernel
theorem c84 : R 84 4 0x40300c0304c0300c0f00c0300c0304c0300c030089900c0300c0300d3d9b4003ea01806018060182a07806018060180609806018060180601807b080336cda011f500c0300c0202c0300c0300c0304c0300d1700c0100c03866194f400268e69603c03005d10089300c0129c0102ca668089 = true := by decide +kernel
theorem c88 : R 88 4 0x50802318020180206816060af00c0304c0300c030140300c0300c0300c0300c0300c03d8c014f0d28020a8020082a008120a8020282a11026008020083a008120082a028020a802001284f80a008120080225c7e02810b9401004010040100415014010141508813004010040107401024010540500415004002489d01401024010040b4f4050217c = true := by decide +kernel
theorem c92 : R 92 4 0x100c0300c0500c0304c0300c0300c0300c1300c0300ca70040300ca700e023c2018060180a018060180601eca018060180606802018060181a01c046e40300c1300c020340300c0345c0300c0300c0500c0345c0300c034f40239a8400054037440100c0227403004a702c0b29893 = true := by decide +kernel
theorem c96 : R 96 4 0x200802068a2068001e4630040d02c0c0ca008c60081a0881a0208d0041500401054010041500413024150040505423004010041d00409004150140105401000962840500409004050044b8fc050219a = true := by decide +kernel
theorem c100 : R 100 4 0x10040100401004010040100401005832b0a50144b35c0912c01128d2a3da4010340b030398020e8020083a008020e8020483a0080a0e80200802008020480e0280207802028026e8120384600817b380a042d196c010301e = true := by decide +kernel
theorem c104 : R 104 4 0x15231d6e0081a0581821c0105401004150040105401024150040505401004010041d00409004150140100401358a701401024010140112c050217ca774c010340c0be94010301b = true := by decide +kernel
theorem c108 : R 108 4 0xb700417001ea0be009945b8ba0b3901e5a8020581812c05010b101405010ac2bc050141b01c0761c0506ed62cc1b00c05048ab61c0706c0b0140506c0306c1b61954 = true := by decide +kernel
theorem c112 : R 112 4 0x2ec1112411359122fc041362c9945d172248208817a020b501405014050144b50c05dac050144b0040506405508b90154306c0512d430144b01c050644b01136b906e6f0e6573ac070240502061 = true := by decide +kernel
theorem c116 : R 116 4 0x23b996008963b8160d08d82048ee07c1a038106181204976048ee048ee568ee068120680e0483071de8120481e048120417cec81a2489204932038120444c58c050140501405014010140501405004050640501479014002ee71014044c4045a104 = true := by decide +kernel
theorem c120 : R 120 4 0x143c0501c782e4c71e101128c81922e802068020481a1c816068020481a058020681a058185a63812058120481c628160681206816068123b812041860681604816048ee058ee0581a0481894c01004010040106c770047631c1b14c0132c0102c0512c1b004763041b02c0102c011dc1b1dc0b06c0106954 = true := by decide +kernel
theorem c124 : R 124 4 0xcb06c39004eb05c0810e04812048122581207896008120c81204db20380a13894658122598e638020d80e0421d92048020498a02810f58102bd0f014c71e40512c058144b3195a32878 = true := by decide +kernel
theorem c128 : R 128 4 0x100401000d12640126401004032649902c9902c0100c01000be8020080205802008006781606802068020581a009320481a0580205932059320581a0081891401004010040106c99004990041b14c0132ebb004003440b0144b06c01260cd06c0b0040b2641b2640b06c01b6968cd00c092640f9bc090240900cbb26409264ad264bb024eb01c09060d9 = true := by decide +kernel
theorem c132 : R 132 4 0x355570040106c0b0684380200802008020e802048020a80a0082a00802008020a80a0080a118022e802001a46a80a0081200802068ee02810b96980200aae2e8ee0d80826c5d0040d004010343983c0b00c0b034010240d02c0d0340b030c8 = true := by decide +kernel
theorem c136 : R 136 4 0x8020c8020083209862008020c80203832008020c80200802038020c80a00832008020380202896a18006c1ba028020280cc36d8ee298006e896ba8ee00837b6816ba83444c01004010040107401024010540500415004010040104c150c4050040508c0117401000d636c05004090040106c770140861b5c011dc01148d912c77175751dc1a6c87f = true := by decide +kernel
theorem c140 : R 140 4 0x40701c0701c070040701c0701c0101c19174070044b318e437c010141b06c063ea04812048120881204802088060483e0783470806088360481071822008120a8a6a280a0d8360826dbe0080600806003d421c0100c01148df0044b00c5c72064 = true := by decide +kernel
theorem c144 : R 144 4 0x1ca018060b04b00c0238c0300c0300c0300c0900c0300c0300c0300c0901c0300c030cc0303c03024070266b04136e1148e5dc403005a13341a15f8401004010340f03c050746f03f6f03c6f03c3922c0d2d8bb = true := by decide +kernel
theorem c148 : R 148 4 0x104401148ed12c11174170441a6c06e822008a475896088ba0b8220d35c37411004523a44b0445d05c11069a21bb9c0100c0100c007a843 = true := by decide +kernel
theorem c152 : R 152 4 0x1e22c806088008d800dc09be26e8b20d8060822e008a60536c35ff8020036812c11004523bc4b0445d05c110041a69078 = true := by decide +kernel
theorem c156 : R 156 4 0xd704401148fb12c11174170441a6f8758206982200872048160881a0b8220637841403000fb04417041ba11bcc0f03c050040f02409014010340f03c0e4540d03c3903c110440f004110440d22c0f0340501c0f08947 = true := by decide +kernel
theorem c160 : R 160 4 0x208802ec1fe6e8220682e08818e30dd04401148fd12c11174170441a7106e822008a47b896088022e82e08834e10f1044ca3d40b04401174167005a = true := by decide +kernel
theorem c164 : R 164 4 0xf1004531290b200df0041a74861f31710712c1046453164c90440b029ce1fe018a482a162c8360b8220d398324110010301c1132d450445272864 = true := by decide +kernel
theorem c168 : R 168 4 0x8b2bb82204b167782cee0a1045770440935e57059d81422c98485eea2e804eb08d1611930909dcc10304171241a7506e = true := by decide +kernel
theorem c172 : R 172 4 0x2008120882e08ab4f208df22c8062c23a00800f109bea2c8220bb16003c021c11de4103310dddc1677850 = true := by decide +kernel
theorem c176 : R 176 4 0x22c8020882e0821a02802253d832404590041105c11001ea13a081f62c8020882e0880e02802053d03c45900411044170440079850 = true := by decide +kernel
theorem c180 : R 180 4 0x200822003ec1441c030441105c110011e7c858828060882e08800f808903164010448b044007b84e = true := by decide +kernel
theorem c184 : R 184 4 0x3f0fa3d8ee3b400360f841c070010506102438e70044b1e51a420bb0118e4ba00406048007a80a00800ff08df60480a0081e0781203802048320480e04802058de0481202812043f871c0105d5a7e028 = true := by decide +kernel
theorem c188 : R 188 4 0x21e2c8060141018434590440305a060ea162c82201408184245847c1105c4880844 = true := by decide +kernel
theorem c192 : R 192 4 0x8220080261242258220080e0b82e0880a053904b46409024170240b0240e454c902e490240d01c1647c0b034c90440904409020c338c0905c170440b024088a95c8b81e0782207816048208d8160681e078b2078b20681e06816078220581a07806198b20581e074509f44409044090341103c11124090240d0e4090e41044c07034170440905c17044090340d0240889934 = true := by decide +kernel
theorem c196 : R 196 4 0x246018060b04d01c0701c0701c0101c0701c07004070640734401dec4b3192239c0101405018fa80e0080a0080e0c8120380e03802038320380304816048120080a0280c7348459004010441705c11004007a86c = true := by decide +kernel
theorem c200 : R 200 4 0x82229800938960b82200836248160b8344141114c004944b05c110041b1240b05c1a20a0380e03802e180e0380e0080e0c80e0080e0c80e0380203802258f07724c7629e0280e0280c9640701c0701c070040701e550140701c0112c7946c0700405018c8 = true := by decide +kernel
theorem c204 : R 204 4 0x80a028220280a028360880a2c82e0280a0d996029960880a0225a0280e138ba0b8220b820b2834d380a0d2a90443905c110240c4ac07059da19208802292520382e088360282e088020d39046401064010041900401064010141900401064010040101c0106405004190040101c010144b1e0e8494050040501968 = true := by decide +kernel
theorem c208 : R 208 4 0x25e08800f78220b800fb8085f0c5044007292f000c9044042f416192028220280896822028220b80a0280a0b8220b822028209580a022ccd41cd291640105c1105c11004007a862 = true := by decide +kernel
theorem c212 : R 212 4 0x802008020880200802008b2008020a816029ba0026602816088009aad64580608816088149140701c0701c0101c0701c07004070640701c0731cc7004071e1290112d0016a8559d01118988b2008022482e0882e08808890d904401004524c40101c490111101417044170440106c01068be = true := by decide +kernel
theorem c216 : R 216 4 0x26a07812088120880e0581e0781e0781601822059160780619822058220581c7c4cc524dc4b00c016840b068588020080200802028262c81604ad6458060582205141330040102c0f03c0504c6f03d6b7546f00c0b0440b038b2 = true := by decide +kernel
theorem c220 : R 220 4 0x8009c9ba008220081499814708a62e0f159058129b8120182c1340100401004010040100401004010040112cc64dc05308df01cc3000dc = true := by decide +kernel
theorem c224 : R 224 4 0x2038020380e008120080e0481a0081b2cefa1c8121c80e2c81aea81a039d4784ec0f0040f004090340103c0f038c50040f03c0e4540d03c0f0440d22c0d03c0c40a0082a008020a8020082a008120a8020282a00802008120080a85a1e008007827202802848120428200ad60c80a84810be4e4010440f00c0102844 = true := by decide +kernel
theorem c228 : R 228 4 0x802081aa08872008120582e08802068920582e0614103c033415505c100f20082a008020a8020482a0080a0a80200802008020a80a0380a118020d802001e49d80a2980204812088022e916048122930d004010040100401024090040433c013f5150e4010240d004110348b030e6 = true := by decide +kernel
theorem c232 : R 232 4 0x82229800a38960b82200836248160b8344141114c005144b05c110041b1240b05c1a20a048120482204812058b203810a0816079ba0d26a0822e29816048020a8b2058ba008ba04810718b2058a6048a4b44f0db044530015512c170440106c4902c1706894 = true := by decide +kernel
theorem c236 : R 236 4 0x82229800a68960082e088020d8920582e0d1193e4f41b044530014b12c0105c110040106c4902c17068b282229292058020b82200836248160b8b84141114cd1044010695112edd02cd106878 = true := by decide +kernel
theorem c240 : R 240 4 0x822002ba02a8a0880265efe84a8a290f1165d90015937417044010344902c17030829f82229800ab8960b82200836248160b8344541114c0053c4b05c110040106c4902c170688c = true := by decide +kernel
theorem c244 : R 244 4 0x80e0880e0328207822008060f822038060f822058220481603236058160081603209b7d0858c4b004110044905a2c192722980225802008020d26e611ca0d0ed3b06c0057c4b3245831c0b1211902c170688a = true := by decide +kernel
theorem c248 : R 248 4 0x8020080292802008020080200802008020080200802258f07b28e028007629a028008740100401004010040100401004010040102c783d401011490140034a86048060b04d004010040100401004010040100401005db3444b31943010e701405000e6 = true := by decide +kernel
theorem c252 : R 252 4 0xa88b20882e088920b800275245905c1112417000448020080200802008020080200802618020098e63802258f090800b1ce2024287d401064010041900407064010141900401064010040101c0106405004190040101c010144b1e0ea514050040501968 = true := by decide +kernel
theorem c256 : R 256 4 0x2082aa008b20b8222482e00802050dd1641105c11124160f2008120b8201454c010440900830 = true := by decide +kernel
theorem c260 : R 260 4 0xaf80664822249908f0895d1648b045d52283a8b20b8222482e00802250a15b16417044490583a = true := by decide +kernel
theorem c264 : R 264 4 0xab2a8a5800a324c6e2a6008028d2bcae802689a200284918963c80a00a34842c4b521902401004d00a2aa0081e0e8020781e008023781204802008120481602802378120481072411e0014 = true := by decide +kernel
theorem c268 : R 268 4 0x8020c80200832008020c802038320080a0c802008020380202a163c8020080e022c2028020c1f0a980a0080a032d156c010040100401044110055b3155b0040135c002820282202808b0806008420880a0580204822028061082205822058088e8087840100401004010040100401004190040117401004010044b1e4070041b0110b06c0106918 = true := by decide +kernel
theorem c272 : R 272 4 0x2008020cbb692802008020b8020b8020080200bb6058f2c580064401064010041900407064010141909c3100401064010040101c0106405004190040101c010144b1e4003e955014010140661a008020080a008020c802008020080e008020282a008028a816038006e4010040101401004010040105c0105c0101c0100405054010051502c07000f0 = true := by decide +kernel
theorem c276 : R 276 4 0x8020c80200832008020c802038320080a0c80200832008020080e00832028020c8020080e0080a858f07f2b2028020280cc3401064010041900407064010141900401064010040101c0106405004190040101c010144b1e0fc55c050040501968802008020080200802008020c802008020080e00802021a200bb6258f0878007d401004010040100401004010040100417004170040700401010d10040176c4b1e10d00118 = true := by decide +kernel
theorem c280 : R 280 4 0x2c76f8222482e0045c224010640100419004010640101c19004050640100419004010040567c0106401004070140512cc64195f0140101c065ca00832008020c802008320080e0c802028320080287832878020080e008320080203802028330b204ae80a0080a032e50041900401064010041900407064010141900401064010040101c0106405004190040101c010144b1e10056c050040501986 = true := by decide +kernel
theorem c284 : R 284 4 0x822292d46596e00802d045a0b0c9004b7004005a4b7004b705c010040105c172dc172dc012dc0100167624003c20080200822008020d822008220b8020d8a6008a608802002d202802028320d82e00b425b2ca0d806008260b96e00834be594092dc09034b703c1105c090240d0e4090e4b659c07034172dc0905c172dc090340d0240889934 = true := by decide +kernel
theorem c288 : R 288 4 0x451004385c451034a31440c83864d7144011496f12c51174a31441a830758a0698a200870b68162881a518a206414415acb72dc1705c008b844 = true := by decide +kernel
theorem c292 : R 292 4 0x80228872002fa518a20081a9081651818415d0db144530017b12ca31440106d2102ca306894802281aa28872002f2059462880206a420594606141144011497312c51174a31441a8406e = true := by decide +kernel
theorem c296 : R 296 4 0x80200802b28020c8020080a0080a1380200832008020080e00832028020c8020080e0080a05ac8b82fa028020280cb9401064010041900407064010141909c31004190040100407004190140106401004070040512df85b97b01401014065ca0080200aca0083200802028020284e008020c80200802038020c80a00832008020380202816b22d8bc80a0080a032e577144530017f12ca31440106d2102ca30688a = true := by decide +kernel
theorem c300 : R 300 4 0x2038020380e0081200ab203ab20480202f0bc1aba0480eac81aae8aa031cd8703c0103c0102189394013940f03c013940f5740f0398503c0f5640d3945503c54433020781e0780a00810c1812028027281e0781cc281e07ab2078030dc36069ca078aa0281e074249a4010640100419004190041900407064010141909c01064010040101c0106405004190040101c010144b7e1725fc050040501990 = true := by decide +kernel
theorem c304 : R 304 4 0x8060180601806018064c80a4cd7ef880600b67201410041900401004190618b0040101c0101401004e500407015590141939401004050140500418609890140101c065a20082a008020a8020482a0080a0a80200802008020c828c580a0380a1180200b0a00300c380a0081204ab202836c281204b74c840100401004e5004e5004090240500789e1c01394013940900559034e5150f0 = true := by decide +kernel
theorem c308 : R 308 4 0x80e018060184a05912c28364e8143740300c85240190a0df1041a16a34802258d2008160d08d00c0307c0300c0300c0300c0500c0300c0300c0300c050040300c0300c050040300db300401904050094a = true := by decide +kernel
theorem c312 : R 312 4 0x20080200802038020084a128160586a44f1a20810718160517d00c0354ccd274a03847d3305a806368ae6691ed0836660a101c0701c0701c0300c0300c0700c07084852140806c8122481e2ca910509420fa = true := by decide +kernel
theorem c316 : R 316 4 0x201806219201085074a6e0d0b500c0300c852401f0a0e71041a19202808c68060081a0480a068c6028c6038060681a0081a0181a05806068160580a058188c40310c9007437200e5e3850 = true := by decide +kernel
theorem c320 : R 320 4 0x8a4e631e258360b07900c0300c43240270a0ef4dc1a192018064292012850768820d0b500c0310c9008c803ac410685a = true := by decide +kernel
theorem c324 : R 324 4 0xc8326018020184a05910793024e8143b4f4665192b489164ad40cac16a7a804cb80636052441e2408820d0dd8e7c4167e026 = true := by decide +kernel
theorem c328 : R 328 4 0x8060197e1f05a142e21e94c2d40300c85240950a16f1041a16a018065f87c49850b687a530b59100c02654030902b1ec2860d0302876 = true := by decide +kernel
theorem c332 : R 332 4 0xcd806018841a836441f2818343140300c0310c900cc803dc410686480642ae0189007a882400a100c03214900bc285cc410685a = true := by decide +kernel
theorem c336 : R 336 4 0x2018dab807a1420a208342840300cbf9a0390a0ff104a616a0180642a701b8507e8820d0b500c032149025c283ec410685a = true := by decide +kernel
theorem c340 : R 340 4 0x3338ae14088868830908d3d485e48430a10b104801433a21f20209508486e4009d90674032148e0fc8841d5132862 = true := by decide +kernel
theorem c344 : R 344 4 0x326048120332a04812048120181204dc2a9bba3df369681c8a81cc2bbaee1dd004090940b0a4410440b0285a80642ae2678505b8820d0a1e67970a04643c41e5046 = true := by decide +kernel
theorem c348 : R 348 4 0x88648a36549028d9002366401024013840100519464ade759b0a42d40c0f164ad2b0bc8020080200800cb800cc8021284a058161a912c08808b8b2058146965c01004e10904b0ec294091b0286c = true := by decide +kernel
theorem c352 : R 352 4 0x33e028c60281a0681a0509d004010040064c010019d0040198e63e7d819ce738ce32464c99cc0a3733a0032a0080212858278f65023e710ed9b00401095021343b0a11d02862 = true := by decide +kernel
theorem c356 : R 356 4 0x8860da36549028d8342361d10c901743720123e8850c3a1587e1d85a2f82e6a0a18740385491e8481344a93085a = true := by decide +kernel
theorem c360 : R 360 4 0x806219203086e4024ecf0a100c6d2405f49c804959e142218ae0586e248360508d1b45702ee31241b02846 = true := by decide +kernel
theorem c364 : R 364 4 0x36e0781e01816043720581a0781e0781a0781a058de078160281e05872048720781d1481606255c70e1b502c090340d0304ed58120181262802043d6040b1a7024010340903c0d0e4090e409021a90040c76c0d05c170241701c0d0240889902 = true := by decide +kernel
theorem c368 : R 368 4 0x8b21c81201818fb98a088182d4390340679c0b0340c11b8204ae607812043b8f08160b81204816828120682e0b8145e6ec0901d2302409019e9021fd02c17024091bc0905d23058bc = true := by decide +kernel
theorem c372 : R 372 4 0xe4812048060681e06872048720480cf58160682e0481a0481a058de0481a0b82e058188b74c086e43901c0a6d40c8140c18a1c8120b3f6628181e43901c1702c0c7e40b03050 = true := by decide +kernel
theorem c376 : R 376 4 0xe681204806068020783a06872048720480cf88160682e0481a0481a058de0481a0b82e058189572c09024030e4090440f01c3902439024067bc030e48b02439024392ac6f0243922c8b2ac384ab88e137cd6834d236e0d994e88a4e73bcf63a500814d58960d82ceb834d383605a08ea8360b82e05834a4409021bd0240d021c06ec0306c387fc0b0308c = true := by decide +kernel
theorem c380 : R 380 4 0x3ae048120781e048120340a06812068125680a0295854754090240f024070222b01a031240901409064e3124091241738c0836ba20481201872048120783a0480cfa8061c9160487204872558de0487245916558708673c090240302c090240f08c0b03409034067cc0b0340705c09034090340b024088ac0b05c170240902c0b0315c = true := by decide +kernel
theorem c384 : R 384 4 0x10a82cf545c13d0901a15429c906c050122c16bc8ff3d9003c0f13e8f982d048160b82d03814fd352374045e40677c070240701c1701c050241901a073bcef05c173b8b4 = true := by decide +kernel
theorem c388 : R 388 4 0x46d15c0b0dc4906c3611a218ae0586e248361b08d0b8862b8161ba420d86c27c030ac3f02c2d484f91f850 = true := by decide +kernel
theorem c392 : R 392 4 0x20180601806018060180610806708060184a128160586a44802c2836298164e1f500c2502d2e4cc7d3ed2c142038021281697aba05f4a690b50940b4bc5502c5f1f846 = true := by decide +kernel
theorem c396 : R 396 4 0x40700c010940b0a4364d453028648646d15c0b0dd2106c3613e018561f81616a422f8fc2840300c0301c25094350a40b2c401395779940b348a0 = true := by decide +kernel
theorem c400 : R 400 4 0x44315c0b0dc4906c3611a1a8644315c0a2ac4906c36166218ae0586e248364708db2ec90dc0bb745d0d846 = true := by decide +kernel
theorem c404 : R 404 4 0x11b45702c371241b0d846f522b817d389206858234362191a0586e248361b09f10c5702ee31241b0d846 = true := by decide +kernel
theorem c408 : R 408 4 0x201806018d83386e0d2722e91c324855c0650d937204a811a368ac5286e248364708d384010954702d2f127ab0285a = true := by decide +kernel
theorem c412 : R 412 4 0x100c2100c030840300c2100c070840300c0301c0500c026421d01c07214430506b204890518b2a4405021d00c08654241a47b0d50c624d21b60143a019c0c984a0586a1a274c3a583c40300c0300c0300c0301cf4894851b40133ee5b948106c81204a9100dc = true := by decide +kernel
theorem c416 : R 416 4 0x10f806429204f86e402f6540b300c032fc3e274f1139791f85a80a00802008050f802018010b802028022e8ae058160215e2e940ba8a24786c7d40501221024028640115c0a2b4a04f1770d88c = true := by decide +kernel
theorem c420 : R 420 4 0x80e0380e0380e0180d1232e038061080e03b7edf81038b8244bbe54810a0bbeef2091280600332128161a86a1b822050db10806219203786e402fe540b300c030ac3e1b4f11397d1f85a = true := by decide +kernel
theorem c424 : R 424 4 0x201886480ee1b900a395028403214901d437201452a050c3a429203986e40286540a11b45702c3706c490d846 = true := by decide +kernel
theorem c428 : R 428 4 0x1118111080601806429203d166402965410300c05004010040288c010021b004050041bb9c0b02c042c41b2813f044370d8fa80621ae03c86e402921b0a1854910d8b5204d12a046 = true := by decide +kernel
theorem c432 : R 432 4 0x2018da2b14e1b8360b91c2840300e155c0a90dc80544a816a01806369203fa4e4029e540b500c03214901f4372014d2a05a = true := by decide +kernel
theorem c436 : R 436 4 0x4460190a9c1061b900ab9502cc0900c85240a10dc80554a816a01884408361b900a986c284031b49028c372041723850 = true := by decide +kernel
theorem c440 : R 440 4 0x8940500ce1094591ec35ec563eb86d80a0280a0280a0180a01842023360290adf9524780c459024480cb0952a31e10e804ceace1b112a3a4cafbbc31c030ae68214f1eb1593c050 = true := by decide +kernel
theorem c444 : R 444 1 0x22d00c0903c6f024028bc0900c2105c030240904c170346f024cd058db = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (appendSafe (cs c12) (cs c16)) (appendSafe (cs c20) (cs c24)))) (appendSafe (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))) (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (cs c52))))) (appendSafe (appendSafe (appendSafe (cs c56) (appendSafe (cs c60) (cs c64))) (appendSafe (appendSafe (cs c68) (cs c72)) (appendSafe (cs c76) (cs c80)))) (appendSafe (appendSafe (cs c84) (appendSafe (cs c88) (cs c92))) (appendSafe (appendSafe (cs c96) (cs c100)) (appendSafe (cs c104) (cs c108)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c112) (appendSafe (cs c116) (cs c120))) (appendSafe (appendSafe (cs c124) (cs c128)) (appendSafe (cs c132) (cs c136)))) (appendSafe (appendSafe (cs c140) (appendSafe (cs c144) (cs c148))) (appendSafe (appendSafe (cs c152) (cs c156)) (appendSafe (cs c160) (cs c164))))) (appendSafe (appendSafe (appendSafe (cs c168) (appendSafe (cs c172) (cs c176))) (appendSafe (appendSafe (cs c180) (cs c184)) (appendSafe (cs c188) (cs c192)))) (appendSafe (appendSafe (cs c196) (appendSafe (cs c200) (cs c204))) (appendSafe (appendSafe (cs c208) (cs c212)) (appendSafe (cs c216) (cs c220))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c224) (appendSafe (cs c228) (cs c232))) (appendSafe (appendSafe (cs c236) (cs c240)) (appendSafe (cs c244) (cs c248)))) (appendSafe (appendSafe (cs c252) (appendSafe (cs c256) (cs c260))) (appendSafe (appendSafe (cs c264) (cs c268)) (appendSafe (cs c272) (cs c276))))) (appendSafe (appendSafe (appendSafe (cs c280) (appendSafe (cs c284) (cs c288))) (appendSafe (appendSafe (cs c292) (cs c296)) (appendSafe (cs c300) (cs c304)))) (appendSafe (appendSafe (cs c308) (appendSafe (cs c312) (cs c316))) (appendSafe (appendSafe (cs c320) (cs c324)) (appendSafe (cs c328) (cs c332)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c336) (appendSafe (cs c340) (cs c344))) (appendSafe (appendSafe (cs c348) (cs c352)) (appendSafe (cs c356) (cs c360)))) (appendSafe (appendSafe (cs c364) (appendSafe (cs c368) (cs c372))) (appendSafe (appendSafe (cs c376) (cs c380)) (appendSafe (cs c384) (cs c388))))) (appendSafe (appendSafe (appendSafe (cs c392) (appendSafe (cs c396) (cs c400))) (appendSafe (appendSafe (cs c404) (cs c408)) (appendSafe (cs c412) (cs c416)))) (appendSafe (appendSafe (cs c420) (appendSafe (cs c424) (cs c428))) (appendSafe (appendSafe (cs c432) (cs c436)) (appendSafe (cs c440) (cs c444))))))))
end Lu10d4
namespace Lu10d3
def R := chunk book fu10d3 fu10d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu10d3 i n := chunkSafe Lu10d4.safe ok
theorem c0 : R 0 4 0x8120403a0080a00812068120703604812008120a81a318123182e0780202802068100f0320081a058035b8160b8160281606812044f4d7401004010041505017004010041d004050040100401004010740102401054050340118c1518c01004011dc1d00405004010341500400040130140d0040b024010040b1dc0502c090324480a020120281a028020280a068c6028c6028020282a0880a0680a0080847808038020283200822008220880a068082b80851321004010043b004190040106401004050040502c270040d00401004010000500407004190140d00463004ff0ec01004010ec05004010343b0000300406004050140d0040b3fc0700405034010cc0502c070328a = true := by decide +kernel
theorem c4 : R 4 4 0x812040a2028020481a07b260281a31812318220780a0081a048de048020681604802058220581a0680a068c6048c4b94090204d00405004090340f02409004090540d18c0918d3b03c010140103408138210040d02c010240102c1702c0502c0d03409031a4e02a0e827014000440c09031024000bc15034620b4621041008c05000350540c0c83f1b83d030070340a064010441102c1102c0d034050340612c2276f60a40118842084010040d0340102c0cb1887 = true := by decide +kernel
theorem c8 : R 8 4 0x8020083a0e0c6008020080200802028020283a0081600802008222280200802028020081a0e8020082200800120c20281a008160703600802058220781c358021983a4980a0581e0648900401004010041d00401004150709b014010141d0040100401114010040103c01074050041d00401004000885f0140103c010040b04405004013141d31405039fe802000b6008020080206802008020081a31802318029d8020080206803298002e81a0281a058160b032048160081605818c34090205900401014090340f02401024150240d18c0918c1103c05004010340811c00124002940d0140900401024110240506190 = true := by decide +kernel
theorem c12 : R 12 4 0x420f631802000dc2781a0081a05816060ff004001dc01004010040b004010040102d41005410040100411004ab004010004500400284010141902c1102c045a20080038ae69280206802008020081a3180231802008020012608802068020004e068160081600802020f20680a06816008160582205818dc4010006d004010040103401004010040d18c0118c01004014ec01034010006f034050340b004000840702c0102c0b05c0b03190 = true := by decide +kernel
theorem c16 : R 16 4 0x40100401000950040d00401004010040d18c0118d3b0053b004090040d0140d03401034fd454110040103401000410340b0040b02c1102c0c70a00802008020a82848802008020080a0080a0a8020680200802008020e8020480c468023182a31802008022c83a0080a008020682a00800140f60281a0081604802008162c80a058120649d0040022c0100401034010041500411004110040d18c0118c0100415004110040d004090040d0140d02c0102e530003f0340b0040b0440b0440b031d6861f0890040004c0d004001846e2040d1887f18c010041017c0c20c010000b0100d034010305d1b83d0340a2840a07c0b0440b030a5031b5 = true := by decide +kernel
theorem c20 : R 20 4 0x200802008020a8284f80200802008120080a0a802058020a802008020082a0e0ca0080a058020682a06802008020b83a0080a038020682a00800181020281a0081604812008160b81205812064c5004010040105414274010040100405004050540118c010040100401074010240105401004014ec1d004050040118c15004000b07f0146300541024010041322c055040918a268020a8020082a008020a8020482a0080a0a8020d8020a8020a802008020e802048020a80a0d802ab82aab8020e8004a8020883a0082a028460082a008360a802000543e80a0d80205812008020582202816048354f40100401000970040d00401054010040103463004630240103405034110040d0040010c0d02c0102c0b0440b03168 = true := by decide +kernel
theorem c24 : R 24 4 0x8284c828390ea0a83834828290aa0a8440b82a0e82a0e0c60a0a20a13e118284e0b445074440103b03a0e83a258f2110b0c34010540100415004010541c19c010241500405054010540105401054001c40105401074010540508c01054050542205c01054010040107401024010540500415004000e08701401024010040b1e405022808020a8020082a0082a0082a008020a8020482a0080a0a8020d8020a828488020a802008020e802048020a80a0d802e782ae7800368004b810268020a8020006c4280a0d80261812008022582a2580a618120d5290040100401054010040100405004050540100401004010041d0040900415014010540100401cc41d01401004000c8830140102401004c573405021d6 = true := by decide +kernel
theorem c28 : R 28 4 0x200802008020a82a0080200e660080a0080a0a8020680200802008020e802048020a80a068023182a31802008020883a0080a0080a068020682a008006118a0281a0081604802008160880a05812064ed04c1304c1304c130c42107c2203c1504c1304c9f04c3304c930641324c13048aa2ec182d43304c230753d088ae5a2008020082a0082a0a18200802008020c80a0080a0a8440a802538020982a4980209802008020e802048020a80a53802e882ae8802098005f8020a838588020a810568020a802001505c80a53802058120080a538020582a0580a05812535dd004010041500415050c100401004010640500405054230040d0041300413004010041d00409004150140d004630546300413000bd00451074010540508c01054010341300400298b70140d0040b024010140d0040b1440502c09032da = true := by decide +kernel
theorem c32 : R 32 4 0x200802008020a8286a802008020080a0080a0a802068021d802008020083a008120082a0281a008c600ba6008020e802028021d80206876008026b1a60281a00816048020281a00816028160481936401000cf00401004010343b00401004010346374c010040174dd30043b0343bcdcac3440d0140d02c0d02cd70240b0040b02c0c66a008020e8386580200802008020080a0080a0e802058020080222802008fb9a802028020081a1d80200802008120380a068020581e0080a068020581203846008163e80a058120647500401004010545d004010040171405004050549700401004010041d00409004150140d00463004010045107401014010140d08c0103401000c6324050340102c09004050340102c0502c0103262 = true := by decide +kernel
theorem c36 : R 36 4 0xe503c1103c0d03c110bc111240f03c0d0e40f0e40f040e63840c554490440f124490440f0441103c0d03c0e6040d03c0e3ac0f03c226ae028087180a0281a02836028164c80a4c80a068720287205802028320280a0598a0298a029307081a0080a0e9320680a059320281a029d60580e028320581a0680a028390e6e81e0780a0080e0685e078120081e0a81a1c81e1c8106f80a008160682e078de0781a0781a0582e0782e0b8020682e0581a0781d77357004010040105401004010040500405054010340100401004010441d044010240105405034010e4150e4010040104401014010140b0040d006530040f03c050340102c09004110040d0440502c0903276 = true := by decide +kernel
theorem c40 : R 40 4 0x100401004003c401004010040500405074010340100401004011dc451dc0103c083cc05034010e41d0e40100401004050040502c0103401074011dc0e3b40f0140d0040b0740b03c1d004770040d1dc0502c0f0341d032b2ef0040103c0d004091dc2f834e903c0d0e40f0e4010040b0340f1dc011dc0f1dce903c0d02c0f02c0f1dc0d1dc0b0340f0318d80a0880a021d2028020880a2c82e0280a02802028320282e248220b822028220282208802088220280a028020243873b1202808d58091e37101405014110140506c05004110141105c0506c5301453014010141504405010e90140638c1b0140105c0512410394010141905c11004110440506c046a4048e9fe = true := by decide +kernel
theorem c44 : R 44 4 0x812041fa048020580a0381a0483607816008120c81206872048720780e0598a0082e0380a138147f81a07812268160b82e0081a038120681275399014230140508c05014230147903c230140708c0512c05014051e44743c0531c0f0142301c4b0141908c6101c0508c0531c051e0f63e40638c0542c070142303cc7014790141509a3101c4b038fd01c0f08a8af903c110140f044c505c110140b0140f1240b03c16820ff038c5f703c110140703c11014c5040e103c170416503c0a3ec05038c5 = true := by decide +kernel
theorem c48 : R 48 4 0x21e00802178ee00802179d20781a1c81e1c802008ee0581a008020780a0e81a0081a079d20781a0581e0581e068ee0581a07818cc42c0f0bc770140103c150bc0f0240103c150343903c39024770140102c0d03ce903c0d03c0d02c0f004771dc0d1dc0b0340d0140d01c0f089c08020080200206008020083a0080a0080a0e8020680200802008024c88a4c802078008280a068021c83a1c802008020020e02802028160081a0083a00932072020780a068020583a0581e009320081a4c80a0581e0683a7557900401004010040d0040126401264010343900439004990049903c01ce60f0040b03401264090340b0040b2640d2640b034013a99a = true := by decide +kernel
theorem c52 : R 52 4 0x2320781e0b80a0081e0a81e06806178ce0b81e048020782a06872078720482c8d80a0081e0a8160682e0181e198de0781a0781a0582e078160681e075dcf44010540100415004010541c44c011dc09054010040100401004770747700575024010540506c0114c1514c01004011dc010641445c050040502c2312c0106c015d4011d9104540506c0102c095d4011dc0106c770140b0241ab1a0082a008020a8020082a0e21a008120a80200802008020083a008120082a0283600aae0aaae00802008ee0082a0280202836118020d802002148780a0d8020581200802068ee02816048352c4010040100477004010040103439004395d4015d40102401004050740d0040dcee0f1dc0b034010240d02c0102c0d1dc0b03190 = true := by decide +kernel
theorem c56 : R 56 4 0x918020782e0781a0785c9082e3781e06872078720082c9399a0682e018021981e0283a0682e0782e018de0781a6681e6681a07818d140705c070191f004050040301c3305c0701c0101c190340705c0305c0101c1902c17004050040b0192646c010159d6740661a048120482e04812008120d8120723a0b812048020482a0d8a6048a60b80e0423e0080a008120a816078960d82e012448c8020d816008120a816028160d83604835044090211d0bc0903c0903c1d0240f0cc090440f16c0903c0f03c0903c090540f0440907c0f0240d03c2f0bc2e4842f19c2f0442f0342f03c0f16c5a4940f0440f0745b1cc090e48b03c2303c0d03c0d04280 = true := by decide +kernel
theorem c60 : R 60 4 0x28207822b9a4a0781a0885e0882e0781e0687207870ab820ad80a0581a0b822078228281e0081e0a81a0781a0582e0881e0b82e088160681a0781d713bd3b03c050042f48c1105c0f0240103c1503c0904163039730140102c170440f0446f03c0f05c110141705c010441148c110140f03ae06b26a1785e0880a0085e0581e0826e028020581a17822178b2178de1781a1781a0585e0885e018ce008220885e17306078021783a1c81e1c81606816028161785d6f40d47044010e13302c1103c0d05c11014010340cb709e = true := by decide +kernel
theorem c64 : R 64 4 0xa781c9b8021c812078020526600818bd8188d802065d85941100439024170440b031718440b0440d05c11032e82aa2c8021c81e0880a002de628220682e088197312d044010e4110040d02410584050040b03411034170440cb90be = true := by decide +kernel
theorem c68 : R 68 4 0x2960781e0b80a0081e06806178ce0b81e06872078720482cb580a008160682e0881e088de0781a0781a0582e0881e0b82e00822088160681a0281a0781d7b3e54903c0f22c050040f0e40f0442f0440f0240103c150248a5a405004070e48b0440f0446f03c3903c392ac8b0440f22c8b00411044ab0e4390143903c0ebd1f2a22849f8209825e002220d8209a8220b29a04800a582a0d8a4a48a4ac820b329cbb80a008147b8960d82e082a608a08a8834728ba0582e082320b82e00822088160d83602835433497949903c0e4f41103c0f0040f031404ec110140042c1b044010e17502c11034170440cbc10e = true := by decide +kernel
theorem c72 : R 72 4 0x810ac8120881277822078b20b812049debb812bb82e08812088120481c809de082fa7e9de5d82e088120b82e089de5d9de04811803495303c0f0440f2b42f0442f1645903c0f2b6b903eb9024105ecad0340f0340f034030440f00c33044ad034ad03c0ebf97aa881e07822079c60885e088920481cc281e719560795604820bc9c6068920881e0881e071da7181e2482e0881e24892089c60681e069c60781d7e3a94d03c0f05c0f0140103c0b03c2e4e4c902c0d03c0d024165b4090140102c0d05c1103c1103c0e6140d03c0d02cc903c110440f05c17004110440b03c0b0340b0140b03c0ebe22e = true := by decide +kernel
theorem c76 : R 76 4 0x20481208802028020481a0881e0882e04812008120a81a1c8121c82203c9a028020581a0b8228281e0081a0582e088120b82e0082208816068160281606812063fd01c1701c06634010140100c0707c1701c07004070640705c030040704c0b05c010140102c066392900405014065a30e0781e0880a0081e05822178220b8020783a048020782a059560795604820c480a008165582e0881e088de0781e0081e0a81e0789a0581e0b82e0881e0b82e00822088160781e11816028160781d774fd5f041745997656c0500410574590596d01c005ac185a4165fc11044170412905c17004110440b0417d014005c4190296f1b97839c04a21a6c09ca = true := by decide +kernel
theorem c80 : R 80 4 0x2048120880a00b86028020482a0481a0881e0882e048020482a048020482a06872048720880e02802028020581a0b8220781e0781e068160482e0b802088220482e0b802088220580a0581a0481a0580a0581a04819544095cc090464f014010240d0440f044170040905409004090540d0e4090e41101c050140102c0d05c111bc0f0040d02c0905c170440905c17004110440b034090340b0140b034090324480e0880e03322028020880e0882ec980a0382e0882e0880e08822008b22c8160880a00816038de038020280caf4090240904409024010241b0440f044179540506c530245304407021910140102c0f12c1b05c11414090041b02c170440904411004591640b06c1b0141b14c0914a08 = true := by decide +kernel
theorem c84 : R 84 4 0xcd81e0281e088020081e0680a02822178220b8120081e0a81e06872078720281208342008020381a0b81e0b82207822078de0781a0781a0781e1181e0b82e008220882e0881e0781e0e81a0281a0781d7781e065390041500401054010041500411014150041b0040100401004110741100417024010540506c0114c1514c01004010440106414664050040502c2312c0106c0105c010412a6540506c0102c0905c010440502c0906a9e802008020082a008020082a00822028020a80a0a8020680200802008020883a088020b8120082a0281a008720a87200802008220083202802028160081a0082e008220781e0281a008160482e0082202816048194f409024090440170c0906c1103c1105c090040905409004090541b14c0914c1101c0864c05004050040b03c4b06c17041306592e7841b02c0905c17004110440905c17004110440b0140b06c0906c0b0140b06c0906aa8 = true := by decide +kernel
theorem c88 : R 88 4 0x204812088020080a0081206822078220b812008120a812008120a81a1c8121c822038020080a008160682e0881e0781e0781a058120b82e00822088120b82e0082208816028160681206816028160681275515a903c11004010140103c0d0442f044170240103c1503c0103c1d0343903c39041ab004010140101c0d05c0f1241103c0f08c0f03c0e6040f0340f03c230241705c010441103c1705c010441103c050740d0240d03c050740d03c0cb634a0781e088020081e04822178220b8120081e0a81e07812075ea04820d3802001f57382e0881e0881e07846008de0781e071d60781e0b82e0b822078120781cfe405014050119f014230141103c0501c0501c230140d014050141111c110141701c0508c070142301c0d0143908c3901411011a30199d01c0501c270140d03c1703c1101c170141103c0e8e40f0340eb640708c05032a8 = true := by decide +kernel
theorem c92 : R 92 4 0x802008020b802008020083600800d782e008020083629802298020b80200372008020082a0580a25836008020936a0d80a0d8160b8008c81205802058160d3e9004006bc0111401004010041d004110140101401004006cc010040104401054050040502c01004011142f0b9b1014470040b004110041d0bc2e6dc015ac8b0bc670bc590040b0440502c2e962038220380cd68020080a0880e2c82e03802038320380e0b8220382e0b82e008220880e08802008020380cd0808d18012060ece808d24090240904409004090241b0440f0441702401024150241b14c0914c1101c086b40103c1d004010240e3f41b05c1066c0467c008fc1ac140905c1705c0104411024050521c = true := by decide +kernel
theorem c96 : R 96 4 0xf28221c800de8160b822008020081a248160b81a0615100417004006e401004010040107417004010040105c010041305c0102c17004010040b001bb0158846c07624005a2008020082e0097600800d982e00976bb802bb82e00802098020080a0e9760b8027ecae5d82e0081205802059765d2e5b50040f1240f0340f0b9b11246f03c0d0e40f0e401121bb02c0d1240f0041303c050740d03c4905c0f1bc0f02c0f02f3d0340f031a2 = true := by decide +kernel
theorem c100 : R 100 4 0x8020e8020083a008220083a0081e0e8020283a0081600802008b20082a0e386008020e80a0080a0588e6e8020d800d78020880200268df80a2e8020581c8e8020881e073a6008a60a8a602816078b93b40100401004110040b0040107411004110040103c01004051140b0040b3f5150440102c0d004006cc1103c0d02c0102c0f0440f0e4010e40b031ccdf8020085e0885e0580200820e08160685e0083a2c802088021785e0288a058020585e173622c8de1781a0585e0585e172422c8de17872078720581a17818f940100401054010040100401064148bc05004050540100415004010040100409004150140105401004090040502c11004004c9bd01401014010040d06405021f4 = true := by decide +kernel
theorem c104 : R 104 4 0x2008020080a91802008220b8020082e0082e0880208812008020283a009fa8a82200801108160b822048020b82291820be734010bc450042f48c010041105c6f03c0f004010420703a1302c17004170440104405004170446f03c0f05c1148c110398482a0a3962282a0e82a2d82a118e60a838e483a0a844e38460a81a228889c38a2381a228b62d8220a81a458b62d818b9401054010440100415051c300401004010140101401004450041102433004110140b0440100401004050040502c010540100136704050040b024087bc015ac190140b0221c = true := by decide +kernel
theorem c108 : R 108 4 0x802008020a8020a802008020a8020882a0880a0080a0a844868020680200802008020883a088020b8120082a0281a008720a8720080200822008320a8c20280202816118160081a0082e008209e39e0281a008160482e008220081a0880a05812066190040100401054015cc010041500411014010140148c0100401004010440105c090041501401054010040104401064050040502c01004170041103c0f014016240905c0104401624110140896200802008020a802008020a802088132780202802068020080200802088020b8120082a0281a0082a0080200822008320280202816008020b8020881e0780a008120b80208802ce82202812ce4c500415004010540102415004050542324c010040100401004110041702401054050041500401004110041905225014010140b1e40100417004104e9cd01401014170041100523044050224e = true := by decide +kernel
theorem c112 : R 112 4 0x2008029280208802008360080200802088020882e008362980229802008020082200800fb816028960d82e0082e0880208284eb83602836058020582e0082e088020825cef83602836058020582e088160d5150040149401044010045d0040104401044170045d14c0132c010040104401001f502c0502c1b05c0105c105045d02c0102c1700417044010440476c5d0141b02c0102c170440b1723a812043a61781207812078b60482207812078b6048160781e0781207822043de07812078160481a1785e1736e178b2173061785e0685e0581e2d83a3981e0881e058120682a0681e2d8b49281e0881e0581e068b60655100415004010540102415004050542244c0106c0100401004010441d0440105c09004150141b004530545300401004110041905225014010140b08c4b0041b00417004104f9d10141b0040b02417004110041b0440502c0906ac6 = true := by decide +kernel
theorem c116 : R 116 4 0x80e00802038220381a00802088122c8923780e0687203872008020880b2c81606802078920082e0880208816028160680206892088de0681603892248220581a03819097640f04439824110341704401034107fc0b0344902c17030bc8020080200802088020081600802088020882e0081661802848020082a0080208802003f60580a859860b8020b30e0082e08802083da0080a0c82e08815823e90041500401054010440905401014150041b0040100401004110741100417024010540506c0114c1514c010040104401064147e4050040502c2312c0106c0105c010412c7540506c0102c0905c010440502c0906a9e = true := by decide +kernel
theorem c120 : R 120 4 0x22c87200802088010898a0b8220081a249560b818504110e41103401004108140b03417044010344902c17030b4ed8020081e08e7e0781a008020885e0882e8281e068720787200802083fa0581a078020a81e0b8020b822008220780a0e81a0081a0b81e248228281e06816078160782e0b8220581a078192b40100401004110040d0040104401044170040d0e4010e401004fd0440102c0d05c0105c11004110240f004050740d0040d05c0105c1103c0d02c0102c170440b03208 = true := by decide +kernel
theorem c124 : R 124 4 0x3ce008020791607872008020885e088de07802009150680a1c91600916088020881e0283a1c8021c91607baa088de078725581e5581e45916089561c81e1c3e5e277400759d1041964541b00401041bf04417411e906c5279c53001d9054010420a7aa17028f912c1b05c0105c11004103bc043c41b0041b059b5124114115106c0a7b40a48c1705c1102c1a8fc1a9d20781e0081ce78220781e068020039a0821e0d8221c8010a8160b8220081a248160b8188c7ac0e704390040103c0f029bd0340100401031bb02927030bc = true := by decide +kernel
theorem c128 : R 128 4 0x2038020380e2480e0580e00e8603810e38920581a0381a00812248026482203822058120581a0081a2480b2ce820581a248220481a0580e24892088160680e063fd0040100401004110040d0040104401164170040d0e4010e40100411004110440104405004010141d0340103611044010021d314053140d05c0105c105540d2ac0175c17044ab0323a80200802008020880200836008020a80208802088b200836298022980200822008010c816028960d812008360283600802092a60d816008160182205834f57a40f0040f05c0f02c070040f03c2e714c902c0d03c0d0040905a0f02c0d324013241103c1103c0e3cc0b0040b05c0f1241103c0e6140d02c0f02c0f324c90440b0340f03224 = true := by decide +kernel
theorem c132 : R 132 4 0x802008020082e0081600802008020039264816068020682e0082e0880208812048020220a05802059fa8a82e008160682e0082e0881206816008166482205818ff401004010048b004390040100411004110048b0048b0440104409004010141d0e4010e4fd4548b004010e48b0048b044090e4ab005d722c112ac3875a008020080200822008020d80200822008220b8020d8a6008a60b8020b82200822048020080881836008367ed7608802004520580a258360b8020b820ac836058020582e088160d475004010041500401494010440103401004110041105c010343900439004010540105c0105c110041102401004050740d0040d3f611044010022702c0502c0d05c0105c1055c0d02c0102c170440b03276 = true := by decide +kernel
theorem c136 : R 136 4 0x802008020082a0082a008020a802088120080a0a8020680200802008020883a2c8020b8120082a0281a008720a87200802008220083202802028160081a0082e008220781e0281a008160482e0082202816048194f4010540100415004150041500401054010440905401014150040d004010040100411074110041702401054050340176415764010040104401064148bc050040502c23374010340105c0104146794050340102c0905c010440502c09032e4802008020082a0082a008020a802088120a8020282a008360080200802008220e8220082e048020a80a0d8022982a2980200802088020c80a0080a058020d8020b8020881e0780a0d802058120b8020880a058120d5510041500401054010440905401014150041b0040100401004110741100417024010540506c0114c1514c010040104401064148b4050040502c2312c0106c0105c010414478c0506c0102c0905c010440502c0906a9e = true := by decide +kernel
theorem c140 : R 140 4 0xf680207822078160885e088923781e0595607956008211b8165581e0082a24822008220780a0e8162481e248de0781e2482e088160781dbc3810041500401054010041500401054010640905401014150041b0041500401004010541c70c0106409004150141b004cb0545300401024010144b08c4b001b900218539eb0141b004c30211f00415014c30241aa520082a008020a8020082a009920482a0080a0a8020580200802008020a838e58026480a058020d82a2e802008020b8020c8291a80a0380a05846258020d8020b80208298f480a0d802058120b8122c812058120d53d004150040105401004150054502415004050540114c010540100401004590741102401054010040151401064148cc0500405064231840114c0122c010414879c0514c0142409514010440530c0914a76 = true := by decide +kernel
theorem c144 : R 144 4 0x80208802003f60080200822008220b80200802058020082e0b82e008220882e08816088020080205800c48011bb120260cc340104401001f55cd25044011641700401004010041705c110041705c010441105c1102c11004010040089c0b0015b004047f405001a48020b802003e200802008020083a0b8020080200802008260b8020582e0080200816003e6022520280a002a900401004110040b04401044170040b75c0175c010041505c1100411004010141902cfd454110040b75c1700417024170440b0219a = true := by decide +kernel
theorem c148 : R 148 4 0x401064011640100401004190621f0040101401014010041d0041101c1f004590140b1640100401004070121b0140106401004050040502c010615c804050040501a0880208802004320080208802088b2008020c8020081a008020083200822088020083a08806088160880200832008160080e0081a022f60680206399004010040106401064010440100405004050040100401044191640105c0100407004190140d00419004110041900401014010140b0040105c010440705c01044050341103c0f0140d0040501c0c9b2030421482a17004010420116417004011ba0e8340105c1700411041f305c490418f05c170440b044010040a844050046e5e236901a3 = true := by decide +kernel
theorem c152 : R 152 4 0x80200802088020045200802088022c82e008020082e0082e088020880e008020220e008020b82e0882e08816089fa8a80205800be800d740100401064010441904401064010641889401004050040509c0100411064590041700419004190040101c010640500419004170041101c17004110140b0440104401054008840509c010640502c2702c010616281c050040501ad0802008020c80208802008320c8020080a0080a0c802008220c8b20082e0080200802038020c80a008320083208822008320082e008220382e0082202816088020080a0080a058020c2c10280a0080a03501004010040153c19004010140101427004010440105c01004010040700419014010640104401064191840105c010440505c01044050440104401004050040502c017315e80c050040501a4e = true := by decide +kernel
theorem c156 : R 156 4 0x2008020083200916008020c831198020080a0080a00802088322c802008020080e008320091600822039160082202832458020080a0080a0c8020c2d10680a0080a03425004190040106401044010640101c19004050640100411064590041700419004190040101c010640500419004170041101c17004110140b04401054008a40509c010640502c2712c010616682c050040501a8a802008020c80208802008320c462008020280202802008220c8b20082e0080200802038020c80a008320082e008220382e0082202816088020080a0080a058020c2c90480a0080a034890040100411004008ac01004190041100411164010040700401011070040104c030440b0440b0017f0014a = true := by decide +kernel
theorem c160 : R 160 4 0x8020c802008320c8c2008020c802038320080a0c8020c8020c8020c802a783200832003ea008320284e008320284e0083200832008020080e00832028020c8020080e0080a058f0ba42a028020280d3b41906419062250741909c1909c830641944419054191341918427064610722262c1909c0b0617284c23074271316880200802e6802008020c8020080a0080a008020c8020080200802038020c80a00832008320882200802038020298ae68020080a002dd0880a0080a033c100401004190041700401064188d40100407004050040108419294013240106401004010140b00419004170041101cc9014110140b05c01004050140502c010616c83c050040701a3a = true := by decide +kernel
theorem c164 : R 164 4 0x11f8020796e0781a5b85e5b82e3781e06872078720096d201fe0682e5b8025b81e0783a0780a0e81a0b81e0b96e3781e0681e076f20782e0b38300401004010540100401054010440500405054013ac0100401004010441d1640105c0900415014eb006bd056bd004010041100419014010140b004eb004170041103c0f014eb0040b02417004110140b024eaa5200802008011d802008020e8025b80a0080a0e8020680200802008025b88a5b8020b81e0083a0281a008720e872008020096e0047a02802028320081a0082e0e82e0096e074720780a068021983a4981e0b8025b80a0e81e0658d0622d06418894187d9f90619266419099170641887c1905418644188d427062327c22a6341909c4b1e176858e87ec266b186 = true := by decide +kernel
theorem c168 : R 168 4 0x20082a008020a8020082a008a20a8120a8020282a1180200802008022883a28802518120082a02836008a60a8a600802008a2008320a4b20280202816118960083600946008a1244a2028360081604946008a2028362880a058120d5b50040100415004150040100415004510540500405054230040d00401004010045107451004a30240105405034010e4150e40100401144010641495c050040502c230040d004a30045091a4f0140d0040b024a3004510140d1440502c09032ee8020a8020082a008120a8020282a112260080200802008a20e8a200946048020a80a0d8022982a2980200802288020c8292a80a0080a05846258020d80251802284892680a0d80205812518022880a058120d5290040100415004150040100415004510545101401014150890d0040d00401004010045107451004a30240105405034010e4150e40100401144010641494c050040502c2302c010340128c011424292c050340102c0928c011440502c09032ee = true := by decide +kernel
theorem c172 : R 172 4 0x8ba00cb72d80228b8a0792e00802179d20781a1c802008a2058060581a00802078087a81a0081a079d20781a0581e068a205818cd45d03c51714050040f25c2f03c090040f0540d0e409144050040b00c0b0340f3a40f0340f0340b03c01144510345102c0d03405034070042070a00802008028480200802008d2048ca0080a0a8020680200802008023483a34802048020a80a068021c802008023480202802028160081a008020781e0281a00816048023480a068d2028160481936401004010045d0045f004010045101401014150040d00401004010041d00409004150140d004390040100451004050040502c01034010045103c0f0140d0040b024010140d1440502c0903258 = true := by decide +kernel
theorem c176 : R 176 4 0x200802008020a802008020a802028020282a0081a00802008020083e0e4d2008120082a0281a0087200802008020c80a0080a0580206802009820781e0281a00816048026080a0698202816048193640100401004010340100403002670040d0e4013040130409004010141dafdf10040b03401304090340b0040b3040d3040b0319082a0a4c62282a0e8e60a8b60a8460a8393083a0a4ca114be1182a229ca224b52e88e228b62dab21181a728b62d8a8b94010045d145c50049700401004010343928c0128c0102401004044240d0040dd160f1440b00c0b034010240d02c0d1440b03190 = true := by decide +kernel
theorem c180 : R 180 4 0x4de0781201812038060081e0181e19806078120181e0181e19806018060483e1284a058761a85206d820681a0593a05814c2c05014050140500c0504c070140500c0504c049b40100c0504c050040510c4306c5702c0b06c28464170dc4106c1a5ca6d00c0500c0500c2b0f8190ec2846c3d0308b9ac0f0040f03401004690bdaf3540f034390040902c0d0046903c6903c0f0740f1a4d503c0d02c0f02c0f1a40d1a40b0340f03199 = true := by decide +kernel
theorem c184 : R 184 4 0x40701c0701c0701c0301c070227101c0700c07084029e26d00c0301c432141b244080741b0a40847c37104c33096880e0380d388060780601806008060180603806038421284a04036058761a89e06d8205a06058149b409024090240900c070227102403004030241e9ba7501c0300c03024089dc0700c0907c250940b02c352240e4745d1f40b2740b029a49bc0301c029cc030040500c4315c0b0a41706c41028a9 = true := by decide +kernel
theorem c188 : R 188 4 0x13c80201806048561f03e1d85a2724e6a103004009dc0100401004090040500401004010040901c05004010040f0040507401024090942502c7b0d50dd1d031692502d7a6427500c0300c0303c0303c0303c330140f0140f54d533347b4b49d0d44f0b92103455334d44867300c0303c330240900c0300c090142b0ac0d0fccd0ec2d0b40f05c0d17ccd35103 = true := by decide +kernel
theorem c192 : R 192 4 0x101405014070140500c0504c04a040100c05004050140310c6d06c5702c0b06c5c4b4110dc4106c1a5020280a0280e0280a0180a098093f8020180a0080a02806218da0d8ae058160d85095822058160d834a04fa0180a0180a018061587c10876142521e8184ac0100401004009d4010040100a79004029cc010144310c1b15ccd334370dc1b2812305ccd3312c = true := by decide +kernel
theorem c196 : R 196 4 0x40703ab500c0100c2502c290445502c3d0288ca1c0f03c070340f0242f0343903c3903c0f0240ebdc08a240b0340eba41703c0d03c0d02c6f03c0d05c1703c1705c0f02c0c63e0280a0280a0180a0380a02806028260250a00806028020280a0180a0280a09886368362b816058361426208816058360d30d014050140501c0501403014130128300403014010140500c431b41b15c0b02c1b0a12f044371041b0694a = true := by decide +kernel
theorem c200 : R 200 4 0x20380e0380e0380603516038020151a0380a0380e0180a02576038060283e1284a058161a9109a8222e8fa0593a05814be5160380e018067a8055c8061204a1d8509b8aa1e81454c054643f2b429044ad0f4ac16aa500c0300cbf0f8230a1331c43d29877 = true := by decide +kernel
theorem c204 : R 204 4 0x8055080a01802018da2b816142762e8822e1194781e0781e0080604522048020181e0781e0781d5b81e0281e0180a0981e0283a078060783e1284a058f61a85217272174b60593a05814dbc0701c0501c0701c0101c050141501425094350a40b2c40f164ef1540bd240b02904a340703c073d40701c0f03abd03d19464ad0ed9b0a42f164ad1565d0f4ad2b0f9 = true := by decide +kernel
theorem c208 : R 208 4 0x80a0280a028060380a02806028260252a00806028020280a01886368362b816058361448a2886e208360d2a901405014050040301c0501403014130129300403014010140500c2b0ac0d0fc0b02c0d0a2431442d0f40d0315e80e038054c5420280a0280602806218ae058509f492208345f40501c0700a97024050140500c0500c2b0fc0b0a13c91c3d030c8 = true := by decide +kernel
theorem c212 : R 212 4 0x4050140501403014070140500c0504c04a740100c050040501403014130140310c4306c5702c0b06c5c50c110dc4106c1a61a0280a0280a0280e0280a025360080a0080a0180a0980a368862e8ae058162e8b8a0822478822e8b8a05360280a02cbe018561f04e1d818ad87a0611701402acc050044315c0b0a0dd0444106882 = true := by decide +kernel
theorem c216 : R 216 4 0x1012a101403014050140301c0100c030ac3e29c0b0a1630f40c322028060280a02806018061587c61876142c21e81850403024050040300c032bc3e31c3b0a15f0f40c25a9f0140500ac100c0300c2a0a4550ec285743d0309f = true := by decide +kernel
theorem c220 : R 220 4 0x20280a0280a0180e0280a0180a09809518020180a0080a02806218da0d91a058160d850a28221b8820d834aa552025220280202806015860184a160623d850b6aa2051675380a0280a01806018561f05e1d850b587a0612b014030140500aaf0040300c6d1582b02c2859c41068aa = true := by decide +kernel
theorem c224 : R 224 4 0x20180a028061587c1a876142e21e8183c405014050140500a8f012a90040100c0500404b140101403094250dc3702c0b0d488534c902e0b02c0a52a0280a0280a028060380a0254e00806028020280a01886368362b81605836142960b86e208360d26d0140501405014050140301c050140301413012a500403014010140500c2b0ac0d15c0b02c0d0a1470442d1040d03172 = true := by decide +kernel
theorem c228 : R 228 4 0x556025860280a02b8e1f07a1d940bc8fe71117515414e531425060153d455520380553841584fa015595f55536805598422190a0d9201b0760d850a72ee1b8820d834bdc08a5c02a6c0100c0300cbf0ac3e0e4285d43d298a0a84090140100c0f03c0901c030242101a9302403024090240900c09084bf2fca70f8a82aca70a40e5ccf10f4a729971 = true := by decide +kernel
theorem c232 : R 232 4 0x2af01405015c90fc28104b05f43d3b87780a0280a0280a0251a0280a0255a0280a8ca325695a5695acd850a98221b882569588755a029ea0280a8c87c1f876142f61e95840c05014050140501c01012c501405012ab01405015c771ce315ce338ca128151044370dce33892c = true := by decide +kernel
theorem c236 : R 236 4 0x2b300c05014030ac3f0443b0a0df0f40c2060280a0280a0280e0280a028095780202d8761cc22be9614816052b20891e20cc30921d01405014050140701405014050140597c01015c9724ef0fc060040b029570442d0f4ef3b922ac405015190fc2810c3a5fc3d2b06d = true := by decide +kernel
theorem c240 : R 240 4 0x10040100400b14010540102401014010040100401022b70040100419012c301401024010540505409096630b42d02c7b0d4a06141702ce26e200802008020080202802008015f9ae00886218362b99b6386e1b83650a0b628360d21d5f802048021587e37a2e1e942379d03bc01002bb0041d004010040f00405004010041500400ad2b901401004010740f03abd03c010141d03c250940b0ec350a42d101830440b029b8 = true := by decide +kernel
theorem c244 : R 244 4 0xb340100acb0ac3e13c3b0b44e63cd41de0380e0380e0380e0180e0480e038060384164806035993e8060180e0188642836488102683614810c686e20986612e564805658060080a018561f8761481a0b8820512b01c0500c0100c07084070240701c0301c2101c0300c090240300c0700cbf2fca70fc082b4a713c0862cf11040b02972 = true := by decide +kernel
theorem c248 : R 248 4 0x401004010040100c05002cf35c01004431b41b15ccdb1c3723c1b28505b141b06904b3c01024010ac3f1bd170f44f1bce81de0380e0380e0380e0180e048060080e0159e03806038062190a0d8ba040a20d852043221b8820d834a040735c030040500c4315c0b0a41706c410688c = true := by decide +kernel
theorem c252 : R 252 4 0x8060183e018060180601806008060f80601806018060180201806018060180e028120180e0282a1284a058f61a89e0e822068aa058e8d740300c0300c0300c0300c0300c0300c0300c2100c02b4405004431b41b15c0b02c1b0a40105c1b06c0b0295480e0380e038060380e0480e0180e1080e0180e1080e0180e015096b505b180e0180e0188636836488102983614810c986e1b9866134900c0301ad2ca405004050046d15c0b0a41706c37028aa = true := by decide +kernel
theorem c256 : R 256 4 0x20184201806108060184201806108060184201806018060f80603806108060180e01806014fd6a80e0188621836488282a83614828cc9869b3850040100c010040300c050040100c0104c02b5c0300ad300405004431b41b15c0b02c370dc1b281970440b0295e802008060080201806028020080600826015aa018056880202802218da0d8ae058161a86a0d940ca82205814af40307c0300c1f00c0307c0300c0300c0307c0300c1f0040300c0300c0301c050240301c05054250940b02c352241d0445d1f40b029a4 = true := by decide +kernel
theorem c260 : R 260 4 0x40300c0300c0300c0300c0300c0300c2100c02c2c05004431b41b15c0b02c1b0a40128c1b06c37101408060180601806018060980601806018060180601806108060161202802158560687e0581606852009460681a16878b960a0281a0781e018160081a1c85e05956079560780e0681183816558060b81a0781d778160681a0781e1181a0b81e0781e118160781dbc8160b82e013bf02408b92f0bcc0eb8c0903ae10240f084090340f0240f0240f0240eb7c0903c0d02438bec3903c08be40f02300b72ecc0adb02aeb0340f0240f05c0ebfc0f032d90340f02c0f03c6ebf40f0341703c1703c0f02c0f032b2 = true := by decide +kernel
theorem c264 : R 264 4 0x196622018561f81616892058be3f0db00c0300c0300c0300c0300c1f00c0300b1100c02c4c0300c1f004250940b02c350a40d1540b02c0d0340b0f15e806018060180601806018060180601806108060161e02802218860d8ae058160d8520082e0d8361b880a540300c0300c0300c0300c0300c0300c2100c02c3405004431b41b15c0b02c1b06c0105c1b06c3710140 = true := by decide +kernel
theorem c268 : R 268 4 0x40300b1700c3300c0300c0307c0303c0300c02c640300c0300c210040900c030cc0f03da900c0307c0f03c0f03c130942502c7b0d429114e50340d02cd27aa01806018060180601806048120384a1286a1481658800d99762a9762f8161e1f58a80601622078060781e078660781e0780e1284a058f61aa5e17362068aa068be058fc8bc0300c0300c0300c0300c0300c0300c0307c0300c02c526f00c02c7c07014250940b02c35224006bc5d1f45d1740b2717c = true := by decide +kernel
theorem c272 : R 272 4 0x63e07812008118980a0381e0380a0781e078061980a0081e0781e0283a0084a128163d86a1485a1685cdb81a06816692f701b2f0044315c0b0a43705c1b0d86e80601806018060180601806018060180601806108060163a018060182602802218da0d8ae058160d852009460d8361b880c340300c0300c0300c0300c0300c0300c0300c0300c2100c02c6c0300c0304c050042b0ac0d0fc0b02c0d0a40128c0d0342d0f190 = true := by decide +kernel
theorem c276 : R 276 4 0x20180601806018260180601806018060180601806108060165602802218da0d91a058160d8520082e0d8361b880b4402d9cd70044315c0b0dc1b05c1b0d878806018060180601806018060180601806018061080601806018060964e02802218da0d8ae058160d8360082e0d8361b880c340300c0300c0300c0300c0300c0300c0300c0304b230146d10c5d15c0b02c5d06c0105c5d1748f10140 = true := by decide +kernel
theorem c280 : R 280 4 0x80601806018060180601806018060180601805999c203886218362b80067836148020b8360d86e2028100c0300c0300c0300c02c5c0300c0300c0300c030840300b3101401094250dc3702c0b0d4890041706c1b02e0a5a2018060180601806018060180601806018060180601842018059680a008561581a2b8160581a148020b81a0685a202e500c0300c0300c0300c0300c0300c0300c03024050044310c1b15c0b1ec1b0a40105c1b06c3710136 = true := by decide +kernel
theorem c284 : R 284 4 0xc8c030240703c090240300c0902409024050ac2b0343f02c3b0b42d03c490345f0b42c45e01806018060180601812028561581a1f8163de9a148020b81a2f85a3f1cd908121587e3d85a058922f8fc31c0300c0300c0300c0300c0300c0300c0300c02cd26d01c432141b2440016c1b0a4006e41b06c3710140 = true := by decide +kernel
theorem c288 : R 288 4 0x1978060781204806018120480a158560687e058761685a07892068be168fc77e6a04806048561f0ba1d858dd8be3f0ef99806048561f1a25885a248be3f0db00caf0fc3b02c2d1245f1f85a = true := by decide +kernel
theorem c292 : R 292 4 0x8060180601806018060180601806018060180a89a265d87e00006058160082e5d8be16878916620481207b520280e028120480a0a84a1285a168163d86a9781e2481b3281669207956498e61d6962a6b661908059a666014e66b80a218da0d8ae058161b86cda8920d8361b86c95c090231b0240900c2b0ac3f02c2d1245f1f88c = true := by decide +kernel
theorem c296 : R 296 4 0x200805b480597802218ae0586e5082d3586c4640300c0300b1900c0301c03014250962388c350a40b2c40105d779940b348f080601806018060180601806018060180b33ccf098af28852058160082f09cc21b8808740300c0300c0300c030151344cbb0fdab0a40b2c40105cbb17c2d0f0dc = true := by decide +kernel
theorem c300 : R 300 4 0x40300c0300c030140300c0300c0500c01094250d43502cb10d44f034550026702c3c43b7100cbf0f85f3c44e6f4711f86381204812028020482a038118980a0756a0181200812048021284a058161aa1a1685a0782205816059a4a540500c0300c02c442502c3513c111540b1f88c = true := by decide +kernel
theorem c304 : R 304 4 0x20183e018060f8060383e01806018060183e018060f80201806018060180e028120180e0282a1284a058161a9120e8222e83605938d240307c0301c1f00c0300c0300c1f00c0307c0100c0300c0300c070140900c07014150942502c0b0d489074511741b02c9c61a0183e0183e01806018060f8060183e0080601806018060f8060183e0080601806018060380a048060380a0a84a128160586a2783a2881a068161e3ad00c0307c0300c0300c0300c0100c0300c0300c0300c0100c0300c0300c050040300c1f014010540900c250940b2c43513c0d1541c9a40b0f1c2 = true := by decide +kernel
theorem c308 : R 308 4 0x2018060180601806018060180601806018060180e02806018060180e028021284a058161a86a2e8ba008222e8fa05938be40300c0300c0300c0300c0300c0301c0300c0300c01014010942502c0b0d4351741b004111747d02c9c52a0183e018060f8060980e0f80601806018060f8060183e0080601806018060380a0183e0183e048060380a0a84a128160586a4483a288ba3e8164e3ad00c2100c1f00c0300c0307c0300c130040300c0300c0307c0300c210040300c0300c0301c0500c1f00c1f0240301c05054250940b02c3513c1d1440d1540b0f1fe = true := by decide +kernel
theorem c312 : R 312 4 0x40500c0501405014030141f00b370140100c1f00c0301315014069d405004250940b02c350d435281bf0445d1f40b4b17ccdc0300c0f0140300c241847b0d44e704551f8958060180601806018060183e018060180e02806038021284a058f61a86a1a89e00822068aa058fc9b40307c0300c1f00c0707c0300c0300c0307c0300c1f0040300c0300c0301c050240301c05054250940b02c5d3fc1d0445d1f40b271a4 = true := by decide +kernel
theorem c316 : R 316 4 0x8060180601806018060183e018060180e018060180601806038021284a1a86a058161a86a008222e8fa05938af40300c0307c0300c0300c0307c0300c0307c0300c0301c0300c0300c0300c0700425094000140b02c3513c010440d1540b0f1908060180601806018060180601672018120180601519a684a128160586a1a86acd802088ba3e8164e28100c0300c0300c0300c0300c0300c0301c0500c0300c07004250940b02c350d4350d4010445d1740b2714a = true := by decide +kernel
theorem c320 : R 320 4 0x2018060f8060f8060180601806038060180601806018060080601806018060380a048060380a0a84a128161d86a1483a2c81a2a8161e35d00c1f00c1f00c1f00c0307c0300c1f00c0707c0300c0300c0307c0300c1f0040300c0300c0301c050240301c05054250940b02c350a41d0440d1f40b271ea8060183e0183e018060f806018060383e0180601806018060180201806018060180e028120180e0282a1284a058f61a9120e8220d8fa05938e140300c0300c0307c0301c0300c0700425094350d40b1ec3513c010440d1540b0f104 = true := by decide +kernel
theorem c324 : R 324 4 0x201806016720180610806018060180e7a6ee1284a00822058761a86a1a89e068aa058788c40300c2100c0300c0300c030040300c0300c0300c030040300c0301c0300c030240901c0709c250940b0ec150443513c0d1540b0f1a48060f8060183e018060f8060183e018120f8060180604806018059c806015159b8113880604811a7886368383183644838e18364086e8137100c1f00c0307c0300c1f00c0307c0301c1f00c0300c0300c1f01c0300c0300c0301c050240301c05054431b41c32c1b2241d0441b06c37409c2 = true := by decide +kernel
theorem c328 : R 328 4 0x40307c0300c1f00c0307c030241f00c0300c0300c2107b3f00c0307c0101c02c5c0300c02a3b3b0240904c09024150942502c0b0d489071cb0726302c9c7aa0180601806018060f806018060481201806018060163201812018021284a1a86a059621ab9600392004c2059a4b440700c0701c03024030040704c0301c0501c030240901c0101c010942502c0b02c0b0d5cb021c70225f02cd257b3b03c0303c030233d03c0307c0f00c0f03c0f6a40f03c0eadc0f00c0f004250940b1ec350d43572c2e7142e9740b3497b = true := by decide +kernel
theorem c332 : R 332 4 0x1a080a02805a56da01806018058e61e00802368ae0586e503a12886c6dc030040501402d240900c0300c02c6c09004010ac3f02c2d139ce93c7e39a07805b6806018da2b81647940e68ba4710500c2100c0300c210833f00c0300c0301c0300c3300c070141300c0300c1f00c010140300a90cf40701c25094141940b1ec35434149940b349c2 = true := by decide +kernel
theorem c336 : R 336 4 0x80610806018420180e108060184201806018060f80603806108060180e0180601529a380e01886428364882859836148292a86e2034900c0300c2100c2100c0300c030840100c030840300c0300c1f00c0700c2100c0301c0300c02a4b4501c032fcbf29c3f050b129c4f052533c43c732008020068601802008060180a008020180209805a3806016160080a00886368362b8160586e1b8365049a2886e1b2e50040100c0104c030040300c050040100c0104c02d140300b09004050042b0ac0d0fc0b02c2d0b40d13a4b1442d1f972 = true := by decide +kernel
theorem c340 : R 340 4 0x8060f8060183e018060f8060283e0180601806018060183e008060180601806028020183e0180a0082a048061284a058161a8520d8fa0e82205938eb40300c0300c0300c0307c030140300c0300c0500c01094250d43502cb10d44f034550041102c3c4da0184201806108061080610806038420180610806018060183e0180e018420180603806018054c696038062190a0d9220a0d20d8520a4b21b880e640300c03084030840300c0300c210040300c2100c0300c0307c0301c030840300c0700c0300a96d240700cbf2fca70fc1419ca713c1495cf10f1cc = true := by decide +kernel
theorem c344 : R 344 4 0x401054010041500409054010141500401004010040901b4f0140100400c7b4d012bb0040907c0102277004250940b02c35225810d9d30440b029cc8020080200802008120a8020080a0a80200802008120080a0a8060084a1286a1a8165886a8685a1681e08816692d101c0101c06d3c0f004030041f00407014150040901c08ddab901c030840701c25094081ac0b1ec35435630b4087bc0b34986d34010040f01c00ddc030241f0040f024150040f01c0503c0eaf403004250940b1ec350d43572c2d0b42f1640b34971 = true := by decide +kernel
theorem c348 : R 348 4 0x35100c0f0240900c0302409014090ac2b0343f02c3b0b42d0345f03c490b47e3e75302402b2c2b0f86f0ec2d179f31f87780601806018060180601806018060180601592016a6018053e80a2190a0d922000da0d8520d836003e21b880af40300c0300c0300c0300c0300c0300c0300c030840300402d440300c050044310c1b15c0b02c1b0a41b06c0105c371017c = true := by decide +kernel
theorem c352 : R 352 4 0x802008060080201806028020080600826016aa018058680202802218da0d8ae058161b86e0d834ea8221b86caf40300c0300c0300c0300c0300c0300c0300c0300c0300c02a735700c02a0b6110c8506c910007306c1b06c1b001f70dc4061a018060180601806018060180601806018054d80601801ad88642837a7800388360d8360d800fa86e2029500c0300c0300c0300c030151344cbb0fdab0a40b2c4bb17c0105c2d0f0e6 = true := by decide +kernel
theorem c356 : R 356 4 0x1ac812008561f876161b62782e3f0db0040100c010040100c03014010040300b64c840101401b2e1506ec90dc3702c0b06ca0764110dc36502018420180610806018420180e108060184201806018060f80603806108060180e0180601501aa80e0188621836488283a83640828fc86e203850040100c010040300c050040100c0104c02d5c0300b0f00405004431b41b15c0b02c370dc1b069d7044370d95e = true := by decide +kernel
theorem c360 : R 360 4 0x40100403004010040300c050040100c0104c02d840100c130040300b27004050044310c1b15c0b02c370dc1b281df044370d990802006ba0080200681a1802008060180a008020180209805af802018260080601802028260064a0080a00886368362b816058086c836503ba0886e1b3c10040100c010040100c03014010040300402d6c0100c130040300b23004050046d10c5d15c0b02c8f0dc5d281db0448f23986d6c0100c030240100c2b0f8790ec2d139fd0b095 = true := by decide +kernel
theorem c364 : R 364 4 0x1b480601812008061587c668761689e0b8fc45ece0180604802018561f1a65885a2782e3f117b28020080601812008061587e1d1ae1689cff8fc4fc0100403004010040300c050040100c0104c02d8c0300c01014130032900405004431b41b15c0b02c350d41b281e1044370d990 = true := by decide +kernel
theorem c368 : R 368 4 0x400db4030040300c090040100c030ac3e2dc0b0b44e81c7e2fa0080201806048021587c628761689d028fc464030240300caf0f8c90ec2d13a031f878dac0300c090042a1ec550ec2d13a011f881 = true := by decide +kernel
theorem c372 : R 372 4 0x4010040100403004010040300c050040100c0104c02dc40300b2d004050042b0ac0d15c0b02c2d0b40d281e50442d0b17c802006ba018020080201806028020080600826016de018059580202802218860d91a058161b86e0d940f18221b86cb96e60067a01802048016184a161023d86a8641e6913f0040300b510040300c6d1587d02c372820b0d896 = true := by decide +kernel
theorem c376 : R 376 4 0xdbb6cd7c02d5b4ab5b6b00c02cdacedcc02d642100b52b340300b34afaaa9e44310c1b24084224370dc1b201ea85c372a185811a4806018065f8561f10e7889d0a8fc416da0181e198060081e01806078120480601811a28120180604812048125f97e5387c5c176789e25389e07426788fcb8c0100403004010040100c00cec03004130037300c00cc401012c5004250943723c0b02c350d4350d1e93240b02968 = true := by decide +kernel
theorem c380 : R 380 4 0x201842018061080601842018061080603842018060180e01806018060f80603809ba8060153db580e0188621828488360d836448290f86e2038500c2100c030840300c2100c030840301c2100c0300c0300c0307c0301c030840300c0300c2101c0300c033836701c0310c4306c57050d506c29054170dc407d20280202809ba802018420080a02806108120080a028320080a035820284a1285a1680c468163d86a8680d0d816692e500c0300c0300c0300c0300c030840300c02ce40300c0300c0700c0300aad00c432141b2440022d2749c1b204008643710186 = true := by decide +kernel
theorem c384 : R 384 4 0x2018061080601806018060180610806018060180601cbe158560687e00876001260689e0044e16878a04030840300c2100c030840304c070840300c2100c0300c0307c0301c030840300c03084030840700c0300aa0db40700c432141b244143041b0a41489437101f4806018060180601842018060180601806108060380601806018060397e5f94e1f86a1a8005f94e27801119e21e2d100c0300c0300c0300c0300c0300c2100c0300c0301c0300c0300c0301c2b0ac0d0fc350d4002f40d13c008842d0f172 = true := by decide +kernel
theorem c388 : R 388 4 0x80610806018420180610806018420180e108060184201806018060f80603806108060180e0180601549b880e0197e5f94f348284d94e14829179e2203c100c2100c030840300c2100c070840300c2100c0300c0307c0301c030840300c0700c0300aa2dbc0700c432141b4e4142641b0a4148b437101c28060180601806018060180610806018060180e0180601805588864283648a4e938004b837a88011586e202a900c0300c0300c0300c0300c0300c0300c030840300c0300c0700c0300c02abc4310c1b15d2749c002541b944008a43710186 = true := by decide +kernel
theorem c392 : R 392 1 0x100c2100c030840300c2100c030840301c2100c030840300c0300c2107b3f00c0300c070140300aa8dcc0701d672154723c1427ccb224148d547541d6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20)))) (appendSafe (appendSafe (cs c24) (appendSafe (cs c28) (cs c32))) (appendSafe (cs c36) (appendSafe (cs c40) (cs c44))))) (appendSafe (appendSafe (appendSafe (cs c48) (appendSafe (cs c52) (cs c56))) (appendSafe (cs c60) (appendSafe (cs c64) (cs c68)))) (appendSafe (appendSafe (cs c72) (appendSafe (cs c76) (cs c80))) (appendSafe (cs c84) (appendSafe (cs c88) (cs c92)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c100) (cs c104))) (appendSafe (cs c108) (appendSafe (cs c112) (cs c116)))) (appendSafe (appendSafe (cs c120) (appendSafe (cs c124) (cs c128))) (appendSafe (cs c132) (appendSafe (cs c136) (cs c140))))) (appendSafe (appendSafe (appendSafe (cs c144) (appendSafe (cs c148) (cs c152))) (appendSafe (cs c156) (appendSafe (cs c160) (cs c164)))) (appendSafe (appendSafe (cs c168) (appendSafe (cs c172) (cs c176))) (appendSafe (appendSafe (cs c180) (cs c184)) (appendSafe (cs c188) (cs c192))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c196) (appendSafe (cs c200) (cs c204))) (appendSafe (cs c208) (appendSafe (cs c212) (cs c216)))) (appendSafe (appendSafe (cs c220) (appendSafe (cs c224) (cs c228))) (appendSafe (cs c232) (appendSafe (cs c236) (cs c240))))) (appendSafe (appendSafe (appendSafe (cs c244) (appendSafe (cs c248) (cs c252))) (appendSafe (cs c256) (appendSafe (cs c260) (cs c264)))) (appendSafe (appendSafe (cs c268) (appendSafe (cs c272) (cs c276))) (appendSafe (appendSafe (cs c280) (cs c284)) (appendSafe (cs c288) (cs c292)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c296) (appendSafe (cs c300) (cs c304))) (appendSafe (cs c308) (appendSafe (cs c312) (cs c316)))) (appendSafe (appendSafe (cs c320) (appendSafe (cs c324) (cs c328))) (appendSafe (cs c332) (appendSafe (cs c336) (cs c340))))) (appendSafe (appendSafe (appendSafe (cs c344) (appendSafe (cs c348) (cs c352))) (appendSafe (cs c356) (appendSafe (cs c360) (cs c364)))) (appendSafe (appendSafe (cs c368) (appendSafe (cs c372) (cs c376))) (appendSafe (appendSafe (cs c380) (cs c384)) (appendSafe (cs c388) (cs c392))))))))
end Lu10d3
namespace Lu10d2
def R := chunk book fu10d2 fu10d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu10d2 i n := chunkSafe Lu10d3.safe ok
theorem c0 : R 0 4 0x80a0280a02846110ba0280a02846028220380a0384602816038460282a118e60280a0280a02822238220282e0780a1180e0580a0c8463080e1180a0a8463980a0280a0888e0880a1380e0280a628466280a0b80a080b02d80c2680a0580e1180a228463981e0b80a0880a0a84c9d80e0581c2f80e1181c5b844a67a90140501404144050140511c05044070140711c050340711c05054050140501405045e50440505c2f0144701c0d0143911c3901c230141511c7301405014110105301c050184d0140d01c23011050141711c49014110b84f0bc05114474442f05c0504405114110440711c2f0340708c2e2d44652ba282a0a82a0a0681506c0d82a0e82a1182a1100a0a81a0a82a0e82a0e02e0a01e0a05e1181a0a8c4168c60e04e0e8200a82a1182a0a8181802411014100060603a0500e0e83a058221181408819314010040105401054010041505033004010040101401014150040d00415050250041500401004010041d00409004150140d004630546300019000290200d00415004010053b074050040103415034010000807c050340102c090040102c1502c0502c0903320 = true := by decide +kernel
theorem c4 : R 4 4 0x20280a0280a1180a0280a1180a0881e0e80a038460282a11226038460281a0280a0280a02822238220282e0780a1180e1180a0a8463980e0680a1c8461c80a0280a0880a1381326c12038160281a0282e028221785e03846021e20381a028160782e0282203846088220283a118e6038160781a03816118160281a0e819f440f038802208b0b87f03c2e1f40f0442f03c2f08c0f0542e1940f0342f03c2f03c2f0407b0440f05c2f038910bc5b03c1423c730bc0d03c38234390bc0e25879040862642f03c2f0888505059028830342f05c2f040950442f1b8930bc0c13c0d0bc0b0bc170bc110b86f05c170bc1d044110bc0b0bc0d0bc0d08c0d0b98c2ca0901a04812048103985e0481e2d8120b81e0e812078460482a078b60481a0481207812078b6940e20482e078122d81e2d8120a8b63981e068121c8b61c81e0781e0b8103a81e0482a078460482a078160481a1782e178ce1785c3b85c3785e2285e0685e0581e0e8b63981e058460581e0681e068b60674505415054141ac450541d2e4151dc23054150541d0541d2e41516c151cc23034150e4730e41c1a41d1dc1508c1508c0b0540d114441906711c0d1140b16c1d0540d1dc2302c5b0323a = true := by decide +kernel
theorem c8 : R 8 4 0x802008020e8020e802008020e802088020e8020a8388a80a0080a0e8020680200802008020888a088020b8020e8020a81e0083a0281a008720e872008020082a0e1920280202816238160081a0082e008220083a008883c18e0281a008160782e00822028460083a0081a0a81a0281607819c740100401000bf00445004011140105c0107401054050040511401034010040100401114e62f40105c01074010542f004450140d00439114390040030c0105c003140107401054050040502c01034011144527c2f0b8c10140d11c0d0040b0bc17004450b86f0bc5b0040b1140b0140b0bc0ce3a04812048105c85e0481e2d8120881e0e8120a81e11812078b60481a048120781207822948220482e078b60482a2d8e6078122d81e068121c8b61c81e0781e088105d81e0e8120a81e0482a070be0481a1782e178221715e231620482a1785ca785e0685d0581e2d82e0b81e0b81e0e8220881e2d8463976d02409024082842f0240f16c090440f0240f08c090540f16c09034090240f0240f045290440905c0964c2303c0d0243916c3903c0f03c11020a303c0903c230241503c0b0240d0bc170bc110bc2f1bc0f16c2f1142f0342f02c0f05c0f0440f16c110440f074591640f02c0f0340f034230340f0e45b0e3b6 = true := by decide +kernel
theorem c12 : R 12 4 0x80200802001ca00ae692802228020880a0080a228020680200802008020e8020a802089ce088020b85e0088a0281a00872228720083a008020e80084802088009280a0080a05802068020b88a0b8020885c3f85e0281a00816228160082e0e82e008222282202846171e60281a2381a008160a8161782e008220281617819f9401004010041d0041d00401074010541c45c01074010440500405074010340100401004010740105401044450440105c0f0041d0140d0043907439004fd4540104401054050040502c010340105c010442f0bc050340102c010441d04401054144ac0508c083bc0503423034012ac152ac0f05c010440502c0f033d482a0a82a0a1b22282a1182a11a960aa460a82a0e82a0e8220a82e2d82a398460a8e60e1ae0e8220a26a3928a1182a118160a83a0b88a080f86a88e228460b83a0882a91822118b51d41d070cf39c1d114b9074111141d11c1d11cb90740b110cd11411070d11141d11c1d11c0b0740d398bd39c11114e61e8cb7940d39c0b4a071114114a52838c1d0e4730e44702d2903244 = true := by decide +kernel
theorem c16 : R 16 4 0x802008020a82a008020082a00822028020282a0081a008020082a0082a00802008220e8220082e048020a80a068021c82a1c802008020883a088020c80a0080a058020682a068020e8020e8020883a088020c8289980a118020a80a05846058020682a068020b802081007a80a06802058120b8020880a05812067a9004010040040c01114010540100401114010440500405114010340100401054e7acc010540100401044e7044011642f004450140d0043911439004150041d00401004110012d014010140b0040d0bc5b004450140d11c0d004451149f0b8950bc050340102c4502c2f19c010440502c2f0338e81e071e87d1fa1788a0782a1781e171aa078221781e170ce0781a1781e1782a0782a1781e17820658220782e178de072021781a078707f8707682a0783a1781c638207c2521781c2d8147b81a1782e0e82e1782222822170aa230ae1781a0a81a1782c6089217822178dc4985e0685e0523e0585c3b82e0b85e0885e0585e0629e0682100401004003ac01054010540111401004450041101401014450040b004010041500415004010041139c11004170bc011140502c012ac452ac010540105401001210041100127014010140b004ab00417114170b89b004150041700411114110bc2e47c05114474442f05c010440502c2e82b8e = true := by decide +kernel
theorem c20 : R 20 4 0x802008020e8020a8020021600802001ae0082202802020d20081a0082a0082a008020080200820668220082e078008780a068021c21a1c8020b83a0b8020883a0881c4f8020e8083088c318020682a068027ea2a008220026e02802028160081a0082c6182e008220712e0780a06802052420581e0b8020880a0581e067d1004010041500415004010541447401004010540106405004050540103401054151cc010540100401004010541c3440106409004150140d0043905439004450041d0245b004150140b08c0b0040100415070c9014010140b0040d0540d000c50012c218f90140d0040b02075004150140b0240ce62008020082a0082a008020a802008020a8020880a0080a0a802068020a8020a80200802008020883a2c802248120320e0281a008720a8720088a0083a008920e82e008220a82202816118160081a0a81a00802008220083204c9b0480a0580206802248020881e0780a06802058120a892248020880a058120682a757bd004010041500415004150041500401004150041101401014150040d004150041500401004010041107459004170240105405034010e4150e40111401054010441d0440508c010540100401044010641450c0500405314233140105c01040823dc05034012ac0905c01044052ac090337a = true := by decide +kernel
theorem c24 : R 24 4 0x82888828731d20a8387082a081505682a110da0a8360a82a0e82a0e820678220a82c508288d8460d82a29232298388583a088289e238a48460a846050ba2582a0d17e0b206081147e0a20d1d6050e60b83a08846051720d57900415054730041500415114730041500415070df004110541102414298ab004150141508c730040d0540d0041500415004150540039401054010541c36401044150440508c0105405054221ac010341506c0100401004010441d0440105c09004150140d004390543900401004110041905147014010140b08c0b0040d0041700410220fb0140d0040b02417004110140b0240d2720082a0082a0082a0082a0082a0e1ba008220a8220414a0082a0282a118e60081a0a81a00802008020a802b9a4a0082a00822028020282a0081a0080200802008220e8220082e048020a80a068021c82a1c80200802088020c80a0080a05802068020b8020881e0780a06802058120b8020880a058120676d0041500415004150041500415114730041500415070db00411054110141508c730040d0540d00401004010540100401054010440993dc3014150040d00401004010041107411004170240105405034010e4150e4010040104401064050040502c010340105c010440f03c050340102c0905c010440502c09033ca = true := by decide +kernel
theorem c28 : R 28 4 0x20a82a0a82a2e88a0a83a0a8a2e28460a8463992e0a82a0e82a0e9720a8b60a8e61181a0a8720e2c20e8a20a8460a84605ac20582a0688a222b8af88e0682a058b60e846068a2118160e8192c419064184c41904419061464f1484941909c1909c19064104bc5906417064190541828c18504270613e48c164e410274170641109c0b044144dc270642702c18508984a05249c262ea4482a0a82a0a2362282a0e8e60a82e2d82a118e60a8160a82a2282a0e8e65c1a60a992118160a81a3981a0e21e0e82e0a2821120e118160a81a2282e22820482022381a228162d9922d8222d8162d8193b415054150511911415074730548b08c1508c73054390541511415074112e41116c151cc1c4341d22c144fc2305423184150e44522c450408c3fc470e4452ac5b22c1d044232ac5b0e244 = true := by decide +kernel
theorem c32 : R 32 4 0x80e0280e032ee018020180a038460380e042ea0380e0180e1081e0280e0180e1080e0480600804bf2d601806038561581a1f810038161d81a278103a85a2081605411024085cc2f0240f16c0903c0903c330240f0740907c0f03c0f0217503c0903c0907c0f0740907c2e5bc2f03c2f0bc2e5ec2f1ac2f19c0f0cc3303c0f16c5a5f40f1340f0cc5b21c250940b0ec3513d281c40d1540b2740b02ac6b881e0480a018020181e172de0380e0781e0181e198120380e018020180a0381e072f20780607866018020381e0483a0780e118060483e158560687e05876068521782e0681a16882058152b405014050116d014230140f01407014070640504c230c40501405014071ac0901c0508c0709c0504c230c405014270196b01c0501c190141308c3103c0508c070141d08c0703c2b0ac0d0fc0b0ec0d0a06f05c2d0f40d032bc = true := by decide +kernel
theorem c36 : R 36 4 0x20380e0380e0380a0338200804c780e0280e03806038420381cc8802013260380a038460280e038060380a0080e0c8060283e158560687e05816068503c822058161687a068191840300c030840300c030840300c0300c0100c0300c0300c0300c0307c03014010640300c1f00c030840300c0300c050840300c0301401ad6b53ac3fcb44102c3b3ac4f0544902c648ea0080200800c080219802008020780202802008020080200802072f60480a0e8020e8020083e00802022fe02802078021981cbc8020283a11802158560687e668761685a0689c3b82e669a92c40509c05014270140909c0501c270140709c0504c0501405014085cc0701c0509c0709c0504c270c405014070197701c05084070640504c270c17101407011810196d014130241f07c4310c1b15c0b02c1b0a07305c371040b02ad0 = true := by decide +kernel
theorem c40 : R 40 4 0x80a0280a0235a0780a0380a0380a098460280a0280a038d60280e028460380a1180a023b6033560380a038320281e028460380a0e8460380a098461880e0280e1181e158560687e05876068183f8221687a068194f6a40f0140503c0100c050bc470142f03c0900c0f07c090140477c0100c050140f08c0f03c0f03c070140703c070642b0ac0d0fc0b0ec0d0a42e12c2f0442d0f40d03210cf81e0280e008061780e0281e048060783e0480e0336e07392008060781e0281e1181e0781e0181e0f80e02802038320180a0f8565781a1f8161d81a1485c3e85cae85a1e81a0647101c0665c071ac070bc0702407024070241d01c1f01c066698e6540901c0901c090740707c2f0b999024071ac0711c6b0bc070246b0bc330240711c4678409134070cc4721c250940b0ec350a07b0440d1540b0f40b02ab2 = true := by decide +kernel
theorem c44 : R 44 4 0x20280a1180a0280a1180a02340d280a0280e1180a0280e11806028260280a0280a02808d6808cf80a0380a0080e0c806028260380a02806028260239600806028020280a01856158561581a1f8160581a141120885a1e81a0658db3011ca6e1cc6ac0100c046c423011946f407009bb0840e7640509c070118301c2300c05049d7039910040271c20749e27396b009df0842b0ac0d0f80802c0b0ec0d0a0862642d0f40d0325680a0280a0280a008060280a0380a02806028260280a0284e0380a0380a02808e380e0280e0c80a0080a02806158560687e058160581606850428221687a06818ff40501405004030140501c0501403014130140700403014130140501427019b501c05004070640301413014010140500c2b2bc0d0fc0b0ec0b02c0d0a0810442d0f40d0321c = true := by decide +kernel
theorem c48 : R 48 4 0x80a0280a023a2028460281e0280e0280e0280a0280a0280e3580a0380a0a844f380e028460280a1380ce780e0280e0281e02846038460280e1181ee3b8e7187e718765094049822168fe719c53140501405011c5014230140f0140708c0501c190141301405014050399d0140501427019bd01c05054070640504c0f014230141d089e701c050740708c0f07c250942d0b40b1ec350a09105c0b82c0b02a8080a0280a02386028460281e0280e0280e0c80a0980a0280a0280e3580a0380a1180a0284e033760380a03832028260780a1180a0e8460380a038460783e158560687e05876068504782e1687a068193b4046fc05011af011a269c050198b014066240504c05014050140665c0501c047140709c05049c30c405011dd019b873407014070640504cf5011d5011e474407014065b1a907c4310c1b15c0b02c1b0a08b044371041b06abc = true := by decide +kernel
theorem c52 : R 52 4 0x80200802008060080600462008020080200806008660080200806018020081e008060047a008060380a0080a0c8060083e158560687e058f6068520282e0681a16882058151340100401001e5004010040103c01014010040100401004010540511c010141d0041d0040100401011e30140103c0103d07004050740f3a42b0343f45d171fc3d034a11bc6f3a4e88ea0280a0284e0280a023ba0480a0380a0380a0280a0280a033360280e0284e0380a138120284e0380a1380ceb80e0280e0c80a0380a0384e04b92e49de1fe5e148165812e0885a1e9de7749d01405014047540508c0503c0501c0501c0501405014470140e6640501c0508c0701423014050999274c0701407014070142301c0f01c2303d19464ad0fcad0ed9b0a0950442d0f4ad2b24e = true := by decide +kernel
theorem c56 : R 56 4 0xf881e0480a008061780e02806008120380e008060280e0781e8381e0181e1981e0180e0780a0a81e0384e0180a0f8561581a1f8161d81a1485e0b81a0685a1e81a06421014050140509c0501409014070840501c1901413014050140501c4d014070142701c270141309c310140501c0701c0504c070640504c0f014070141d01c230141301c0501c270141f0ac2b0343f02c7b0344e27c110b44102c0ab420380a0380cf6806008060280e1380e0480e0380603840f580a0180e0980e0480600804f73060180603806158560687e0401a058760689e0413a1688205814fa4010041d00401004010040102433004050740107c1ca0c0100401004010040707c1f0040100401024070141d0027303c010141d004330240708c05074010cc1d1cc250940b1ec3513c470440d1540b2740b02a94 = true := by decide +kernel
theorem c60 : R 60 4 0x20280a0280a1380a1380a0480a0380a0980e0c80a0980a0280a0280e2680a0380a0984e1880e1380a0984e1880a0280e0380e0c80a03832028260780a0380a0e80e1180a0980e1380a0384e0283e158560687e0587606850528221687a058157c40100401001f7004010040103c0101401004010040104c010040511c010040100401011f50140103c0103d0700405074010141d004e90ac0d0fd1745c7f0f40d13c6f1bce93a23080a1380a0284e028121380a0384e0280e1380a0980a0280a0280e2680a028260c80a0280e033e60380a0383202824f880a03808fb80e1380a0980e0280e1380a0f886218362b81605836141420886e208360d52901c0501c067cc0100c0501c270140900c0103c0501c0501c0709c030141301c09004027d40700c0700c2b0ac0d0fc0803c0b0ec0d13c0828c2d0f40d031ea = true := by decide +kernel
theorem c64 : R 64 4 0x20986209826188260f86209826098260983d008261382618826098421040e0c824fe824c24061383e218da0d8ae058160d8505682205814dc41304c1304c3104c1307c13064130c41304c1304c1e7fc1309c130c41304c210841904c3304c230742707c2b0ac0d0fc0b1ec0d138ab0440b1d1cc80a1380a0284e028121380a028261380a0280a0280e2680a0384e02826138620384e02826138620280a0380cfd80e0c80a0980e0c80a093f20280cc58090280cc48096c80e1380a0f80e1380a0f886368362b81605836141520886e1b816055f1014050140509c0501409014070640504c2701c190141309c31014050140501c4d0140709c0504c270c40709c0504c270c4050140701c070640504c070640504c0f0140708c050740708c050740709c0507c0709c0507c2b0ac0d0fc0b1ec0d138a70442d0b40b02b3e = true := by decide +kernel
theorem c68 : R 68 4 0x40300c0300a2900c0300c0304c330040300c0300c0300c6700c0300c0f00c3300c0293c0300c03084030040300c0304c2100c0304c330c40103a3f03c0303c2303c2b0ac0d0fc0b0ec0d0344505c0d17c2d0f2948940f00c030240100c030bc050040f03c0900c030140700c0f03a4701c0503c0f00c0303c0f03c150ac2b0343f02c3b034290b42d0bc170340d0b47e77e018050c806338060180601806018660183e00806018050e8050a80601806018660183e008060183e0f806018ce1785d0d85cb780601866018661785d1385e3585e1184a128161d86a149cc5e81a2a81a068161e53d00c0300c0300c0300a3300c0300c028540300c0300c0300c0300c0300c0307c0300c0300c030ca1700c0300c2100c0307c0100c070142b0ac0d0fc0b02c0d0a40105c0b02c0d0342d0f24e = true := by decide +kernel
theorem c72 : R 72 4 0x40300c0300a3700c0300c0300c0300c0300c0300c0300a5100c0303c0300c0300c0300c1f00c0300a43384070ac2b0343f0004502cb103429004170340d0b43c7fa018060180601806018060180601812018060183e0180601806108060182601806018061080601806018120180a008561581a1f85a168161d81a148022481a0685a1e42500c0300c0300c0300c0300c0300c0300c0300c0300c0307c0300c0300c2100c030840100c0300a41014010acaf0343f02c3b02c0b03429004170340d0b43c7d22d00c0303c0903c0100c0303c090bc050040f03c0300c0f02404b740300c0103c0f03d0703c0f0141d0042b0ac0d0fc0b0ec2d0b40d0342f05c0d0342d1f9f3 = true := by decide +kernel
theorem c76 : R 76 4 0x806018660180601866018060144201806018660180609806078660180601806018060145201806018060183e0180609802018060180601806018060180610806014920280215856158560687e05816068520082e0681a168796340300c0300c0300c3300c0300c0300c3300c0304c0300c0300c0304c030040300c0300c0300c0300c03024050042d0b42b0ac0d0fc0b0ec0d0a40105c0d0342d102088060180601806018060180601806018060180601806078060180601806018060481202802158560687e1a86a0596206b560082e0681a16878e140300c0300a3900c0300c0300c3300c0300c0300c0300c030840f00c0300c0300c0300c029116b01c2b0ac0d0fc0004c0b0ec0d0a4003140d0342d0f1e0 = true := by decide +kernel
theorem c80 : R 80 4 0x806018060f806018052980601806018020180601806018050e80601806048052a80601842048060f806018061080600806048060484e04a26899761fb5614816581860b9762f85a1e489024089024892c0f0cc0903c0903c0903c0903c0903c0903a1b0240f0240f41c089323b0241e85a4503a4303c0903c0f0840e5e40f03d0708c0f0ac2b0343f02c3b0b42c304490345f0b47e96201806018051a80619806018060183e01826078060180601806018663343e018061980609806014aa01806018420184200812018261981e0749a0781e078460782a1284a1685a058f61a8522282e0681a059a54a4028bc0300a2b00c0288c0300a1300c127e1fd00c0300c0300c028640300c2100c127c4028d40300a5300c028e4030840308236bf40100c0304c213d22c9297100cf45b2250544310c1b15c0b02c1b0a0bf05c1b06c37102bc = true := by decide +kernel
theorem c84 : R 84 4 0x40300c0300c0300c0300c1300c0307c0300c0300c0300c0300c0301c0300c0300c0264c0100c2b0ac0d0fc0b02c350d40d13c010440b02c2d0f1cc80a028060180a02802025de018052c80a0080a02806028420181d2e8060180a01842008060942e028020280e0280a008561581a1f8160585a1681a2718e088160585a3f43900c3300c3300c0300c3300c0300c030cc0307c32a140100c0300c0307c3300c030cc0100c028540300c0300c3300c6663a5903c0300c3300c3303c0e96c01074030cc250940b02c3513c450440d1540b02c0b0f29e95c0f00c0f0040300c010bc450140103c0f00c09012df0040f04c0f0040f03a470040f03c0f0040f0141d0042b0ac0d0fc0b0ec2d0b40d13c2f05c2e5a42d1f9fd = true := by decide +kernel
theorem c88 : R 88 4 0x2018061980619806018660183e1950e0180601806008060186619806018060180201806018060180e02806198060f83d46806198060f8020e80a1381e0180e0283a1284a058761a8520581622822068aa058794a40300c0300c1f00c0300c1f00c0307c0304c0100c0300c0300c0307c329840300c2100c130240307c0300c0300c2100c2100c210040300c0304c030cc0304c0f03c0900c1f0242700c1f0ac2b0343f02cb10344f07417071670b43cb6a01806018060180601806018052f8060180601806098120180601806018060180601805288060480602806158560687e1a86a059620689e0082e002ca16878fa40300c0307c0300c0300c1f00c0300c2107b0f0040300c1f00c0300c030cc0300c030240307c0300c0900c0300c03009909740900c0100cbf2fca70fc1c054a713c1c324a71c4f10f244 = true := by decide +kernel
theorem c92 : R 92 4 0x2018053d806338060f806018063380601806008060183e01866018060180547806018020185e2d806338060f83e01806173321785e0185e175621284a058761a86a1a89e73822068aa058792c40300a7900c6700c1f00c0300c0300c030040300c1f00a8100c0300c0300c030040300c3300c6701c6b0144700c6700c0319c3301c6b0142f00c07014450942502c3b0d4350d44f39c110340d02c3c9da028093b80a3380a0f80a0285e0280e0280e0280a0f80a1980a024b13a80e0280e0285e228664380a3380e1980a2385d0d85e0380a0388e3585cbd80a0388e0288a1284a058f61a86a1a89c65822068aa058fd4a40300a6d00c1f19c0300c0300c0100c030cc0300c3300a7d00c0300c030040300c6700c0300c071ac0500c3300c6700c3300c670041d014470bc0301c05114250940b0ec3513c0d034e70440d1540b0f280 = true := by decide +kernel
theorem c96 : R 96 4 0x8060f8060f8060183e0f51601806018060180600806018ce018660489a0183e018060183e1980601802018060151e01804ca4ea042ea01812045661284a0e02e058761a89e0e1a2068aa058793140307c0307c0300c1f07a8900c0300c0300c030040300c3300a8100c3300c1f01c4d00c1f00c0300c3300c0307c210040300c0300c0301c050240301c05054250941c10c0b1ec3513c1d1640d1540b0f2808060f8060f8060183e01806018060180600806018ce01866018660183e018660183e0180601806018060383e0f806018060180e028120f8060380a0a84a12816058160586a2783a2c81a2a8161e4d900c1f07c0300c0300c0300c0100c0300c030cc0300c030040300c3300c3300c3300c1f00c3300c1f0041d00c1f00c0300c0301c050240301c05054250940b0ec0b02c3513c1d0440d1540b0f262 = true := by decide +kernel
theorem c100 : R 100 4 0x8060f8060f806198060f806198060f80e268060f8060183e0183e3380601806018020180601806018060180201806018060180e028120180e0282a1a86a1284a058761a8520e822068aa058793140307c0307c0307c0300c1f00c0307c0304c0707c0300c1f00c1f00c3300c1f00c1307c071340307c0300c0300c1f00c2100c1307c310040300c0300c2100c1301c050240301c270141510c4306c1b02c0b06c290741106c1b0dc40b6a018660183e018053f806018060180601802018052f8653080619806198054080e2680619806198660180601806008060143a018060180ccd80a07806038095a84a1286a1a8165886a2719a0881a2a8161e51500c0300c0300c0300c0300c1f00c0307c0300c0300c0300c0700c0300c1f00c0300c2100c0304c0700c0300c0300c0300c0301c050042b0ac0d034350d40b2c40d13c010440d0342d0f24e = true := by decide +kernel
theorem c104 : R 104 4 0x29b00c2f19c030040500c030bc050040f03c0300c05012e703af300c0303c0307c0100c1303c0f0040f03c0f014010acaf0343f02c3b0b42d0344f0b8d50b95f0b47e8460f83d4b8ce0f8664383e1983e2d83e1952a1983d4c8660f839498cd0f8ce338ccce5222d8b64f8b62d8e61284a058f61aa1a5c1a65c2c6059a4e64dd3883e194d60f8653383e264020f8653f8660f5161983d4483a0f4313d8653c32d3b2e61989a1156e1284a058161a910678222e8fa05938e0c0307c6721c0307c0307c329a40307c0307c3321c0307c0707c4c7fc0307c0307c1f00a6d00c1f00c3300c1f00c3300c1f0041d00c1f00c0300c0307c0300c1f0040300c0300c0301c050240301c0505425094250940b02c3513c1d0440d1540b0f30c = true := by decide +kernel
theorem c108 : R 108 4 0x201806018060f8060f80601806098060f80609802018060180601806198060183e01826048060f80601806108060184201842008060180609806198060981e0781201812138060f8565781a1f8161d81a148386e838ac85a1e58d00c0300c0307c0300c0300c1300c1f00c130241f00c0300c0300c0307c3320c0300c1f00c130240307c0300c030840300c2100c210040300c0300c3300c1303c0f0240304c0909c0307c2b0ac0d0fc0b0ec0d13c1c36c1c56c2d102da8060f8060183e018060f806108120f8060180601806018660180610806098120183e01806018420183e01842018420f60a00806018060183e01824cf53604806008320183e368da2e8ae058162e8520e1b22e8ba478815940300c0300c0300c0300c0300c0300c0307c0300c0307c0300c130240300c0300c0300c02c040300c030240100c2b2bc0d0fc350d40b2c40d13c0035c005842d0f208 = true := by decide +kernel
theorem c112 : R 112 4 0x20986209826188261386209826098260983d328261382618826098421054e0c82507824d35461383e218da0d8ae058160d850a98a21b880dc41304c130c4130c41304c1f04c310641304c1304c1307a6304c2704c3104c1308420a941904a0d049a4a842707c2b0ac0d0fc0b02c0d139511442d0f1e08060f8060183e018060983e0483e0180601806018060f86535806098060f86533806098120183e0180601842018420f55601842018420f60a0080601446018260142601824d153e0484e0183e0484e0183e218860d8ae058160d8520e1c20e2ae1b8818b40300c0307c0307c0300c0307c0304c1f00c1f00c1307c310040300c0300c0300c1f0ca6900c1300c1f0cc8700c130240307c0300c03084030841eaa403084030841f2940100c028840304c030cc03049a0a740909c0307c0909c0307c2b0ac0d0fc0b02c0d13c1c37c1c5542d0f370 = true := by decide +kernel
theorem c116 : R 116 4 0x8060f8060183e018060f806098060f8060283e0180601806018060f865578060980619806028020a8060180609806098060183e00806018260182601806028020483e0f886218362b816058361486e1b83a0886e1b55100c0300c0300c0300c0300aad00c030040300c1300c0304c0300c1f00c0500c0300c0300c0300c1300c030140300c2b0ac0d0fc350d40b2c40d13c2d0b4010442d0f21282a0a56e2282a0e82a2d82a1182a0e56a0e8292d5661182a2288913562233c2228b64383a2d2fa0e84a128163d86a8685a161c6088166937107c1eabc6707c3307c3307c1d07c32ab43307c3307c1d07c3319c6719c471143321c3308c1d1cc5b0cc250940b0ec3513c0d154b90440b0f1c2 = true := by decide +kernel
theorem c120 : R 120 4 0x806098060182601826018260180a0980601806018060182601826014da0180a018260182601806098060980601586008060145201808d68020183e0182600832005a602806368da2e8ae058162e8ba2e83472822478815940300c0300ac300c0300c0304c0300c0300c0300c030cc0300c0307c0300c130140300c0300c02c1c0300c026ac0300c00b442b0ac0d0fc0006c0b0ec0d13c0d034004942d0f230806018060157201866018060f806098060180201806018060180609806098063380607806198060158201826018420180600806018061981e0757e0186601842078460783207806158560687e05876068520681a2282e168796340300c0300abb00c0300c0300c3300c0300c0300c0300c127ac0300c0300c0300c02af403009830142b0ac0d0fc000640b0ec0d0a40d0340048c2d0f1e0 = true := by decide +kernel
theorem c124 : R 124 4 0x200802008020c80209802098020080e0080a008020080209802098020080a1380202832008320082600826008020280a0283200802098020e80a0f8020981e0080a0c80202832008561581a1f8161d85a1681a271de0885a3f58d00400b340100c01004010740100c0300401014010040100413004050040300c0100404b6c050023b004050042b0ac0d0fc0b1ec2d0b40b02c0d138ed0442d1f9fe826188260f8620984e1882609826098260f4e20984e09862098261084165832094220930d6384e0f886368362b816058362e1d20886e2037100c1300c0304c1300c1300c0504c0300c0300c1300c1300c1300c1300a6f00c0500c1300c1300c1300c1300c1300c02b140100c028ac0304c046bc00b240284c0304c0462400b5c0500c431b41b15c0b02c1b06c1b068e704437102da = true := by decide +kernel
theorem c128 : R 128 4 0x1718017a5d17b806018017083a00806014e8fa5d60159e10806008255e81d5f800f780a0e80201806074ba01805223c4e72fe158560687c0f042058761685a0689c7c252168fd17c010040300c010040300c050040100c03014030041300c0104c0100404b94050040300a41004050042b2bc0d0fc0b0ec0b02c2d0b40d138f50442d1f9e080200802005a6008260082600802078020282a008020080209802098020080a238020283a0083a008260082600802025a2028020083a098620083a0783e008260747e0080a0e8460080a0e802158560687e058761685a0689c79822168597740300c0300c1300c1300c1300c0300c030140300c0300c1300c1300c0300a7300c0500c1300c1300c1300c1300c0300c010040307c0304c0509c01074028f403014230040500c2b0ac0d0fc0b1ec350d40d138f10442d1fabc = true := by decide +kernel
theorem c132 : R 132 4 0x806018060184201842018260180601806008060180601826108620182601806018420f51a0180e01842018260184201806018420180201806198060980e1380609806108060781e03806108561581a1f8161d8282481a278289585a1e5c90040100400bc4010740104c010040f0040500401004010640104c010740103a910040104c010540100404bac050040f07c010740e934010141d089e70141d004250942d0b40b1ec350d4354310105c0b34a8a80176802005aa00826005920053d518020240a00802008020980209802008093b802023ee005e200825668620082600802025d17b80a004ae0f8020945925802023c8e8808c0802218860d8ae058161b86e0d9407e8221b86d634010041d004010041d00c0104c010041d00400a72a1004010141d0040100401004030041300c0104c010029b004050040300c050040100c0104c02bd40300a49004050042b0ac2b0ac0d0fc0b02c2d0b40d138fb0442d1fabc = true := by decide +kernel
theorem c136 : R 136 4 0x2008020083200826008020c8020080e0080a008020c802098020c802008020352600802098020a80a0f8020c8020080a0280a0c842048020282a0080a0c8021284a1685a05816058161aa1883892059a54040304c0300c1300c1300c1300c0304c030141300c0300c0304c130c40304c0300c029ec030140304c0304c0304c0300c0300af9004030142700c1300c1308404754010140310c4306c5702c0b0d43506d9a40c110dc40aca01806018057c80601806018660180601842018060151e01806018420180609806018660180a0180601842018060180e01806013a6018561581a1f800118161d86a1a81a278009685a1e49d00c0300c0300c0300c0300c1300c030040300c1300c0304c0300c3300c0300c0300c0300c030142100c0300c0500c2b0ac0d0fc2d0b40b0ec350d40d13c010442d0f212 = true := by decide +kernel
theorem c140 : R 140 4 0x201806018420182601806108420180601842018020180609842188060980601806018060f8060380610806108261880610806198060980e1380609806018061083e0180201806013697280e018561581a1f8281f8161d81a278289985a1e5dd00c0300c030842100c0300c0304c0100c0304c0304c0300c0300c0307c0301c030840304c03084212940307c0304c0307c03084010640304c0300c030841f00c0100c03009b2b8c0700c2b2bc0d0fc141040b0ec0d13c144c42d0f2da80610806098060180601842105fe01806018060080601866018260384e0182601806018060183e0180e025f601806018420f80201806013617080e01856158281281a2a8161d81a278289785a1e4d900c0300c2100c1300c0308420bf40300c0300c0100c0304c0304c030840300c0300c1f00c0700c2100c3300c1300c1f00c2101c2700c1300c1f00c0307c03004030840300ce0b740700c2b0ac0d0fc1411c0b2c40d13c1505c2d0f2da = true := by decide +kernel
theorem c144 : R 144 4 0x80610806018420182601842018061080603842018060984218806098061080610806018060f80603806108055c8060980e13806098060f805848061083e0082a0184201804dc5d203806218da0d8ae0a056058160d8520a27a1b8816d40300c0300c0300b0b00c030840300c0304c0300c0301c0300c0304c0500c0300c027642b0ac0d0fc350d4000a40b0ec0d13c004e42d0f1b88060180601806016120180601806098060180601806018420180609806018420180e01806015820180a018060180601806013ae158560687e1a86a0004e059620689e0026e168791d40300c030840304c210c4030840308420c140300c0300c130040300c130843100c1300c2100c2100c0300c1f00c0700c2100c3300c1300c2107c3100c2101c2700c1300c1f00b0100c2107c03084010540308403009b6b9c0700c2b0ac0d0fc140e40b02c0d13c144d42d0f35c = true := by decide +kernel
theorem c148 : R 148 4 0x8060180609806098060182601806018060280601826018260180601826018054a8060183e018260284e0082a018260980601802008052a8060284e0080a0084a1285a1686a1a8165886ae521e0b8166950100c1300c0304c0304c0304c0300c1300c0504c0300c1300c1300c0300c0300a7f00c0500c1300c1f00c130142700c1300c1304c0300b090040300a5300c04774010140310c4306c570d43502c0b06e5042c110dc40aa201806018260182609862018260182601806098060180201806098060980601806018053e80602806098060982618806098060f8060980a138060980609826018060160e008060149e01808ed80202806158560687e0c002058160689c84822168798640300c030840304c0300c210831100c0300c0301c0300c210846100c1300c2100c0300c030841ea640300c3300c1301c270141900c0300c2107c0101403009bcbac0701c250942d0b4140bc0b1ec35434145040b34aa8 = true := by decide +kernel
theorem c152 : R 152 4 0x8260982609862098620983e0984e09826098260983d438261382618826098421083209866098460e84e0f8561581a1f8161d81a1422e0885a1e39904c3104c130c4130c4130c41307c3104c270c41304c1304c1307a8504c2704c3104c1308420c3c1904a33049c0bbc2707c2b0ac0d15c0b02c0d0a1150442d101fe8260982609862098620983e0984e1882609826098260f5060984e0986209826108420c825188261183a1383e218860d8ae058f60d850898221b880eb4130c41307c3104c270c41304c1304c1307a6704c2704c3104c1308420c341904a2f049bebb42707c431b41b2340b02c1b0a11104437101b8 = true := by decide +kernel
theorem c156 : R 156 4 0x21061a1084182841625961083d55840fd40e108417f8420f8420f516103e6106215d614f68411c5f0e65ecbb83e2190a0d9201906e0d8508e2921b880f04030840300c21084a500c030840300c2107aa900c070840300c2100c2100c210840308402b0c030840307c030840105403084030840300c0300c1f00c0700c2100c0301c0300c0272af501c032fcbf2fc2b29c3f0503529c4f051473c43cbba1084210841828661083e108620a84210ac21083e1083e4384226842528658183d52840f484219864e45e62683e5f97e5387c1d07a5389e3928a78878f04130c41304c3104c1f0c41309c3104c1304c1304c1ea5c1304c1308420c441906235049c4bc42705425094370dc0b02c352211b3240b829b8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (cs c24)) (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))))) (appendSafe (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (appendSafe (cs c52) (cs c56)))) (appendSafe (appendSafe (cs c60) (cs c64)) (appendSafe (cs c68) (appendSafe (cs c72) (cs c76)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c80) (cs c84)) (appendSafe (cs c88) (appendSafe (cs c92) (cs c96)))) (appendSafe (appendSafe (cs c100) (cs c104)) (appendSafe (cs c108) (appendSafe (cs c112) (cs c116))))) (appendSafe (appendSafe (appendSafe (cs c120) (cs c124)) (appendSafe (cs c128) (appendSafe (cs c132) (cs c136)))) (appendSafe (appendSafe (cs c140) (cs c144)) (appendSafe (cs c148) (appendSafe (cs c152) (cs c156)))))))
end Lu10d2
namespace Lu10d1
def R := chunk book fu10d1 fu10d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu10d1 i n := chunkSafe Lu10d2.safe ok
theorem c0 : R 0 4 0x20c8320c832308320c83a0c89a52832138c20c862302660c8320c8320e0e20c89a0c8c2138c20c862309be0c8320a82a13862300de238d62384e308308089a0e84e3083a438561581a1f8163d81a2701e0885a208160556508c221605e1844615c2214c231ac231ac6108c3111c2311c231a85108c6b088651ac8308c3018cdf11c221a84e1746b08c6b1805b0c64b118691186c19c6b11c6a1005521c2b0ac0d0fc0b0ec0d0a00d0442d0f40d032b284e1384e130922384e2d84e2690e1389a3084e1884e1388e118b42289a2684e4189a4184e189066f846118982389a1309a268c2138602188e3588c258d42088e4f8b64390e158560687e058760689c0582e1688205815594731c8260d036078332e01b1cc1152831528091cc0dacc732e4732e410064111cc16044720ed4b034730e0390e01c0b8170402c0f00e0a8070282903015058250400c08805030210280b05cb90454b0281303294 = true := by decide +kernel
theorem c4 : R 4 4 0x20f90e0f90e0f83c668ce0f8660f8665283e1883a0f83f9483e43866aa83e4383e1890e26a660f90e191921983e1994a0f8620e83e338ce1994a3393e3588e2d86626906118e6158560681a058760689e5c8220681a168795e421084212942129421084332942107ca508431291350742108421084210c8ab0841f294210c44d084a50842107d602c415078882bc1f294212784e2b44d0cc15184331cc2b0ac0d0fc0b02c0d138170440b02c2d0f2a8866191244f1423311e198ce198ce43866188884e8ce198ce198cc458663394a198603b864518cc4d14c44132339484b2303712a3393eb0c9448148218cf25080468e6158560687e05876068500a82e0681a168794f42709c270987b11c2716c27134271346109c3109c2708c271353309c270c46108c2313079134271346109c301dc471ac461f44d20c4727c4d08c4d20c2321c2b0ac0d0fc0b0ec0d138110442d0f40d03280 = true := by decide +kernel
theorem c8 : R 8 4 0x104c1304c1324c1324c1304c9304c31249370cc130641304c1304c1304c9304c310c8b704c2304c9304c9324c2107c1904c6704c47114212941e43c19184143fc230cc2b0ac0d0fc0b0ec0d0a40d0301d0442d0f29e83e0f83e0f1de3383e199260f8621983e0e83e0f83e0e82a1990eaa1d20f86219aaa0f8460a8e6191da199260f8621983e0e83e3393e3393e338ce2388a2d90e438561581a1f8161d81a2785a169720885a1e52907c1f07c1e36c6707c1f0c4a50741f07c1f0cc1f0cd5507c332941f0c45b07c870c8d90cca507c332941e484864ec1d07c6719c3321c672785235c5b0cc1d184331cc2b2bc0d0fc0b0ec0d13cb806cb80fc2d0f29ec0340d22e0cf55487554872e4822d8ca2a8c7550c41c0c2228bf550bc140ba115554cd4a3ac250940b0ec35138190440d1540b0f1a1 = true := by decide +kernel
theorem c12 : R 12 4 0x20982609862188260983e09832098260982618826188260983c60826138261882609842528420c82609926099261094a1023e0c8c209860498242c20a1383e1595e0687e05876058160689c13822168794041304c130491504c9f04c3104c1319c131141304c1304c31caeb104c3104c13198bf04c4704c9f04c3104c9304c122b9131191111c8304c9f19c9f584461a44511c670ac2b0343f02c3b0d4350344e094110b43ca7a0e838822108588a4f83a1888a0e1ae0e88e0e88a0e88a1883a1888a0e88c5d83a230fa0e2187e8620e926228385620e238385490e2293c4814a2288c360ce23096228561581a1f8161d85a1681a270460885a3f53d04c1304c123dc130c49f19c130641304c1304c1304c9304c31198b904c4704c9f04c9304c1324c124ac203d41904c6623c13118571146721c1327c191844440c4719c2b0ac0d0fc0b0ec0d13c0d0301f0442d0f29e = true := by decide +kernel
theorem c16 : R 16 4 0x209862098620986209862098624f9be098620f1ba098620982609826188260983e0984e188c209826098260f9060984e0986209826108420c8244e8261183a1383e1685a158560687e058760689c18822168814a41304c1324c130c4130492d04c12364130641304c3104c3104c1304c12320cb04c230492e2c8b504c930887504c9304c9324c2048c190489a29c130886b074223b42b0ac0d0fc350d40b2c40d1382f0442d0f294842108408e84218842102789327c7a8420f8420a842108608d9be10862108420f8420f18e100f210250781e49292439906108620f2460fac05882a10130890b88308e0f8561581a1f000018161d81a270581e85a1e55104c1304c3104c3104c130c41304c1f04c1904c130c4130c41304c1304c1e30c2109c1845c1327c1324c1f21c130c41304c1f084270c4602511108c1d0984d07c2b0ac0d0fc2d0b40b0ec0d1382b0442d0f28a = true := by decide +kernel
theorem c20 : R 20 4 0x218862188609c93e1890e18906188621893e1890c6a8624925e522523022c5193c3221a418e61284a1685a058f61aa181d82e059a4d24304c4303e0fb0c0e239c30208870c4310c4930c0cc34c301ec304e4924b4a44993f18430281141810a120ef10c4306c5702c0b06c280dc110dc4075a09862189be09862098624f9be098620f860701ca09862138604010a09862098620986209862188247b8261883c6d826188323082618826098260983c688261382618826098421027a0c8244f8242f2121383e15856158560687e058160689c1a82216879904130c4130c4130c4130c41e37c130c4261fc130c41304c1304c3104c3127c1f04c1904c1304c1304c1e33c1309c130c41304c210841904c3304c230742707c2b0ac2b0ac0d0fc0b0ec0d0a0330442d0f280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20))))
end Lu10d1
namespace Lu10d0
def R := chunk book fu10d0 fu10d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN fu10d0 i n := chunkSafe Lu10d1.safe ok
theorem c0 : R 0 1 0x137cde0782a0b0180a01337da209eb137f273780e044de024de0b8160900c088060800a07004068020542b0ac0d0fc0b0ec0d138010442d0f1c2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Lu10d0
theorem finalNine : ¬Possible full target (MorningSuffix.rootState 9 3) := Lu9d0.safe 0 _ (by decide +kernel)
theorem finalTen : ¬Possible full target (MorningSuffix.rootState 10 2) := Lu10d0.safe 0 _ (by decide +kernel)
end CompactFront
end PEqualNP.Outside.V_meta_127082__k13
open PEqualNP.Outside.V_meta_127082__k13
theorem PEqualNP.Outside.V_meta_127082__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12934892033285289983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12934892033285289983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨Upper.upper13, MorningSuffix.exactLower CompactFront.finalNine CompactFront.finalTen⟩
