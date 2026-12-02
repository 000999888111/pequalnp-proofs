import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_130467__k13_aux

def readPacked : List Nat → Nat
  | [] => 0
  | w :: ws => w + (readPacked ws <<< 60)

namespace Step130467Sens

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
def target : Nat := 3474299510240837374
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
  let xs := wordsFor roots ((code/4) % 64) ++ extras dict 8 (code/256)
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
private theorem rootCert : Matrix.binateClique roots [12297829382473034410, 14757395258967641292, 18446462603027742720, 18446744069414584320] 8 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 8 u).words [12297829382473034410, 14757395258967641292, 18446462603027742720, 18446744069414584320] (rootState 8 u).bin = true := rootCert
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 32) (xs := [40, 44, 46]) run (by decide)
    have drops : successiveDrops target 32 [40, 44, 46] = 2 := by decide
    rw [drops] at bound
    by_contra! small
    have power : (2 : Nat)^u ≤ 2^(1 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
end MorningSuffix
end Step130467Sens
namespace Step130467Sens.B10
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x14f,0x18f,0x197,0x19b,0x1b3,0x2880004,0x2880008,0x2880010,0x2880040,0x2eb2880,0x2fb6924]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 12 1 8 #[0xfe]
def book1 : Codebook := ⟨[], #[0xf,0x17,0x1b,0x27,0x2b,0x2f,0x33,0x39,0x47,0x4f,0x53,0x57,0x5b,0x63,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xc7,0xcf,0xd7,0x107,0x10b,0x10f,0x113,0x117,0x11b,0x123,0x12b,0x133,0x139,0x143,0x14f,0x159,0x163,0x187,0x18b,0x18f,0x193,0x197,0x19b,0x1a3,0x1a7,0x1ab,0x1b3,0x207,0x20b,0x213,0x21b,0x223,0x233,0x243,0x263,0x28b,0x303,0x30b,0x313,0x323,0x343,0x1304010,0x1304080,0x1349610,0x1608004,0x1649304,0x2880004,0x2880008,0x2880010,0x2880040,0x2880824,0x2880828,0x2880830,0x2880860,0x2eb2880,0x2fb2880,0x2fb6880,0x2fb6904,0x2fb6924,0x33c9610,0x369aeb0,0x3945308,0x39c5308,0x3eb2880,0x3ef3840]⟩
def words1 : Array Nat := #[0xf0f0f0f0f0f0f0f,0x3333333333333333,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000,0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00ff0000000000,0xffff000000000000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000]
def page1 := pageBank words1 11 21 13 #[(readPacked [0xfe27f0ff85fa1fd,0xc9fe47f1ff8dfc5,0xbfccfe5ff2b795f,0x7ff3bf9]),0x7fa9ff4bfa3fd0fe]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x25,0x27,0x2b,0x33,0x35,0x37,0x39,0x43,0x45,0x47,0x49,0x4b,0x4f,0x51,0x53,0x57,0x59,0x5b,0x63,0x67,0x71,0x83,0x87,0x8b,0x8f,0x91,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xc3,0xc7,0xcb,0xd3,0xd7,0xdb,0x103,0x107,0x10b,0x10f,0x113,0x117,0x11b,0x123,0x125,0x127,0x131,0x133,0x135,0x139,0x143,0x145,0x147,0x14b,0x153,0x155,0x163,0x171,0x183,0x187,0x18b,0x193,0x1a3,0x203,0x207,0x20b,0x213,0x223,0x243,0x251,0x289,0x291,0x303,0x403,0x1304010,0x1304080,0x1308080,0x1340080,0x1349610,0x1349650,0x1608004,0x1649304,0x1b24830,0x1b24880,0x1b69e30,0x1e28824,0x1e3aeb0,0x1e69b24,0x2880004,0x2880008,0x2880010,0x2880040,0x2880804,0x2880808,0x2880810,0x2880824,0x2880828,0x2880830,0x2880840,0x2880860,0x2904008,0x2904040,0x2924828,0x2924860,0x2b0d340,0x2b0d348,0x2b8d340,0x2b8d348,0x2e19648,0x2eb2880,0x2ef2880,0x2ef3840,0x2ef3860,0x2ef38c0,0x2fb2880,0x2fb6880,0x2fb6904,0x2fb6924,0x2fb6980,0x2fb6984,0x338aa28,0x33c9610,0x33cb610,0x33cb690,0x369ae30,0x369aeb0,0x379efb4,0x3840004,0x3840008,0x3840010,0x3860828,0x3945308,0x3965308,0x3965b28,0x39c5308,0x39c5b28,0x39c7388,0x3eb2880,0x3ef2880,0x3ef3840,0x3ef3860,0x3ef3880,0x3ef38c0,0x3fb6880,0x3ff7840]⟩
def words2 : Array Nat := #[0xff00ffffffffff,0x303030303030303,0xf0f0f0f00000000,0xf0f0f0f0f0f0f0f,0x3300330033003300,0x3333000033330000,0x3333333300000000,0x3333333333333333,0x33333333ffffffff,0x33ff33ff33ff33ff,0xc8c8c8c8c8c8c8c8,0xcccc0000cccc0000,0xcccccccccccc0000,0xeeeeeeeeeeeeeeee,0xfafa0000fafa0000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xfefefefefefefefe,0xff000000ff000000,0xff00ff0000000000,0xff00ff00aa00aa00,0xff00ff00cc00cc00,0xff00ff00f000f000,0xff00ff00ff000000,0xffaaffaaaaaaaaaa,0xffccccccffcccccc,0xffccffcccccccccc,0xffff000000000000,0xffff3333ffff3333,0xffffaaaaffffaaaa,0xffffcc00ffffcc00,0xffffcccccccccccc,0xffffccccffff0000,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xfffffafafffffafa,0xffffff00ffff0000,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xffffffffeeeeeeee,0xfffffffff0f0f0f0,0xfffffffffafafafa,0xfffffffffcfcfcfc,0xffffffffff00ff00,0xffffffffffff0000,0xffffffffffffaaaa,0xffffffffffffcccc,0xfffffffffffff0f0]
def page2 := pageBank words2 10 115 22 #[(readPacked [0x02fd0007f5401dd,0x3f4c04fd000ff40,0xd7813f5404dd381,0x704fd9813f6204f,0x13a5004edb413f6,0x201bf4005fd40]),(readPacked [0x08fd001ff4807fd,0x3f5308fd4023f4c,0xd7023f5408dd502,0x208fd7823f5d08f,0x23f6608fd8c23f6,0xb023f6908fd9c]),(readPacked [0x08f94423d6d08fd,0xff800afd0027f50,0xe9c33f940cde002,0x30cbe8832fa90cf,0x3b7ad0dfeb432fa,0xb43bfa90efe50]),(readPacked [0x10fe50437800ffe,0x77ad10fe9c43fa2,0xe9847f9e11fe504,0x7147e8853fad11f,0x5379b14deb451fa,0x8c537a214de78]),(readPacked [0x14de9c537a514de,0x17a7145e98517ad,0xe94527ad145ea45,0x716de005b78015d,0x6378018de005f7a,0x6ff801afeb4]),(readPacked [0x21fe0083f801ffe,0xbfa722fe988bf80,0xeb48bfac22fea48,0x028fe0097faf22f,0xbbf802bfe00abf8,0xc3f802ffe00]),(readPacked [0x10ee0096fad297e,0xbe900cfa402fe91,0xa4843e900ffa403,0x210fa7843e9410d,0x43ea610fa9043ea,0xb443eaa10fa9c]),0x1110ea0067e9914da]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x15,0x17,0x19,0x1b,0x1f,0x23,0x25,0x27,0x29,0x2b,0x33,0x35,0x37,0x39,0x43,0x45,0x47,0x49,0x4b,0x4f,0x51,0x53,0x55,0x57,0x5b,0x63,0x6b,0x71,0x73,0x83,0x87,0x89,0x8b,0x8f,0x91,0x93,0x95,0x9b,0xa3,0xa5,0xa7,0xab,0xb3,0xc3,0xc7,0xcb,0xd3,0x103,0x107,0x10b,0x113,0x123,0x125,0x129,0x131,0x143,0x145,0x149,0x183,0x203,0x1304080,0x1308080,0x1340080,0x1349610,0x1349650,0x1608004,0x1649304,0x1b24830,0x1b24880,0x1b28880,0x1b60880,0x1b69e30,0x1b69e70,0x1e30824,0x1e69b24,0x2880004,0x2880008,0x2880010,0x2880040,0x2880810,0x2880824,0x2880828,0x2880830,0x2880860,0x2880888,0x2904008,0x2904010,0x2904040,0x2924828,0x2924830,0x2924860,0x29b6880,0x2a08004,0x2a08010,0x2a08040,0x2b0d340,0x2b0d344,0x2b0d348,0x2b2db60,0x2b2db68,0x2b8d340,0x2b8d344,0x2b8d348,0x2b8f3c0,0x2b8f3c8,0x2e39e68,0x2eb2880,0x2eb2a08,0x2eb2a28,0x2eb2a88,0x2eb3840,0x2eb3860,0x2eb38c0,0x2ef2880,0x2ef3840,0x2ef3860,0x2ef38c0,0x2fb2880,0x2fb6880,0x2fb6904,0x2fb6924,0x2fb6980,0x2fb6984,0x2fb6a08,0x2fb6a28,0x2fb6a88,0x2fb7840,0x2fb7860,0x2fb78c0,0x2ff7840,0x2ff7860,0x2ff78c0,0x3369e30,0x338aa28,0x33cb630,0x33cb690,0x369ae30,0x369aeb0,0x369aef0,0x379aeb0,0x379efb0,0x379efb4,0x3840004,0x3840008,0x3840010,0x3860824,0x3860828,0x3860830,0x3880824,0x3880828,0x3880830,0x38c0824,0x38c0828,0x38c0830,0x3945304,0x3945308,0x394530c,0x3945348,0x3965308,0x3965b28,0x3967388,0x39c5308,0x39c530c,0x39c7328,0x39c7388,0x3a4930c,0x3a49344,0x3ac930c,0x3eb2880,0x3ef2880,0x3ef3840,0x3ef3860,0x3ef3880,0x3ef38c0,0x3ef3a48,0x3fb2880,0x3fb6880,0x3fb6904,0x3fb6924,0x3ff6880,0x3ff7840,0x3ff7860,0x3ff7960]⟩
def words3 : Array Nat := #[0x33003333333333,0xff00ffffffffff,0x303030303030303,0xf0f0f0f00000000,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0x3232323232323232,0x3333000033330000,0x3333303033333030,0x3333333300000000,0x3333333333330000,0x3333333333333333,0x333333333333ffff,0x3737373737373737,0xbbbbaaaabbbbaaaa,0xbbbbbbbbaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xcccc0000cccc0000,0xcccccc00cccc0000,0xcccccccccccc0000,0xcfcfcfcfcccccccc,0xeeeeeeeeeeeeeeee,0xfafa0000fafa0000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xfefefefefefefefe,0xff00ff0000000000,0xff00ff00aa00aa00,0xff00ff00cc00cc00,0xff00ff00f000f000,0xff00ff00ff000000,0xffaaffaaaaaaaaaa,0xffccffcccccccccc,0xffff3333ffff0000,0xffff3333ffff3333,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xfffffafafffffafa,0xffffff00ffff0000,0xffffffccffffcccc,0xffffffff33330000,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xffffffffeeeeeeee,0xfffffffff0f0f0f0,0xfffffffffafafafa,0xfffffffffcfcfcfc,0xfffffffffefefefe,0xffffffffffff0000,0xffffffffffffaaaa,0xffffffffffffcccc,0xfffffffffffff0f0,0xfffffffffffffafa]
def page3 := pageBank words3 9 217 30 #[(readPacked [0x000007f401c01dd,0xb470097661c02dd,0x00980bf731c025d,0x00a40b74033027d,0x00700f74029029d,0x00b00ff402503fd,0x00640fb403303fd,0x4c13f401903e9]),(readPacked [0x009813f401c045d,0x006413a4033047d,0x00001bf400005fd,0xcc4c1ef5c1307dd,0x94701f75c1707dd,0xb0701d7661c07dd,0xcc701d76d1c075d,0xb81ff6c2607fd]),(readPacked [0x00d41ff403407fd,0x98641fb5c1907cd,0xcc641fb6d1907ed,0x644c1fa591207e9,0x64601fa591707e9,0x70641f25b1907e9,0x98641fa651907e9,0xb0641fa681907e9]),(readPacked [0xc0641fa6d1907e9,0x000023f731907e9,0x002c27f401908f9,0x00002bf5c0d09dd,0x004c2ff5c0d0b5d,0x00902ff401c0b5d,0x003433f40260bfd,0xcc33f40000cfd]),(readPacked [0xcc4c36f5c130ddd,0x984c36d6d130df5,0x706437740180dfd,0xcc7035f73190dfd,0x9470377641c0ddd,0x9c70377661c0ddd,0xcc70377691c0ddd,0xb4703576c1c0d5d]),(readPacked [0xcc703576f1c0d5d,0x0074377691c0d9d,0x007c377401e0ddd,0xcc8037740200ddd,0x00ac37f40230dfd,0x00d037f40300dfd,0x00d837f40350dfd,0x8c36f732f0d7d]),(readPacked [0x706837573240dbd,0xb06837d651a0df5,0x8870375731a0df5,0x686437940220df5,0x004437e40100df9,0x706437659180df9,0xa06437e65190df9,0xc06437e6c190df9]),(readPacked [0x847037673190df9,0x686437840210df9,0x00003ff40330efd,0x00704b780190ff9,0x00984bd803312fe,0xb4704d7802d12f6,0x98704e7af1c135e,0xcc704c7a71c139e]),(readPacked [0x00d84ef803513be,0xa470527801c14de,0x00005bf731c155e,0xcc705d7af1c175e,0x009862f801c18de,0x9870677803318be,0xcc70657ad1c195e,0xb070697a51c1ade]),(readPacked [0x00d06bfb31c1a5e,0xb098717b3221c5e,0xbc98717ad261c5e,0xd498717b3261c5e,0x00b4717ad291c5e,0x00c0717802e1c5e,0x00cc71780311c5e,0xd471780341c5e]),(readPacked [0xa49872780361c5e,0xb4a4707aa291c9e,0x00987b7b3291c1e,0x00cc7d780261fde,0x7068673801a18ee,0x70644b6b31a19ee,0x00944beb31912fa,0xb04be802812fa]),(readPacked [0x005c4bc803012fa,0xb4644bca61912f2,0x68644b8801b12f2,0xcc644ee9c1913da,0x70646369c1917da,0xcc6462ea61918ba,0x00c063e802c18fa,0xa062e802518ba]),(readPacked [0x94706769c1b19da,0xa070676a61c19da,0xb470656ac1c195a,0xcc70656b01c195a,0xc09867eac2619fa,0x00c867e802e19fa,0x00d467e803419fa,0x9884736803719fa]),(readPacked [0xcc84716ad211c5a,0x70686729a1918ea,0xa06867aa51a19ea,0xc06867aac1a19ea,0x331a19ea])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x15,0x17,0x19,0x1b,0x1f,0x23,0x25,0x27,0x29,0x2b,0x31,0x33,0x35,0x37,0x39,0x43,0x45,0x47,0x49,0x4b,0x4f,0x51,0x53,0x5b,0x63,0x65,0x6b,0x83,0x87,0x8b,0x91,0x93,0x95,0x99,0xa3,0xa5,0xa9,0xc3,0x103,0x121,0x1308010,0x1340010,0x1349610,0x1608004,0x1610004,0x1b24830,0x1b24880,0x1b28880,0x1b60880,0x1e60824,0x2880010,0x2880040,0x2880824,0x2880828,0x2880830,0x2880860,0x2888824,0x2888830,0x2888860,0x2904008,0x2904010,0x2904040,0x2924830,0x2984828,0x2984830,0x2984860,0x2a08040,0x2a88824,0x2a88830,0x2a88860,0x2b0d344,0x2b0d348,0x2b2db64,0x2b2db68,0x2b8f360,0x2b8f3c0,0x2b8f3c4,0x2b8f3c8,0x2eb2880,0x2eb2888,0x2eb2a88,0x2eb38c0,0x2ef38c0,0x2fb6880,0x2fb6904,0x2fb6924,0x2fb6980,0x2fb6984,0x2fb6a08,0x2fb6a28,0x2fb6a88,0x2fb7840,0x2fb7860,0x2fb78c0,0x2ff78c0,0x33c7924,0x33cb630,0x33cb690,0x33cb6d0,0x369aeb0,0x369aef0,0x379aeb0,0x379efb0,0x379efb4,0x379eff4,0x3840004,0x3840008,0x3840010,0x3880824,0x3880830,0x3888824,0x3888830,0x38c0824,0x38c0828,0x38c0830,0x38c0888,0x3945308,0x3945348,0x3965b28,0x3965b2c,0x3965b68,0x39c7324,0x39c7328,0x39c7388,0x39c738c,0x39c73c8,0x3a0d344,0x3a4530c,0x3a4930c,0x3a49344,0x3a49650,0x3a69b2c,0x3a69b64,0x3ab3840,0x3ab3860,0x3ab38c0,0x3ab6880,0x3ab7860,0x3acb38c,0x3eb2880,0x3ef2880,0x3ef3840,0x3ef3860,0x3ef3880,0x3ef3888,0x3ef38c0,0x3ef3a68,0x3fb2880,0x3fb6880,0x3fb6904,0x3fb6984,0x3ff6880,0x3ff7840,0x3ff7860,0x3ff78c0,0x3ff7924,0x3ff7944]⟩
def words4 : Array Nat := #[0x33003333333333,0xff00ffffffffff,0x303030303030303,0xf0f0f0f00000000,0xf0f0f0f0c0c0c0c,0xf0f0f0f0e0e0e0e,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0a0a,0xf0f0f0f0f0f0c0c,0xf0f0f0f0f0f0f0f,0x3232323232323232,0x3333000033330000,0x3333303033333030,0x3333323233333232,0x3333330033330000,0x3333333300000000,0x3333333332323232,0x3333333333330000,0x3333333333332222,0x3333333333333030,0x3333333333333333,0x333333333333ffff,0x333333ff3333ffff,0x3737373737373737,0xbbbbaaaabbbbaaaa,0xbbbbbbbbaaaaaaaa,0xbbbbbbbbbbbbaaaa,0xc8c8c8c8c8c8c8c8,0xcccc0000cccc0000,0xcccccc00cccc0000,0xcfcfcfcfcccccccc,0xcfcfcfcfcfcfcccc,0xeeeeeeeeeeeeeeee,0xfafa0000fafa0000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xfefefefefefefefe,0xff00ff0000000000,0xff00ff00f000f000,0xff00ff00ff000000,0xffaaffaaaaaaaaaa,0xffccffcccccccccc,0xffff3333ffff0000,0xffff3333ffff3333,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffffafafffffafa,0xffffff00ffff0000,0xffffffccffffcccc,0xffffffff33330000,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xffffffffeeeeeeee,0xfffffffffafafafa,0xfffffffffefefefe,0xffffffffffff0000,0xffffffffffffaaaa,0xffffffffffffcccc,0xfffffffffffff0f0,0xfffffffffffffafa]
def page4 := pageBank words4 8 238 38 #[(readPacked [0x780b7403826015d,0x740301e029d0000,0x430025d00e89809,0x29d00c0b80a7403,0x0d0c00874031300,0x80f7403830021d0,0x403326035d00b49,0x3903fd00e0980d7,0xed00988c0f34000,0x8c880fa40382303]),(readPacked [0x8c0fa40262303c9,0xa402f2303e900b4,0x62303e900cc8c0f,0x45d00e08c0fa403,0x0b89811740261d0,0x413a40231c04e90,0x40232204e9008c7,0x23044900948c13a,0xe900b88c13a4026,0xe08c11a402f2304]),(readPacked [0x8c17b400026055d,0xf40002305e90000,0x01d07bd0000001b,0x7ed0000981d7400,0x0008c1fa4000230,0x027f40000008fd0,0x78261d0a1d00000,0x260a5dccb898297,0x5d00e4982974035,0x988c2b3403a260a,0xb8]),(readPacked [0x8c2937426230a4d,0xa66231c0ac9e098,0xf1c0ae9e08c702b,0xae100d8702ba402,0x08c702b86e231c0,0x42b240251c0ae1d,0x78231d0aa9988c7,0x220ac9988c842b2,0xa9b88c882aa6623,0xd8882ba7823220a]),(readPacked [0x8c2b2402f220aa9,0x26d26230ac99894,0x6230ac9b8988c2b,0xa49cc988c2926f2,0x8988c2927426230,0xc2ba7826230a49d,0x762e230ae9ccb88,0x230ae900d48c2ba,0xe900e48c2ba4037,0xf08c2ba403a230a]),(readPacked [0x882fe4000260bdd,0xe4026230bd90000,0x4230be100e08c2f,0xddd009840317402,0x0008c3be4000260,0x83e74000260fdd0,0x40261d105d00c09,0x26105d00b87442d,0xfd00b898417402c,0x8c47e40000011]),(readPacked [0x744af402615125d,0xf40002312fd0000,0x026125d00009849,0x25d0000984b7400,0x000a04b74038261,0xc4af40000012fd0,0x40002412f50000a,0x2312f900006c4be,0xfd0000004ff4000,0x987454740000014,0xe0]),(readPacked [0x7456574261d1555,0x7403a1d15b5b898,0x82215bd00988857,0x55de0988c557403,0x0c898557402b261,0x8557403626155d0,0x403926155d00e09,0x26155d00e898557,0x1d00ac98547403b,0xc098547782c2615,0xe0]),(readPacked [0x90575403827155d,0x57326241555b498,0x92415f5e0989055,0x5e5e0a898555403,0x8908c5714024221,0x457678242315e59,0x40261a155900986,0x2215d900006c57e,0xf9e08c8856e6623,0xd88857e40332215]),(readPacked [0x8856e402d2215b9,0x66d262315d900bc,0x6231559bc988c57,0x559d8988c556732,0x0e48c57e7826231,0x8556403c2315f90,0x64232215e1e0a49,0x2315e198908c570,0xe1bc908c5786d24,0x908c57873242315,0xd8]),(readPacked [0x9859778242315e1,0x740002617dd00e0,0x02618dd00c0985e,0x8d90000e063f400,0x0e08c63e4026231,0x871780242318e10,0x802e261cd600e09,0x261d1e00d098715,0xf500ec98747803a,0xe09878780001f1d]),(readPacked [0x987a58034261e56,0x5b430261e1600b8,0x0261f5d00c4987a,0x29e00000083f400,0x0e098887802e262,0x0987803926245e0,0x80262422ce00e8c,0x24234e00e0908ab,0xdae0988c716b826,0xbc98736802d261c]),(readPacked [0x987168033261c5a,0xe8000391cfa00d8,0x6211cd20000f073,0xc52b8988c734802,0x09894734b426231,0x873c80332e1cf20,0x8000351cf200d8b,0x231cc20000dc73c,0xe9e0988c746a624,0x988c8a68000231f,0xb8]),(readPacked [0x98896b82623221a,0x6803626225a00cc,0xf26229a00b4988a,0x2ba00ccb88ae802,0x000e48ae80362e2,0x88d680003c22ba0,0xb62e26235accb89,0x26235a00d4988d6,0x5a00e4988d68037,0xf0988d6803a2623]),(readPacked [0x8c8b2803a29265a,0xab8242322aa9890,0x62422ea00cc908b,0x2aa00b4908aa803,0x498908f2802f242,0x08d2af262423cab,0xb62624234acc989,0x2423eae098908d2,0xf0908fa8039])]
def book5 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x15,0x17,0x19,0x1b,0x23,0x25,0x27,0x29,0x2b,0x33,0x35,0x43,0x45,0x47,0x49,0x4b,0x51,0x53,0x55,0x63,0x83,0x91,0x2880830,0x2880860,0x2984828,0x2984830,0x2984860,0x2a88830,0x2a88860,0x2b8f368,0x2b8f3c4,0x2eb2880,0x2fb6880,0x2fb6984,0x2fb6a88,0x2fb78c0,0x33c7924,0x33cb690,0x36cbab0,0x379aeb0,0x379efb4,0x37cbab4,0x3840010,0x38c0824,0x38c0828,0x38c0830,0x3945348,0x3965b68,0x39c7368,0x39c7388,0x39c73c8,0x3ab38c0,0x3ab6880,0x3ab7840,0x3ab7860,0x3ab78c0,0x3acb38c,0x3acb3c4,0x3acb6d0,0x3ef38c0,0x3fb2880,0x3fb6984,0x3ff6880,0x3ff78c0,0x3ff7944,0x3ff7964,0x3ff79c4]⟩
def words5 : Array Nat := #[0xff00ffffffffff,0x303030303030303,0xf0f0f0f00000000,0xf0f0f0f0c0c0c0c,0xf0f0f0f0e0e0e0e,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0a0a,0xf0f0f0f0f0f0c0c,0xf0f0f0f0f0f0f0f,0x3232323232323232,0x3333323233333232,0x3333333332323232,0x3333333333330000,0x3333333333332222,0x3333333333333030,0x3333333333333232,0x3333333333333333,0x333333ff3333ffff,0x3737373737370000,0x3737373737373737,0xbbbbbbbbbbbbaaaa,0xc8c8c8c8c8c8c8c8,0xcccc0000cccc0000,0xcccccc00cccc0000,0xcfcfcfcfcccccccc,0xcfcfcfcfcfcfcccc,0xfafa0000fafa0000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xfefefefefefefefe,0xff00ff0000000000,0xffaaffaaaaaaaaaa,0xffccffcccccccccc,0xffff3333ffff0000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffffafafffffafa,0xffffff00ffff0000,0xffffffccffffcccc,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xffffffffeeeeeeee,0xfffffffffafafafa,0xfffffffffefefefe,0xffffffffffff0000,0xffffffffffffaaaa,0xffffffffffffcccc,0xfffffffffffffafa]
def page5 := pageBank words5 7 162 46 #[(readPacked [0x05540002d18011d,0x41801950000a460,0x0a4986004540002,0x474000271801950,0x1f025d0000bc980,0xb47c7009340002e,0xa401f1c1b02c900,0xb02e900b4706c0a,0x0946c0aa40002b1,0x40231f1c02c9000,0x024900947c700b2,0x7c7009240281f1c,0xac]),(readPacked [0x0ba402d1f1c0249,0x01c02e90000b870,0x07c70580d240003,0xfa402d1c1603690,0x1603e1000094580,0x0078580f840241c,0x2401f1c17034900,0xb03a9007c706c0d,0x0946c0ea40241c1,0x401f1e1c0349000,0x034900907c700d2,0x7c7011340251f1c]),(readPacked [0x11240001c1604e1,0x01f055d00007c70,0x0007c5c18740000,0xba40001f1c064d0,0x1706a9000070581,0x00706c1aa40001c,0x740001f1c064900,0xf085d0000007c1d,0x0007023a4000001,0x6d1f1c160949000,0x094900947c58272,0xc05827a402b1f16]),(readPacked [0x250641f1c1609c1,0xe1609c1a47c7058,0x0ac9058278401f1,0x4240002c1609e10,0x1b0989b47c705c2,0x7c706c242641f1c,0x2402b1f1b0949b4,0xb09a900947c6c26,0x0c06c26a402b241,0x68241f1c0949000,0x0949ac907c70252,0x7c70252402a1f1c,0xb0]),(readPacked [0x252402e1f1c0949,0xf1c094900bc7c70,0x0007c6c2b640301,0x9640002d1b0ab90,0x1c0ac100b47c702,0xb474702b8401f1d,0x64000001b0bb900,0xc0be100007c702f,0x0007c31740001d1,0x4000001b0cf9000,0x0ce100007c70316,0x7c5c34740001d1c]),(readPacked [0x3574000001b0dbd,0x01f0d5d00007c70,0x000887c34740000,0x554000261f0d1d0,0x1f0d5500007c743,0x007c54356400021,0x640001c1b0db900,0xf0d5900007c7035,0x074703784000201,0x4000001f0e5d000,0x0ef9000000743bd,0x7c3d74000001c]),(readPacked [0x4454000001c10f9,0xf1b111d00bc7c5c,0x0b87c74455402d1,0x69401f1d1b11c50,0x1c114500b4746c4,0x007c544566d1f1d,0x66d1f1c1b111900,0xb115900a07c6c45,0xc7c6c466402b1f1,0x40251f1b1199008,0x11b90000b86c46e,0x7c704564000301b,0xb8]),(readPacked [0x47040301f1c1159,0xc1b11a17c74706c,0x0a0746c4786d1d1,0x68402b1d1b11e10,0x1b11a1008c746c4,0x7c747047040251d,0x0651f1d1c11c18c,0xc1141a07c747045,0xc74704506b1f1d1,0x402e1d1c11e1b47,0x121d00c07470478,0x4ff40002d1f]),(readPacked [0x5174000001c13f9,0xf1c14590000b47c,0x07c7470530402d1,0xed40001f1917550,0x1f1816000000685,0x00007c69740002f,0x6802d1f1d1b0e00,0xf165a0000b87c59,0x070645b84000301,0x8028241f1652000,0x165200ac907c594,0xb07c59480002a1f]),(readPacked [0x67a40001c1917e1,0xf1c19490000706c,0x000947067a40001,0xc68000001c1ae90,0x1f1b1a00a0907c6,0x00b87c6c6802b24,0x28000301f1b1a00,0xd1b4ab47c74706c,0xc7c746d280281f1,0x80231f1d1b8a00a,0x1baa00947c746e2,0xc0746ea80002e1d]),(readPacked [0x712802e1f1d1c4a,0xc07c74])]
def book6 : Codebook := ⟨[], #[0x7,0xb,0xd,0x13,0x15,0x19,0x23,0x25,0x29,0x43,0x45,0x37cbab4,0x38c0830,0x39c73c8,0x3ab78c0,0x3ff79c4]⟩
def words6 : Array Nat := #[0xff00ffffffffff,0x303030303030303,0xf0f0f0f00000000,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0c0c,0xf0f0f0f0f0f0f0f,0x3232323232323232,0x3333323233333232,0x3333333332323232,0x3333333333330000,0x3333333333332222,0x3333333333333232,0x3333333333333333,0x3737373737370000,0xc8c8c8c8c8c8c8c8,0xcccc0000cccc0000,0xcccccc00cccc0000,0xcfcfcfcfcccccccc,0xcfcfcfcfcfcfcccc,0xfafa0000fafa0000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xfefefefefefefefe,0xff00ff0000000000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffffafafffffafa,0xffffffffaaaaaaaa,0xfffffffffafafafa,0xfffffffffefefefe,0xffffffffffff0000,0xffffffffffffaaaa,0xffffffffffffcccc,0xfffffffffffffafa]
def page6 := pageBank words6 6 51 54 #[(readPacked [0x240000022120115,0x249008064585408,0x40a240001e19150,0x1502a9000070645,0x645809240000023,0x319160249000084,0x06460400d040002,0x001c19150309000,0x000064584011040,0x240001916110509,0x649000064585414,0x01d240000019160,0x10074100008c644,0x64401d0401e1b19,0x7c]),(readPacked [0x2401e1b19150709,0x81900008c64541c,0x821040002019150,0x1509990080645c5,0x5c5827040000019,0x019150a59000064,0x00064542c740000,0x001916150b19000,0x000000005432e40,0xe40000019160c59,0xd59000000005436,0x438140000019160,0x150e190080645c5,0x645438640002119,0x8c]),(readPacked [0x060191716150e01,0xe410074645c5439,0x43a0401e1917150,0x150e810068645c5,0x5c543a8401c1917,0x317150ea1000084,0x4645c5839040002,0x231917160e41008,0x00000000643d740,0x540000019160f59,0x041000000645044,0xc45040001916131,0x1411a1000064584,0x70544ea40000016]),(readPacked [0x280000019161449,0x50a000084645c54,0x2319171])]
def book7 : Codebook := ⟨[], #[0x7,0xb,0x15,0x23]⟩
def words7 : Array Nat := #[0x303030303030303,0x3333333333332222,0x3333333333333232,0x3333333333333333,0xcccc0000cccc0000,0xcfcfcfcfcfcfcccc,0xfafa0000fafa0000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff00ff0000000000,0xffffffffffffaaaa,0xfffffffffffffafa]
def page7 := pageBank words7 5 6 44 #[(readPacked [0x021900c0a070109,0x0a0703190000a07,0x1b0a09070401000,0x60501c0a0907040,0xa080])]
end Step130467Sens.B10
namespace Step130467Sens.B10
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book7 page7 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x0405300c080a000,0x460402b02015806,0x301c0f00c041]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer7
end Step130467Sens.B10
namespace Step130467Sens.B10
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book6 page6 page7 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x80e078360180046,0x140030001580e0d,0xc030c028003000]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x06c041960000014,0x018083cc0300c03,0x041960180603806,0x0846c0300c0306c,0x0601806078180b8,0x0c0301c03010798,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x80601806018083c,0x0a02b05c0c0a601,0x1b09c1b06c181e6,0x3c002361002b05c,0xc2301c0f01c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x0560f8060182028,0x0f8060182028c10,0x060182028c10056,0x1c1f04c041461b8,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x0ae158060183828,0x0300c100ff00c10,0x608082c030402dc,0xf0701960180]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x00e01878078083c,0x00c3c04c041e60e,0x2983e0805f0700b,0x300530401b80]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0xa6080181498200d,0x801e0007b040100,0x014c1004c000f60,0x60182]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x0508d8060f8101e,0x00c0300c0701c0c,0x0380e138060c11b,0x1b00c042360380e,0x083cc0701c0f01c,0x46038080b8360d8,0x301c0300c041]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 3 (readPacked [0x02e038360180864,0x1960380e0780e06,0x32c3b0bc330f00c,0x1876160061e020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer7.safe c0) (chunkSafe Layer7.safe c6)) (appendSafe (chunkSafe Layer7.safe c12) (chunkSafe Layer7.safe c18))) (appendSafe (appendSafe (chunkSafe Layer7.safe c24) (chunkSafe Layer7.safe c30)) (appendSafe (chunkSafe Layer7.safe c36) (appendSafe (chunkSafe Layer7.safe c42) (chunkSafe Layer7.safe c48)))))
end Layer6
end Step130467Sens.B10
namespace Step130467Sens.B10
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8061f81e078008c,0x0061f80e0780e1f,0x00c004660380e02,0x03c0701c2303c23,0x01c0400c0708c07,0x1181e1180600233,0x0380e1180e0780e,0x030011980e02006,0x0f01c2301c0f08c,0x070100301c2301c,0x0e078460180096c,0x0e1180e0780e118,0x010580e02006038,0x100301c0f08c030,0x1c2301c0f28c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x10e078180b81828,0x000c14dc0331c04,0x3000040bc02c0f0,0x8c03000e300201b,0x8c6301c6301c631,0x1003c071]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xaee0181e038d02b,0x099d80607808060,0xe1f87e0387e0180,0xe3183e1f8ee1f80,0x0180099b87e1f80,0x1f80e1f87e0387e,0x1f80e3183e1e016,0x980e0180099d87e,0x600e1181e1180e0,0xd81e0780e1183e0,0x81e078080b9703c,0x607]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x81e078080c02032,0x2cc0703c0705191,0x00c0007c3f03c60,0x00c0300c0300c03,0x1780032c0300c03,0x0f010518060181e,0xc60183014c0306c,0x0c1b0fc3f08c3c3,0xbc3f0001f00c230,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x16e0380e03828aa,0x806018060181e06,0x806018060181e01,0x00c0301c0701141,0x01c0300c0300c07,0x14c0300c0008c03,0x07030bc41601858,0x2301c030bc0701c,0x0882c0301c07000,0x060787e018000f8,0x060180601806018,0x0c0300c03011058,0x0c0301c0f00c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x04601806018088c,0x8060780e0180600,0x18c204b60180601,0x00c0300c0300c0f,0x00c0300c0300c03,0x018061180846c03,0x23151e18060004e,0x0009c0318c3f01c,0x0317c0300c2303c,0x0300c0301c0f00c,0xc0aac0300c5700c,0xae0780631846318,0x06318c6318c6018,0x81418c6018c6078,0x0c0300c042bc030,0x0c0701c0f0002b0,0xc0301c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x8060181e07818a0,0x806018060180601,0x196018060180601,0x50c0300c2f01c00,0x15806078185d808,0x0700c0428601800,0xeb00c000bc0300c,0x060780e03840603,0x66018060780e018,0x560180e03806018,0x060f80017806000,0x3c2303c0c5a6018,0x9c0700c1f01c030,0x8c0f01c0301c072,0x303c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x06601806018a096,0x8061f8060384600,0x030c980e0180e01,0x01c0300c0700c07,0x1780040c0f00033,0xc166e1780e0181e,0x1e26b706c0306c0,0x1f80e1f87e1f80e,0x1f87e318781d81e,0x80dc0c0f6e11878,0xc1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x466160760183028,0x06c3f0fc3f0fc3c,0x0f03f0fc6009c3f,0x1f87e1e25b0bc23,0x3003e1f8361f87e,0x178461e07e1f87e,0x4610193060380a6,0x461f8461e07e118,0x0c2301105836118,0xac0f01c0f03c0f0,0x303c2303c200]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x4b6240860185828,0x01c4b01c0f03c00,0x12c070302f01c07,0x038008cc0701047,0x020860780e0381e,0x038082385e0381e,0x0f01c0703c00506,0x070302301c2f01c,0x5301c0411c070bc,0x1c0f000dd858200,0x1c0f01c0411c070,0x301c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x85e0180e3b8e832,0x0bc03010400e065,0x1f8fe0780e1e283,0x2b87e1787e0787e,0x1985e1f87e078c6,0x3f0f03f03c070f1,0x6315c3f0bc3f0fc,0x0e03800aac2f0fc,0x0e6381e0380e3b8,0x5e0381e0f80e038,0x3c030310580e038,0x3c4b08c2303c2f0,0x30bc0f080330]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x8081b80e0380096,0x80e038082381e03,0x0408385e0381e0f,0x52c2700ccf00c03,0x309c0012c030406,0xe000960009e020f,0xc3f0fc3f010bf84,0x94f0fc3f0fc3f04,0xc3f0fc0413c101]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x8b631806318c0a5,0x8c6018c60b8c631,0x6a63184e018c631,0x00a6018002b8084,0x301c3f180bf84e0,0x718c6318c5b18c6,0x0f03c0f08c085f5,0x0718c6301c2308c,0x2301c2307c0f03c,0x06018202dc2303c,0x8061f878dcb6658,0x8c60b8c63187631,0x8c631806318c601,0x0b66b8063188e31,0x630]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x87e1f80e1f8785a,0x0d14187e3187609,0x01c0301c0b08c07,0x00c070fc030fc03,0x098082dc0701c23,0xe2180841be0384e,0x10b4be0381e0384,0x06118060381e038,0x160381e0180e118,0xa60380e03806038,0x0c0701c0f01c085,0x0c0708c0700c230,0x1c0701c0703c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x8060381e03810b4,0x81e0180e1180611,0x80e0180e0580e03,0x09c3b01c044b603,0x01c070fc0f01c0f,0x6ec0701c0701c07,0x0780e0380e07808,0x6980e0380e0380e,0x2301c0303c03011,0x0b01c0f01c0301c,0x0701c0701c0301c,0xc621806018482dc,0x8761180607818dc,0x886018460b81e07,0x8460b87e1181e01,0x6100c61f81e01]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x8061f80603808aa,0x87e038060781603,0x81e1180e0181e05,0x09c0701c07010b5,0x0432301c070ec07,0x118460781e07846,0x0781e038803580e,0x1f81e1180e1183e,0x0837c4319029846,0x2d340ce01806338,0x8460180e0780e04,0x80e078060384601,0x80e0380e0180e05,0x1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x0de018063380837,0x384603806021bb8,0x38460381e0381e0,0xc1dc0f10c042d60,0x832c401e05f00cf,0x04781e218060013,0x90740d742108f01,0x970]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x0734f8483b80024,0x301c0308c0f08c2,0x703c0700c0301c2,0x701c0301c0b00c0,0x855c0700c070ac0,0x62009601a184180,0x084380855fe200c,0xf61380e6980e01a,0x80e01a084580855,0x780855fe120b669,0x380e1380e01a004,0xf61]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x0a601a104980855,0xb80846fe1380e12,0xd848320f601a204,0xc1fc034409b0108,0x61213e0216b0906,0x6120d03d806878e,0xd0f1cc2428c042d,0x8202ec241c07f00,0x1004580849]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x4084d8484182024,0x264d8204406a508,0x18c6318c0f01c60,0x60780e301fa508f,0x6318c6318b6018c,0x3c00124c1260180,0x27c042]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x946000a8498002e,0x302c0f01c3f0f13,0x30f08700c3f0fc0,0x78a69f00c3f0fc6,0x7e018160780e1f8,0xc61d878458061f8,0x13141460187e1f8,0x01c0308c0301c04,0x01c0f0ec0701083,0x4b80046c03010a3,0x7980e0180e32138,0x0700c642809b000,0xc]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x80e1184603818a0,0x80e0780e0381e01,0x0d60380e039b611,0xe0d8082ea700c24,0x9c0309065560184,0x38360211b09cf02,0xc2d679848558061,0xf18c3f0fc3f0fc3,0xc1b0fc3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x806038185b8188c,0x806078060180603,0x030b82860180601,0x00c002bc0300c07,0x6380e6d8465e25b,0x0780e7f8080180e,0x0c5a60181e0180e,0x0300c23030c308c,0xaf00c0300c0303c,0x0b00c0300c03000,0xbe5598e7c0ee5e1,0x2cc771ccf02d639,0xc1301c0325c8b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x9165806e399e05a,0x080dd826038064b,0x18c0701c070fc03,0x7811b01c042cc07,0x0992e3990e598ee,0x7321cb00ecf0236,0xfe1f9e08cc1325c,0x36179061f9661f8,0x6609846118461f9,0xfcb30f03f0fcf04,0x8c230fc9b0bc830,0x304c230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x80e07846018086e,0x80e038085b84603,0x03c002fc0301079,0x1f81859808f0c07,0x2f81e0780e278c6,0x5b80e0380e2f846,0x2b80e0381e07818,0x0700c042860380e,0x8301c0300c042fc,0x76018460b80e022,0x460580e1180e061,0x408d81e02186018,0x9c971ecb33dc773,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x8f6599e8219a046,0x3107b3012d84e4b,0x27c072cc073dc07,0x00c2700c0431c07,0x7b808220fe6025b,0x6580e4f80e5980e,0x802161380601808,0xcb27cb001cbf460,0x8f6598ee4a10842,0x002c94220858e4b,0x32c971ecb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x8de578d64611842,0x403d14240858e47,0x204a10b2ce31bcb,0x21639ce779d65da,0x39cef3a01344098,0xe5802e4a1384ccb,0x50a0266380649a1,0x2c0324d0f2c01b2,0x3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c0) (appendSafe (chunkSafe Layer6.safe c6) (chunkSafe Layer6.safe c12))) (appendSafe (chunkSafe Layer6.safe c18) (appendSafe (chunkSafe Layer6.safe c24) (chunkSafe Layer6.safe c30)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c36) (appendSafe (chunkSafe Layer6.safe c42) (chunkSafe Layer6.safe c48))) (appendSafe (appendSafe (chunkSafe Layer6.safe c54) (chunkSafe Layer6.safe c60)) (appendSafe (chunkSafe Layer6.safe c66) (chunkSafe Layer6.safe c72))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c78) (appendSafe (chunkSafe Layer6.safe c84) (chunkSafe Layer6.safe c90))) (appendSafe (appendSafe (chunkSafe Layer6.safe c96) (chunkSafe Layer6.safe c102)) (appendSafe (chunkSafe Layer6.safe c108) (chunkSafe Layer6.safe c114)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c120) (appendSafe (chunkSafe Layer6.safe c126) (chunkSafe Layer6.safe c132))) (appendSafe (appendSafe (chunkSafe Layer6.safe c138) (chunkSafe Layer6.safe c144)) (appendSafe (chunkSafe Layer6.safe c150) (chunkSafe Layer6.safe c156))))))
end Layer5
end Step130467Sens.B10
namespace Step130467Sens.B10
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x80601806078490e,0x81e0180e0184e03,0x80e0180e2580603,0x80e0787e0180e03,0x002d180e0380e13,0x13c0f09c0f03c07,0x03c0701c0713c03,0x02c0701c0707c4f,0x13c0703c0701c04,0x0100701c0701c1f,0x4ac070100301c07,0x0784e0781e03801,0x0380e0389e0189e,0x038080989e0381e,0x0383e2780e0780e,0x0380e0201e0380e,0x6b0026d80e02006,0x0700c0700c2700d,0x0703c0f09daf09c,0x0f93c0301c0701c,0x0701c0405c0701c,0x7b01c2701c0f59c,0x1f2780e13806005,0x0e0380e2784e038,0x0e2784e0381e038,0x1e0380e03808038,0x0e0202e0384e038,0x660380e03886038,0x3e4f01c2700c009,0x3c0701c2709c070,0x7c0701c0402c070,0x1c2701c0f01c070,0x1c0701c0405c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x80e0784e01800fa,0x80e07c9e0380809,0x80e0780e0384e13,0x8080b80e0380e13,0x13c57012e580e03,0x01c5713c4f03c07,0x01c0703c7f1cc0f,0x01c4f09c0f93c17,0x17c8f01c070100f,0x01c5f13c271cc0f,0x025f301c0405c07,0x1389e0780e1382e,0x0781e1b81e03816,0x0781e0f87e0380e,0x0380e020060384e,0x0787e0783e1fb1e,0x0383e038080b84e,0x03030330309380e,0xf1224bb03c0703c,0xf1fc0700c0f09c7,0x31fc7f1f03b1fc7,0xf03c7f1fc0f03c0,0xb0fc0f1fc7f1fc0,0x0926db1fc7f03ca,0x10c0301c0300c0f,0x01c0300c070901c,0x01c0301c4b01c4f,0x03c3f00c0701c07,0x01c0701c0406c07,0x3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x8000d818238185a,0x0924b80e0380e07,0x1fc0700c0f1fc1f,0x03c7f1fc0f1fc27,0x3ac240cc7f09c7f,0x1f03b03cab0fc7f,0x10b5f1fc7f09c4f,0xfc2411c0c07dbf0,0x5806003ab1fc7f1,0x580e559560784e5,0x59561381e039565,0x381e039565405e5,0x05c14c848100561,0x39c7f1fc1f1fc27,0x09c0f09c1f03c7f,0x03c2703c271fc73,0x03c0f1a0200dc27,0x1ac2707c9b1bc0f,0x10c271303f09c0f,0x558060046303c0c,0x55956039565580e,0x5583e07956559b6,0x3f8d65584e5580e,0x220660381e07956,0x1818]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x956039560180104,0x950179565580e55,0x956039560f81e55,0x80e0781e5584e35,0x00c00876060901b,0x40c0713c4f01c4f,0x03c4f1f03b09c07,0x13c2713c071fc1f,0x11c4f03c6b03c7f,0x0389e0180122c0c,0x020562780e2789e,0x0789e3e07e2784e,0x138d62780e3f83e,0x2589e078d60789e,0x1301c0300245818,0x070302709c0f01c,0x0f03c0f03c0c10c,0x271ac0f01c2707c,0x0f1ac0f1f04b03c,0x0603816124b303c,0x06024261381e078,0x0e0780031806018,0x060380e07806038,0x0e0384e0180f2b8,0x0c03091e180e038,0x3c0309c001dc030,0x0c0701c0700c030,0x1c2709c0f00c079,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x45e078fe0382931,0x8f82f8fe278fe3e,0x81e0381e038fe3f,0x81e0182e020a82d,0x800278062780627,0x780e0382922a63f,0x780e0784e064860,0x784e0781e0381e0,0x181e0381e0f81e0,0x791e07800318060,0xf03c049124581e0,0x701c5b01c0703c0,0x70106c1ac0701c0,0x701c0701c1f00c0,0x70dc070006700c0,0x82f8fe3e3eb01c0,0xe3f81e0f89e3f8f,0x6038662d80e038f,0x6038064189e0180,0x2487362d8fe000e,0x04c1cc3f17c3f26,0xc871ec3f23c3f07,0x078180770fc1f0d,0x818e6c1f07c6c19,0x0d60784e060b607,0x80e0380e1981e06,0x81e078003b80601,0x180e0182e07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x81e020ae0249904,0x81e0f80e0380837,0x8060380e1386603,0x80e0380e000f601,0x03c24af60380605,0x07c0414c5b03c07,0x01c0701c0f01c0f,0x0dc0703c8f03c0f,0x0bc0f01c0707c07,0x1bc0701c0b01c27,0x55ab9aec0707c1f,0x559560780e41956,0x4c0f84380e2b8be,0x4180e0390e07956,0x0381e5594e0780e,0x038960380e4380e,0x0580e039563381e,0xf580e0390e0380e,0x2709c0f1fc1f091,0x0f00c0303c031fc,0x0f00c7f03c2703c,0x001fc0300c2703c,0x9e1384e3461b1fc,0x1e3e1063f8fe0f8,0x4e0784e0784e0f8,0xb61984e0784e078,0x1e1383e0781e078,0x0e0784e2784e0b8,0xd60781e078d6461,0x1c2703c7f02c7c7,0xfc7f1ac0f00c7f0,0xfc0703c0700c7f1,0xa08b00c0703c031,0xc7f2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x8060242e01848aa,0x80e078004d80601,0x80e0211e0180603,0x0121f09c2757371,0x01c0b05c2722c0f,0x65c0f03c34240a3,0x17c0f01c0b01c07,0x01c1f01c0703c0f,0x09c0f03c0702c07,0x01c0702c0423c07,0x0f818fac0701c1f,0x0181e1384e0781e,0x0381e0381e0181e,0x0381e018060181e,0x0d81e001260181e,0x0f07c0703c24943,0x0703c1f0109716c,0x0f03c0701c0703c,0x070109f01c0c26c,0x0f03c0f07c0701c,0x1f070a301c0701c,0x160641301c0701c,0x060780e1381e078,0x065d80e0783e038,0x061381e0380e038,0x1e0614e0180e038,0x0c0700c0f191b98,0x0c0709c642bc030,0x0c0301c0700c070,0xc07010ab00c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x806138061f80140,0x81e121ae0380603,0x8060380e0380e01,0x8060180e0381e03,0xb360384e0381847,0x3cc0c3260380603,0x09c0f00c0f19c04,0x3f8d63e52b19c03,0x3e1f63f8fe3f84e,0x138fe3f8fe018fe,0x3f8ce078063f8fe,0x54116078fe3f806,0x338fe018fe218fe,0x0703c0f07c0caa6,0x0301c0c40c0f52c,0x0f01c0f01c2764c,0x0309c0f03c0700c,0x0f090a701c0f03c,0x0303c0303c1719c,0x0e0184e01896005,0x0e03806138c8838,0x060180e2780e018,0x060380e0180e038,0x0e218ce03818558,0xaceb030dd80e018,0xcc0303c0303c333,0x319c003]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x8fe138fe358495e,0xa460184e038fe3f,0x8fe138fe138fe3f,0x8fe338063f86601,0x89e3e1f63f9503f,0x8ce3f8063f8863f,0x01c0f03c1f032d1,0x3ac0303c0703c5b,0x01c0303c0f01c0f,0x03c0f76c0309c0f,0x0310303c2424c0f,0x00c0f05c6703c07,0x078fe038295ac0f,0x3e1963f8fe3f8fe,0x3f8fe0780e3f8fe,0x278f85a1860780e,0x0780e3f83e3f950,0x278f85d89e3e18e,0x05303c33000f166,0xc331fc04250b301,0x95603950bac7c2f,0x956079564795655,0x9565592e5595655,0x71319d785b8302b,0xf03c0713c4f13c0,0xf1f0bb09c0f130c,0xf09c4c34c4f1fc4,0x2fc4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x9565595655950a0,0x9564b956559563f,0x5f618180660b655,0x13c1b13c4f13c4c,0x20c4f1f0c709c0f,0x13c27130d313c7c,0x538fe3f9495ec33,0x3f8fe538fe3f94e,0x55956278fe3f8fe,0x3f89e559564b956,0x698fe278f82f89e,0x198f86589e3f898,0x0f01c07052598fe,0x0f03c0703c0309c,0x0f09c2703c0f01c,0x1f03c2418c0f03c,0xd703c2703c0703c,0x0613808c8c0f030,0x4e4780e0781e078,0x36078186b81e078,0x060781e1381e121,0x1c271fc6b01c7ca,0x7c7f1fc7f3ac270,0xfc071fc2701c7f0,0xac9b1fc5b01c331,0x1c4f1f0fb1fc272,0x316c7f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x81e0781e0380140,0x80e0380e2d80e07,0x80e021c86d81e03,0x83e2d80e060ce03,0x80e021c60380e03,0x2aca8506038086f,0x2acab2acab2ac7f,0x3a06b2acab28cab,0x0781e0039b160d8,0x0786e0380e2d80e,0x038086f80e0380e,0x021de2d80e0613e,0x0f01c006460380e,0x07010eb03c0701c,0x0703c0701c0438c,0xa301c043bc070cc,0x560780e5580e405,0x0e0790e0381e479,0x1e4391e0380e078,0x0e0380e55956518,0x0e0381e19818378,0x0e021de021ce038,0xf0cb1fc7f1f21d8,0xfc7f1fc7f1ac7f1,0xfc070cc5b01c7f1,0xfc7f1fc7f2a0731,0x316c0713c7c3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x80e7580e038014a,0x80e0380e7581e03,0x81e1980e0783e03,0x80e0380e0383e03,0x80e038660381e0f,0x0320980e0380881,0x09c27030c303c03,0x0cc2701c0c36c0f,0x03c241dc0703c07,0x03c0c41c0c3dc0f,0x5b80e0380118c07,0x038087381e03808,0x138660381e0f80e,0x1980e060f60380e,0x0380e022160380e,0x1f07c7f01c54d26,0x1f01c7f44c7f03c,0x0701c5f03c7f03c,0x1301c0c3cc0f01c,0x6f01c0701c5f01d,0x0f130fb03c1f23c,0x0440c0702c0717c,0xae1384e345cb01c,0x1e3e18e3f8fe358,0xfe3984e0784e358,0x661381e1381e138,0x0e0781e078d62d8,0xfe261fe138d64c1,0x1c54b9607818838,0xec7f03c1f07c7f0,0x3c7f03c5f01c7c2,0xdc0f01c0701c5f0,0x1c5f010e301c0c3,0xfc0f17c8f1bc070,0xc070110b1fc4c3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x83e0b84e038297c,0x81e0f808598b607,0x80e0380e1b81e07,0x1be038186b81e07,0x1460380e0383e02,0x84e0620e0783e1e,0x40d002d60380885,0x0cc0f00c0c3cc07,0x7b8087419864c07,0x038660781e07818,0x4f2cc0f01c4c826,0x7c3ec0f0cc0f13c,0x4f03c7f1ac0713c,0x0707c0713c0707c,0x0e2634b01c3313c,0x662789e261a6078,0xfe3589e3e1fe278,0x662780e0f80e278,0x0c0701c00876038,0x1c0701cb703c074,0x3c1f01c07011030,0x1c1f01c270cc070,0xc0701c1f01c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x81e1981e01818d2,0x81e0620e078b613,0x80e1981e1215e03,0x001b981e0383e03,0x3bc0f010bf01c07,0x01c0442c0701c04,0x01c270cc0703c1f,0x138114ac0701c1f,0x1384e0781e0781e,0x0380e3f8fe0380e,0x0380e1383e0781e,0x0384e0f84e0784e,0x1381e138861380e,0xab00cab2a20384e,0x032ac172acab24c,0xab20cab1fcab2ac,0x032acab2ade700c,0x1f2a31043cab0ac,0x46c071fc1f00c7f,0x01c031fc7f1fc7c,0x00c7f15c7f1fc7f,0x1fc571f10f7ac07,0x1fc4f1fdff01c03,0x11f010dd171fc7f,0xc2b09c004511300,0x31fc7f1f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x94e3f8fe0f8f94a,0x8fe3f8fe3f8fe3f,0x926558fe5594e3f,0x89e3f89e5595655,0x89e3f89e3f89e3f,0x522818f88f8f88d,0x09c0f07c0f03c0c,0x01c0f09c0f0fc0f,0x01c0f01c4f01c0f,0x09c0703c0703c4f,0x03c0f01c0f07c0f,0x0381e038114ac0f,0x1380e0184e0180e,0x0580e0780e0180e,0x0380e0380e0180e,0x1380e0180e0580e,0x7b80e0380e03886,0x072ac1f00cab2a2,0x032ac172aca84ac,0xab01c032acab1fc,0xab2ac0700cab15c,0x2b01c032aca848c,0x03c0702281272ac,0x01c0309c0301c07,0x01c0f01c0301c27,0x01c0701c0301c0b,0x09c0700c0702c07,0x18c0701c0701c43,0x0180e0381e03811,0x0180e1380e0184e,0x0380e0380e0780e,0xfb84e0380603816,0x60380e0380e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x80e0584e038792c,0x89e0180e1381e01,0x8060380e0389e01,0x80f2b80e0380e13,0x80e0380e3b89e01,0x01c0301c044b603,0x01c2701c0701c27,0x2cc0301c0701c77,0x018060384e03cd1,0x03cae0381e0184e,0x0380e0380e13806,0x0380e0384e0f80e,0x0380e0380e0f80e,0x0301c2701d6c876,0x5701c0f00c2700c,0x0701c071dc0301c,0x2709c0f00c0712c,0x1104c0701c0701c,0x4e0781e0781e138,0x063f8fe0380e138,0x4e0380e1383e038,0x489781e0380e078,0x7c0313c4c9b6138,0x5c7f1f13b01c7f0,0x0c7f1fc7f00c7f0,0x1c031fc571fc070,0xfc4f01c004cde30,0xc7f2a1371]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x89e2789e0633954,0x80e2789e0381e21,0x80e0781e2781e03,0x90e0781e1381e03,0x81e0381e0f80e07,0x5560781e07bbe07,0x00c0702c2701c3c,0x01c4f00c4f00c07,0x6bc070113f01c03,0x0395e078a603808,0x48a88a180e0780e,0x84e0180e0780e04,0x80e078060384e01,0x80e0780e0780603,0x806038160380e03,0xeb60380e0380e03,0x10c0f13c3c57d6c,0x52c4f13c7701c4b,0x55c0c5116703c07,0x5ac0f01c1f01c04,0x01c070115b03c24,0x03c070214f18c07,0x0113f01df713c27,0x7cc070115301c07,0x0180e0381e03811,0x0180e1380e0184e,0x0180e0580e0780e,0x038160380e0380e,0x0784e0381e0f806,0x0380e0380e03886,0x60380e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x80e0381e038112c,0x80e1380e0184e01,0x80e0580e0780e01,0x84e0380e0380e01,0x80e0380e0388627,0x01c0f01c0891603,0x09c0700c2700c07,0x01c0b01c0700c07,0x00c0701c0701c03,0x01c0452c0701c07,0x0381e03810fac07,0x1380e0184e0180e,0x0180e0580e0180e,0x0380e0180e0380e,0x07021a580e02296,0x0309c0301c0703c,0x0701c0301c2701c,0x0453c0701c0301c,0xde0380e022ab01c,0x0e0780e0381e562,0x08ab80e0380e038,0x0c0f00c04696038,0x2c0700c0709c070,0x0c0701c0700c070,0xc070115f01c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x84e0f8060781936,0x84e0b81e062de03,0x84e038062984e01,0x89e0780e0184e0b,0x2ce1381e03800b1,0x03c270221d84e12,0x01c2709c0f03c0f,0x07c07001745ec07,0x13c0f09c0701c27,0x09c245cc0f01c07,0x0380e0780e043eb,0x0384e0380613806,0x038060381603806,0xbf80e038060380e,0x5709c4c8c603808,0x0700c0313c0301e,0x2701c0301c0713c,0x0c4fc0301c0701c,0x0701c0461c4f01c,0x4e13806023c301c,0x1e0380e0384e038,0x0e1381e0180e038,0x0e0384e0381e038,0x1c03011a580e023,0x1c0701c0f01c270,0x1c0f1dc0701c270,0x1c0461c0701c270,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x80e1380e018088c,0x80e0780e0230e03,0x14c0453e0380e13,0x01c2701e3c64c0f,0x69c0f7c1af03c03,0xc53010c98b01c50,0x14062c039119703,0x8a6038b0aac506d,0x81e138b0cd81e01,0x378a231601cae73,0x09c0f0935d84e28,0x00c0709c0700c03,0x95c0301c0f01c03,0x09c0703c1f00c07,0x01ddf01c0717c4f,0x00c0701c0701c07,0x01c4309c070314b,0x1255301c0701c07,0x1380e018061381e,0x0381e038060180e,0x0380e0180e05806,0xa5806038060385e,0x0380e2184e03818,0x180e0380e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x84e0784e13ad94a,0x8fe078fe138060b,0x81e0781e078063f,0x8060784e0781e01,0x886138989781e13,0x0929584e1381e13,0x09c0700c0309c0f,0x01c0f01c0300c07,0x01c0700c0795c03,0x52c0301c0301c2f,0x01c0710c2701c0c,0x1384eb65cb01c07,0xa584e0182e1381e,0x0781e00318df81e,0x0784f2b8060781e,0x0189e1781e1381e,0x2184e262e60784e,0x248c61384e0784e,0x2701c0309c2709c,0x0703c0700c0701c,0x0701c0301e5701c,0x0c52c0701c0461c,0x1e1250301c2701c,0x0e1380e01806138,0x060381e03806018,0xae0380e0180f2b8,0x18bf8060380603b,0x0e0380e2184e038,0x6c4f0fc4f263ad8,0x7c0720c4f0bc4f2,0x1c8703cab26c0f0,0x3c1f01c8301c0b0,0x2c0721c0f09c8f0,0x3c0795c0701c070,0x7c077fc4f09c0c5,0x1c0721c0701c077,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x8061384e138494a,0x80e0180e0384e03,0x80e1780e0380e07,0x81e0f8060380e03,0x80e0380eff84e03,0x0929580e0390e03,0x09c0700c0309c0f,0x01c0f01c0300c07,0x01c0301e5701c03,0x54c0301c0775c07,0x01c077fc2701c0c,0x1381e1246301c07,0x0180e1380e01806,0x2b8060381e03806,0x0385e0380e0180f,0x0380e0380603806,0x0700c007709b80e,0x1f22b8f03c0303c,0x01c7f1f1e709c7f,0x1fc7f00c1703c27,0x03c7f1fc0303c7f,0x1fc431fcab1fc03,0xc07012598f00c0f,0xc0f01c07031987b,0xc0700c0701c4f00,0xc0700c0705c0701,0xc070118f01c0c55,0xc0301c0710]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x2e8c7806003e05a,0x0120980e0181e02,0x01c0701c0701c0f,0x01c0700c0700c0f,0x0315b00c0705c07,0x01c0710c0703c07,0x3f8be55950a7c03,0x559565584e03956,0xc839e55956543ae,0x8fe3f8fe0647f28,0x82e078063f84e03,0x8063f81e3f8fe01,0x3ce558f8c9818ef,0x8063f8fe0789e3e,0x656330cb8005acd,0x2a98fe018fe063e,0xc0700c0303c0f09,0xc0f01c0300c0709,0xc0700c0702c0301,0xc0301c0301c2f01,0xc077fc2701c0f07,0xc0701c0301]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x8d62787e27931d6,0x83e039062785e13,0x80e4381e5593607,0x81e0f80e4180e05,0x8160390e0784e47,0x87e03cd60380e03,0x85e03bfe2784e07,0x80e0390e0380e03,0x00c2703c2709231,0x01c0300c0709c07,0x01c0301c0b00c03,0x01c0300c070bc07,0x9dc070119f00c07,0x0181e03cc0e3808,0x02366f980e2821e,0x80861d0356138a6,0x3462822601ce0e5,0x8e780861dd8a0b0,0x60234ef380e01cc,0x1cc8e980861db85,0xd85098356f380e0,0xd]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x3ae03956439515b,0x95655cbe0195654,0x806019564195603,0x956439560180603,0x956019565593e03,0x768d78061580e3f,0x0ed80e5590e5459,0xe55957378065595,0xe01806559065580,0x091956558060180,0xe559565593e5595,0x0d995601856038f,0xf9ce143be0224f7,0x185603818d78072,0x0889df8560384e0,0x6601cde73850f18,0x560384e1424e063,0x038fe2f8f997e18,0x3fade018fe3e3ce,0x3f8fe878fe3f8fe,0x3f84e018fe038fe,0x3e34e01bf603cc6,0x3fbfe039564389e,0x078fe138fe0189e,0x80e3f8be3e5bf7e,0x8feb78063f8f8f5,0x8fe3fa1e3f8fe3f,0x8fe3f8063f80e3f,0x8f8d5806fd80f31,0x8feff8fe5426e27,0xe18fe27]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x3de0384e0f84983,0x8a08b8a60181e06,0x84e0181e0381e73,0x81e0381e13cf627,0x81e123460189eeb,0x81e13bfe13898b3,0x60225b861384e13,0x8db807399fe143e,0xe1384e142f60637,0xc287dc044161384,0xc0c701bb00e733f,0x89940c2709c2860,0x80e0380e0189e03,0x89e0180e0380e01,0x82e0380e0381f3f,0x848b580e0780613,0x81e0780e07bfe07,0x2ac9303ca87be07,0x2acab01c2701cab,0x76cab00c0f01c03,0x74c0f01cab2aca8,0x11b1f30dc871c00,0xc571fc0f07c1f1f,0xc0f1fc7303c071f,0x1e303c0701c0b01,0xc0701c5f01c0471,0xc0f131eb03c8f01,0xc047bc0702c0717,0x301]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x8160780e5595118,0x950eb9560195601,0x8be559560395655,0x80e0180e559563f,0x876023e0ef80603,0x00c0b03c072aca8,0x2aca876cab00cab,0x2acab2a12b01cab,0x00c0701c0301c0b,0x2789918c047d1e3,0x0189e018160780e,0x278f8f38060639e,0x0589e3f89e3f80e,0x2780e2f80e0180e,0x0713c4c966023e6,0x0313c4f00c0b03c,0x7c7ac0313c0c74c,0x4f13c7c4ec0713c,0x0717c0700c0702c,0x088e48b011f713c,0x08e580e01806038,0x0e03808f7806038,0xee03818b780e038,0x0e0180e0580e3e3,0x3c0c8c60380e2f8,0x9c0700c2701c0f0,0x2c0703c0700c070,0x1c0701c0700c070,0x1c4309c070314b0,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x84e0381e078195e,0x80e0180e1380e01,0x80e078060380e07,0x80e0380e03be613,0xc0e1380e0783e01,0x80e023f60380e03,0x09c0703c0f03295,0x01c0301c2701c03,0x09c0703c0701c0f,0x07c0301c0701df3,0x01c0781c2701c0f,0x0057301c047ec07,0x3fc3e3f8fe078fe,0x3f8fe038fe038fe,0x018fe3f80e038fe,0x0f8063fbdf0f81e,0x0189e3fc7603956,0x0a0b5038fe278ff,0x841ff0020701c03,0x018fe3e5c31fc2b,0x3f8f90780e3f83e,0x018fe3fc3e3f8fe,0x038063f8fe3f80e,0x5586e018ff0fbde,0x3f8fe278ff0180e,0x010f10589e3fc76,0x0020b01c030ac1b,0xc7f84c7f0a203]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0x94e538fe539494a,0x8fe3f8fe3f8fe3f,0x956559563f8fe3f,0x89e3f89e5595655,0x89e3f89e3f89e3f,0x381198fe0d8f907,0x52e5767ceb39207,0x0022703c070ac03,0xcf9d6f79c064c33,0x1846609a9673cb6,0x231fe031fd1c736,0x5319d271fd9f1fd,0x1313c4f13c4f1fd,0x3313c271323b13c,0x0e03a8e27ba0bec,0xb603b4603bb6023,0x060181e0184e03a,0x1c2774155806138,0x8c0766c0775c075,0x0c0701c0756c076,0x300c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x8060381921818aa,0x806018060780601,0x806018010980601,0x75c047ec4f741e1,0x95c0400c0776c07,0x00c0f00c2709c07,0x00c0086c2700c03,0x03c0e139e0f0c03,0x039f60200e039ee,0x078060381e03a9e,0x0d8060780601806,0xf309ce078601801,0xef0100b01ceb01d,0x0301c0f01ccb01c,0x0300c0f00c0303c,0x4ee437300c0086c,0x080780ee780f038,0x0e0780f2980f258,0x360181e0181e018,0xcc27351cd806004,0x2c0404c0731c077,0x0c0703c0732c079,0x6c0300c0f00c0f0,0x300c008]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0x89e4d89e1f899ae,0x80e559364c49627,0x806018ae0180641,0x806019060384e47,0x806418064180641,0x801098062784e01,0x906018060180721,0x03c270321d80601,0x00c0300c2709253,0x0021700c0302c03,0x00c0300c0b00c03,0x00c0087c0300c0b,0xcfa6675be670193,0xe18b12b856a59de,0x0f7618b75c0f741,0x0f55c0f67c0f50c,0x0303c0088c0314c,0x0716c030125f01c,0x380db20c7ad86ec,0x1e0380941a972bb,0x1c077fc27701918,0x3c0795c0405c077,0x021b00c0703c079,0xc0303c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0xb3e75a90c99c06c,0x441344e603a9677,0xe2b6fe1865db42c,0x6b218a7888e278b,0xea5caece03eb233,0x339208455011180,0xb00d5f4fdaf380b,0x68ac2b00c070ac1,0x1a66d39d673c387,0x38260980e01a967,0xcdac2dce7870ed1,0x4c1301c0332ce34,0x22b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0xa263fa1e3fc7120,0xadeb7a2e3fb5e3f,0x89e27806278163f,0x89e264660389e01,0x44e2784e2647603,0x0bb1fd0f1fe3886,0xd6f5bd171fdaf1f,0xc4f13c0313c0b1f,0xc4c8dc0713c4f00,0xf081ba2b09c4c8f,0x6b1ade95ace819f,0xe103760844e0380,0xd635bd2b590bf3f,0xc38e6c108ac0700,0xb563f9d63f9ce3f,0x89e3f99e2d9de3f,0x4762789e0989e27,0x7b0c98562784e26,0x32ce74ddaf380c3,0xc288dc13]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0xa3e3e18e3fc00e6,0xaf62da4e3fb5e3f,0x89e0989e2789e3f,0x856138991f89e27,0x39c7c32c7f871e1,0x33c5b3bc7f6bc7f,0x13c1313c4f13c7f,0x09c4c8fc4f13c4f,0x97ace81c185ac2b,0xb58211997eb79fe,0x6f3fd2f590cf830,0x9f082fb0423758d,0x668d89ebb89e598,0x761389eb989ebd8,0x460984e1384e264,0x3d77130d313e106,0x3d7313d7b0cd1b1,0x9c4c8fc2709c271,0x304c270]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0x9ce3f9c63e418aa,0xabe1d9de3fb5e3f,0x8362789e2789e3f,0x35c4f75c0f511b9,0x62c0f6cc0f74c0c,0x01c0301c0f01c0f,0xaec0701c0709c07,0x3f8be278f9178f9,0x3988e0784e07816,0x2181e1381e1382e,0x064892784e07849,0x0784e0f86e0781e,0x1389e1382e4d846,0x0781e359192581e,0xe34c0db7c0c981e,0x5096c2b32cef6bc,0x86021b8d1ba8f0c,0x0e03b5e03ba603a,0x06018a6024ce03b,0x0131806018a6018,0x1d1069d0c826018,0x1d1701daf01d6f0,0x0c030126b01d6f0,0x0c030ac03002570,0x300c0097c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0xade021c0d5a18f0,0xade03a2e03b5e03,0x80601806024de03,0x80131856018012d,0x01ce86bce478601,0x01cef01da701e23,0x0ac030127301d4b,0x97c0300c2b00c03,0x72366723eb00c00,0x7780ed780f11808,0x018093b80e6980e,0x018061580615806,0xe42d60180131806,0xc35bd0759e0b40d,0x1075bc85ac2895c,0x512dac6b7a0eb3c,0x5c072d1b76e1918,0xfc0761c0760c078,0x0c0097c049ec075,0xc0300c2b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 6 (readPacked [0xc2e021d8ddb70d2,0xafe03b0e03b0603,0x4c601806024fe03,0x7e0dd8061580600,0x57e774edaf5b0f3,0xfc1bb0ac0095233,0xafcee9db5eb61ee,0xfc7d6158012c46e,0xaf1fd6f1f0fb1fd,0x4f1fd5f16cef1fd,0x2b13c0f13c4c8ec,0x2b13c4f03c4f13c,0xde3e1fe3fbf8d2c,0xbe2d9de3fb5e3fa,0x9e278991f89e3fa,0x920985627856278,0xbc075bc04401bf3,0x0c0757c074fc076,0x025f01c0300224a,0x0c0300c2b00c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c222 : R 222 6 (readPacked [0x9c61220e13bf8dc,0xabe13a7e13b5e2d,0x84e1381e1580e13,0x6e61581e0781e29,0x01d6f0110870ce4,0x01d5f01d3f01daf,0x98c0700c008a287,0xfe2ab0ac0300c00,0xb381ed789e8581e,0x1381eb581e9f81e,0xc43660380e0381e,0x5f3bdac08ce3571,0xe4162649bc049dd,0xbfb0ec004edbd00,0x40d60730b13e4ce,0x9e26b58d6f41d67]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c228 : R 228 6 (readPacked [0xa0eb2056b03a058,0x1d4594f937ac6b7,0xe372acdb2ad4b2a,0xc7f52d4b2acdf2a,0x0da9e2731fc7f1f,0xe5405e55d06543b,0xf19c66559be55c6,0x63f8fe3f8063f8f,0x4770d93e4ee0180,0x352d6752da40cd6,0x23c076a0c049cc0,0x1abeb3ceed606eb,0x920543806024ee0,0xbc7c0ec7f5bc7c7,0x3c7f57d5f3bc7f6,0x0c4f13c0302c4f1,0x0c4f13c4f1326b0,0x2830]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c234 : R 234 4 (readPacked [0x07e3fade3e3d102,0xabeaf9de3fb5e3e,0x89e018162789e3f,0x89e278993780627,0xc0c7b1f54380627,0xc0f6bc0c10d6738,0xc0306c0f57c0f9e,0xc070126703c0309,0x23300c04a1c0701,0xabf39ac823ac0f8,0x80e025013d806af,0x12d607d10580e01,0x9fc0357d5f9cd64,0x301c0301284]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6)) (appendSafe (chunkSafe Layer5.safe c12) (appendSafe (chunkSafe Layer5.safe c18) (chunkSafe Layer5.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c30) (chunkSafe Layer5.safe c36)) (appendSafe (chunkSafe Layer5.safe c42) (appendSafe (chunkSafe Layer5.safe c48) (chunkSafe Layer5.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c60) (chunkSafe Layer5.safe c66)) (appendSafe (chunkSafe Layer5.safe c72) (appendSafe (chunkSafe Layer5.safe c78) (chunkSafe Layer5.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c90) (chunkSafe Layer5.safe c96)) (appendSafe (chunkSafe Layer5.safe c102) (appendSafe (chunkSafe Layer5.safe c108) (chunkSafe Layer5.safe c114)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c120) (chunkSafe Layer5.safe c126)) (appendSafe (chunkSafe Layer5.safe c132) (appendSafe (chunkSafe Layer5.safe c138) (chunkSafe Layer5.safe c144)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c150) (chunkSafe Layer5.safe c156)) (appendSafe (chunkSafe Layer5.safe c162) (appendSafe (chunkSafe Layer5.safe c168) (chunkSafe Layer5.safe c174))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c180) (chunkSafe Layer5.safe c186)) (appendSafe (chunkSafe Layer5.safe c192) (appendSafe (chunkSafe Layer5.safe c198) (chunkSafe Layer5.safe c204)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c210) (chunkSafe Layer5.safe c216)) (appendSafe (chunkSafe Layer5.safe c222) (appendSafe (chunkSafe Layer5.safe c228) (chunkSafe Layer5.safe c234)))))))
end Layer4
end Step130467Sens.B10
namespace Step130467Sens.B10
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x816258762595276,0x80e458962580e05,0x80e0799e5581e0f,0x93e039164980e05,0x80e059260381e13,0x81e1d80e2380e03,0x80e0380e0389613,0x94e038a60380e49,0x81e139560783e6d,0x80e4980e0580e49,0x2a4b180e0200603,0x01c0b02c4b0ec4b,0x03c1f01c8b12c4b,0x01c0b01c0f33cab,0x01c0f07c0702c93,0x01c0702c9301c0f,0x09c0f35c0736c07,0x01c0701c0701c4b,0x09c0f07c0714c07,0x01c0701c0b01c0f,0x1cc0701c0724c07,0x0380613806fb802,0x0784f2384e03806,0x0180e0380e0381e,0x0b80e0380e07d66,0x0180e0580e03808,0x0384e1380e07b76,0x0383e0380e1f80e,0x0384e0381ef980e,0x0380e0201e0380e,0xab22df701c894a6,0x4b03c9301c8b12c,0xab03c9301c8b12c,0xab91c0701c0f33c,0x0724c0f27c2727c,0x0724c0724c0724c,0x0f6ec17b0c0714c,0x0701c0701c4b09c,0x0724c0404c9007c,0x272ac0f24cdb7cc,0x0403c0701c9312c,0x2efb80e0aa7b01c,0x1edd80e0584e1d8,0x1e0f80e0584e258,0x8e0380e0781e1b8,0x6e078760783e1dc,0x3e0383e0386e03c,0x3e1dd8603816038,0x0e3b80e1381e078,0x0e0f8381180e038,0x1e0f876f980e0f8,0x0e0201e1381e1d8,0x6c010e60380e0f8,0x1c0301c0309c033,0x1c0f01c0703c270,0x3cd700c0701c070,0x2c0701c0701c070,0x9c0703cd700c070,0x1c0707c0701c270,0x9c0703c0701c1f0,0x1c0701c0701c070,0x301c0701c3f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x81e0384e0b80a8a,0x86e0780e0584e25,0x83e1d80e0381e07,0x83e078760383e07,0x83e0383e0386e03,0x81e0f8761180e03,0x80e038ee0384e07,0x83e0383e0f94e03,0x81e1d81e0f87603,0x80e0f80e0387e13,0x80e0f80e0f83e03,0x03c0709c17015a1,0x0dc0f01c0b09c4b,0x01c1f01c0703c0f,0x03c3b03c1f0eec3,0x01c770101709c77,0x07c3b01c1f01c1f,0x0fc271dc0f0ec0f,0x07c0707c0401c07,0x03c3b03c1f0ec07,0x01c1f01c0404c0f,0x07c0707c1c08c07,0x07c0707c1f8dc07,0x0f8ee3786986c07,0x1d83e2f8ee5f93e,0x2186e498764f8f6,0x040363b8761dd86,0x41876399760f838,0x3986e2c03e1d876,0x1583e0e0460f83e,0x0b02ccf0eccf1f5,0x0722c9333ccf01c,0x0703ccf2a03410c,0x1f01c8b01c0b24c,0x0701c0f33cbf03c,0x3b01c4701c0724c,0x0701c073302703c,0x5301c0724c0724c,0x2b03c1f36ca701c,0x9301c0724c0f210,0xbb01c040bc0701c,0x0e0181e139fe6c6,0xfe7e08e7f9fe7f8,0xfe6d81e038067f9,0xfe7f9fe6781e079,0x1e7f8760780e299,0xfe039267f80e7f8,0x601381e0780e039,0x3c2721c44dc6020,0x3c8721c8701c030,0x3c0700c8721c841,0x3c8721c0f03c870,0x1ccc0ac8703c0f0,0x3ccf0ec0f01c532,0x4c0701c8701c870,0x30103321c072]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x80e0180607849e0,0x806038481c0ae01,0x80e0180e2380e01,0x80e038060380e03,0x8a60380e0380817,0x0660381e1d80603,0x80e0380e4980e66,0x80e4980e0380e49,0x3ec7333ca931603,0x3eccf24c8b33c3b,0x0eccf3eccf2accf,0x33ccf3ecfb33ccf,0x33cab33c9f33c3b,0x3fcff33ccf33ccf,0x3fcff33cab3f047,0x21ccf21cff51cff,0x33cab2104f33c3b,0x0dc8733c8733c87,0x378d968ccc0eccc,0xa19f67d8e67d956,0x5593e558e64f9f6,0x6f9b66f9b65593e,0x398ce4f8c81e096,0x339502995633956,0x24e664e0ae4e086,0x0f07c0301c0b01c,0x03012bb09c0f01c,0x0f0906700c0301c,0x0701c0700c0701c,0x0709c0700c07aec,0x0701c0707c0701c,0x070105b00c0300c,0xee5c66b01c0737c,0xee778766a5a61d8,0x6e5c0e60f8be398,0x3e4b86e6b8766d9,0x6e6b8761d94e1d8,0x760fd6e0f83e538,0x3e0e0b02f8ee1d8,0x1c24be60f83e538,0x907700c0301c030,0x1c0700c0700c270,0x3c1f00c07adc070,0x1c0701c2709c070,0x105f00c0300c070,0x1c0302c0701c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x8960780e07849fe,0x8703f80e0582e13,0x80e0380e0781e1b,0x80e0381e0381e0f,0x81e0783e0380e03,0x80e0380e6f80e13,0x80e1381e0380e0f,0x80e038160380e05,0xce2e580e0f83e53,0x1bc3b1cc5b0eca8,0x0ec1f0ec7307060,0x190770ec1f0dc1f,0x2cc6707c1c1a078,0x1cc1f0dc9716c3b,0x07c1c1fc1f1cca4,0x4599e1d99ef49db,0x2d99e6781e4980e,0x6795042116038a6,0x038160380e4981e,0x0380e0780e0783e,0x0783e0388e0380e,0x0387e0380e678c6,0x0f80e2980e0380e,0x038160381e4381e,0x6a1060380e038b6,0xe93b60380e03926,0x93012d709c3b09d,0x0702c1709c9b03c,0x0f03c0f0d09827c,0x0f07c0702c0701d,0x0701c0701c0f01c,0x2703c0f07c0702c,0x0701c170109301c,0x0f07c0702c0701c,0x0705c0701c0f03c,0x0707c1c25c0701c,0x061d8026cc0701c,0x1e4f80603816138,0xce038061381e038,0x0e0393e0181e121,0x060380e0380e1b8,0x060380e0381e038,0x0e1380e07bae018,0x0e0380603a66038,0x3e1380e060b6018,0x0f1780e0380e038,0xc60380855806018,0x1c0309c030ec00d,0x0c0f090eb01c030,0x1c0301c0701c070,0x3cdf00c0300c070,0x0c0301cdf01c070,0x309300c07010ab0,0x0c0744c0709c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x99e2599e5599a30,0x896038166784e67,0x99e661de6799edd,0x99e018d66799e01,0x99e2599e0399e0f,0x936138066780e67,0x99e67806038c667,0x99e678967f9de13,0x99f1780e4399859,0x07c0d1d64d80601,0x42c0f6ec0703c0f,0x01c274bc0301c0c,0x03c0700c0f01c0f,0x03c0f00c2703c27,0x03c276ec0701c0b,0x07c0303c1701c63,0x0ec0701c0f03c07,0x03c1718c0f03c27,0x03c0c2dc0f00c03,0x13806f580226c07,0x018485e21e03806,0x03896038060380e,0x0180e0380e01806,0xdd806038160380e,0x0387e138c60381e,0x0380e0380e0f806,0x0215e038182f806,0x5d80e0180603c5e,0x272757980e03808,0x0f24c270ec9f1cc,0x1709c9f33ccf6ec,0x2309c2f03c93271,0x3b03c9309cab33e,0x2733c2703c9309c,0x0f07c0f05c0f27c,0xaf09c9f03c276ec,0x9f03c9f03c17090,0xdf2ec0f07c0f03c,0x2f09c842cc270ec,0xb703c1703c1727e,0xd603912a8c0f030,0x26039166795645b,0x50602366799e079,0x260392607916679,0x7e0792603916039,0x0e4980e0381e679,0x1edd80e2980e458,0x0e1f80e0399e318,0xa60380e4980e498,0x66079266c106038,0x0e2d9271799e421,0x96038085d80e498,0x9c3b05deb01c155,0x9c9b03dbb01c0b0,0x3c2f03c34311230,0x1c0b01c3701e2b0,0x1c0f03c5b03c1f0,0x2c0705c0707c070,0x1c2703c0f07c070,0x1c1f01c17010ab0,0x5c0702c0701c1f0,0x9c0c2dc0f07c382,0x5c1f8bc07010bb0,0xc0707c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x81e318089381896,0x806138005781e01,0x213ad80e3180e01,0x21c8721c2721c67,0x21c8700c872112f,0x18c0f00c0309c0f,0x00c2703c8700c87,0x01c0b21ccc2cc03,0x21c3f21ccc23c0f,0x07c0721c0707c03,0x0678301c6321c07,0x07b760381e0783e,0x13a1e0180e0626e,0x0780e018060780e,0x0780e078061381e,0x0581e0616e01806,0x3181e121460380e,0x0383e0181e0b80e,0x9981e0383e0381e,0x0700c2700c47003,0x0701c0309c604ec,0x0700c0300c0700c,0x0301c0301c0301c,0x0702c07010bb00c,0x2718c07030a700c,0x0701c1f00c070fc,0x72c6c0701c1f01c,0x26138764f8e6138,0x4e4f9987799e079,0xb6678d6138761b8,0x1e4984e1d81e67a,0x1e4f84e6784e1d8,0x188584e0781e0b8,0x1e0b8485f84e4f8,0x1e0781e4f81ead8,0x388b84e1d9be5d8,0x086184e1d81e2d9,0x2e0782e4fc5e139,0x93e981e0618e078,0xfcff3fc273fcdb0,0xfcff51c0309c073,0xfc0300c2703c273,0xfd4700ccf3fcff3,0xfcff39cff03cff3,0x0cff34cff09c9f3,0x9c0f03cff03c9f0,0x80bf00c03091270,0xc0f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x90e1390e3384a1c,0xb0e0184e0390e43,0x8061381e1390e43,0x84e318064386601,0x8060190e1384e25,0x9984381e4399861,0x84e4f8964225e43,0x81e4f8064387e43,0x8c64381e4f81e43,0x03c0f07c0d22607,0x00c0f01c0f15c07,0x00c0303c0703d47,0x03e5300c2703c07,0x01c0f09c3b03c0f,0x03c0c31c0300c0f,0x03c2426c0f03c0f,0x03c2727c0703137,0x27c0303c1733c63,0x03c0f27c0f03c0f,0x4f99e7d86e36963,0x7d99e7d99e7d99e,0x679f67c1c6679f6,0x1d99e0f99e7d99e,0x4399e6799e6799e,0x6d9fe6d9fe0f9fe,0x439fe7e1a67f9f8,0x4383e660c64399e,0x6b99e421be67876,0x679986590e67908,0x0f35c371b475998,0xd312c4b37c2727c,0x2736c0f24c270ec,0x1f09cdb03cff3fc,0x0f12c0f09c3b03c,0xdb37c2737c0f03c,0x0f03c0f03cdb09c,0x3b03c1f0906703c,0x0f03c0f12c2709c,0xdb03c0c3ac0c39c,0x966786e6799e7c9,0x9e55926679567d9,0xf6679f67da8e679,0x9e679267d8e6679,0x9e0f99e6799e559,0xfe4399e6799e1b9,0xfe1b9fe739fe7f9,0x0e6790e7f9ee7f9,0x089799e4399e559,0xde4399e4399e1b9,0x1cd1226678ae661,0x7c0f27c0707cff0,0x3cd736c0f36cff2,0x3cd701cff3fcf70,0x1c3701c1f03c070,0xdc0f36c0701c070,0x1cd73510303cfc3,0x5c0c1ac0701c070,0xfc070dc0707c0f1,0xec043cc0701c043,0x301c043]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x9f67d99e679f21c,0x996679f67c1c667,0x99e7d99e679f67d,0x99e0f99e6799e67,0x9fe7f9fe4399e0f,0x83e7f9ce7f9ee7f,0x9983790e6790e7f,0x9089999e4399e43,0x8ae6620e4399e0f,0x1bcab0dc6cc3667,0x1cc1c3210727c73,0x0dc931ec3b27c3b,0x3c1103910f0ec1f,0x2e07307c1f07c70,0x47c3b1911b0ec73,0x80c1f071230dc58,0x0783e0f9fe039a2,0x0783e039fea39fe,0x0780e0380e0780e,0x6ba8e0381e6d9fe,0x0383e0380e039ae,0x7f9ce0783e6dafe,0x498e6039ae079b6,0x0383e0383e039ae,0x0381e1981e0f80e,0x0380e022160380e,0xd90e60383e0226e,0xff3fcdb34c2709c,0x0f09cdb03cfc36c,0xdf09c0f09c0f09c,0x0f3f0f73fc2736c,0xe709cdf03c1f03c,0x1f03c1f3fc933fc,0x2703c241dc0f03c,0x0f0310f03c244ac,0x9b03c1f0313b03c,0x1e0f83e7f80e688,0x1e6b80e7e1a67f8,0x1e0380e0381e038,0xae6a206079b67f8,0xae6dafe0380e039,0x3e7f9567f9ce079,0x183d80e0383e038,0x260380e0381e198,0x3e0227e0380e022,0x7c8701c51546038,0x1c875ac8703c1f0,0x1c0b03c0703c1f0,0x1c0c49c0f01c070,0x7c0701c0701d6b0,0x2c3701c0f12c0f0,0x1c5b2411701c070,0x7c7301c1f01c070,0x3c9f1212f03c1f2,0x1c0b24c5f01c5b0,0x1c5b07c7301c1f0,0x301c1f011370]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x8ce2984e138ca4e,0x8ce079086f90e43,0x81e1381e1381e13,0x81e2b8661381e13,0x8ce1d84e3381e07,0x9388d81e1389613,0x81e0f81e0781e33,0x8909984e3395045,0x83e3981e0f90e49,0x81e0f8189d81e33,0x07c1f21c071449d,0x16c07210d721c0f,0x01c0716c0f01c0f,0x3fc070312b03c07,0x03c5b01c0701c04,0x01c0716c3703c4b,0x01c0701c5b2411f,0x1213303c5b27c73,0x07c7301c1f21cab,0x01c1f0113f01c5b,0x0f82e1380e0a9db,0x0783e0219e2b81e,0x0780e0380e0780e,0x021f6038187581e,0x1c0fe0380e0383e,0x0380e0781e0783e,0x0f80e0f8389180e,0x1c13e0383e0383e,0x13956062760783e,0x0383e039260227e,0x5d4560383e0f8e6,0xdb12c3b12c9f37c,0x4b37c4b37c2736c,0xcf3eccf07ccf24c,0x2702ccf33cfb33c,0x4b09c4b09c4b07c,0x2707cdf29ccf09c,0xdb12cdf09c4b24c,0x2709ccf09c4b09c,0x4b09c4b07c2707c,0x2733c2712c270fc,0xf26cc2709c2450c,0xf63999e4599e7d9,0x9e7d9f0a999e1b9,0x2e679f6679f6679,0x9e6799e6786e678,0xf66199e6799e7d9,0xff3f99e6b9fe699,0xf8a39fe679fe7f9,0x9e1b90e2999e439,0x9e7d90e6790f4b9,0x9e662964399e439,0x7c0f031a0dc6662,0x3c2703c1f03c0f0,0x1c0f03c2703c3b0,0x1c0f01c4b01c0f0,0x1c0f01c0f12c0f0,0x3c0f01c0f07c0f0,0x3c0f01c0f07c0f0,0x303c0c55c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x8960789606449e0,0x80e2580e07d1e13,0x81e2581e0381e03,0x84e0780e0780e07,0x81e0381e0f81e07,0x818ef81e0381e2d,0x81e122ae0381e03,0x81e0781e07d4625,0x12cdb35c9545607,0x37c0734cd703c93,0x03c1f01cd312c4b,0x01c0735c0f3fcdf,0x03c0703c1f01c0b,0x35c5f01c0701c07,0x12c2703cd701c0b,0x35c0701cd701cd7,0x07c0702c0701c07,0x01c070fc0f09c0f,0x01c0456c0701c07,0x439de6c4529ec07,0x5190e3b90e7784e,0x2d90e7781e4993f,0x079ae1381e6b90e,0x6d84e7f9de13876,0x1381e6b81e0f81e,0x259be13876079ae,0x0781e0f81e6d84e,0x13818ed9b0fb81e,0x43896122ae062e6,0x0781e07ac607d26,0x070e30d81e079b6,0x0f00c0702c0709c,0x0700c4b00c0709c,0x0700c0701c0712c,0x0700c07aec0701c,0x0701c070116f12c,0x070116b00c0701c,0xee5d94efc6bb01c,0xee77926dd98e1d8,0x766d96e1d83e4b8,0x4e1d83e4b86e6b8,0x3e1b9ae638761d9,0x760fd6653d8e0f8,0x3e0e2d0bb8ee1d8,0x1ed4c360f83e538,0x1c0300c0701c270,0x0c07aec0700c270,0x1c0701c0709c070,0x1c0701c0709c1f0,0x1c0701c0701c1f0,0x1c0701c045cc030,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x80e0384e03bd986,0x80e0184e0380601,0x808b780e0180f59,0x81e0f8060388e03,0x80e0380e1384e03,0x80e022ee0180e03,0x8b38580e0181603,0x0fc4b12c0f12c0c,0x03c0712c4b01c0f,0x01c0f03c4b03c07,0x24c0f03c0f01c0f,0x01c0f07c0f01c0f,0x01c0f03e4f03c0f,0x60c0f03c0f01c0f,0x1c35ef6a5303c0c,0x0388e1f81e49896,0x0f80edd89625cfe,0x0235606310d981e,0x0381e0f80e0580e,0x2f80e0380e0381e,0x1381e6b80e0434e,0x03808c380f3d896,0x0f80e0580e0380e,0x0380e1f81e1381e,0xca318c980e0380e,0x070233580e03808,0x0309c0301c0703c,0x0b01c0301c2701c,0x0701c0701c0301c,0x0466c0701c0700c,0x3f12c2701c0701c,0x0701c0701c0701c,0x4e247d301c0467c,0x96258960180f598,0x0e0389603806018,0x0e1380e0180e038,0x1e3b8060380e038,0x0e03808e3896038,0x9603818b5806038,0x08e180e0380e498,0x0e0237e0380e038,0x0c07aec27122e58,0x1c4b01c0300c4b0,0x1c0301c0700c070,0x1c0701c0701c030,0x318700c07011bf0,0x1c07011cb12c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x80e1384e0180972,0x80e0380e0380e13,0x80e0380e1381e01,0x80e03808e180e03,0x806038061380e07,0x808e580e0185e01,0x35c4b123e980603,0x35c0712c4b01cd3,0x01c0703cff37c0f,0x01c0f01c0f35c07,0x03cd716c0701c07,0x01c0735c4b09cdf,0x09c0c5bc0701c07,0x01c0701c0701c0f,0x69c07011cb011c7,0x7f9e6079fe6b9fa,0x079fe6d9fe019fe,0x598067f9f90d9fe,0x5581e079267f9ff,0x7f80e498967f99e,0x0380e678067f9a6,0x7f80e038060181e,0x7f9f92181e7f9b6,0x679fe019fe7fd0e,0x0380e018991d81e,0x99e67bd2c3e839e,0x99e67d1e0799e49,0x99e4f99e6780645,0x99e6643e2589607,0x890a199e67b7601,0x99eab99e138d667,0x99e2599e0799e67,0x81f5980e6789601,0x39e138074799925,0x4a6079fe6d90e66,0x90e67d462590e66,0x84e663c62599e01,0x62780e2a3c3ae03,0x60784e2a4460780,0x6423a8e98075da8,0xe6799e279992e31,0xc0f0948999e6784,0xc0709c0700c0309,0xc0301c0f01c0300,0xc0f07c0301c0b01,0xc0301c0b03c0701,0xec701c0700c0702,0xc070bc0701c0301,0xc0701cd701c0700,0xc2701c0c63c0301,0xc0701c0701c070f,0xc0701]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x8061384e1384a1c,0x80e0180e0384e03,0x80e0783e0380e07,0x80e0380e03d1e13,0x85e038965580e03,0x80e039260380e03,0x80e062e60180e03,0x80e0380e03d4613,0x80e4980e03808fd,0x03c2709de52c603,0x03dbb09c0305c27,0x03c0f03c008124b,0x03c0f09eb300c0f,0x00c4b0bc0f09c4b,0x12c3b03c0714c27,0x01c2f03c270fc0f,0x03c0709c0709c03,0x09c3f09c0f12c3b,0x091eb09c2700c0f,0x1384e1273301c27,0x0380e1380e0184e,0x5980e0381e03806,0x03808e380e0180f,0x2584e0381e1d80e,0xbb8060380e0380e,0x0380f5184e03818,0x03808f780e0380e,0x0309c0f0946180e,0x0300c0709c0700c,0x07adc0301c0f01c,0x0301d5701c0700c,0x0301c6701c0701c,0x3f12c2701c0c56c,0x0701c072ac0701c,0x2701c0f07c0301c,0x0701c0301c070fc,0x4a9ec0701c047cc,0x4e038060184e078,0x0e0780e01806038,0x760180f5f80e018,0x0f478961380e078,0x0e038060385e038,0xc60180edd80e038,0x0e1f8961380e062,0x0e0380e03aae038,0x461380e0783e018,0x08ff80e0180e03d,0x0e03808f380e038,0x0c0309c0f094758,0x1c0300c0709c070,0x0c07afc0301c0f0,0x1c0301c2f01c070,0x1c0f07c0301c470,0x2c0701c3f03c270,0x1c0701c0700c070,0x1c0c65c0301c530,0x4c0701c3f12c270,0x301c0701c072]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x8762595655bf2bc,0x956178de2595625,0x4a66793e67b7625,0x99e459990589666,0x84e4f8961d84e4f,0x99e2585e1393e25,0x84e2587613d6625,0x8961784f4f89655,0x8ce1384e5599e13,0xd46258767797613,0x3c62585e138ce55,0x2c613848f589612,0x12cab12cab12ca9,0x03c9301c8b12cab,0x24c0724c0f33cab,0x27c0f24c0722c07,0x01c9301c9303c27,0x03dbb01eb301c07,0x011c301ea312c27,0x29c0701c9301c07,0x12c272ac0f24cdb,0x01c047bc0701c93,0x478961d896f2a2b,0x0f80e4589617897,0x039260799e5581e,0x0783e0391603816,0x0580e4981e1397e,0xdd80f5980e0380e,0xab80f478961381e,0x0380e4980e0380e,0x0783e6d94e038a6,0x2d9275181e123c6,0x03808f980e0580e,0x9f12c3b12de5596,0x1f01dbb12c2f12e,0x0483c0c7525b03c,0x0f07c076ec0702c,0x0b0121703c2499c,0xb07eec701c0701c,0x9f12c2703c3b01e,0x0701c2c6fe7301e,0x0711c07011ff01c,0x247ac0c6618064c,0x5701c3c7bea312c,0x5294c07011f301d,0x5e2595625876259,0x560783e03916258,0x0e0580e4981e679,0x4e4f81e0f80e458,0x260381603926078,0x18b380f5f80e039,0x0f2d80f47896138,0xb65380e2980e038,0x460784e5581e0f9,0x2603816038b649d,0xb603808ff80e039,0x2cab12c3b12ca93,0x3c1f01c8b12c2f1,0x2c0724c0f33cab0,0x7c0f07c0722c070,0x1c0b01c9303c272,0x3c3b01cdb01c070,0x1c2f01cdb12c270,0x1c5301c0701c070,0x1c5b03c2703c1f0,0x4c0701c0701c0b0,0xc0701c072]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x95625876259526c,0x83e039162585e25,0x80e4981e6795607,0x81e0f80e4580e05,0x80e0580e4981e13,0x81e1d80f5980e03,0x80e1780f4589613,0x80e2980e0380e03,0x80e2d81e1381e0f,0x9260380e0380e05,0x12ca94060380e03,0x12c2f12cab12c3b,0x33cab03c1f01c8b,0x22c0702c0724c0f,0x03c2727c0f07c07,0x01c0701c0b01c93,0x12c2703c3b01eb3,0x01c0701c2f01e8f,0x03c1f01c5301c07,0x01c0b01c5b03c27,0x80c0724c0701c07,0x1d89654a0301c04,0x458961789655896,0x0799e5581e0f80e,0x039160381603926,0x039260784e0783e,0x039b60380e03816,0x039b62584e07876,0x039260380e0385e,0x1381e0f80e2980e,0x4980e0580e2d81e,0x0380e4980e0380e,0x0309c0f093c180e,0x0300c0709c0700c,0x0301ebb00c0701c,0x0700c070bc0701c,0xe701c0301c0700c,0x0714c0701c07011,0x4b09c070319f00c,0x0701c9301c070fc,0x4e0784a58c0701c,0x060384e03806018,0x0f5d8060180e018,0x961380e0783e018,0x0e03c9e0380f3f8,0x0e6980e0380e038,0x961380e06346018,0x0e0385e0380e1f8,0x0e0180e0380e038,0x0e03808ed806038,0x3c251860380e038,0x1c2701c0300c270,0x2c0300c0700c030,0x1c2f01c0700c070,0xfc0703c1f00c030,0x11df01c0701c070,0x8c0301c5301c070,0x1c3f03c2701c0c6,0x1c0701c0702c070,0x1c0701c0724c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x84e0784e13bd9f4,0x90e0790e138060b,0x8060781e0380643,0x8060784e0781e01,0x84e0181e1381e07,0x81e038a613848f1,0x81e1387e13890bd,0x80e4980e1380e49,0x09decff60384e13,0x09c0305c2703c27,0x01c008425f03dbb,0x03c27aec0300c0f,0x00c4b0bc0f09c0f,0x091eb00c0f03c0f,0x121b703c0714c27,0x01c9303c270fc27,0x01c9301c0709c27,0x1384e1384986c27,0x0180e0384e03806,0x0180f5d80e0380e,0x0180e023960380e,0x03808f780e0380e,0x038961380e06346,0x9980e039260380e,0x0700c0309c0f093,0x0301c0300c0709c,0x0701c0301ebb00c,0x0701c0300c0793c,0x0714c07011f300c,0x4b09c07031bb00c,0x0701c9301c070fc,0x49d6c0701c9301c,0x4e038060184e078,0x060180e01806038,0xa60380e0180f5d8,0x0e0380603806039,0x0e0380e02406018,0x260380e0180e298,0x0e4980e0380e039,0xa50180e03926038,0xbc4b2ac4b0ec4b2,0xac0f07c0722c4b0,0x1c0b01c9303ccf2,0x3c0703c1f01c0b0,0x1c0701c0b01c0b0,0x2c27031a701ebb0,0x1c0701e4f01e7f1,0x3c1f01c5301c070,0x1c0b01c5b03c270,0x4cd47dc0701c070,0xc0701c072]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x8061384e13849ae,0x80e0180e0384e03,0x80e0385e0380e03,0x80e0380e0180e03,0x80e0380e023f603,0xcfe1380e0783e01,0x9260380e0380e03,0x24ccf334d980e03,0x2721c9bc0f0dc07,0x1ac0f0dc1f03ccf,0x2fc0f01ccf0bccf,0x24c0701c9303ccf,0x81c0f01c0702c07,0x01c3f01c9301ccc,0x01c0701c9301c17,0x24c0f2120b03cdb,0x01c5b24ea301c07,0x9ac070120f01c0b,0x7f9f93984e7f9f9,0x7f8060b81e1380e,0x7f9fe679fe01806,0x7f80e019fe0b81e,0x7f9b67f80e499fe,0x0380e0180e0b81e,0x498090840e0181e,0x872127b09c87213,0x8700c1703c2701c,0x0f21c8700c0321c,0x0b00c0f21c0f00c,0x0721ccf01c87332,0x0301c1703c870fc,0x0484c8701c9301c,0x191050603809ccc,0x06018060780e038,0x060382e0380e038,0x09078060380e038,0x18d580e0380e038,0x0e4980e66426038,0x0e0b80e0387e038,0x160380e4980e018,0x7c0f16c0709c253,0x3c5b01c9303ccf2,0x7c0701c0f03c930,0x9c2f03c9f03c5b0,0x3c0701c0b01c930,0x1c9301c0709c0f0,0x1c0705c070fc070,0x3c9f03c5b36cc70,0x4ea301c0724c0f0,0x121701c0b01c5b2,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x81e2d80e1384a62,0x8b6039260799e4f,0x83e0380e0780e07,0x84e1781e4f81e2d,0x80e0580e0580e49,0x81e0380e498162f,0x80e0380e0384e07,0x8b60380e0b80e6d,0x80e0380e0781e07,0x80e0580e2d80e49,0x3eccf274c580e03,0x24ccf3eccf3eccf,0x27c2f33cfb33cab,0x33cfb22c6f33ccf,0x33c9f33c9333ccf,0x3fccf05ccf33ccf,0x3fccf27cfc9ccff,0x33c873fcff3f21b,0x33c9f2127b33c87,0x21ccf05c8733c87,0x6ea53332233321f,0x1784e6d8961d896,0x6f81e0f80e69896,0x03816039ae079fe,0x0780e0783e03816,0x0380e0381603816,0x079ae039a66b92e,0x6b966039ae2584e,0x0380e0380e0385e,0x0784e0783e03916,0x0380e0381603d2e,0x0180e038091380e,0x2719c4b0ec4b2a5,0x0f07c0722c4b0bc,0x0b01c9303ccf2ac,0x0703c1f01c0b01c,0x0701c0b01c0b03c,0x2703c3b01ed701c,0x0701c2f01e7f12c,0x1f01c5301c0701c,0x0b01c5b03c2703c,0xd48ac0701c0701c,0xfa4cc0701c0724c,0xfe7e4d6039fe6b9,0x966b9fe7fda6019,0xfe699fe1393e038,0xf8a39fe2599e019,0x067f9fe7f9e67f9,0x96139fe01806038,0xff4380e7f9ae7f8,0xfe7e48e7f8067f9,0x4e7f8062780e679,0xa9634691847e258,0x6f12c372ac7312c,0xeb12c2f09c9f272,0x5733e8f3314b33d,0x9f12c3709c9f33d,0x4b2ac2712c2f09c,0xeb09ed312ccf2fc,0x2712d5709e8f12d,0x2709ca88c24f12c,0x4b0dcef2dc2719c,0x4b0bc2719caba8c,0x8495c4b2ac272ac,0xc270925b12c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x4e6039fe6b9fa62,0x9fe7f9c6019fe7e,0x8067f9fea19fe7f,0x9ff6784e0180603,0x8067f9a67f80e7f,0x9fe138ce7f9f921,0x9fe7f9c6039fe6b,0x84e259fe0189669,0x84e139fe679567f,0x496138061580e67,0x3fcd73f4398492e,0x38c033fcfc9dc07,0x3fd433fcff3fcff,0x3fc0300c0700cff,0x34cff01cff3fedf,0x19cff3f24700cff,0x38cff3f15f3fc27,0x09cff12cab3fcff,0x3fc030ac0733c27,0x2d90a76c249824f,0x0190e424f60390e,0xb390e4390e43bde,0x01806038064390e,0x01cfe03da60784e,0x138062580e24476,0x3390e664a607896,0x3f80e679262584e,0x43806259162590f,0x6793e4384e25956,0x2f90e139561381e,0x0721c5b2144d849,0x877bc0321c849fc,0x8721d6721c8721c,0x8721c0300c0700c,0x488fc039fc07b4c,0x8712c8700c4b01c,0x4b09c6721ccc95c,0x4b21e7f21ccc5fc,0x272ac2721c4b2ac,0x3e129630926321c,0x06078194180e138,0x0e01a862629e278,0x1e13dc613806018,0x6e018972781e038,0x4e0181e0381e124,0x4e1384e124b6138,0x4e243660784e338,0x4e259560784f3f8,0x993184e25956138,0xf51584e13956139,0x4c872fc8716c872,0x4c2707c0f24c871,0x4c2712c2705c0f2,0x5c0f24c2707c0f2,0x3edb09ccf2fc270,0x9c1703e8f09c1f0,0x3c0f03c9f21c0f0,0x7cdf29c0f16c0f0,0x5c0f16c9fa8c270,0x3c9f09c0f2fc270,0x303c0c99c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x97e438b64397a76,0x83e07816438a643,0x81e1382e0781613,0x9261383e0792613,0x84e6797e1382e07,0x83e079ae0793e07,0x81e1382e079ae13,0x8b60781e0781e43,0x82e078b61383e07,0x81e4f81e1381e13,0x3e2d181e0781e07,0x3ec9f1cc733e153,0x27c9327c933ecc3,0x9dcdb35c9317c93,0x16c9316cd735268,0x24c5f16c9c9fc9f,0xa4c90a0c909bc5b,0x0184e0381e07819,0x0580e0180e1380e,0x0380e0380e0180e,0x0250e0380e03806,0x03818d180e0380e,0x0380e0387e2584e,0x0380e4980e0380e,0xcf0ecfb33c154a6,0xfb3eea733cfb3ec,0x1f3eccf07ccf33c,0xfb3eccf33cfb33c,0xcf07ccf02ccf33c,0xcf33ccf33ccf33c,0xffa9cff36cff02c,0xcf3fcff3fe8333c,0xcf07c8702ccf21c,0xcf21e9b33c87abc,0x973329321ccf21c,0x16679f67ca2b332,0x466786e7d8e6679,0xf67d99e679f67c5,0x9e679f67dd4e679,0x9e6799e1b99e0b9,0x2e6799e679f6679,0xfe7fd067f9ae7f8,0x0e7f9ff5399e7f9,0x366786e4382e679,0x5e679f64399e43d,0x3e665364399e43d,0x329333d50f46665,0x3e3733d5b33d573,0x1c0b33dbb6ed5f3,0x1c872131303c870,0x1c8700c0721c1f2,0x02fb21c0301c872,0x2c84c0c84aac0f0,0x12af00c0321c0b1,0x2a721c4b2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0xbe6a3a814ba78be,0x80e15806ddb775d,0x90e006115380607,0xa0cff4f21d90e19,0xb2cff7ccff51cff,0x33dbb6ecff50cff,0x28c8733ccf33ccf,0x0c2a8c8ccf33ccf,0xc390f4d90ec048b,0xe38c6c590ee190e,0x258962590edf90e,0x259095780613826,0x198962584e24656,0xc301dbb12d50aa6,0x5f01e3701d5b011,0x2709c2701dbb01d,0x0300c0f00c0300c,0x0300c0300c2700c,0xa300c00acc0309c,0x0eab80edd84ea85,0x0eaf80f1b80f178,0x060381e0380edd8,0x06078060180e018,0x060581e01806018,0x060056e01806018,0x1c0767c4b542598,0x7c078dc0756c047,0x3c0309c076ec075,0x9c0300c2700c030,0x02b300c0300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0xaae03b6e13aa118,0xabe03c7603a6603,0x80e0180e03bae03,0x806078060181e01,0xd26018015b80601,0x6fe731ddb31de6c,0x1dde31de382ae74,0x0333709c4b09c0f,0x07c0300c0300c07,0x00c0300c1f01c0f,0x09c0f0ec0300c03,0x00c00adc03002b3,0xe580ecb897243c3,0xf180eef80f29808,0x018061380eed80e,0x0184e0180159806,0x076ac27921a5806,0x0777c0744c0793c,0xb701c0776c0778c,0x8300c0303c03002,0x0eab80945896a87,0x0eaf8080380ead8,0x4e1381e0380edd8,0x060181e01806018,0x060181613806018,0x06018060058e018,0x860180601816138,0x060057e01806005,0x6c04a3c4b9535d8,0xfc0402c0797c079,0x9c0f01c0748c07a,0x0c0f00c0300c270,0x02cf09c0300c030,0x0c0302c2700c030,0xfc0300c00b2c030,0x300c00a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0xaae0250e25aa172,0xd8e03c6e03ab603,0x84e0780e03b7603,0x806078060180613,0x806018760180601,0x8062384e0180601,0x12c3b1252980601,0x2a33b12c3b12cab,0x00c0322c0733cab,0x01c0300c1700c53,0x17c0302c0300c0b,0x09c0300c0302c8b,0x00eb7002bb00c4b,0x00c0300c0300c0b,0x00c1705c0301c27,0x00c0b34c2300c53,0x22cd0b4c0300c03,0x25be14ac0300c03,0x67c5e25be625d1e,0x25b7625abe25c6e,0x078060790e1381e,0x138060784e0181e,0x0181e1388e1384e,0x4ba7c4b7c2f984e,0x4b8dc9b56c4b7cc,0x2703c4b6ec4bb1c,0x0303c0f00c0f13c,0x0312c0b03c4b09c,0x4709c2709c2709c,0xa1ccc2700c0f09c,0x7607ab0e7aae07a,0x7607abe07c6e07b,0x0e0a5d60189e07b,0x060381e0181e018,0x060269e0180e018,0x060268e038096d8,0x060180e0580e2b8,0xfd3c876038096f8,0xfd933fd473fe873,0xedbb3fd4b3fdf33,0x1ccf33ccf33ccf6,0x635733ccf33caf2,0xc54b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0xca0e9c9e07c9140,0xba607b9e07b4e07,0x5de0189e07b9607,0x806038060181e00,0x806026be038096f,0xa3df05560380e2b,0x6eebfafe377c0bf,0x01c0f01c28b62ab,0x67be1b8c5703367,0x67be66618667d46,0x67b764dabe67c6e,0x0790e1384e4390e,0x1384e4390e4255e,0x2b81e438560190e,0x4390e25909b790e,0x2b90e0790e2390e,0xc475d5703df0e16,0xc703e3703df3030,0x0f01c4f03dbb03e,0x07002a7032f301c,0x0f01c0300c0701c,0x7701c07012df01c,0x0701c5701c03013,0x709ec0701c0707c,0x76ddc6813a5903a,0x1e0180e0273eddb,0xcf7e31d7181e018,0xcc0accf88ccc82c,0xcf6edbb57ccf8dc,0x2721c87213a721c,0x8721c8703c1f03c,0x0703c8721c0703c,0x0f21c4721c8721c,0x2e301c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0xc560241eddaa19a,0xd8e03c6e0205e03,0x8197875e03b7603,0x8062581e0780601,0x83e018060180601,0x806005c60180601,0x806018062380601,0x7c0334321346155,0x01c04ecdbb6eebb,0x00c0303c03002e3,0xad8090b84ea85cb,0x638080180f1b80e,0x038060780edd80f,0x018060781e01806,0x018060f80601806,0x0188e018060181e,0x9f09df8b4601806,0xbf09e342bd5b09e,0x0f09dbb09ebf09e,0x0f03c2703c04d9c,0x0703c0f03c1f03c,0x4703c0f03c0703c,0x4ea852b01c0f03c,0x0f1b80ead80f518,0x0edd80f5f80f5f8,0x1e018060180e078,0x1e0180601806138,0x060188e01806018,0x1e8f09d50a06018,0x1ebf01e3701e2f0,0x1c0f01dbb01ebf0,0x0c0f03c0300c030,0x0c0303c0300c030,0x300c0300c470]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0xab603d3e13aa14a,0xd8e03d8e03c6e03,0x8060381e03b7603,0x8060181e0780601,0x806018060780601,0x5421d8060180623,0x8dc0756c07a8c27,0x6ec07b1c07b1c07,0x00c0300c0703c07,0x00c0300c0309c0f,0x5184ea86bb00c0f,0x5f8080980ead80f,0x0780edd80f5f80f,0x018061381e0180e,0x1381e0180601806,0x018060180161806,0x01806005ce0181e,0x50dc6018060188e,0x3724d5b24ea32ad,0x2724dbb1fd5f24e,0x0300c0721c6709c,0x0300c0301c0f16c,0x0300c0309c0f00c,0x0f19c0300c5300c,0x0311c0300c5309c,0x5751956fc6bb00c,0xfeaf9571a166ad9,0xde138ce13956dd8,0x1e2d90e4384e426,0x1e1390e1381e138,0x0e0784e0784e338,0x0e0788e0781e339,0xedf8d760781e239,0xee3727e2c78d570,0x7c270edbb0ed5f0,0x3c8703c0714c0f0,0x1c0f03c0f01c0b0,0x3c0f03c1f01c070,0x1c0701c1f01c070,0xc0701c1f09c0f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0xc5e49d463faa19a,0xb763fabe49c6e49,0x80e438ce1384e49,0x8060381e3b80601,0x8061381e0180601,0x806018a60180601,0x8060188e1381e23,0x561e755c3b54385,0x6ec1fb1c1f8dc1f,0x01c0705c0f09c1f,0x00c0701c0b00c03,0x00c0f01c0300c03,0x00c0b00c0300c3b,0x00c4703c0707c03,0xfc6e300c0302c03,0x1a16eac3d6ab876,0x13876dd87763877,0x7181e026ee0783e,0x0781e0780e05819,0x0781e0f80e0380e,0x0383e0380e07876,0x0383e1381e2380e,0xefa8c7f5434980e,0x7fb100f8d0bb561,0x54dec2709c7f6ec,0x070338300c0301c,0x2703c0300c0300c,0xe700c03002b300c,0x4709c0f11c03002,0xae1daa1a4c0300c,0x8e0fc6e0fc58f9a,0x2e0784e0fb760fd,0x0e058060180e038,0x0e0180601806038,0x06018015b806078,0x1e0383e01806058,0x9d50c3601806238,0x101701d5b01e8f0,0x1d2301ebf01ebf0,0x0c0f03c0301c0f0,0x02c700c0300c030,0x3c0300c0b00c030,0x0c03002e700c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0xa3e03d1e13a6940,0xd7e03d7e0203603,0x8060381e03a4603,0x8060781e0180167,0x5ce018060181e01,0x2ae54d760180600,0x2401f24e5f24ea3,0x09c2724ec3afebf,0x16c0300c0721c67,0x00c5300c0301c0f,0x002cb00c2703c03,0x14c2703c6700c03,0xaec03002e700c03,0x0fcd0ffcce1dcc1,0x0fd860fd8e0e046,0x0180e0382e0784e,0x018060380e05806,0x0181e0380601816,0x0383e018060057e,0x01816018017381e,0x07a2c2754209806,0x07afc0789c0756c,0x0303c076ec07afc,0x0300c0303c0f00c,0xa118c0300c0300c,0x6603a9e03d1e13a,0x7603d7e03d7e03c,0x1e018060381e03b,0x060180601806078,0xed50e1601806018,0x7e3307d4c80d570,0x3c2707dbb07ec70,0x2c0300c0701c170,0x0c0300c0301c070,0x0c030ec0303c070,0x3c0700c0302c030,0x2c0300c0300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0xb767e4367fa7920,0xa967fbe67fa8e7f,0x90e2d99eddb767f,0x999cb99e6799e67,0x5d97471e6799e67,0xdf33321f33df0cc,0xd5f33e373303733,0xc8703c8733dbb6e,0xc0707c0f03c8721,0x39f01c8703c8721,0xc4b213a7212eb03,0xaf301c8721c8703,0x6f8076f6446f62a,0x1785de03b76ddd7,0x64380e4390e0676,0x0cb33d5733298ea,0xd5f33e4733d5333,0xc0321c5333d237a,0xc84c7c872133301,0xc8721c8701c0321,0xc17212fcc5c0700,0xc4b2131b01c0321,0x2f712c84c1c8721,0x6f9a7867a814e32,0xe1583601bd6f5b4,0xe1590e005ee0180,0xcffa92919098790,0xcff7ccff51cff50,0xdbb6ecff4fcff64,0xc9333ccf00ccf02,0xc0733ccf33c0733,0x2fb04ccf33ccf28,0xc2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x1a67fa867fd493e,0xa7e7fb267fbe67e,0x80667816f5a067f,0x80e679266799e67,0x8266799e5199e67,0xc87ab2b9865fe67,0xc877cc875ac8759,0xc8745c877edef5b,0xc0312c4b00c4b02,0xc84c0c270132301,0xc271232b01c4b12,0xe43d5952c2c4b12,0xe43be6421ae43ac,0x643bde43bf6f7ad,0x601896258062581,0xe2584e0264e0389,0x613891978964260,0xb50cfba93858789,0x752cfb80cfb51cf,0xf21c872fde741cf,0x721c8721c8721cb,0xf28ccf33c8721c8,0xb21c4b21ccf33cc,0x712c871232b21c4,0x321c2b2131312c8,0xe9f9f86d9ff4046,0xea19fecb9fef99f,0xe6799e67bd6819f,0xe679466799e6790,0x2598518a64e6799,0xc8760c8437c87a6,0xc8781c5762c8780,0xc0f04c4b12c877f,0xc4b12c84c6c2712,0xc2b12c271232f12]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0xa867c1c67dd49b8,0xa0e7ba967dc067d,0x90e4390e4397ef5,0x99e4390e4397e43,0x99e679464399e67,0x97e2590e2590e25,0x63e2590e2465e43,0x3e2a0c364385642,0x3edf33ed433ed3f,0x21c877adeb3ad4b,0x21c8721c8721c87,0x33ccf33ccf33ccf,0x21c4b21c4b21c4b,0x06c84ccc4b21c4b,0x25aae07bd19ac87,0x07c8e07aa6061ce,0x0381607bd607abe,0x0180e0181e03806,0x0381e1380e0380e,0x038060382e0380e,0x0266e0380e0384e,0x4b93c0f6a25980e,0x0f86c0f92c0c3ac,0x0f01c0f85c0f87c,0x0701c0701c0301c,0x0701c2701c04cdc,0xe667d19a4c0701c,0x8667be6661de67b,0x0e67a5647abe67c,0x0e426260184e439,0x064380643816439,0x0e278061590e138,0x0e01896426de439,0xcd54d762790e139,0x1d5301deb010f08,0x1deb01d5f01e470,0x3c0300c07033870,0x033f00c0300c031,0x0c4f00c03003530,0x2c0300c0305c030,0xc030034300c00d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0xb267e1ee7fd0918,0xa967fbe67fa7e7f,0x90e6799ef5a067f,0x99e5799e6799e67,0xa5626679ad99e67,0x01da7010f88de4c,0x01e1301e0f01e4b,0x00c4f0138b01e0b,0xd0c0300c0300c03,0xd8c0300c4f00c00,0x1dac94ac0300c00,0x03be603bde03ad1,0x03bde03bf603ade,0x006ae018060271e,0x1580601801a3806,0x006be0180601806,0x043f23f59281806,0x075bc077cc077bc,0x04e4c077bc077ec,0x030035b00c0300c,0x2b00c030034b00c,0x81ccc030036300c,0x1e6bd566ba8921a,0x2eddb766ba966bc,0x06039266780e667,0x060180603806018,0x064580e6795e018,0x060385601806018,0x01a780601806018,0x1d40e1601801af8,0x5e0f35eab351009,0x339b7ad0b35d4b3,0x0c0301c9333c073,0x0c0322c0301c030,0x0c0333ccf2bc030,0x0c0322c0301c2b0,0x03630035300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0xbe66620e67d195e,0xabe67c8e67be667,0x9098f90e67a5647,0x89e0190e4390e43,0x90e4390e4380615,0x89e01896426e643,0x7cc044224b5535d,0x7cc0766c078fc07,0x002f8e7c076ec07,0x00c030034f01c03,0x00c0300c0301c2b,0x0ac0300c0300c17,0x0037700c0300c03,0x8784f465cb00c03,0xcd84f23be6a9848,0x0384e9184f7384e,0x9f81e1384e0662e,0x078061580607819,0x066d60781e07806,0x54b460181e066f6,0x4701df30111093d,0x2701df301d9b01e,0x0700c00bf3a301d,0x270ac0300c00d4c,0x0300c030ac0300c,0xd300c030037f00c,0x26fd9208a4a6aa7,0x26f5bd6af927239,0x098190e03909d39,0xa60182e0180e439,0x0601809b3806018,0x06018a60068e018,0x2e018a603891b78,0xee01816018a6018,0x6caba8385806006,0x7cab91df354ca84,0x9c0f16cab7adeb5,0x3c2703c84c6c870,0x3c2721c7709c670,0x9c4f0ac2703c270,0x9c6703c6703c0f1,0x3c0cdec87123730,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0xbf6482392baa9a4,0xbd6f5abe49c8e49,0x60e4380e4275649,0x806298060390e42,0x806026d60180629,0x80629801a580601,0x801bf90e246e601,0x0d12096d54e6601,0x0ddaf0de477cd53,0x13c07033af0ddeb,0x00c1700c07032f7,0x0133703c0300c2f,0x05c00d0c0300c03,0x05c270337b00c03,0x00c00dfc0305c03,0xc7be6f624f3e2ab,0x006a991bd6f5dc6,0x018560780e066ce,0x8f7cdec4ae7c556,0x00d63277adebb8d,0x030ac0f03c0cdac,0xde4225e43cf97cc,0xd62ba9643be643b,0x919589643bd643b,0x09b781e1581e258,0x96078060b896259,0x060b806258060b8,0x1e7c96601856258,0x1df321def211332,0x1deb21deb15d4b2,0xac4b12c48cbc4b2,0x5c0312c84dcc4b0,0x300c2b12c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0xbde022692fa8186,0xbd603b1e03be603,0x8018476603bd603,0x6ee01806006be03,0x82e0184e1580600,0x8060182e0180601,0x9f2958060182e01,0x7cc574fc244ec27,0x7ac277ac2763c27,0x13c2703c2b01c27,0x05c0f03c0cdec0f,0x05c0300c2b03c03,0x9e4c6a04db03c03,0xc780ef980ef7808,0xdb80ef580ef580e,0x01801b180e00619,0x1385601801bf806,0x8ca06018060b806,0x3703e4712d7703e,0x2303eeb03d9b03d,0x0701c0703c2703d,0x0700c0700c0700c,0x070138301c0701c,0x7ebb93f5066b00c,0xe6bd93ef993f239,0x1e038962593efbb,0x0e3b81e0381e138,0xb62580e0780e079,0x0e3b80e0380e038,0x09c180e038b6258,0x6d7499d70d26038,0x7daf07df307e471,0x1c0701c4b07df70,0x0c2f01c0700c030,0x0c0301c1f01c030,0x0c0300c0300c0b0,0x2c0300c0b03c04e,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0xa7e7fbd67e4d166,0xa967fbe67e07e7f,0x99e6780ef5bd67f,0x80e0199e6780e67,0x99e667366780607,0x70e007260780e67,0xdf354c9c9b3c1c4,0xdeb57c9f91c9c10,0xc872133321c9f7a,0xc871dc0f01c8714,0xc0f01c0702c0703,0xc0716c0701384e8,0xc48eac0f01c5b01,0x3af01c0b01c5b03,0xbde7e4e190c0701,0xb767fbe67e08e7f,0x99eddb767fbde7f,0x99e0199e0181667,0x81e6799e67999cb,0x80e6799e438b667,0x761cf8060380e01,0x3fdef3f274c3602,0x3fee33fdf33f04b,0x33ccf7adeb3fdef,0xe6ccf00ccf00c0b,0x03c5b33ccf33ccc,0x01c0301c0b33ccf,0x90c04ed3a300c07,0x4209e43bde424f1,0x43bd6f5a9643be6,0x018162589643bd6,0xd38060671e01896,0x438960789625909,0x2d80e0180e05896,0x7cd26027662580e,0xf32105321def212,0xeb21deb7ad4b21d,0x4b00c0b12c4b21d,0x0312c0ce4c0312c,0x0f16c4b12c84eac,0x0700c0702c4b12c,0x3013b712c0716c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 1 (readPacked [0x0aef7a7e065019a,0xbd607dc607be606,0x8060183607bd607,0x75e0180e0271607,0x8b60380e0380e02,0x81603909db80e07,0x80e038b60380603,0x1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c6)) (appendSafe (chunkSafe Layer4.safe c12) (chunkSafe Layer4.safe c18))) (appendSafe (appendSafe (chunkSafe Layer4.safe c24) (chunkSafe Layer4.safe c30)) (appendSafe (chunkSafe Layer4.safe c36) (appendSafe (chunkSafe Layer4.safe c42) (chunkSafe Layer4.safe c48))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c54) (chunkSafe Layer4.safe c60)) (appendSafe (chunkSafe Layer4.safe c66) (chunkSafe Layer4.safe c72))) (appendSafe (appendSafe (chunkSafe Layer4.safe c78) (chunkSafe Layer4.safe c84)) (appendSafe (chunkSafe Layer4.safe c90) (appendSafe (chunkSafe Layer4.safe c96) (chunkSafe Layer4.safe c102)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c108) (chunkSafe Layer4.safe c114)) (appendSafe (chunkSafe Layer4.safe c120) (chunkSafe Layer4.safe c126))) (appendSafe (appendSafe (chunkSafe Layer4.safe c132) (chunkSafe Layer4.safe c138)) (appendSafe (chunkSafe Layer4.safe c144) (appendSafe (chunkSafe Layer4.safe c150) (chunkSafe Layer4.safe c156))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c162) (chunkSafe Layer4.safe c168)) (appendSafe (chunkSafe Layer4.safe c174) (appendSafe (chunkSafe Layer4.safe c180) (chunkSafe Layer4.safe c186)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c192) (chunkSafe Layer4.safe c198)) (appendSafe (chunkSafe Layer4.safe c204) (appendSafe (chunkSafe Layer4.safe c210) (chunkSafe Layer4.safe c216)))))))
end Layer3
end Step130467Sens.B10
namespace Step130467Sens.B10
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x94647c0e1591ab2,0x9ee67bc60b90635,0x93e179260b90635,0x947138566385e67,0x98f1185e5185e49,0x82e4982e498564f,0x85ef186f3182e29,0x82e0b8d0058d617,0x82e498280f92011,0x85e5185e499d701,0x82e498563e01e17,0x235a182e0a0260b,0x20c6b28c8f2ec2b,0x20c6b3dccf47c17,0x0bccf27c2f24c17,0x24c2f24ca30acc7,0x27c1724c2f28c17,0x14c1724c1724c2b,0x0bc2f35c3798c17,0x19c1705c6805c6b,0x0bc933ac1724c17,0x0ac7f61c2f0bca3,0x05c6724c1705c93,0x4ec170501b05c93,0x41906a7946a7a22,0x63a368fa9ea798e,0x6399ea7a481a076,0x4998e4198e41a3e,0x6398e6399e6399e,0x15a6e75a667998e,0x63a3e99a6699a98,0x679263f956638fe,0x638fe638fe6605e,0x9d98819988138fe,0xc485c2f24c6b284,0x5319c6b3dc2f24c,0x2f33c9f2804f05c,0x2f24c1720c2b31c,0x1705c2b05c2f05c,0x6b0bc2f24c1795c,0x1705c170503c11c,0x670accb1fc2f0bc,0xd410c1705c1b05c,0xa305c1412c1724c,0x7e35a5e7580e96f,0x6e9180e9782e418,0x7e6d83e6781e99a,0x7ea981e9980e978,0x1e2383e9ba704f8,0x664f80e99a66918,0x0e9980e9980e15a,0x1e0381e9980e978,0x0e0380e1580e0b8,0x0e9780e9980e138,0x3e9d81e99a6ef38,0x66b580e99a661f8,0x0e0380e9980e97a,0x1e0f8181f80e618,0x0e0380e1580e0b8,0xb60380e9980f098,0x376d80e020be020,0x3d2b3dd4f49d2b5,0xad4f36d2b53d2b5,0x3de34ad3f05c834,0xad4f530a34ad4f5,0xad4f4ad4f4acc34,0x3c934ad4f4bd0b4,0xacf74acdb4ac175,0xac174ad2b4ad2b4,0xacc34acc34ac174,0x3d5354d4b2fd3b4,0x5d5350d5354d2b5,0xfd2b53d534bd530,0xfd2b3dcbf45d2b2,0x5cbc1fd2b2fd2b2,0xfd2b30cbf84d2b0,0x34ac874a0632]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x94647bf61591ac6,0x0c667bc60b9066d,0x936679384415e6c,0x9061593e63afe17,0x85e6795e179260b,0x82e4782e4985663,0x9b03385ef182e29,0x82e4982ebe0b035,0x0860b8a60b82e49,0x85e440de1792674,0x8ce49c36158f839,0x82e0a0ee0b91e0b,0x0bd3735c1f4d781,0x54d5378c0f4cc1f,0x03d334d0b307d37,0x07d3b54d6707c27,0x07c0f07c2f03c17,0x03c1303c1307c0f,0x4dcdb07d3703c17,0x03c1307d3b54c1f,0x05c5303c0f03d37,0x07d374ede303c17,0x4dcd307cc754d43,0x03d3705c9303c13,0x03c1703c1703c17,0x07c5707c0f07c2f,0x19c0f03c1303c13,0x05c0c20c0f03c0c,0x97bf603a5bacc0f,0x07a6603a5ea9a76,0xa9a704616ea9aa6,0x03a6603a6607a5e,0x0780e07a6603a5e,0x03a6603a5e0380e,0xa9aa607a6603a5e,0x9980e9780e99a66,0x9782e2980e0380e,0xa181e99a6ef180e,0x97a6677aa66daa6,0x0b80e9982e4980e,0x2380e6180e0b80e,0x0980e038183d818,0x020d60380e9980f,0x0382e0210e0380e,0x2f22c6707c89f96,0xbf2fde303c7f07c,0x0f1fc882fc1f22c,0x1f25cbf59c1f09c,0x0f1fc1f0bc0f05c,0x1303c1307c0f07c,0x0f07de303c1703c,0x0f04c1c1ec1f22c,0x0f05c0f03c0f22c,0x7707c8b0bc1f0bc,0x0f03c1303c1307c,0x0f03c0f22ccc1bc,0xdb28c0f05c1714c,0x1f31c741fc1f0bc,0x1723c0f04c8b84c,0x1724c0f05c0f04c,0x0f05c0c20c0f22c,0x2e3dbf6038f3d4c,0x7e078fe038f65f9,0xf65f928481865f9,0xf6038fe038fe078,0x0e0780e078fe038,0x8e038f6038f6038,0x0e5f8ae07bc6038,0x0e038fe03866038,0xee078fe0388e038,0x0e2780e3f856078,0xfe620e60380e3d8,0x8e0b8a60380e038,0xfe078fe660a6038,0x9e3face5f9b63a0,0x2e038fe0b926038,0x0e038fe0b926038,0x1c120860382e021,0x1c0b07c2f04dfb0,0x50cb07c8703de30,0x1d6703c2703c282,0x3c1701c0b01c2b0,0x1c1301c0703c070,0x3c1701c0b01c130,0x4c0417c0707c0f0,0x1c0705c0705c070,0x3c170b04b01c0b0,0x5e1701c0703c0f0,0xdc0701c1301c130,0x1c1705c0705c141,0xb05701c0b05c530,0x7cdb0308303c170,0x5d6701cc7010870,0x1c1705c9301c130,0x1c1705c9301c170,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x946919766d9428a,0xa9851a9e67a3e6d,0xa166d9464f9b691,0x9b65199ea7b2ea7,0x9b6679b65199e49,0xa764599e4799e47,0xa70479b691a6859,0x99e45a6ecba6e69,0x9464417e6d94645,0x91e45c266c1266d,0x9984b9984591667,0x2ecb749c9f2d2bd,0x28cbb240982ad23,0x3ac6727c9328c93,0x24c64290b8270b7,0x31ca030ca013c67,0x240cb240af19c9c,0x4185e498d65084b,0x0b906359ee63906,0x6385e6793e17926,0x4f98e4185e63856,0x4982f2982e0b856,0x0ba66998d61785e,0x4982e2982e0b82e,0x0b8563f85e1785e,0x0b82e0b9260b82e,0xcf1dd3f4d1a1ae6,0x3b1dc6b1dd3f07c,0x4f1dd3f03d334de,0x3307ccf03d331dc,0x1f54d3f07d3703d,0x0f31c0f4dc0f4dc,0x1f4dc0f4cc1f33c,0x0f4dc0f0ac1f03c,0x0f4cd3735c0f03c,0x3740c0f4dc770fc,0x0f03c0f03c0f13d,0x0f31c1f33c0c59c,0x0f91c1f0fc1c35c,0xdb03c0f03c0f4dc,0x98d2e1303c0f030,0xee7b83e678ee7b9,0x1e3f917238ee358,0x1e638ee278ee7b8,0x3e1781e6383e678,0x2e0799e0fa567b8,0x2e0f99e0798e078,0x2e0f81e0f85e078,0xfe0781e0782e078,0xde0f99e062c6662,0x763b87e0e1ae061,0x1e0781e07b2607c,0x7e078fe09906078,0x2e099a6079160f8,0x687181e0781e078,0xf49d81e0781e67a,0x0c2f24c6b28c937,0x5c831acf71fde34,0x1c2f33c9f0bc930,0x5c2f24c1720c2b3,0x6c1705c2b05c2f0,0xbc2f24c1794c939,0x5c17050e43cc6b0,0x2c7f40c2f0bc170,0x50eb05c1705c2b3,0x305c1705c933]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0xca63b8d63ba7b66,0x9ee3ba7e03a5e99,0xa5e3b88e3ba7e3b,0x81ea9a7e07a6603,0x80e9980e6380e99,0x81e9980e9780e99,0x80e6380e6381e03,0x80e0380e9980e13,0x81e99a6e8780e97,0xa669821e3b87e9f,0x80e0380e03a6603,0x81e1f8187380e61,0x8088580e6380e3f,0x2060380e0380e99,0x7e89980e0220e02,0x33d4f47d2b53d4f,0x46d2b53d4f8ed2b,0x48d2b53d2b53cc3,0x4acf73dd2b33d4f,0x4acc34ad4f5319f,0x4f0cf4ad4f53de3,0x4ad4f4ed0b4ad4f,0x4acc74ad4f53d93,0x4acf74acdb4accf,0x3dd2b4acc34acc3,0x94d2b31d2b31d2b,0x53d506cd534dd53,0x54d534bd538ed2b,0x2fd5044d534ed2b,0x6ed2b33cbf45d2b,0x30cbf91d2b3dcbc,0x2f16b4acf72fd2b,0x46d2845cbf4acc7,0x1f85e1f9b38ed28,0x039861f84e1f9b6,0x6381e959b60782e,0x6198e8d80e0580e,0x6d81e0b99e4980e,0x6398f1f81e6783e,0x6380e0598e4180e,0x0b80e0580e6380e,0x0580e0581e0381e,0x9980e9780e0380e,0x1380e9987e0f81e,0x038fe2780e0380e,0x0783e0782e038f6,0x0380e03816038fe,0x6380e0398e038fe,0x3f368fd80e0380e,0x3f09c3f36c3f0bc,0x2b36c0f05c0730c,0x1b01c0b01cc703d,0x1733c9301cc331d,0xcf07ccf361cb03c,0x8301cc73119b03c,0xc701cc701c0b31c,0x9301c0b31c8301c,0xcf01cc703c1733c,0x8301c0b31c8303c,0xc701cc701c0b31c,0x1f03c2f01e5301c,0x0701c2701e3b0fc,0xc701d3b31d2701c,0x7b01cc701c7f01c,0xdb03c174dcd701c,0x071fcc793c0f07c,0xc701c0731c0702c,0xa301c0447c071fc,0xef219ee519eefaa,0x9e4998ef19ee4d9,0x066230e66228d79,0x8e6792663bc6639,0x8e41988cb99e6c3,0xb6f02472998e639,0x06d6257219e8921,0xc662260a5988962,0x7667920701d63fb,0xff2427f2799e4a2,0x8e638f8a198e418,0xbc3f3671d9889a2,0x0c3f09c3f36c3f0,0x3d2b36c0f05c073,0x1c0b01c0b01cc70,0x1c0b03c0703c170,0xfcff01c0701c0b0,0x3c1733c9301c7b1,0xfe4703ccf07c970,0x1c0b31c8301c7f1,0x1c7f01cc701c7f0,0x3d3301d2f01cc70,0x1c2701d330fc1f0,0x1c7b01c0701c070,0x1c7f03c1f03c170,0x1c0701c0701c0b0,0x301cc731c073]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xa761fa761fa738e,0xa6603a5e1fa761f,0x80e9981ea9a7607,0x81e9980e9780e99,0x80e9980e9981e03,0x81e99a6e6b80e03,0xa6699c761f83e9d,0x80e03a6603a6603,0x9ee9380e3f80e03,0x80e99a667187e99,0x80e9998e8f80e99,0x80e6180e6380e3f,0x80f2381e0f81877,0x2460380e0380e99,0x80e3f80e0230602,0x4ed3b7d7bd80e3f,0x34c3f4ec3f0bc3f,0x4dd5378c3f4ec27,0x5418b0fd506cd53,0x0fc2f07c1754d2f,0x0fc2707c130fc1f,0x07d374ee530fc1f,0x4dc3f4ecf70fc2f,0x07c3f09d3f38c1f,0x4dc7f3fc1f07d53,0x3bc3f0bd3f3ac1f,0x09cc738c1f4dd3b,0x1fd5331c1f4ec3f,0x0bc1f33c1f31c1f,0x09c1f0cc3f07c3f,0x0712707c3f07c3f,0x07c7f0716f07c1f,0x9d87e9d87e9cd23,0x9980e9787e9d87e,0x03a6607aa69d81e,0x07a6603a5e03a66,0x03a6603a660780e,0x03a5e99ca60380e,0x9821e1f83e07a66,0x0380e0380e03a66,0x0fa7607a669b9d6,0x0398e03a661f9ee,0x039860398e038fe,0x03c8e0783e061e6,0x9580e0380e03a66,0x3f808b980e03808,0x3f0bc3f4e76d80e,0x074bc3f09c3f4ec,0x3303d534ec0f05c,0x1701c0b01c0b01d,0x0b01c0b03c0703c,0x2f4ce5701c0701c,0x330fc1f03d3301d,0xc701d2f4cd9301d,0x3341c0701c074cc,0x0f4cd3437c074bd,0x333bc3f3dc1f4ec,0x074cd3349c074cd,0x0730c0731c071fc,0x070cc0f07c0f05c,0x2f01c0701c0702c,0x7f0117701c07011,0x7e4b92efefcb01c,0x4e2f87e4b87e178,0x7e4597ef187e4b8,0xf65e31e1f978dd9,0x161f85e0f82e5f8,0x7e1383e0987e0f9,0x7e1783f2987e0f8,0x4e0fc761f92e0f8,0xb60f83e5f83e1f8,0x7e4b99e1f85e0f8,0x7e0f87e1383e2d8,0x3e0f92e6c2760f8,0x460f8b63f9560f8,0xb64bc761f85e7b9,0xd61f84e639360f8,0x9e0f8fe1f98e0e2,0x660e2de0f92e622,0xfc970fc95b860fa,0x1c7b0fc970fc970,0xfc0f2fc9703c7f0,0xfc071ec071fc071,0xfc071fc0f01c0f1,0x8c0794c0701c071,0x2c0791c3f07c0f7,0xfc0701c0701c044,0x7c0f1fc0711c7f3,0x1c071fcc720c0f0,0x1c7f3113f01c070,0x3c7f33c9301c070,0x1c7f0fcf707c970,0x115301c7f01cc70,0x1d330117301c7f3,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0xc761f85e1fbebe8,0x82e038f61f84e1f,0x80e3f81e5f92e07,0x81e0b80e0580e05,0x80e0580e0581e03,0x81ef180f2980e03,0x80ec980f1d87e0f,0x8fe7f80e0380e03,0x81e0f81e0b80e23,0x80e0598e4180e27,0x988a180e038fe63,0x95603808bd80e3f,0x82e679260388e3f,0xc8e0799e0e2d607,0x816639060389e3f,0x8fe622ae038fe03,0xc260398e022ee03,0x0fc970fc2f0fc95,0x03c1701c7b0fc27,0x02c071fc0f2fc97,0x01c0f05c0702c07,0x01c0702c0702c0f,0x07c0f0bc0794c07,0x01c0709c078ec3f,0x05c0711c0701c07,0x02c0713c0f07c0f,0x01c7f31c0701c07,0x01c0b1fc5301c07,0x01c7f03c1733c93,0x01c0b1fc5303ccf,0x01c7f01c0b31c83,0x01cc701c7f01cc7,0x1d87e1787efafcb,0x0b80ef187e1387f,0x0232606230e181e,0x0782e0381603816,0x03816038160780e,0x03ca0c1cb60380e,0x03c761f83e0785e,0x0380e0384883c5e,0x0b80e1d80e03a66,0x0580e1981e0f81e,0xa380e03808bd80e,0x0398e638089a238,0x7a1f6038763f956,0x1f9ee0e2de061f8,0x63a3e03860b9c76,0x0398e022ee03b26,0x022be622b6038fe,0x9f31d1f53d4d186,0xcf53d20671cf33c,0x9b53d0b33c9f24c,0xc733cc733cc753c,0x3331c8331c8331c,0xc747d335318b4dd,0xc71fd3334d333bc,0xc71fccc63ccf1fc,0x871fcc720c7f91c,0xee92a2b31193311,0x40e79ee4fa4e5d9,0x9efd9ee4d9b691a,0x9ec9a9f1da9869a,0xb6479ee4f9b647a,0xb67ba4e6d9ee4d9,0x769fbf69dcd67b9,0x6e7ba769fb269dc,0x3e4b9666d928d43,0x2e7b9364bc8e7b9,0x5e4b9e8df9ee939,0xac8d1d66c3866c3,0xdccf47c8f1aca30,0x7c2f24c1720c6b3,0x5c830acc70bccf2,0xac170bc170bc930,0xbcd705c5305c170,0x5c174cd331ac2f0,0xbc2f24cd305c170,0x4c2b1fcaf24c2f0,0x5c1724c1705c172,0xc170]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x91e359461591a3a,0x82e418d67b99e49,0x98e1799e4f85e49,0x85e6385e4994615,0x82e498566390649,0x85e179ae0b8a60b,0x82e0b82e99a6635,0x85e179260b8a60b,0x82e0b82e158fe17,0x6362d82e0b82e49,0x65d4f64d4c75d4f,0x78de366d4f80d4f,0x0bcbf45c7f14de3,0x2fcbf45d14b1cbf,0x1fd1719cbf2fd17,0x2fd1745cbf04cbf,0x04cbf02cbf2fcbf,0xadcbf2fcbf2fcbf,0x4accf4ac0b2fd28,0x1dcbf4ad2b4a1e7,0x1dc0b2fc74afcbf,0x1dcbf1d1eb2fc13,0x2f1e32f1df1dcbf,0xd78d6f18d6d4b43,0xdd8d7100b6d8206,0x1781e158d6f18d6,0x038196d83e1f83e,0x0180601826018fe,0x098060b80e0782e,0x178060180601806,0xfd806443ee0f81e,0x178060185e01800,0x01816178a60381e,0xf9806003de01826,0x0185e163fe01800,0x0778c3f633d5806,0x0780c0765c0442c,0x0778c0778c0766c,0x0300c0307c1f07c,0x0300c1f00c0300c,0xef00c0300c0300c,0x0307c1f00c03001,0x0300c030bc0300c,0x3ec691300c03002,0x0f0980ec980ef18,0x0ef180ecd80f018,0x060381e0380ef18,0x060181e01806018,0x060180601816018,0x9e01800f9806018,0x060580e07806019,0x060180601826018,0x01038060185e018,0x4d3f63489806018,0xbd3365d3043d337,0xfde378d3366d337,0x1d2b36c3f0fc3f0,0x0c0330c0300c030,0x0cc300c0300c070,0x0c3f07cdb00c030,0x1c1f00c0300c033,0x0c0330c0300c030,0x0203001f700c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0xb2699bbe9db1a30,0xb3699bde99ad699,0x87e0f81ef3bce99,0x8260180e0798e0f,0x806038060180601,0x99e018060180601,0x806018066183e07,0x806018060381e01,0x800fd8060180601,0x1ae293160180103,0x17e3041e2f1addb,0x1adeb1adf31adec,0x032df07c3f07c0f,0x00c0300c0300c07,0x00c0300c0302c07,0x04c0301c0f00c03,0x00c0333c0300c03,0x0bc030bc2c7fc03,0x81c030020307c0f,0x08c030bc0300c00,0x03b26023a61fb1a,0x03cb603c0603b2e,0x0780e03bc603bc6,0x01806018060f83e,0x018060185e01806,0x018060180601806,0x0f8060180600426,0x01806018061d87e,0x89596018063d806,0xb33de033de433dd,0xe378dbb3de2018d,0xbcb8c3f25c2f3dd,0x0b07c632fcbf0fc,0x3f07c3f07c8b2fc,0x3f2fc3f02c1f22c,0x3b0fc1f0fc9707c,0x972fc1f0fc0b07c,0x970fc1f25c1f07c,0x1f16c949ac3f07c,0x1f0fc1c86c3f02c,0x761fae212c1f072,0x065fc261fbfe1fc,0xc61fbc61fb361fc,0x06078ee0f81e1fb,0x7e0181e0f806018,0x3e1f8061f816078,0x7e0f83e0f8390d8,0x160783e1d87e0f8,0x3e0f92e0f8061f8,0xec3f5c48983e0f8,0x0c8765c3f7fc3f8,0x8c3f78c3f96c3f8,0x0c0f10c1f03c3f7,0x2c0f0fc1f00c030,0x7c0303c1f00c3f0,0x7c1f07c1f0721f0,0xfc9707c1f0fc970,0xfc0b03c1f0ec1f0,0x7c9707cbf07c030,0xc1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xb2889b269bb1b02,0xb369bc069bbc69b,0x81e959f6f1bc69b,0x81e945460780e61,0x81e1780e618fe2f,0x80e3f81e67a563d,0x81e0381e0380e05,0x80e0580e0580e03,0x44e0780e619897d,0x80e0380e6381e94,0x81e2581e025e603,0x80e0580e0580e03,0x80e024560244603,0x221176bccf80619,0x6eccf88ccf80ccc,0x1fcbcb8ccf78de3,0x2f2a703c2b0bc0f,0x1ecbc77cbf18c0f,0x01c0f2fc0f0ac07,0x01c0b01c7f01c2b,0x0322f03c7f01307,0x0122301c1701c07,0x11c7cc4c0701c7f,0x03c748cc0f0ac07,0x1f26f01c2b01c7f,0x0123701c0b01c17,0xa9c76a9bfa6cc07,0xa9c06a9bfea811e,0xf1bc6a9cb6a9cb6,0x07a560f83e95a56,0x0f83e07a56943ce,0x5fa5695a5601806,0x959be95a511381e,0x03a569581e3fa56,0x9580e3f81e9599e,0x0783e0e6460380e,0xfd4a60389117806,0xff2f0932fe472fd,0xe321d9b2fe032fd,0x1f1dc772fde32fd,0x771d1eb03c7707c,0x2300c0307c1f03c,0x0f07c3f12c0f1dc,0xbc8cc0303c1f1dc,0x0f1fc3f1d32b1dc,0x3b1dc071fc771dc,0x071dc071fc0f1dc,0xcb01c4b1dc071fc,0x184a236c981efea,0x1f2d81f0181eff8,0x0e2181ef181ef18,0x00f18195580e078,0x0e018060180e038,0x0e038091580e078,0x060380e0380e018,0x660380e038091b8,0x960381e3f806026,0x2e0380e3f80e5f8,0x0e0380e3f80e038,0x8da96860380e3f8,0x102731d7f311877,0x1de378dbb31e233,0xfc88a934f2fcbf3,0xfc6300c271ec072,0x0c072fca72fc2f2,0x0c7b00c031ec030,0x0c032f23b00c0b0,0x5c030ec031ec030,0xd23f00c031ec030,0x0c7b00c031ec071,0x2c0311c789cc030,0x300c0090c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0xacea8316a9ae226,0xbc6a9c06a8056a9,0xa56f1bc6a9bc6a9,0x81e0fa5695a51a9,0x97e0380e9581e0b,0xa560b81e95a5695,0x8063da5601a5603,0x8063d81e9599e95,0x4760381e0180603,0x63cbf7f46180122,0x80cbc0bcbf59cbc,0x78cbf78de366cbf,0x1dc771d35b1dcbf,0x1dc7703c1703c1f,0x01c0f1dc7701c07,0x2f23f01c0f1dc07,0x0ec031dc031dc77,0x00c0700c7b03c77,0x58c0091c7700c7b,0x03ace02326f1b1a,0x03cb603c0602066,0x546c603bc603bc6,0x0181e0780601819,0x0182e0180601806,0x218060180601806,0x5e48e0180601801,0x3d806018063d806,0x3d8060187601806,0x018063d80601806,0x9701e3b07d8d456,0x5b01e030101701d,0x0f01d5b01e5b01e,0x0300c0701c0f31c,0x0300c0700c0300c,0x0333c0300c0300c,0x0f03c0300c0300c,0x0b00c0333c0300c,0x0b00c0302c0300c,0x0300c0303c0300c,0x0300c030ec0300c,0x2e63c9e6db1aa8c,0x3663c0663b0e63b,0x160f83e63bc6f1b,0x1e3f8060180e5f9,0x060180609806038,0x063d80e3f8063d8,0x063d8063d8063d8,0x06018060183e078,0xf60188e018063d8,0x063d83e07916018,0x063d80623816018,0xbd8d686018061d8,0x501b05d9447d930,0x5de305e6705e030,0x0c0701c1303c1f0,0x0c0301c0702c030,0x5c0302c0300c0b0,0x2c0304c0302c070,0x0c0f01c0302c030,0x0c0b00c0300c2f0,0x0c0b02c8300c0b0,0xec0f01c1700c0b0,0x2c0300c0b00c030,0x300c0b00c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0xb666232e6db52bc,0xb766200663c4663,0x9160f83e63bc6f1,0x8fe0188e0180e5f,0x8060188e3d80e07,0x8f60f85e0791601,0x8060f81e0181601,0x806018f60180601,0x81e458060b8061d,0x8f60188e018f603,0x806238f13380601,0x5e6018012580605,0x19db049daf0bd89,0x0bde30bde30be20,0xc1c0f05c1f0bde3,0x01c0b0323b03c04,0x0bc0701c0f03c0f,0x01c0f0bc0f03c17,0x03c3b01c0705c07,0x01c0b01c1703c7b,0x01c1701c0b01c17,0x01c1703c0f0ec0f,0x0527b01c0705c07,0xd4aa301c0b01c17,0x100d6d825721bc6,0xf1cbf2fbc72e017,0x024598583e0fbc6,0x0180e0667e01806,0xfb83e0780601806,0x0050e0180601910,0x1d83e1781e1d806,0x058061d80605806,0x004a60381927806,0x004b6018012b806,0x058061c4b93f806,0x2f6bc2f6a565806,0x1797c1788c175f1,0x0f07c1778c1797c,0x0b00c0301c0704c,0x0300c0300c0701c,0x0b001fb00c0f01c,0x1700c0302c0302c,0x9700c3b03c2f01c,0x1700c0b00c0b00c,0x0b00c030ec0701c,0x8300c0302c0300c,0x0b00c0b00c0b022,0x2ed8266d785ed4c,0x2f2f82f2f8280f8,0x0e0981e0f82ef18,0x0e0381601806038,0x2e0180605806018,0x5e0050e0785e038,0x160181601816018,0x1e1780e0b806058,0x0605801058061d8,0xc60380e0b806058,0x260180605806004,0xee0181601816045,0x060181601816044,0xfdb31fe4b25da94,0xfde31cdbb1fe231,0xdc5b07c1f1fde31,0x1c0f13c0300c071,0x7c0f00c0300c030,0x0c4700c0300c030,0xec071fc0f16c030,0x0c7b00c4700c471,0x3c5b00c7b00c3b0,0x0c0b00c4707c2f0,0x300c0b00c3b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0xb609bb5e17b528a,0xbc60bcbe0bc460b,0x8260783e0bbc60b,0x80e058060180e03,0x80e018060180603,0x806018061780607,0x82e0382e0180605,0x816018260187603,0x806058160181601,0x8061d81e1780e0b,0x80605806058063d,0x6c13b6bca382399,0x78de36eca38806f,0x1f3130bc6725ca3,0x0bc1714c888fc2f,0x19c170ac7f0bc8b,0x19c7f05c2c93c2f,0x9bc2f1626b05c17,0xb8c170527b0ac14,0x39b609fc9ef1b51,0xf1bc6f1b7007c40,0x3d8f91862e4b92e,0x3d8f63f911a18f6,0xf64a64b8763d8f6,0x358f13051e3d870,0x3f8f6224e64b8b1,0xaf78da8dc61d871,0xbb24e2324e1850d,0x5f0b21b24de378d,0x171bc131ec171fc,0x1702c0b04c7b05c,0x5302c087c2570bc,0x7305c149bc0b02c,0x0b02c08a0c13112,0xeed828ed7bc6d47,0xc6f1bc732027100,0x860a4698f8590fb,0x212582e0a68e084,0xf92d85e0b816058,0x160452605816163,0x261c4fe178293d8,0x8d80e1605811404,0x402324d7452e372,0xbc9724d7b97e5f2,0x4c131ec171fc5f0,0x2c5304c7b05c171,0x220ca2c2f05c0b0,0x128f05c1719c0b0,0x229302c0b14c131,0xc0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0xb60a7b5e51b39c2,0xbc675b7649c0649,0x82e3f8be1792e49,0x8f60b82e298263d,0x99e1782e0581609,0x82e058160581617,0x816058160988e0b,0x6a3718160581629,0x83c936c15368ca3,0x25c9378de36ec93,0x04c7b05c7f17c2f,0x02c0b04c7b05c17,0x02c0b0b2970bc17,0x04c4705c1702c0b,0x02c0b14c0b02c0b,0x3fc8e4bb5262c0b,0x39b763fc1e3fb66,0x0f83e3fbc63fbc6,0x078060180e3b8b6,0x07806018060180e,0x01806018060183e,0x0188e0980e07806,0x238f13380601806,0x1781e2d80601806,0x1d806058062383e,0xa36a39980605806,0x9387c93691576bc,0x2f25c9378de36ec,0x5304c7b05c7f17c,0x0b02c131ec1705c,0x0b02c2ca6c2f05c,0x1311c1705c0b02c,0x9f02c5302c0b02c,0x5e51b51ccc0b022,0x6e49cbe49b60adb,0xbe1792e49bc6f1b,0x2e0b8263d82e3f8,0x5e0b816058263d8,0x16298160585e678,0xa60988e0b82e058,0x16058a605816058,0x7daf0bda9406058,0x5e5b05e5f05db05,0x3c1f05de305de30,0x1c0300c0701c130,0x1c0300c0300c070,0x0c0300c2f00c0f0,0x0c0701c0300c0b0,0xdc0300c0302c030,0x0c0b02c0302c089,0x0c3b03c2f01c170,0x0c0b00c0b00c7b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0xb2e63c7e6db1aa8,0xb3663cbe63c0663,0x9160f83e63bc699,0x80e018060180e5f,0x916018060184e01,0x816018f60f85e07,0x81e018160181601,0x80601806618060f,0x806058066180601,0x806018060180e07,0x8160188e018f601,0x36d8d6860180601,0x31e0331d973119b,0x31de378d9b31007,0x00c072fc8b07c1f,0x1ec0301c0300c47,0x03c8b00c0300c47,0x00c0b00c7b07c2f,0x00c7b02c5300c0b,0x00c0300c0307c0f,0x00cc300ccf00c03,0x00c0311c0301c0f,0x00c4700c7b00c03,0xc6af300c0300c0b,0x0182ecba66c985e,0xf182f2d82f2d82f,0x0380e0981e0f82e,0x018060380601806,0x0181e0380601816,0x058060180601986,0x6181e1780e0b806,0x05806058063d806,0x038060580605806,0x01806018060180e,0x058060181601816,0x976355180605806,0x7f80c7f65c7f91c,0x7f78c7f99d3366c,0x0301c7716c1f07c,0x0300c0301c0300c,0x0330c0307c0f00c,0x0f16c0300c0300c,0x0302c0311c1f0bc,0x0330c0302c0302c,0x4700c0703c0302c,0x0311c0300c0300c,0x0302c0311c0300c,0x2e99b2617b1abcc,0xb60bcb60bc060bb,0x260783e0bbc60bc,0x0e018060180e038,0x1e0380601806018,0x160180601986018,0x1e1780e0b806018,0x06058063d806618,0x060580605806058,0x06058060180e038,0x160180605806018,0x960181601816018,0xed9707e3b07dfd0,0x7e5b07e5b07e001,0x8c0f07de307de30,0x5c0f03c1f03c04c,0x1c0701c0f03c0f0,0x3c0f0324f03c070,0x0c0303c0303c070,0xec0303c0f00ccf0,0xc0700c0b03c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0xb2e03c8e0fb1a08,0xcb603cb603c0603,0x81e03bc603bc603,0x8060183e0780601,0x801298060180601,0x81e018062380601,0x8014b806018060f,0x876018066180601,0x046018062380601,0x01e1301e3b07d8d,0x01e5b01e5b01e03,0x00c0f01de301de3,0x00c0300c0f03c03,0x0025700c0300c03,0x00c0302c0300c03,0xa6c0300c0301c0f,0x00c3b00c0300c00,0xc66bb00c0302c03,0x0180ecb80f1d83e,0xf180f2d80f2d80f,0x018060780ef180e,0x01806018060781e,0x038060180601806,0x018060180601806,0x018060580601816,0x9701e3b07d8d0e6,0x5b01e5b01e0301d,0x0f01de301de301e,0x0303c0f00c0300c,0x0096c0300c0300c,0x0302c0300c0300c,0x0330c0307c0f00c,0x0333c0300c0300c,0x0302c0300c3b00c,0x0f1d83ec661b00c,0x0f2d80f0180ecb8,0x0ef180ef180f2d8,0x060f81e01806078,0x06004be01806018,0x060f81e01806618,0x560180667806018,0x5d974ed930bd8d9,0x5e5b05e5b05e030,0x1c1303c1f05de30,0x0c0700c0300c070,0x1c1700c0302c030,0x0c2f00ccf03c2f0,0x0c0b00c0b00c0b0,0xbc0705c0302c0b0,0x2c0330c0333c0f0,0x4c0302c0302c030,0x0c0701c0302c0b1,0x2c0300c0302c030,0x2c0302c0302c030,0xc0302c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0xb2e4bc764bae280,0xbc639b364bc003f,0x83e2d83e4bbc64b,0x81e3b8ee0f8e995,0x81e0f81e0f81e0f,0x8ee0783e0783e2d,0x83e0783e0781e07,0x8b6444d60783e07,0x816078760781e07,0x8b6058a6078163b,0x4f6078160787607,0x22e105ad930bdfd,0x0bde30bd9b0be03,0x11c0f05c1f0bde3,0x01c0b03c7703c07,0x01c0701c0f01c0f,0x01c0703c0f03c17,0x03c0f05c0701c07,0x9bc0701c1701c0f,0x0ec0701c0705c14,0x14c0702c1f1ec0f,0x02c0705c0705c0b,0x3fc8e39b1a76c07,0x39b363fc063face,0x0f83e3fbc63fbc6,0x018060180e3b8b6,0x07806018060180e,0x01806018060183e,0x018260180e07806,0x238f13980601806,0x1781e1d80601806,0x23816298060583e,0x15806058061d806,0x836516f64c2f5c5,0x2f78c2f96c2f800,0x3303c1707c2f78c,0x0f01c0c91c0f013,0x1701c0701c0f01c,0x0701c0f0bc0f03c,0x0f03c0f01c0701c,0x170527b01c0701c,0x7b03c3b01c0701c,0x0b01c0b01c1707c,0xdb01c1702c5301c,0x0eca2e71d8e6c69,0xe6f18e72d9cf001,0x919b83e0f8e6f18,0x060380601806038,0x060f81e01806018,0x060180601801018,0x06018060180e078,0x06018761c4fe018,0x760f85e07876018,0xa60181601816018,0xbd8d3b601876058,0x5e0305d645dd930,0x5de305de305e5b0,0x0c0701c1303c1f0,0x0c0300c0700c030,0x020700c0f01c030,0x1c0700c0300c030,0x0c0300c0300c030,0x5c0300c0302c08a,0xec030ec0f0bc070,0x2c0b14c0302c031,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0xc28bdb2617b1ab2,0xbc60bcb60bcbe0b,0x8260783e0bbc60b,0x80e018060180e03,0x81e038060180601,0x816018060199e01,0x8060180e0380601,0x806018160453e01,0x8060780e0181605,0x80605816018063d,0x80601816058a601,0x5b3ad8060581629,0x97c9355d278bca3,0x25c9356e5b96c93,0x04c7b05c7f17c2f,0x02c5304c0b05c0b,0x02cdb33c2f05c0b,0x05c1702c5302c0b,0x02c0b02c5304c47,0xfeb4302c0b02c53,0x1ba9effa98cfa9e,0xf1bc6cda9f01a98,0x5f97e4597e8bbc6,0x1797e8b97e8ba2e,0x8b8fe3397e5f916,0x5f97e4597e3f97e,0x5f82e5f97e5f97e,0x95a565f916946a6,0x3ba5695a5151a56,0x3b97e458e9ad97e,0x5f82e3b97e3b97e,0xa197955979538ee,0x4c26d4f64d4c765,0xfb66d4f80d4f63d,0xbf1ed172adfb56d,0xbf45d14b5cbf0ac,0x132fd17452d32fc,0xbf2fcbf2fc2b2fc,0x2b04cbf2fcbf45c,0x2b4ad28b2d2b31d,0xbf1dd2b4a2bb2fd,0x74b3cbf0ac7704c,0x74b0cbf45c772fc,0xbcaccbcabc772fc,0x3e9fb269bbf2a8c,0x369bc069bb1e9a1,0xf6638a6fdbf69bb,0x7e0f99e07856038,0x569581e6380e3d8,0x7e0381e1580e09a,0xb60380e0398e038,0x8e0380e6383e679,0x0e0980e0380e039,0x8e0387e0f81e158,0x096d80e0380e039,0x3e396d6038096f8,0x3dff530a353dff5,0xdd6351d9b53e035,0x5cbf45cbf2fd177,0x5d14b1cbf2fc272,0xed1714cbf45cbf4,0x9cbf04cbf2fcbf1,0xfcbf2fc972fcbf0,0xac274acdf4ad2b2,0xdd2b3ed2b2fd2b4,0x9c74cacbf1dcbf1,0xfc772fc971dcbf0,0xcbf10cbcb8c772]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0xbf698148d5b22b2,0xb3699c0699b1e99,0x80e94696fdbf699,0x8063d80e63a5645,0x80695a567d80613,0x806098066180603,0xa51758060180613,0x9817f8060198603,0x80e218060180661,0x84e018260198601,0x5ce01806005ee01,0x8e4c5806005de00,0x7fd4f7fd4c2ad4f,0x58d4766d4f80d4f,0x452d32fcbf45dfb,0x45cbf2fcbf2fd17,0x04cbf04cbf2fcbf,0x4acbf4ad2b4acbf,0x4ac134acdf4acfb,0x45c772fc772fc77,0x04c74cbcbf1dcbf,0x2fc432f3031dcbf,0xd59385635ed675b,0xbdbf6dd93f13c06,0x5660615911a793e,0x3784e2f82615911,0x138216c616138f6,0x8b826098b97261e,0x138be098be158b1,0x098218f84e22636,0xff4c0b06cd91726,0xff4cdcf4ce034cd,0x074a35378de34cd,0x0301c034a2b74ac,0xc74ac0300c0304c,0xc0bec0300c0301c,0x2b37c0300c0330c,0x1309c0330c0731d,0xc31ec5f00cc300c,0x2300c1300c1300c,0x0300c0304c0301c,0x3300c030030700c,0x771ca2b00c13003,0x7701bfec7a705ba,0xf6ada7737a76e7a,0x5165a560f81e63b,0x1e0f99e0783e07a,0x3e0783e679b60f8,0x9e0781e945d6958,0xf6959be0f84e079,0x1e0782607826958,0x399383e6781e0f8,0x6e0781e06616078,0xdd9136607826066,0xce034cdff4c0b86,0xed5f4cdff4cdcf4,0xa2bb4ac074a3577,0x0c0330c0301c034,0x0c0301cc74ac030,0x0c0300cc3302ff0,0x0c134ac974acdf0,0x0c0301c2300c130,0x030f00c0300c033,0x0c130033b00c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0xbfe3e178ddb2316,0xbf6fdb363fc063f,0x80e3a6b63fbf63f,0x806038063a57e3b,0x646018060580609,0x801798060180602,0x8260180e1f80601,0x806018161380601,0x80601806238f189,0x8062380e3f87995,0x806238060984e2f,0x80609806058f629,0x80199806238262f,0x30c979157980609,0x66c9780dff63c94,0x13c977ec977edfb,0x03c74b3c7707c0f,0x07c0f07c5b03c1f,0x10c2307c0f07c0f,0x03c1f16c2b03c0f,0xc5c0f07c3f07c5b,0x16c0f03c0f16c88,0xcbc1f16c2717c0f,0x17c0f04c771ec3c,0x04c0ccdc0f16c13,0x3e188dfb2294c0f,0xfdb363fc063fbfe,0x3a6be3fbf63fbf6,0x038063a5863b80e,0x018062380623806,0x7b806018060264e,0x0180e1f80601801,0x018062384e0188e,0x018060188e3c636,0x018263b92e1e65e,0x006760188e098be,0xc870d916d601826,0xd70ae037fd8f0a0,0x630adfb0adfb0ad,0x07002b310c07033,0x0f00c0300c1300c,0xef00c0300c04b7c,0x0703c0300c13002,0x0300c0304c0304c,0x1300c130431f00c,0x1f25c0ccdc0304c,0x0304c2717c0304c,0x0304c031ec00cec,0x89b8c0304c1317c,0x0649c4e57ae8e3b,0x4e49af701b9649b,0xfe0984e0b8fe279,0x299f8263d8de0b8,0x16058162988e058,0x163782e26686058,0x11a3816058a6098,0xbd5472dbce16058,0x5dc324d6f24e032,0x5c0b13ca724d5b3,0xec6f05c7f04c0b0,0x5cc702c5302c131,0x2c0b02c0b11c0b0,0x4c0b04c0b05c4f0,0xc0b02c0b02c0b1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 1 (readPacked [0x076ffb1e90399c2,0xbf6fdb3691c0690,0x9568ba296ba2efd,0x8fe458fe458fe8b,0x691ab99e638fe29,0x916278fe2798e62,0x89e3f8a627911af,0x18f9b18f9a7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (chunkSafe Layer3.safe c6)) (appendSafe (chunkSafe Layer3.safe c12) (appendSafe (chunkSafe Layer3.safe c18) (chunkSafe Layer3.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c30) (chunkSafe Layer3.safe c36)) (appendSafe (chunkSafe Layer3.safe c42) (appendSafe (chunkSafe Layer3.safe c48) (chunkSafe Layer3.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c60) (chunkSafe Layer3.safe c66)) (appendSafe (chunkSafe Layer3.safe c72) (appendSafe (chunkSafe Layer3.safe c78) (chunkSafe Layer3.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c90) (chunkSafe Layer3.safe c96)) (appendSafe (chunkSafe Layer3.safe c102) (appendSafe (chunkSafe Layer3.safe c108) (chunkSafe Layer3.safe c114))))))
end Layer2
end Step130467Sens.B10
namespace Step130467Sens.B10
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x9965ba864596a8a,0x02e7da764195e7f,0x9867d9881806e7e,0x95e4598e7ba1e47,0x906479064797641,0x936419764196e45,0x0467e03e71a7627,0x89e419766da1808,0x04e4601e278ce41,0x97627a9e4405646,0x900179000d89e41,0x55d0332d034f4cf,0x2ecf74ed0330d03,0x3d0873e04c22cfb,0x3e03b3dcaf3dcaf,0x3dd1f3dcaf40cf7,0x0fd3818d5f3dcf7,0x12d1c1ad5740064,0x2ad3814cef3d06c,0x1dd5b4007010047,0x1607f3d07b3dd1c,0x328d19405c20054,0xb22d233dd1f2209,0xb22d0b4ed2722d4,0xb0dc9704c4f0ac5,0xf12c0710c131ec5,0x312c131bc0f1bc0,0x706c0701c4b1bc4,0xf33c0f12c0450c3,0x306c0701c0701cc,0xf0ec0f12c0709c1,0x701c4b01c0701c0,0x69d9d68ca5301c0,0x6a4026900968f9d,0x645a769d9d6939d,0x8c986e7386e2f85,0xe6789667956699a,0x6678861b99e6799,0xe6799e6799e6789,0x6679605386e0d91,0xe0d99e6799e6615,0x84f99e258361386,0xe0c1360d9985199,0xca34650199e0c15,0xc8b48cf747c8823,0xc8b42d3b49c8b52,0xc3725c1313c2b16,0xc4b01c4304c7b16,0xc4304c0703c6f03,0xc0703c0703c4b01,0xc4b0114b0dc1b01,0xc0701c0733ccf03,0xc3b18c4b04c1b01,0xc0712c0701c0712,0xaae81a2a80c0701,0xa900ba4681a8e81,0x8be9da769da4e81,0x9e64b9e0cb92e5f,0x90e798866f93e79,0x886438864b90e4b,0x92e5f9be4b90e4b,0x9ce3b9be499ce6f,0x92e2990e299e66f,0x92e218a0b592e29,0x17e4216e299285d,0x642]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x06027a3e7da8ada,0xa4e7da967da8e7c,0x9567832e9da769d,0x9e0c58f62d8be3d,0x8967812e7993e3d,0x8e63d8e63d8b639,0x8e6218e6218e62d,0x9a8658f6559a0d3,0x9a0619a6418e669,0x8f62d878d98e61f,0x2de398b61f8f067,0x8e06387e398861e,0x21d3b465298e069,0x52cf402cf743cf4,0x3cd3b4ed3b49cf7,0x1ccf32c18872cf3,0x17cf327c6f15ca7,0x1bc6f1bc731bcf3,0x36c6f10c6f10c6f,0x1bca733ccf33cf0,0x1bc3b33c8333c93,0x1bc3b1bc3b1c0df,0x35c3b1bc430e173,0x47a3276c6c38c6c,0x41a7641a4029a3e,0x41a766da4e41a96,0x37816398960d90e,0x9d816278162780e,0x218062180e258d8,0x0180e0181601806,0x0199e6783605806,0x058160184e0b806,0x0184e0180603876,0x018062180601886,0x5747c8f44619806,0x8352c8001c83410,0x1b21c8342d3b49c,0xc701c6f02c7312c,0x3f02c4f02c43131,0x4300c4301c4b1b1,0x4302c4f00c4300c,0x4300c4301c4b00c,0x03060e706c0b00c,0x43001671018700c,0x4f00c4300c2700c,0x4301c383ac0b02c,0xef00c2710c0300c,0x5e9da51d6c03000,0x6801aa00da602da,0x462e16e9da769da,0x98e18906b898623,0xee21886241e6278,0x3e201f84c1f62e1,0x262786087880802,0x36218488b890822,0x7c8f464ed880842,0xec8352c834805f4,0x1c834ecdb49c834,0x1c6f02c7312c1b2,0x0c0301c0302c030,0xe14702c4f02c330,0x0c4300c2701c4b0,0x6c0b00c4300c270,0x0c0300c0333ccf0,0x0c0301c3b02c0b0,0x0c4310c0310c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xa4033a3e71a2a8a,0xa7671a7671a900f,0x836419be9da7671,0x8166a1b60d9a0d3,0x8be098160d8160d,0x8160d91e6b83641,0x94e6b9260581669,0x84e69886059060d,0x83e0d8160588605,0x8107b816098160d,0x81613810bb81605,0x4806b55d3b464ed,0x58d3b58d4b52023,0x6acdf37d3b4ed63,0x37ccf33ccf340c8,0x37cd733ccf33ccf,0x33ccf33ccf2c0a7,0x24cdf17cd724ccf,0x10ccf09ccf10ccf,0x55ccc54cdc53ccf,0x3315c390f856ccc,0x8ca0333c245817b,0xa59b6860de8f9c6,0x9d9b6b19b6b19b6,0x059a63f8366fa76,0x03806058060399e,0x5599e0d81601806,0x01806018ee21998,0x679260d8be05906,0x018860184e6797e,0x018060383e05816,0xbf806018007f806,0x5f5157980613800,0x5f520274807347c,0x5f4ec5f4ed3b49c,0x1b0f1b306c3314c,0x0b06c0b09c4437c,0x1b0cc0b04c0b06c,0x0b02c3f02c1853c,0x0b06c2b06c3313c,0x0b0cc4c43c0b04c,0x1b29c285ac0b02c,0x0b09c1310c085bc,0x085dc0b0cc4048c,0xb69da329ec0b1dc,0x4ea5a9015a403ba,0xa69da769da769da,0x761d8786636e298,0x761d8761d87e1d8,0x760e138a98a60f8,0xc62587e15876118,0xd0898461d8461d8,0x50b58760f870821,0x7621840b98a62f8,0x709588093846138,0x656583e3b838bd8,0x2c4f5307b47d3b4,0xec4f4ed3b49c4f5,0x2c3f0bc182ec4f4,0x1c0302c0301c3b0,0x815706c0b00c030,0x2c0b00c0300c002,0x0c2710c0712c230,0x0c0309c4045c030,0x2c4f0216f00c006,0x0c2701c4b081730,0x017f00c271012f0,0x300c430]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 3 (readPacked [0xa083fa3e2fa226c,0xa769da4e27a9627,0x85e0d8a627a7627,0x8160180e1d8161f,0x836058060180e01,0x8060180601830ad,0x8060180e1181605,0x84e018060184e21,0x8960184e0589e01,0x84e018860184e03,0x4ed195e60188601,0x52d480bd2020d1f,0x4ed3b4ed3b4ed63,0x38c08341bf060bf,0x00c0700c0b00c04,0x060ac57c1b02c03,0x02c0300c7700c03,0x00c0060c0707c0b,0x10c00420ec46c03,0x06c5f0217700c43,0x0017c2cca70717b,0x1013300c2700c43,0x1a1168e6e300137,0x9398ea5a8e8d988,0x2d960e5a8685a86,0x358962d890c633e,0x3e320d58ae258ae,0xdb89616330d78ae,0x2a3762b8d6178b0,0x1890df890d185e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer2.safe c0) (chunkSafe Layer2.safe c6)) (appendSafe (chunkSafe Layer2.safe c12) (chunkSafe Layer2.safe c18)))
end Layer1
end Step130467Sens.B10
namespace Step130467Sens.B10
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x8380383613829b2,0x84e138461585001,0x8180c0a60802e13,0x01603826038100f,0x0181b8201980e02,0x8201e046018081c,0x050258082202021,0x1609812]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 10 2) := Layer0.safe 0 _ (by decide +kernel)
end Step130467Sens.B10
namespace Step130467Sens.B9
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x4f,0x5b,0x8f,0x97,0x9b,0xb3,0xd7,0x10f,0x11b,0x133,0x187,0x18b,0x19b,0x1a3,0x1b3]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 12 1 8 #[0xff]
def book1 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x2b,0x2f,0x33,0x37,0x39,0x3b,0x47,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x71,0x73,0x83,0x87,0x8b,0x8f,0x97,0x9b,0xa3,0xa7,0xab,0xaf,0xb3,0xc7,0xcb,0xcf,0xd7,0xe3,0xeb,0x107,0x10b,0x10f,0x113,0x117,0x11b,0x127,0x12b,0x133,0x137,0x143,0x147,0x153,0x163,0x167,0x187,0x18b,0x193,0x19b,0x1a3,0x1a7,0x1ab,0x1b3,0x1c3,0x1e3,0x203,0x20b,0x213,0x223,0x233,0x243,0x263,0x303,0x313,0x343,0x826984,0x82aa88,0x8638c0,0x1304010,0x1349618,0x1349650,0x164930c,0x1649344,0x1b2aa88,0x1e3ae90,0x1e3aeb0,0x2880008,0x2880014,0x2880040,0x2880048,0x2924828,0x2924830,0x2924860,0x2a28824,0x2eb2880,0x2fb6984,0x338aa28,0x369aeb0,0x39c7388,0x3ef3860,0x3ef38c0]⟩
def words1 : Array Nat := #[0xffffffff,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0xff00ff0000000000,0xffffccccffffcccc,0xffffffffcccccccc,0xffffffffffff0000]
def page1 := pageBank words1 11 13 12 #[(readPacked [0x3de2be2fe1fe17e,0x7df6fa5f65fe4ee,0xaff9ff8ff])]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x35,0x37,0x39,0x3b,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x69,0x6b,0x71,0x73,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xc3,0xc7,0xd3,0xe1,0xe3,0x103,0x107,0x10b,0x113,0x117,0x123,0x127,0x133,0x143,0x14b,0x163,0x187,0x18b,0x193,0x1a3,0x203,0x207,0x20b,0x213,0x223,0x243,0x283,0x303,0x403,0x826984,0x82aa88,0x8638c0,0x1304010,0x1304080,0x1349618,0x1349650,0x164930c,0x1649344,0x1b2aa88,0x1b69e38,0x1b69e70,0x1b6aa88,0x1e28824,0x1e3ae90,0x1e3aeb0,0x1e69b2c,0x1e69b64,0x2880004,0x2880008,0x2880010,0x2880014,0x2880040,0x2880048,0x2880828,0x2880834,0x2880860,0x2880868,0x2924828,0x2924830,0x2924860,0x2a28824,0x2b0d348,0x2b8d348,0x2eb2880,0x2fb6924,0x2fb6984,0x338aa28,0x33cb690,0x369aeb0,0x3945308,0x3945348,0x39c5308,0x39c7388,0x3eb2880,0x3ef3840,0x3ef3860,0x3ef38c0]⟩
def words2 : Array Nat := #[0xffff,0x33333333,0xffffffff,0x333300003333,0xcccc0000cccc,0xffff0000ffff,0xff00ff00000000,0xff00ff00ff00ff,0xff00ffffffffff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0xff00ff0000000000,0xff00ff00ffffffff,0xffff3333ffff3333,0xffffccccffffcccc,0xffffffffcccccccc,0xffffffffffff0000]
def page2 := pageBank words2 10 44 21 #[(readPacked [0xc0ff4005fc001fe,0x07fd0037e681af2,0x35e901bf440dfa0,0xff1816f8009fce0,0x79a0dbcb06fd002,0x8035f341a]),(readPacked [0x01f7a40d7d106be,0x11bd108de8046f0,0xaee6856700277a4,0xef482bba215dd00,0x5a417fc00bfd685,0x785fb342f]),(readPacked [0x82fda217ed00bf6,0x19f500cfa6866d4,0xd5f806efc833ea2,0x6f003ffa41abf10,0x7])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x2f,0x33,0x35,0x37,0x39,0x43,0x47,0x4b,0x53,0x57,0x5b,0x63,0x67,0x69,0x6b,0x71,0x83,0x87,0x8b,0x8f,0x93,0x9b,0xa3,0xb3,0xc3,0xe1,0x103,0x10b,0x113,0x123,0x143,0x203,0x826984,0x82aa88,0x1304010,0x1349618,0x1608004,0x1610004,0x164930c,0x1b24880,0x1b2aa88,0x1b69e38,0x1b69e70,0x1b6aa88,0x1e30824,0x1e3ae90,0x1e3aeb0,0x1e69b2c,0x1e69b64,0x2880008,0x2880824,0x2880828,0x2880830,0x2880834,0x2880860,0x2880868,0x2924828,0x2924830,0x2a08040,0x2a28824,0x2b0d348,0x2b2db68,0x2b8f3c8,0x2eb2880,0x2fb6924,0x2fb6984,0x338aa28,0x33cb638,0x33cb670,0x33cb690,0x33cb698,0x33cb6d0,0x369aeb0,0x36cb32c,0x36cb364,0x36cb38c,0x36cb3c4,0x379efb4,0x3840008,0x3860828,0x3945348,0x3965b28,0x3965b68,0x39c7388,0x3eb2880,0x3ef3840,0x3ef3860,0x3ef38c0]⟩
def words3 : Array Nat := #[0xffff,0x33333333,0xffffffff,0x333300003333,0xcccc0000cccc,0xffff0000ffff,0xff00ff00000000,0xff00ffffffffff,0xf0f0f0f0f0f0f0f,0x3333333333330000,0x3333333333333333,0x5555555555555555,0xccccccccccccffff,0xff00ff0000000000,0xff00ff00ffffffff,0xffff3333ffff3333,0xffffccccffffcccc,0xffffffffcccccccc,0xffffffffffff0000]
def page3 := pageBank words3 9 43 29 #[(readPacked [0x801c02bc00b01fd,0xe70581ae8038097,0x7a21e06bd10e035,0xde70302cf003813,0xb740260b7c00e05,0x6dd004034e80201,0x187a21c0d3ce0b0,0x987030f4838]),(readPacked [0x401611ba01107de,0xe008846f002c235,0x3802610bc012085,0x4e90704a7443827,0xbf801615ed30e09,0xb5e00705ee80002,0x2f7402617fb30e0,0x80705eb003c]),(readPacked [0xa41c16ad10e0bd6,0xa98805db4c382d5,0x6a41c18b510e0cd,0xde00006ff4c3831,0xf78026217c0100e,0x443])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x2d,0x33,0x35,0x43,0x47,0x4b,0x53,0x63,0x69,0x71,0x83,0xa3,0xd1,0x2880824,0x2880830,0x2880888,0x2a88880,0x2a88884,0x2a88890,0x2a888c0,0x2b8f3c8,0x3324880,0x33cb638,0x33cb698,0x36cb32c,0x36cb38c,0x38c0824,0x38c0828,0x38c0830,0x39c7388,0x39c73c8,0x3ef38c0]⟩
def words4 : Array Nat := #[0xffff,0x333300003333,0xcccc0000cccc,0xffff0000ffff,0xff00ffffffffff,0x3333333333330000,0x3333333333333333,0xccccccccccccffff,0xff00ff0000000000,0xffff3333ffff3333,0xffffccccffffcccc,0xffffffffcccccccc,0xffffffffffff0000]
def page4 := pageBank words4 8 22 36 #[(readPacked [0x0502dd00907015d,0x3dd00504039d000,0x00d09031e000050,0x05041d00b05049d,0x55d00d05041d00c,0x00a0705d500d070,0x07055500b0705d5,0x5dd00d07055500c,0x0090706560000a0,0x9065e]),(readPacked [0x09075d0000006fd,0x7160000807f500d,0x00009085ed0a090,0xd0a091e])]
def book5 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x1b,0x23,0x43]⟩
def words5 : Array Nat := #[0xcccc0000cccc,0xff00ffffffffff,0x3333333333330000,0x3333333333333333,0xccccccccccccffff,0xff00ff0000000000,0xffff3333ffff3333,0xffffffffffff0000]
def page5 := pageBank words5 7 7 36 #[(readPacked [0x03025500802011d,0x21500003025d004,0x00807021d807040,0x05045500006035d,0x6])]
end Step130467Sens.B9
namespace Step130467Sens.B9
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8360780e0781882,0x81e0d81e0b81e07,0x00c170314181e07,0x03c0706c0705c13,0x03c0705c1306c1b,0x0782601818b4c0f,0x038360381e0b82e,0x0381e0982e07836,0x1705c004660781e,0x0f03c0f05c0f03c,0x8301c0f04c0f05c,0x0e0380e0782e002,0x0e0382e0381e038,0x216980e03826038,0x0c1700c0703c070,0x2c0703c0301c170,0xc0701c0700c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 1 (readPacked [0x80e0180e07828a0,0x806078060182e01,0x60380e0180601]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe noNext c0) (chunkSafe noNext c6))
end Layer5
end Step130467Sens.B9
namespace Step130467Sens.B9
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8660781e2581972,0x836038180d83619,0x8660780e0380e19,0x81e0380e0780e07,0x946038060381e0d,0x81e1d81e0780e07,0x0cc0f031f581e03,0x03c0701c0301c1b,0x00c0f06c0703c33,0x03c1b03c1b0ac07,0x0046303c0f03c33,0x038060d8260d836,0x0d86e078060789e,0x0d8262781e03806,0x0d8661981e03806,0x0f0326d8360d89e,0x4301c0f0cc0f0ec,0x0703c3303c0703c,0x3b03c0303c3306c,0x3303c1b03c0703c,0x9b03c0c00c0f03c,0x1e4f8664780e503,0x1e518180181e4b8,0x0e078060d80e038,0x360380e03836038,0x6c3303c0f01c0c7,0x3c030cc1b00c0f0,0x3c3303c1b06c030,0xc0303c0f11c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x80e27836098015e,0x8060d81e0181601,0x8060381e0180601,0x806018060186e01,0x8060983e0d8ae07,0x80601826018061b,0x0cc3306c2b0630d,0x0600303c3308c0f,0x06c0f0cc4f06c0f,0x03c1b06c3f06c0f,0x0ac4306c2b08c0f,0x03c470cc1b10c1b,0x0657b03c0f0ac0f,0x0d80e0d8660181e,0x078660780e03866,0x0780e060260d80e,0x078360381e1d81e,0x13866078300580e,0x009160781e0781e,0x0f06c0f03c1b06c,0x0f01c1703c1b01c,0x0f06c0f01c1703c,0x0f0300f03c1b06c,0x00e6c0703c1703c,0x360381e078360d8,0x0e0780e0d81e078,0x1e078360d81e0d8,0x62f980e0781e138,0xcc330cc3703c1b0,0x3c4306c0f06c0f0,0x6c0f06c1f03c1b1,0xfc5303c0f0cc1b0,0x6c4306c3f0ac1b0,0x3c2703c0f0fc330,0xc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x81e0980e0d80968,0x81e0781e0381e19,0x81e1580e0380e11,0x80e0380e0781807,0x00e0781e0b85603,0x80e0b80e038460c,0x06c0f06c009b603,0x01c0f01c0701c07,0x01c0701c0706c17,0x06c0703c0701c17,0x01c070101301c07,0x0603118c0701c17,0x0d906199160602e,0x078160d8ee0c00e,0x01836038060d806,0x03806078160780e,0x5b01c649660780e,0x0b03c5f03c630cc,0x0f01c0b03c77030,0x0706c0306c0301c,0x0301c0b01c0f00c,0x0e043eb01c0701c,0x060d8060380e078,0x160380603836038,0x060380e03806038,0x56038080b80e038,0x1c0300c1b03c18a,0x3c0700c0301c1b0,0x1c0301ca300c070,0x0c0700c0707c070,0x1c2f06c07030170,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 4 (readPacked [0x8260180e07830f0,0x806018360180e01,0x80e018060180601,0x8080d8060180601,0x06c8701ca078603,0x03c9f0300f03c7f,0x01c0701c0f03c9b,0x02c0703c0701c07,0x0d8663441300c07,0x3d80e378080b808,0x018060d80e3980e,0x018060780601836,0x098060180601806,0x0725c0724c1b232,0x0728c0728c0404c,0x0300c0300c0703c,0x0b00c0300c0f00c,0xc0300c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6)) (appendSafe (chunkSafe Layer5.safe c12) (chunkSafe Layer5.safe c18)))
end Layer4
end Step130467Sens.B9
namespace Step130467Sens.B9
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x81e3181e078da30,0x0960d8761d87607,0x876078363b80e06,0x8760780e0780e03,0x81e0381e3780e07,0x80e0180e0381e03,0x8860781e0381ebd,0x80e038060180e07,0x8180181e0381e07,0x05d20ff60180607,0x0ad3800d7314d2b,0x06c2b0ad830ad47,0x06c3b03c0414c1b,0x03c0f08c0f01c0b,0x05c0702c1701c07,0x01c0701c0703c0f,0x01c1b03c0702c0b,0x01c1701c0701c53,0x4fa5637a41f4c07,0x4ba8e4ba764bae6,0x058761d8fe45b06,0x038d61d87603816,0x0380e0791e3f81e,0x078363b80e358de,0x0386e0380e0380e,0x0380e038760d81e,0x296360380e3780e,0x9306c9725d2306c,0x6714c6727c6703c,0x1b26c0f24c171cc,0x0f24c6710c6727c,0x9f06c2b03c9306c,0x0f05c0f25c1b28c,0x2b03c9303c9325c,0x0f25c1b0ec9b06c,0x0f1bc0f03c0f05c,0x3b06c5303cc306c,0x0f03c4303d7319c,0x415ec0f03c9703c,0x7607ae61da5603a,0x0607b0607a8e07a,0x0e0d8060180607b,0x0e0380e0181e018,0x360d81e0180e058,0x81f580e0380e038,0x6c0f31c3b29c074,0x0c0f60c0f37c0f3,0x3c0701c0706c0f6,0x1c0701c0706c1b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x9e61d9c603a4172,0x9fe0600e0799607,0x8060783607b0607,0x80e018360380601,0x80e0180e0180e07,0x80e0d80e0782e01,0x48c0f3f32180e03,0x33c1b40c6739c0f,0x02c1b60c1802c1b,0x01c030ec0700c0f,0x0ec0701c0303c1f,0x03c0b06c0701c07,0x03c3b06c0701c03,0x1d9de03ae9aec0f,0x0601e079ee07ade,0x0387e07986079fe,0x038060388e03836,0x0180e0780e01836,0x1f80e0380603836,0x0380e0d80e0180e,0x075e26d80e02026,0x0f2bc0f59c3b2ec,0x0f5ec0f60c0f5fc,0x0701c0306c0701c,0x0701c070101301c,0xf301c0701c0706c,0x76298361583614a,0x8e1d84607876298,0xce0d81e0c01e078,0x1e0d8560782e1d8,0x1e078360d88e0d8,0x36298362981e098,0x1e438180b8761f8,0x1e0b81e0981e158,0x5629836158a6418,0x1e2d8360d8a60d8,0x500f81e07856078,0x72f981e0981e158,0x9c1310c8714c330,0xac1f0400b1fc3f0,0x2c1f04c230ac3f1,0x7c2b04c1307c1f1,0x7c5707c3315c231,0x4c3304c1006c1f0,0xc130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x81ebf81e07852a8,0x83e0d8761d87607,0x87607836b780e03,0x8760780e0780e03,0x81e0381e0380e07,0x80e079fe0381e0d,0xa36018760783629,0x81e0381e2181e07,0x8364b80e0181e01,0x876078361580e07,0xa3e0780e0781e2d,0x01d20af60181e07,0x03ccf03d1b0ece7,0x03d8303cff03017,0x03c0f00c1b01c07,0x01c0301c0306c07,0x18c0701c1b03c03,0x31a41b8c0301c07,0x09a6e099fe1fa9e,0x038760bb0608036,0x0380e018060780e,0x1f806018060183e,0x01806018260380e,0x079160380601806,0x01806058060183e,0xf314d5705d20f06,0x830a01f0ad4347c,0x0c04c0706c1b0ad,0x0f08c0f01c1b0ec,0x0f01c0b01c0703c,0x0701c0703c0f05c,0x0f0ac0f05c1701c,0x0705c0701c6306c,0x768980e903eb01c,0x1ebf81e8581e978,0x0e0d81e6f81ebf8,0x0e0d8360780e038,0x6c296360380e038,0x1c671ac0f06c770,0xfc0f05c6714c672,0x3c6710c6721c1b1,0x1c1b0ac0f1bc1b0,0x3c1703c7706c8f2,0x4c0c0dc1b07c0f0,0x0c0c0ac670ec1b1,0x6c7726c0f03c0f1,0x6c2b26c8303c430,0x1c740bc1b0ec870,0x3c0f1dc0f05c0f1,0xc0f030230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x88e2582e3f8417c,0x8563b8560b88e43,0x8561982e118de2f,0x82e0b8861188813,0x8564188e1589e41,0x82e0b89e118462f,0x01d20af60b82819,0x03d470302b0ecd7,0x03d470300703017,0x01c0701c0f06c03,0x03c0701c1b06c0f,0x0bc0701c0706c07,0x37a41d6c0701c07,0x3ba8e3a05e43ab6,0x1f80e3ba8e2c036,0x038761d81e03876,0x0380e078ce2981e,0x038760d81e0980e,0x078863b80e0380e,0x0380e218760d8a6,0x17483c180e0385e,0x2b510200cc5356c,0x1301c2b51c2807c,0x0706c3b03c0706c,0x0701c0f03c2303c,0x0706c0f03c2b01c,0x170ac0701c0714c,0x070bc1b03c2b03c,0x414ac0701c1701c,0x8e01996019f603a,0x76039960399e03a,0x06018060180603a,0x06018060181e018,0x061780601806038,0xec6f48371806018,0xdc6f51c6b4fc6b3,0x1c3f01c6f4ec5b4,0x1c0700c0303c070,0x0c0300c0300c3f0,0xfc0300c0300c0f0,0xfc0f1dc0300c030,0xc0300c2f00c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xa660f9f60ba41c2,0xa7611a8611a8e7b,0x81e0380e0980e11,0x8060580e0380601,0x806078060180601,0x806098060f80601,0x8060981e1580601,0x122e58060185e01,0x2cc3b2fc0c10c0c,0x2ac1b45c1b41c1b,0x06c0700c0f02c1b,0x01c0306c0701c03,0x01c0701c0303c0b,0x03c0c0ec0701c03,0x758765b80e9061b,0x8b81e9781e5781e,0x0780e0581e6381e,0x038060d8060380e,0x038160380603836,0x038060380e03806,0x7d546038081f80e,0x1f0ec7f0ec2b0ec,0x7f03c1701c6b0ec,0x0702c071bc0f23c,0x1b1dc0f05c071ac,0x0701c0b01c6f03c,0x1b03c2b01d7701c,0x0701c1f01d6b0ec,0x070fc0701c6f01c,0x1b1fc0f05c971ec,0x0b01c431bd7303c,0x0411c0701c6f01c,0x1e7b876766bb01c,0x180181e8f818118,0x0e018060d81e0d8,0x1e038060180e0d8,0x0e018082b806038,0x06038060383e038,0x0e17836038181f8,0x3c190460380e038,0x1c1b01c0300c1b0,0xec0300c0700c030,0x1c1f01c0700c075,0x0c0701c0301c030,0x1c0701c0411c070,0x1c0c10c0301c3f0,0xbc0701c2f0ec1b0,0xbc0701c0701c071,0x301c071]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x8fe1d8561d8fa6c,0x82e038d61d83e1d,0x80e3781e478fe07,0x81e3780e0580e05,0x80e3780e0587603,0x81e1580ebb80e03,0x80e0f80eb58760d,0x80e1f80e0380e03,0x80e2181e0d81e0b,0x8de4980e0380e05,0x01d74cd60380e03,0x0302703ccb06ce3,0x03d7303d6f03cf3,0x01c0f01c0701c0f,0x01c0700c0b01c07,0x03c0301c0700c0b,0x01c070104f01c0f,0x03a415ec0301c0b,0x06056079960d9c6,0x07ae6079e607a36,0x0380e0380e0381e,0x03806038060780e,0x1780e0381e07806,0x6f483ad8060380e,0x740bc774fc7f54c,0x1b06c775cc5b3fc,0x0703c6711c0f01c,0x0701c0f03c4303c,0x0701c1b03c0f01c,0x0f10c1701c0710c,0x0701c4306c0f11c,0x8e9070b01c070bc,0x281982e9983ea40,0x0e0d82eb982e798,0x0e018060980e038,0x060180601816038,0x060180603808278,0x760380601816018,0x060580601826060,0x6cbf01d78a06018,0x3d6703d6303cb30,0x1c0f03d6703cd30,0x1c0413c0700c070,0x1c0f01c0700c070,0x300c0702c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x9f6039c60da414a,0x9c6039ce039ae03,0x8060380e03a5603,0x806018360380601,0x806018060380601,0x48371806018061b,0x56c6f3ec6f54c7f,0x06c6f4ac6353c6f,0x00c0301c0f10c1b,0x00c0300c0703c43,0x00c0300c1b03c03,0x1fc0f00c030fc03,0x00c3700c030fc1b,0x77a9615a41c2c03,0x0baae0bab60b9f6,0x038160d80e0ba56,0x0380e058060180e,0x0780e0180601806,0x058060180615806,0x1b81e1580e01806,0xd18060181601806,0x0410c0412c3b2d2,0x0743c075fc072bc,0x0f0fc0306c0748c,0x0300c0300c1b00c,0x0300c0300c0300c,0x030005300c0300c,0xee039e60d9d9aec,0x46039fe0206e039,0x1e0381e0398603a,0x160180601806018,0x160180601806078,0x060780601806018,0x1601806000ae018,0x7c1b2e2a9806018,0xec075fc072bc075,0x3c075ec0760c075,0x0c0300c0300c030,0x3c0300c03000570,0x0c0b00c0300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 1 (readPacked [0xa1603ad60da210e,0xafe03afe03a4e03,0x8060181e03a4603,0x806018060181e07,0x18060180601]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c6)) (appendSafe (chunkSafe Layer4.safe c12) (chunkSafe Layer4.safe c18))) (appendSafe (appendSafe (chunkSafe Layer4.safe c24) (chunkSafe Layer4.safe c30)) (appendSafe (chunkSafe Layer4.safe c36) (chunkSafe Layer4.safe c42))))
end Layer3
end Step130467Sens.B9
namespace Step130467Sens.B9
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xb762fa6e0bb3b02,0xb9617b9e17a5801,0x85e0f85e17b3e17,0x886078fe0213e0f,0x84e0782e038160f,0x82e2780e0381e07,0x81e0381e0b80e05,0x8160580e0380e03,0x80e2f80e0f81e03,0x8160380e0580e03,0x80e0381e0780e05,0x8280380e0380e0b,0x80e058160380e0b,0x6fcd74cc7f675c9,0x74cc36acc34acc3,0x0bc4324cc367caf,0x10c4301c0b02c43,0x2dc9303c1701c7b,0x02c7f13c0701c0f,0x01c0f01c0f05c07,0x05c070ec0701c07,0x01c0701c4307c0f,0x01c4702c0701c07,0x01c0b02c0703c1f,0x1fcbc02c0701c07,0x1791c6ac0701c07,0x0f98661b3e0f986,0x3b9ae3b9ae0797e,0x0797e0b9063b8be,0x3b9ae0f986659d6,0x0f9860797e3b896,0x799ae0f85e0797e,0x3d81e0b81e6183e,0x0b83e6181e5f980,0x0b83e0783e1781e,0x3f81e0781e0b81e,0x2f81ee383e7f81e,0x2581ee18ee2183e,0x4181e0781e0781e,0x17a066981e3f826,0x9d83e3d8866b83e,0x0b8266381e43986,0x6181e0981e6181e,0xa381e619f80781e,0x8f673e981e0981e,0xd36b00f70cdf69c,0x2722d9f74cd36cc,0x5f35cc305c8317c,0x2f30c9b0bc1720c,0x8f05c8323c272fc,0x1705c272fc2f0bc,0x1317c2f0bc1713c,0x1705c8f05c17170,0x7623a2ecfb3a76c,0xa609aa609a9e09a,0x0e0380e09ba609b,0x460380e01806038,0x080b80601806018,0x060180601806078,0x16018060380e018,0x060180601806058,0x061180e0b80e0b8,0x060580605806118,0x947580605806058,0xcc0f48c0f70c436,0x0c0f74c0f74c0f6,0x7c0700c0700c1f0,0x1c0301c03010ab0,0xfc0301c0b01c070,0x1c0707c1f01c0f2,0x0c0700c1f01c070,0x1c0404c0700c070,0x2c0701c3300c070,0x301c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0xa766bb4e3fb3abc,0xba661aa661a9e61,0x8fe2180e61b3e57,0x80e21886078fe03,0x80e0381e5b92607,0x81e0381e3f80e3f,0x81e0380e0380e03,0x80e0380e038860f,0x926078fe0b80e03,0x816038fe218460f,0x8fe0991e0382e03,0x6d6038160386603,0x51d4717da705d9d,0x0bdd30bdb30bdaf,0x03c0707c070bd9f,0x09c0f01c0b07c43,0x01c1701c0703c0f,0x01c0703c0703c17,0x03c1701c1701c07,0x01c0717c0707c0f,0x05c1701c0705c07,0x0cc1f08c0f0bc0f,0x02c0705c0702c07,0x05c2323c0705c07,0x6fa2e47b399ac07,0x69aa669a9e9da36,0x6182e2f84ecfa3e,0x619361782e2f9ae,0x0b8be0b84e5f85e,0x1785e0b82e0b97e,0x0b82e0b8b80b8be,0x074ccfb6757982e,0xff73cff4acff58d,0x4332dd374cff5bc,0x4301cbb08c430bc,0xcb03c1701cbb10c,0x0702c0701c0f3cc,0x0701c0f01c0f05c,0x1f01cbb2fc0701c,0x0701c232fc0710c,0x1701c7b01c0701c,0x0701c0703c1f03c,0x0701c0406c0701c,0x6e7fb3e7fadabcc,0x1e81a5e81ae685a,0x7661906e9a3e81b,0xee3b9ae0f84e3b9,0x2e3b8ee0782e238,0x7e0f82e07976619,0x1e0f9e66b83e079,0x1e0f82e07816078,0x1e0781e0f81e0f8,0xfe0f82e07816078,0x1e0783e2183e078,0x260603e0781e078,0xfdbb41d5f3edc57,0xfd6f3fdcf3fd673,0x0ccb2fca767d273,0xfcab10c4303c171,0xcccb03c1701cbb2,0x5c0702c0701c0f3,0x1c0701c0f01c0f0,0x7ccb01cbb2fc070,0xfc0708c072fc430,0x1c4701c0701c072,0x1c0703c1f03c170,0x9c0408c0701c070,0x301c040]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xb960f9fe7f9a44c,0x9ae3ba0e0f9fe7f,0x99e3b8be3ba0e3b,0x9fe81b76079f625,0x9f63b8963ba0e0f,0x85e079f60f98607,0x81e7f83e89a0e0f,0x83e6181e5f81e0b,0x83e0783e1781e0b,0x81e0781e0b81e0b,0xa066f81e7d9feb7,0x8ee3d8868383e7f,0x9fe6d81e7f9fecb,0x81e0981e7f81e25,0x81e5f81e0981e09,0x83e1781e5f83e61,0x81e0b81e3383e21,0xb36060660781e07,0x17d598160782607,0x0b02b0bd400cd77,0x07c2f07c2f0bd9f,0x07c430302301c27,0x03c2703c1701c0b,0x05c0702c0701c0f,0x01c0703c0f05c0f,0x07c2303c2f01c07,0x01c1701c5f01037,0x01c0b01c1701c0b,0x03c170bc8f01c0b,0x01c071bc0f03c2f,0x05c140fc0701c17,0xcfb39d6c0702c07,0x1ba86bfb0631ab6,0x138be1fba61a05e,0x0b82e118880f8a6,0x278160582609856,0x05826098360b82e,0x0b87e0b81605816,0x058101d8260986e,0xfb6753d81605836,0xff4bcff65d074dc,0xd374cff5bcff73c,0x0f2fc072fc4310d,0xf332c0f01c4310c,0x0703c0701c0703c,0xc301c0701c0703c,0x4308c1f32c0f2fc,0x0702c0702c072fc,0x0f07c0f01c0702c,0x3701c0701c0701c,0x7b01c0b01c6f010,0x26b788e9b8decea,0x2ee9826c7826978,0x1e0380e2182ee98,0x061180e03806018,0x060380601806018,0x0e0180601806018,0x060581601806038,0x160407601806018,0x460795e0382e018,0x160181601846018,0x160583601816018,0x7d3705d9d726018,0xbdcf0bd2f66d631,0x7c1f0bdcb0bdd30,0x1c1f10c0c09c070,0x1c0703c0f09c0f0,0x1c0f01c0f01c0b0,0x5c0705c0701c070,0x5c0701c0f03c0f0,0x5c140fc0701c070,0x3c2f03c1705c070,0x1c0b01c6f07c230,0x1c0b01c0b01c170,0x301c1702c1b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0xb0e59b2647b399a,0xaa6e7b1e4fb16d5,0x946178fe178be4f,0x85e438d61782e2f,0x8be1785e0b84e3f,0x85e1782e0b8b821,0x82e0b82e0b84e25,0x6ad0764cfb674ed,0x73cff73cff62cff,0x01c0f01db354cff,0x32c0f01c4310c0f,0x03c0701c0703cf3,0x01c072fcbf10c1f,0x32c0f0bc0705c07,0x05c072fc4317c1f,0x03c1f0304301c07,0x01c0701c0701c07,0xcea5301c1701c33,0xc590ed5946c98fe,0xd590ea98cec790e,0x2181e0381e0390e,0x078ee2f81e03886,0x2183e0780e0380e,0x038960380e0380e,0x2584e0783e07896,0x0b80e0380e0380e,0x2f81e2585e2d80e,0x0b80e258862f83e,0x6580e0b80e1980e,0xab61c5f64c17675,0x2f6cc2f73c2f62d,0x0f01c0f01c2f73c,0x0f09c0f01c1f10c,0x0f0bc0701c0703c,0x0701c5f01c1f03c,0x0f03c1701c1701c,0x0701c1701c0703c,0x5b01c1701c1705c,0x5f03c2f03c170bc,0x1701c7f01c3307c,0x1ece7d301c1701c,0x3ed808825966a59,0xae1393ed8050179,0x2e2f9464382e2f8,0x4e3f85e438d6178,0x9e2f85e1786e0b8,0x5e2d93e0b82e2e0,0x4e240a61785e398,0x2e0a0ae0b82e2d8,0xfc975ec8f673ad8,0xbd4350c9b6cd3f4,0x1c1709c5709c9b6,0x4c4f09c1708c7b2,0x4c2f04c231ec230,0x4c1315c2016c230,0x8c1315c2726c130,0x4c1018c231105f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xa567bad67db3a76,0xa567da5e7db167b,0x80e5d80e91a9e7d,0x80e018060181e03,0x81e018060180601,0x806018f65d80601,0x976079860182601,0x826018260184601,0x806018060380601,0x806018002d80601,0x6753d8060980619,0x62c7b4ac7b5ac7f,0x4ac7f53c674bc7f,0x03c0701c4701c7f,0x00c0301c0300c03,0x00c0303c0300c03,0x01c0300c0300c03,0x00c0311c2300c03,0x00c0300c471e05f,0x00c4703c8700c13,0x04c5700c1300c23,0x00c1300c3300c47,0x95846b582eceaf3,0xd784e9784ec5a56,0x038260384e9784e,0x03806018060780e,0x078060180601806,0x098061180601806,0x0180e1380601806,0x080c60180601806,0x098060982601826,0x118060981e17806,0x098063d80619806,0x19806098262b806,0xc011cc34fcd7556,0x4324cc0030335fc,0x4308c4324c430bc,0xb724c0f05c071ec,0x7b01c0b01c7f03c,0x0f07c8703c1701c,0x0701c0702c071fc,0x4307c0f0bc0428c,0x0701c0708c0420c,0x8f01c4701c071fc,0x0f07c9303c1730c,0x0702c0712c7c21c,0x070107301c071fc,0xde6b93e6b9da6cc,0x1e5f9c66b92e6b9,0x7e73986879de619,0x864797e4197e419,0x7e4197e419865f9,0xfe699f6e397e5f9,0xf6679f6db9ae819,0xfe5397e3f97e7d9,0xfedf98649986478,0xde3f97e3f97e418,0x0d314065e0ee5e0,0x3d9b03dab03d2b1,0x3c1f0300303d470,0x1c1f01c0300c1f0,0x9c0300c0700c030,0x1c2301c0700c042,0x0c0701c0301c030,0x1c0701c041cc070,0x1c0c1ac0301c470,0xfc0701c3310c1f0,0xfc0701c0701c071,0x301c071]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0xa7e4baa837b39d6,0xb86bbb064609647,0x8ae0b8fe1392647,0x8262782e3f8263d,0x826120fe0581609,0x8160589e0581611,0x826098ae0b91e25,0x816041160581627,0x4ad034ccfb71579,0x6ecff58cff61cff,0x01c1f07dc346cff,0x03c0703cf330c0f,0x12c1701c0703c07,0x01cbf07c0f30c0f,0x20c0712c0701c07,0x13c072fc1f2fc23,0x02c0702c072fc0b,0x01c0f03c0f01c07,0x0108f0107f01c07,0x9ec0702c0712c07,0x7fa5681a667db3a,0x7fac67fb2e7fb56,0x0780e0f83ee1a76,0x0381e0381e79986,0x5f80e5f80e0381e,0x0380e0383e0781e,0x079860797e1380e,0x038160397e0f846,0x0780e0381603816,0x4180e0380e0781e,0x0580e1980e03808,0x934cc7f6758d80e,0x675bc876ac874ac,0x1f07c876fc874ec,0x0703c7714c0f01c,0x0701c0703c0703c,0x0701c0707c0f03c,0x0f03c4b01c4b01c,0x7c21c0701c0703c,0x4b05c0701c0712c,0x4b07c2303c5303c,0x4f01c0b01c0b01c,0x0b01c3301c4b02c,0x46980eeceaf301c,0x2eb182ec382e958,0x0e0f82edd82ea38,0x06018060980e038,0x1e0180601806038,0x06018060180e021,0x060380e01806058,0x160180601816018,0x060581601816041,0x06098183380e258,0x060580605806118,0x060581627806058,0xed5755c9f673ad8,0x9d5b56c8f52c8f5,0x5c1713c9309c8f6,0xec1705c4f04c7b0,0x4c2f05c0b02c131,0x2c0b13c0b02c2c2,0x4c4425c1723c170,0x2c0826c0b02c4f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0xad67da6681b3a76,0xa667da6e7db267d,0x97e0f83ed3a2e7d,0x80e018060180e07,0x83e078060180601,0x80601806019765d,0x9760f9960782e01,0x816018160181601,0x806018060381e01,0x806018004980601,0x6753d806058061d,0x64c7f5ac7f4cc93,0x4cc7f69c6f4dc7f,0x01c0f12c1f07c7f,0x00c0301c0300c03,0x00c0307c0f00c03,0x01c0f00c0300c03,0x00c0300c0311c13,0x00c0300c471e097,0x00c4707c9303c17,0x02c4f00c0b00c0b,0x00c0b00c3b00c47,0xb5a669985eceaf3,0xd382e9b82ec982e,0x0583e0382e9b82e,0x03806018060380e,0x0780e0180601806,0x058060180617806,0x018060380e01806,0x041360180601816,0x0b8060581601816,0x3d8061d81e1780e,0x058060580605806,0x958060581627806,0x0416c0420c1c242,0x0406c040dc0413c,0x0300c0703c0404c,0x0300c0303c0f00c,0x3b00c0300c0f00c,0x204a6e300c0300c,0xf8298f82f8f8439,0x3e0f8f8058d81d8,0x9601806038ee298,0x06018060180e078,0x06018060183e078,0x3e078a601806238,0x060187601806238,0x807022c2c263858,0x1c140fc1415c141,0x1c0704c0f07c140,0x0c0701c0b00c030,0x0c0f01c0300c030,0x0c0b00c0300c2f0,0x0c3b03c0705c030,0x300c0302c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 2 (readPacked [0xace7dac681abae4,0xb3e7dade7db9e7d,0x9860f83ee3a4e7d,0x80e018060180e79,0x81e618060180601,0x97601976019760f,0x806238060180601,0x9765d83e5d85e41,0x9760589e0197601,0x81e018160181601,0x806018060180603,0x88e018005380051,0x27d90dc60181601,0x23da323d881ed87,0x0bc9323d9f67d8f,0x02c131ec171fc57,0x05c0b02c7b02c2f,0x02c0b02c2c2ac2f,0x02c1311c1705c0b,0x02c0b02c4f20c0b,0x3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (chunkSafe Layer3.safe c6)) (appendSafe (chunkSafe Layer3.safe c12) (chunkSafe Layer3.safe c18))) (appendSafe (appendSafe (chunkSafe Layer3.safe c24) (chunkSafe Layer3.safe c30)) (appendSafe (chunkSafe Layer3.safe c36) (chunkSafe Layer3.safe c42))))
end Layer2
end Step130467Sens.B9
namespace Step130467Sens.B9
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xa6e6fa66bfaf9b8,0xa7665ab665aaea9,0x9a65d9762b986bf,0x85e5b90e1b97629,0x836639701184e57,0x8ee0d8365783629,0x836280262985e1b,0x36d817760d8360d,0x31d8b31d3c02d8f,0x13c8b08c735fd97,0x13ccf2cce705c6f,0x2cc830ac7705c6f,0x1bc742bc232ac2b,0x05c2b05c2b1dc17,0x2ec170fc1705c23,0x05c4c05c4f0ac2b,0x14c2b22c1705c17,0x1dc232bc6806c2b,0x03c171dc1706c17,0x06c1407c171dcb8,0x19abe91a9ad0c17,0xbfafe8db268da88,0x87986279162798e,0x0b95e27a3e8805e,0x8785689986158ee,0x0b8563b82e37846,0x6382e0b8460b856,0x6da181f89e29856,0x0d82e0d82e5da1e,0x3b82e3782e0d82e,0x0b8462d85615856,0x0a08e0a06e0b82e,0x4f5fd7cdc60b836,0x7732d4759d6b37d,0xd715cdb65d3b32d,0x870dcbb14cd00ac,0x3706c272bc2f2dc,0x1b06c2706c2f06c,0x2410c2f0bc371dc,0xe30603b06c1b06c,0x0eb7a0ebd9debe6,0x16adb26bb9feb9b,0x3e819163b91641b,0xce459d6519163b9,0x9e4f98e45896419,0x10258963b9766c0,0xee25900299162f9,0x8cef5f3718e82b8,0x1cfb5cd4350cf75,0x0c9b20d3f55d475,0x0c731fce33ac772,0x1cb71fc731fc732,0xcc472f0631fcb73,0xf0671fc4720c4b1,0xc701ac7017c471]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0xb0e95a8697a92d0,0x9e005aa019ace95,0x8fe679e66791667,0x9e6598ee559c667,0x956379567396693,0x966559663b95637,0x956559563795637,0x99e8ba2663a1855,0x95687a1e5fa1841,0x9663b8d64795635,0x956378d0439663d,0x0ee540de3595635,0x3dd481cd7cdc654,0x57d6b3bd6f3bd43,0x1dce720cf363d37,0x1bc771bc7338c9b,0x2dcc01fc6f1bc73,0x24c6f0fc6f2bc7f,0x0fc6f0fc7311c77,0xbe6e31b08b1b07b,0xbd9deb1a96a59fe,0x41b0699a9ea79de,0x399c63b8ee4b9e6,0x378de398de3b8de,0x3795e6212663896,0x3812e3b8963787e,0x4d8d84787e3787e,0x6c1ec88233ad8d8,0x340ec7416c74170,0x6b11c2b1ec74030,0x1705c3f04c6705c,0x2b05c0b02c1319c,0x0b0fc0b02c2827c,0x3828c1705c4b02c,0x0829c0b02c3f04c,0x1841a28489db02c,0x181fa1827a1831a,0x3e0e02809a1813a,0x060180603a16598,0x1e0180601806038,0x06018065394e0f8,0x3e1581e59806018,0x060580605806538,0x060180e07806058,0x060013e01806018,0xf60181601866018,0xa0671a0871e0954,0xa01b160431a0531,0x8c4307c1f1a0071,0x0c0700c0300c071,0x0c1f03c0300c030,0x3c0300c0300c030,0x0c0300c3b04c070,0x0c030ec6428c030,0xec1f0ac0f10c030,0xfc0302c0302c030,0x2c030cc030ec0b0,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 1 (readPacked [0x0d03a11614132bc,0x03e0a08e0a0ae0a,0x8260783e0a0060a,0x80e018060180e03,0x81e038060180601,0x816018060185601,0x8060180e0380601,0x810538060180605,0x82e018160580605,0x8ce018660785603,0x816018160181601,0x6018160587e01]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer2.safe c0) (appendSafe (chunkSafe Layer2.safe c6) (chunkSafe Layer2.safe c12)))
end Layer1
end Step130467Sens.B9
namespace Step130467Sens.B9
open Step130467Sens Step130467Sens.SixInputPrefix Step130467Sens.SixInputCompact Step130467Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x0280c03e1c041b8,0x0000401e1802618,0x826178360b86802,0x81e058260581e15,0x8481582e1181605,0x82603816018160f,0x04e018160181817,0x60406604]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 9 3) := Layer0.safe 0 _ (by decide +kernel)
end Step130467Sens.B9

namespace Step130467Sens
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SixInputPrefix MorningSuffix
def witness : Circuit := ⟨[⟨.and, [3, 5]⟩,
  ⟨.or, [0, 2]⟩,
  ⟨.not, [2]⟩,
  ⟨.and, [8, 5]⟩,
  ⟨.or, [9, 1]⟩,
  ⟨.and, [10, 6]⟩,
  ⟨.and, [1, 7]⟩,
  ⟨.or, [10, 7]⟩,
  ⟨.and, [12, 4]⟩,
  ⟨.or, [14, 11]⟩,
  ⟨.or, [4, 13]⟩,
  ⟨.not, [15]⟩,
  ⟨.and, [17, 16]⟩], 18⟩
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (3474299510240837374 : Nat).testBit (tableIndex x)) 13 := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, witness]
theorem lower (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => (3474299510240837374 : Nat).testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have eq : ∀ r : Fin 64, (3474299510240837374 : Nat).testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (eq i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  have fit : (b ≤ 10 ∧ u ≤ 2) ∨ (b ≤ 9 ∧ u ≤ 3) := by omega
  rcases fit with fit | fit
  · exact B10.final ⟨b,u,fit.1,fit.2,run⟩
  · exact B9.final ⟨b,u,fit.1,fit.2,run⟩
end Step130467Sens

end PEqualNP.Outside.V_meta_130467__k13_aux

theorem PEqualNP.Outside.V_meta_130467__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3474299510240837374 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3474299510240837374 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_130467__k13_aux.Step130467Sens.upper, PEqualNP.Outside.V_meta_130467__k13_aux.Step130467Sens.lower⟩
