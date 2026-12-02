import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_130264__k13_aux

def readPacked : List Nat → Nat
  | [] => 0
  | w :: ws => w + (readPacked ws <<< 60)

namespace Step130264Sens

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
def target : Nat := 1085155307816548864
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
  | k+1, v => if v == 0 then [] else dictionary[v % 256-1]?.getD 0 :: extras dictionary k (v/256)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 8
  let xs := wordsFor roots ((code/8) % 64) ++ extras dict 8 (code/512)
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
private theorem rootCert : Matrix.binateClique roots [14757395258967641292, 18446462603027742720, 18446744069414584320] 7 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 7 u).words [14757395258967641292, 18446462603027742720, 18446744069414584320] (rootState 7 u).bin = true := rootCert
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 9) (xs := [25, 57, 61]) run (by decide)
    have drops : successiveDrops target 9 [25, 57, 61] = 2 := by decide
    rw [drops] at bound
    by_contra! small
    have power : (2 : Nat)^u ≤ 2^(1 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
end MorningSuffix
end Step130264Sens
namespace Step130264Sens.B10
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x1679c30,0x1924830,0x19248a0,0x1a6d924,0x2ea20c0,0x35c514c,0x3de5924,0x3e79c30]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 12 1 9 #[0x1fa]
def book1 : Codebook := ⟨[], #[0x4b,0x53,0x65,0x67,0x8b,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xc5,0xc7,0xcb,0xd3,0xe5,0x10b,0x113,0x117,0x123,0x12b,0x133,0x143,0x145,0x14b,0x153,0x183,0x185,0x187,0x18b,0x193,0x1a3,0x1c5,0x1c9,0x20b,0x213,0x223,0x243,0x245,0x293,0x2a3,0x303,0x313,0x323,0x343,0x389,0x1679c30,0x1924830,0x19248a0,0x1a6d924,0x1a79c30,0x1c30824,0x1c308a0,0x2ea20c0,0x2eaa2c0,0x2eb34c0,0x2f2c34c,0x34c20a0,0x35c514c,0x36c924c,0x3cb2e38,0x3de5924,0x3e79c30,0x3f79c30]⟩
def words1 : Array Nat := #[0xffffffff,0xffff0000ffff,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffff000000000000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000]
def page1 := pageBank words1 11 33 15 #[(readPacked [0x13f41fe82fc83f9,0x23f43fe86fd0bfa,0x33f45fe8afd13fa,0x43f47fe8efd1bfa]),(readPacked [0x53f49fe92fd23fa,0x63f4bfe96fd2bfa,0x73f4dfe9afd33fa,0x83f4ffe9efd3bfa]),0x39f2]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x15,0x17,0x1b,0x23,0x25,0x27,0x2b,0x33,0x43,0x45,0x47,0x49,0x4b,0x4f,0x53,0x61,0x63,0x65,0x67,0x6b,0x83,0x87,0x89,0x8b,0x8d,0x8f,0x91,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xc3,0xc5,0xc7,0xc9,0xcb,0xcd,0xd1,0xd3,0xe1,0x103,0x107,0x109,0x10b,0x10d,0x10f,0x111,0x113,0x117,0x123,0x127,0x129,0x12b,0x133,0x143,0x147,0x149,0x14b,0x153,0x161,0x163,0x183,0x185,0x189,0x18b,0x191,0x193,0x1a1,0x1a3,0x1c1,0x1c3,0x1c9,0x203,0x207,0x20b,0x213,0x221,0x223,0x243,0x245,0x249,0x283,0x285,0x289,0x291,0x2a1,0x2c1,0x303,0x309,0x311,0x403,0x75d4c0,0x75f4c0,0x1124830,0x11248a0,0x124d124,0x124d924,0x14c20a0,0x155d638,0x155d6c8,0x1679c24,0x1679c30,0x1679c38,0x18a0824,0x18a0830,0x1924830,0x19248a0,0x19248a4,0x1924a30,0x1924aa8,0x192514c,0x192ca30,0x192ca38,0x192caa0,0x192caa8,0x196daa8,0x1a6d924,0x1a6d92c,0x1a79c30,0x1c30824,0x1c308a0,0x1c30a24,0x1de5924,0x2ea20c0,0x2ea21c0,0x2ea21c4,0x2ea22c0,0x2ea22c8,0x2ea24c0,0x2eaa2c0,0x2eaa2c8,0x2eb34c0,0x2eb34e0,0x2eb3ce0,0x2f2c34c,0x2f2e34c,0x2f3c74c,0x2fa20c0,0x2fa61c0,0x2fa61c4,0x2fae34c,0x2fb74c0,0x2fb75c4,0x34c20a0,0x35c4124,0x35c5124,0x35c514c,0x35c555c,0x35e5924,0x35e592c,0x36c924c,0x36ca2a0,0x375d4c0,0x375d678,0x375dc30,0x375f4c0,0x3cb2e38,0x3cb2ea8,0x3ce18a0,0x3db6f2c,0x3de5924,0x3de5c30,0x3de5d34,0x3ded924,0x3e7964c,0x3e79c30,0x3e79c34,0x3e79c38,0x3e79d30,0x3e7bcb0,0x3eb34c0,0x3f6d924,0x3f79c30,0x3f7dd24,0x3f7dd34,0x3fed924]⟩
def words2 : Array Nat := #[0xffff,0x33333333,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000,0xffffffff,0x333300003333,0xaaaa0000aaaa,0xcccc0000cccc,0xf0f00000f0f0,0xff000000ff00,0xffff00000000,0xffff0000ffff,0xffffffffffff,0xff00ffffffffff,0xffffff00ffffff,0xf0f0f0fffffffff,0xf0fffff0f0fffff,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaa88aa88aa88aa88,0xaaaa000000000000,0xaaaa0000aaaa0000,0xaaaaaa00aaaaaa00,0xaaaaaaaa00000000,0xaaaaaaaaaaaa0000,0xaaaaaaaaffffffff,0xaaaaffffaaaaffff,0xc0c0c0c000000000,0xc0c0c0c0c0c0c0c0,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88,0xcccc0000cccc0000,0xccccc0c0ccccc0c0,0xcccccc00cccccc00,0xcccccccc00000000,0xcccccccccccc0000,0xccccccccffffffff,0xccccffffccccffff,0xeeee0000eeee0000,0xeeeeeeee00000000,0xeeeeeeeeaaaaaaaa,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f000f0f0f000,0xf0f0f0f000000000,0xf0f0f0f0f000f000,0xf0f0f0f0ffffffff,0xf0f0fffff0f0ffff,0xfaaafaaafaaafaaa,0xfafa0000fafa0000,0xfafafafa00000000,0xfafafafaaaaaaaaa,0xfafafafafafafafa,0xfcfc0000fcfc0000,0xfcfcfcfc00000000,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00cc00ff00cc00,0xff00ff0000000000,0xff00ff00ffffffff,0xff00ffffff00ffff,0xffaa0000ffaa0000,0xffaaff00ffaaff00,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffcc0000ffcc0000,0xffccccccffcccccc,0xffccffcc00000000,0xffccffccffccffcc,0xfff00000fff00000,0xfff0fff000000000,0xfff0fff0fff0fff0,0xffff000000000000,0xffff0000aaaa0000,0xffff0000cccc0000,0xffff0000f0f00000,0xffff0000ff000000,0xffff0000ffffffff,0xffff8888ffff8888,0xffffa0a0ffffa0a0,0xffffaa00ffffaa00,0xffffaaaa00000000,0xffffaaaaaaaaaaaa,0xffffaaaaffff0000,0xffffaaaaffffaaaa,0xffffc0c0ffffc0c0,0xffffcc00ffffcc00,0xffffcccc00000000,0xffffcccccccccccc,0xffffccccffff0000,0xffffccccffffcccc,0xfffff000fffff000,0xfffff0f000000000,0xfffff0f0f0f0f0f0,0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xffffff0000000000,0xffffff00ff00ff00,0xffffff00ffff0000,0xffffff00ffffff00,0xfffffff0fffffff0,0xffffffff0000ffff,0xffffffff88888888,0xffffffffa0a0a0a0,0xffffffffaa00aa00,0xffffffffaaaa0000,0xffffffffaaaaaaaa,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffcccccccc,0xfffffffff000f000,0xfffffffff0f00000,0xfffffffff0f0f0f0,0xffffffffff000000,0xffffffffff00ff00,0xfffffffffff0fff0,0xffffffffffff0000]
def page2 := pageBank words2 10 246 24 #[(readPacked [0x5f9fa03f90003f9,0x1007f11007f9000,0xdf9100bf91009f9,0x100ff9000df9100,0x1f92a11f9000ff9,0x3411f92e11f92c1,0x3811f9]),(readPacked [0x1f94211f93c11f9,0x5011f94a11f9461,0x1f95e11f95411f9,0x6611f96211f9601,0x1f97611f96a11f9,0x8210f97e11f97c1,0x8211f9]),(readPacked [0x1f99011f98411f9,0xa011f99e11f9981,0x1f9b811f9aa11f9,0xd611f9ce11f9c41,0x1f9ec11f9e411f9,0xfa11f9f611f9f21,0xe410f9]),(readPacked [0x0f9f210f9ec10f9,0xe410f1e411f1fa1,0x5f90013f9c413f9,0x1e19f91e17f91e1,0xdf9001bf91e1bf9,0x2c1ff92a1ff91e1,0x2e1ff9]),(readPacked [0xff9381ff9341ff9,0x461ff9421ff93e1,0xff9501ff94a1ff9,0x601ff95e1ff9561,0xff9661ff9621ff9,0x7c1ff9761ff96c1,0x7e1ff9]),(readPacked [0xff9861ff9821ff9,0x9e1ff9981ff9901,0xff9b81ff9a01ff9,0xd61ff9ce1ff9c41,0xff9e41ff9da1ff9,0xf61ff9f21ff9ec1,0xfa1ff9]),(readPacked [0x1f9a021f9e41ff1,0x7e25f90023f9002,0x7f96627f90025f9,0x342ff20029f9002,0x5ba0033fa0031f2,0xe435f27635f28a3,0xd637f2]),(readPacked [0x1fa003bfa0037f2,0x6647fa0045ea004,0x9ead647baf247fa,0x664bfa504bea004,0xdeace4deaf24bfa,0x004fead64fea004,0x6051fa]),(readPacked [0x1fa7e51fa7651fa,0xce51fac451fac25,0x3eaf250fad651fa,0x0057f9fa53ea005,0x1da005bfa0059fa,0xd661bac461fa666,0xd665da]),(readPacked [0x7fa7e67fa0065da,0xd667facc67fac46,0x7daf266fafa67fa,0x0069daf267da766,0x3fa0071faf669da,0x0079fac477fa007,0x7bfa]),(readPacked [0xfbad67f7af27ffa,0xa082fa0081fad67,0x3fa008dfa0089fa,0x0097fa0095fa009,0x1fa009dfa009bfa,0xfaa17afaa0fafaa,0xa3fa]),(readPacked [0x9fa00a7fa00a5fa,0x00affa00adfa00a,0x7fa00b3fa00b1fa,0x00bdfa00bbfa00b,0x3fa00bffac4bffa,0x00c7faf2c5fa00c,0xc9fa]),(readPacked [0x0fa00cdfa00cbfa,0xd6d1fad6d0fa00d,0x5fa00d3fa00d1fa,0x00d9faf2d7fa00d,0xffa00ddfa00dbf9,0x00e3fa00e1fa00d,0xe7fa]),(readPacked [0xffa00ebfa00e9fa,0xfaf3fa00f1fa00e,0xd7a00f9fa00f5fa,0x008bbad6c57a00b,0x3bad2a1bad691ba,0xc0a1eaf6d7ba00d,0xc1ea]),(readPacked [0x1f2e443f2ecc5ea,0x005df2e451f25c5,0xff2e467f27467f2,0xe47ff20075f2006,0x1f2b4a1f2008ff2,0x00b5f2e4a3f2e4a,0xe4c5f2]),(readPacked [0x5f2e4d7f2e4cff2,0xf6e5f2f2e5f2ece,0xfae5f2])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x17,0x1b,0x23,0x25,0x27,0x29,0x2b,0x33,0x43,0x45,0x47,0x49,0x4b,0x4d,0x4f,0x51,0x53,0x57,0x61,0x63,0x67,0x6b,0x83,0x85,0x87,0x89,0x8b,0x8d,0x8f,0x91,0x93,0x97,0xa1,0xa3,0xa7,0xab,0xb3,0xc1,0xc3,0xc5,0xc7,0xc9,0xcb,0xd3,0xe1,0x103,0x107,0x10b,0x111,0x113,0x121,0x123,0x141,0x143,0x145,0x161,0x183,0x189,0x191,0x1a1,0x1c1,0x203,0x221,0x241,0x36d924,0x75f4c0,0x124d924,0x165f5c4,0x1679c30,0x1679c38,0x1924830,0x19248a0,0x19248a4,0x192ca38,0x192caa0,0x192caa4,0x19a4830,0x1a6d924,0x1a6d92c,0x1a6d9a4,0x1a79c30,0x1a7dd34,0x1c30824,0x1c308a0,0x1d348a0,0x2ea20c0,0x2eaa2c0,0x2eb34c0,0x2eb34e0,0x2eb3ce0,0x2f2c34c,0x2f2e34c,0x2fa20c0,0x2fa61c0,0x2fae34c,0x2fb74e0,0x2fb75c4,0x2fb7de4,0x34c20a0,0x35c514c,0x35c555c,0x35e5924,0x35e592c,0x374d924,0x375dc30,0x375f4c0,0x376d924,0x37cd14c,0x3cb2e38,0x3cb2ea8,0x3db2e38,0x3db6f2c,0x3de5924,0x3de5d34,0x3e79c30,0x3e7b4c0,0x3e7bcb0,0x3e7bce0,0x3eb34c0,0x3eb34e0,0x3eb3ce0,0x3f79c30,0x3f79c38,0x3f79d30,0x3f7dd34,0x3fe5924,0x3fed924]⟩
def words3 : Array Nat := #[0xffff,0xffffff,0xf0fffff,0x33333333,0x3333ffff,0x33ff33ff,0x3f3f3f3f,0x5555ffff,0x77777777,0xaaaaaaaa,0xcccccccc,0xeeeeeeee,0xf0f0f0f0,0xfafafafa,0xff00ff00,0xffaaffaa,0xffccffcc,0xfff0fff0,0xffff0000,0xffffaaaa,0xffffcccc,0xfffff0f0,0xffffff00,0xffffffff,0xff0000ffff,0xffffffffff,0xf0f0000ffff,0xf0fffffffff,0x330000003300,0x333300003333,0x33330000ffff,0x333333333333,0x3333ffffffff,0x33ff000033ff,0x3f3f00003f3f,0x55550000ffff,0x5555ffffffff,0x777700007777,0xaaaaaaaaaaaa,0xcccccccccccc,0xf0f00000f0f0,0xfafa0000fafa,0xff000000ff00,0xff00ff00ff00,0xffaa0000ffaa,0xffcc0000ffcc,0xfff00000fff0,0xffff00000000,0xffff0000ff00,0xffff0000ffff,0xffff00ffffff,0xffff0f0fffff,0xffff3333ffff,0xffff5555ffff,0xffffffffffff,0xf000fffffffff,0xfffff000fffff,0x330033ffffffff,0x33333300333333,0x33ffff0033ffff,0x550055ffffffff,0x55ffff0055ffff,0xff0000ffff0000,0xff33ff00ff33ff,0xffffff00ffffff,0x3030303ffffffff,0x303ffff0303ffff,0x5050505ffffffff,0x505ffff0505ffff,0xa0a0a0aaaaaaaaa,0xf0f0000ffff0000,0xf0f0f0f00000000,0xf0f0f0fffffffff,0x11111111ffffffff,0x1111ffff1111ffff,0x88888888aaaaaaaa,0x8888aaaa8888aaaa,0x8888ffff8888ffff,0xa0a0a0a0aaaaaaaa,0xaa00aa00aaaaaaaa,0xaa88aa88aa88aa88,0xaaaa0000aaaa0000,0xaaaa0000aaaaaaaa,0xaaaaaa00aaaaaa00,0xaaaafafaaaaafafa,0xaaaaffff0000ffff,0xaaaaffffaaaaaaaa,0xc0c0c0c000000000,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0cccccccc,0xc0c0ffffc0c0ffff,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00,0xcc00cc00cccccccc,0xcc00ff00cc00ff00,0xcc00ffffcc00ffff,0xcc88cc88cc88cc88,0xcccc0000cccc0000,0xccccc0c0ccccc0c0,0xcccccc00cccccc00,0xcccccccc00000000,0xcccccccccccc0000,0xccccccccccccffff,0xccccccccffffffff,0xccccffccccccffcc,0xccccffff00000000,0xccccffff0000ffff,0xccccffffccccffff,0xccffffffccffffff,0xeeeeeeee00000000,0xeeeeeeeeaaaaaaaa,0xf000f000f000f000,0xf000ff00f000ff00,0xf0f00000ffff0000,0xf0f0f000f000f000,0xf0f0f000f0f0f000,0xf0f0f0f000000000,0xf0f0f0f00000f0f0,0xf0f0f0f0f000f000,0xf0f0f0f0fafafafa,0xf0f0f0f0fffff0f0,0xf0f0f0f0ffffffff,0xf0f0ffff00000000,0xf0f0ffff0000ffff,0xfaaafaaafaaafaaa,0xfafa0000fafa0000,0xfafafafa00000000,0xfafafafaaaaaaaaa,0xfafafafafafafafa,0xfcfc0000fcfc0000,0xfcfcfcfc00000000,0xff000000ff000000,0xff000000ffff0000,0xff00cc00ff00cc00,0xff00ff0000000000,0xff00ff00ffffffff,0xff00ffff0000ffff,0xff00ffffff00ffff,0xffaa0000ffaa0000,0xffaaff00ffaaff00,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffcc0000ffcc0000,0xffccccccffcccccc,0xffccffcc00000000,0xfff00000fff00000,0xfff0fff000000000,0xffff000000000000,0xffff0000aaaa0000,0xffff0000cccc0000,0xffff0000ff000000,0xffff0000ffffcccc,0xffff0000ffffff00,0xffff0000ffffffff,0xffff8888ffff8888,0xffffaa00ffffaa00,0xffffaaaaaaaaaaaa,0xffffc0c0ffffc0c0,0xffffcc0000000000,0xffffcc00ffffcc00,0xffffcccc00000000,0xffffcccccccccccc,0xffffccccffff0000,0xffffccccffffcccc,0xfffff000fffff000,0xfffff0f000000000,0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xffffff0000000000,0xffffff00aaaaaa00,0xffffff00ff00ff00,0xffffff00ffaaff00,0xffffff00ffff0000,0xffffff00ffffff00,0xffffffaaaaaaaaaa,0xfffffff000000000,0xffffffff00003333,0xffffffff0000aaaa,0xffffffff0000f0f0,0xffffffff0000ff00,0xffffffff0000ffff,0xffffffff88888888,0xffffffffa0a0a0a0,0xffffffffaa00aa00,0xffffffffaa88aa88,0xffffffffaaaa0000,0xffffffffaaaaaaaa,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffcccccccc,0xfffffffff000f000,0xfffffffff0f00000,0xfffffffff0f0f0f0,0xffffffffff000000,0xffffffffff00ff00,0xffffffffffff0000]
def page3 := pageBank words3 9 446 33 #[(readPacked [0x1d407f200cc03e9,0x301fc804a80fe40,0x06f2016c02f900c,0xf8803380fa4026c,0x2000005f900bc01,0x052827a400000ff,0x000bf900bc04f88,0x03fe400001bf200,0x8fc8000]),(readPacked [0x02c2be2000013f9,0xf0af88006857c40,0x2be2002615f1000,0xf8c38c053c61060,0x35e3015f1a5180a,0xe0c053c400602be,0x3014f1c0180a78d,0x05747186029e386,0xa5180bf4bc0c]),(readPacked [0x00033f3783016f1,0x80d7c800986fe40,0x37b378301af1c61,0xdc8000077e40124,0x2015e1fb9af180f,0x00008fe4000043f,0x3026f9000012fc8,0x09fe6f0604de386,0x7513fc8038]),(readPacked [0x1e84ff200f227f9,0x7137c804089fe40,0x4ff2012a2779008,0xfc805489fe4026c,0x2018627f9000013,0x04d89de403184df,0x0029f900bc13f88,0x0afe4029457f200,0x16fc8000]),(readPacked [0x0005ff2015e2ff9,0xf18f880260c7c40,0x63e200a031f1004,0xf8de290c3c40144,0x35ea831f1005318,0x02d0c7a4015063e,0xba30f9005c18f48,0x0c7a6bd74637386,0x6118f4802f]),(readPacked [0x18c63d386c430f9,0x418f4d7b20c7a40,0x61d200cc31e9006,0xdcd2b80c7e71998,0x200e431f9af7018,0x03a0c766bdd063b,0xea30d9c675187c8,0x0c3e401dc63b386,0x7e18fce33d]),(readPacked [0x20863f34b0231f9,0x418dce1c20c3e40,0x63f2010a31f9af8,0x7c80458c7e40218,0x2012031f9008d18,0x0490c3e4024463f,0x2830f9009318fc8,0x8c1e71a5461f201,0x9618fce34a]),(readPacked [0x26063f2012e31f9,0xa18fc804c8c7e40,0x63f2013831f9009,0xfc804f8c7e40274,0x2014831f900a118,0x0530c7e70e9461f,0x5430f900a818fc8,0x0c3e6bea861f201,0xae18fc8057]),(readPacked [0x2dc61f3875e30f9,0x9187c805c0c3e40,0x61f2017630f900b,0x7c805f0c3e402f4,0x2018230f900bf18,0x0618c3e4030861f,0x8830f9c6c3187c8,0x8c1e4031861f201,0xa118bce34d]),(readPacked [0x23063735f4a3179,0xc18dcd7c78c6e40,0x63b38b5e31b900a,0xf4e1bd0c36401e0,0x3814a31e900a318,0xe2c8c3c7029461d,0xd030f1bc651878d,0x8c3c401bc63e378,0xbc7a1878de3a]),(readPacked [0x20063e200fa31f1,0x41878de420c7c40,0x61e3791030f1bc8,0x7880470c7c40238,0x3792c31f1bc9518,0xe4d8c3c6f25861e,0x4a31f1009e18f8d,0x8c3c6f29461e379,0xbcaf18f8de54]),(readPacked [0x2f063e3795e30f1,0xc1878805e0c3c40,0x61e3877830f1c0b,0xfce35e0c3c716f0,0x2015434f9000019,0x0578d7e6bea869f,0xea37f900001afc8,0x0e7e400006ff200,0x1dfc8000]),(readPacked [0x1c07bf200ca3df9,0x11efc803a8f7e40,0x7bf201443df9008,0xbc80618f7e402c8,0x200d83de900af1e,0x05e0f7c403007bd,0x003ff900651ffc8,0x107a4025483d200,0xa521fc8000]),(readPacked [0x0008bf2000043f9,0x022bc8050915e40,0x93f2000047f9000,0xfc800012fe40000,0x2006e4ff1000026,0x05b14fe400dca3d,0xba57b900002afc8,0x15ee40194aff200,0x752bfc8038]),(readPacked [0x000aff2010857b9,0xa2bdc806195fe40,0xaf72011e57b9008,0xdc805e15fc40314,0x2012a59b900372c,0x00016fe40000b37,0x005ff900002efc8,0x187e400dcc1f200,0xb6307c805b]),(readPacked [0x134cbe2000063f9,0x432f88028997c40,0xcbd200b065f9005,0xfcbaae997e40170,0x200be65b9c35d32,0x2b1197a40184cbd,0xc865e9006332f4b,0x997e5c194cbf200,0x6c6532f4c0b2]),(readPacked [0x1a8cbf200cc65e9,0x032ec8037197e40,0xcbb200e265b9757,0xecc0ba9976401d0,0x200ee65d9c37532,0x03f997e401eccbf,0x1a65f9008332fc8,0x197e40248cbf201,0x9632bc804a]),(readPacked [0x288cbf2012e6579,0xa327c8053997e40,0xcbf2015465f900a,0xfc805a197e402cc,0x2017065f900b732,0x060997e402f4cbf,0x42657900c232fc8,0x196e40230cb7201,0xa332f48056]),(readPacked [0x15ccbe200aa65f1,0x532f8de2c997c40,0xcbe378ca65f16f6,0xf8c03a997c401bc,0x200fa65f1bc7532,0x047197c40200cbe,0x2c6571bc9532f88,0x197c40278cbe379,0xc0bc32f8de5b]),(readPacked [0x000cff3877865f1,0x035fc80001a7e40,0xdbe200006df9000,0xfc80439bbe402f0,0x2018c6ef900c637,0x0519bfa402b0df7,0x786ff1009e37f88,0x1cfe40000e3f201,0x3afc8000]),(readPacked [0x000f3f2000077f9,0x03efc80001efe40,0x03f200007ff9000,0xfc8032a0fe40001,0x2018683f9007541,0x000217e402f107e,0x0089f9000043fc8,0xa37c4000117f200,0x4947fc8024]),(readPacked [0x0011ff200ea8ff9,0xd49fc8024a43e40,0x27b200c493f9005,0xfc804224fe401c1,0x2015093f900a549,0x06324fe402bd27f,0x8693d9008149ec8,0x24fc4020127e201,0x4afc805e]),(readPacked [0x1b137e2000097f9,0xa54790000277e40,0x5bf20154a9f200a,0xfc80362cfa40001,0x55eeabbba00005b,0x0362efa70ebd777,0x00bff9006c5fdc8,0x307e400017f7200,0xaf61d50000]),(readPacked [0x2a991d586cac4ea,0xb65fc8055327a80,0x977400d8cbf9006,0x7d61c232beabdc1,0x20182cafac3af65,0x04ab37a801b197d,0xd8d5f9000069fc8,0x367e40001aff200,0x756cfc8038]),(readPacked [0x001b3f20102d9f9,0x06dfc8061b67e40,0xc3354aeae1da000,0x9d005b387e6bdd5,0x40158e79aafa570,0x03e3afe402a9d1b,0x6cebf9008675fd0,0xbaf6abe95d6f401,0xb676fcd2c0]),(readPacked [0x001f3f2015eef9a,0x386fd005b40fe40,0x27f2016d0ef900c,0xfd005952fe40002,0x4016d53f900c1a5,0x00058be80002a9f,0x016bf90000b2fc8,0xdb7e40002dbf200,0xc6b67c8061]),(readPacked [0xebe96f40143417a,0x0acdd0056552eb0,0xbf7400015bba000,0xf4800033fa40306,0x4014ad9e900c667,0x03eb2fc802b28f5,0xfaebd200bc6cf88,0xbeec80295f7e400,0xbc97f90057]),(readPacked [0x2f29de4017944f2,0xcaa790058553c80,0xdbe2000157f200b,0xd900005d7c802f2,0x401593db200bc8c,0x05e56ec802f2b36,0x7947e200a39ef10,0x302f297c401])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x17,0x1b,0x23,0x25,0x27,0x2b,0x43,0x45,0x47,0x4b,0x51,0x53,0x63,0x83,0x87,0x89,0x8b,0x91,0x93,0xa1,0xa3,0xb1,0x103,0x121,0x141,0x241,0x36d924,0x76d924,0x1679c30,0x19248a0,0x1a6d924,0x1a79c30,0x1a7dd34,0x1d348a0,0x2f3c75c,0x2fb74e0,0x34c20a0,0x35c555c,0x35e5924,0x37ed924,0x3db6f3c,0x3de5924,0x3de592c,0x3de5d34,0x3e79c30,0x3e7b4c0,0x3eb34e0,0x3eb3ce0,0x3f79d30,0x3f7dd34,0x3fb74e0,0x3fed924]⟩
def words4 : Array Nat := #[0x33333333,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfaaafaaa,0xfafafafa,0xff00ff00,0xffaaffaa,0xffff0000,0xffffff00,0xffffffff,0xffffffffff,0xf0fffffffff,0x333300003333,0x333333333333,0x3333ffffffff,0x33ff000033ff,0x33ffffffffff,0xaaaaaaaaaaaa,0xcccccccccccc,0xff000000ff00,0xff00ff00ff00,0xffff0000ffff,0xffff3333ffff,0xffffffff0000,0xffffffffffff,0xff33ff00ff33ff,0xf0f0f00ffffff00,0xf0f0f0fffffffff,0x8888aaaa8888aaaa,0xaaaaaa00aaaaaa00,0xc000ff00c000ff00,0xc0c0c0c000000000,0xc0c0c0c0c0c0c0c0,0xc8c8fafac8c8fafa,0xcc00cc00cc00cc00,0xcc00ff00cc00ff00,0xcc88cc88cc88cc88,0xcccccc00cccccc00,0xcccccccc00000000,0xcccccccccccc0000,0xccccffccccccffcc,0xccccffff00000000,0xccccffff00003333,0xccccffffccccffff,0xeeeeeeeeaaaaaaaa,0xf000f000f000f000,0xf0f00000ffff0000,0xf0f0f0f000000000,0xf0f0f0f0f000f000,0xf0f0f0f0fafafafa,0xfaaafaaafaaafaaa,0xfafafafafafafafa,0xff00cc00ff00cc00,0xffaaff00ffaaff00,0xffff00000000ffff,0xffff0000cccc0000,0xffffaaaaaaaaaaaa,0xffffcc0000000000,0xffffcc00ffffcc00,0xffffcccc00000000,0xffffcccccccccccc,0xffffccccffffcccc,0xffffff0000000000,0xffffff00aaaaaa00,0xffffff00ff00ff00,0xffffff00ffaaff00,0xffffff00ffffff00,0xffffffaaaaaaaaaa,0xffffffff0000ffff,0xffffffff8888aaaa,0xffffffffaa88aa88,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xfffffffff000f000,0xfffffffff0f0f0f0]
def page4 := pageBank words4 8 126 40 #[(readPacked [0x605e100927e03e1,0x00880e05b1007e0,0x208f1927e1606e1,0x0000000bf100921,0x811b900007e0df9,0x00986212d900008,0x813f100926212f1,0x00008014f900006,0x816b900803e16f1,0x00884c17a998884,0x804e16e9]),(readPacked [0x41799887e5e1739,0x00986c16f900886,0xe167900967e16f9,0x00008617b998887,0x016f100968816b9,0x007e6817f100926,0x216f100886817b1,0x00008216f100927,0x016f100008217f1,0x00926e16b100009,0x928416b1]),(readPacked [0x616b100928617b1,0x00926616d100928,0xe16e100927c16e1,0x00803e18f194927,0xe18e900003e19f1,0x00004e19e900804,0x218f100008a18f1,0x0000921af100009,0xe1dd900003a1df8,0x00885e1d3900625,0x88621d79]),(readPacked [0x61df9006a621dd9,0x0098881d7900009,0x21de10000681df1,0x0000841fa900949,0x21fe10000741fe1,0x00009220f100009,0x825790000762379,0x00002827e100007,0xc29a900002c27b1,0x0062482bb900002,0x98482bb9]),(readPacked [0x02bb900004c2ba9,0x00625e2b99005e5,0x62bb90000642b99,0x0000682bb100009,0x22fd10068502ff1,0x0092722f7100686,0xc2fe100008e2ff1,0x00009231f100927,0x235e900000033f9,0x00006237f900005,0x9837f9]),(readPacked [0x83bb900000039f9,0x007e5e3bd900884,0xc3bf900885e3b99,0x00887e3b7900006,0x83bd1007e6a3bd9,0x00004a3db100006,0x041b9005a503de1,0x00005a43e900000,0xa49e900000047f9,0x00985a49e900625,0x504bb9]),(readPacked [0x64bb9005a504ba9,0x0000624bb900005,0x84bb90000004bb9,0x00005451e900009,0xa51e9005e5a51e9,0x00005a51e9006a5,0xe5bd900000059f9,0x006a625bd900625,0x25f1a0000965bf9,0x00988c62d9887e6,0x71f9]),(readPacked [0xa5be90096887f3a,0x00925a45e100007,0x851b20000924bb1,0x005c5a51e100886,0x85bf100925a51e1,0x00008e5bf100006,0x863d200928c62f1,0x0088686392007e6,0xe693200008c69f1,0x887])]
def book5 : Codebook := ⟨[], #[0x7,0xb,0xd,0x13,0x23,0x43,0x83,0x85,0x77dd34,0x1a7dd34,0x1d348a0,0x3de5d34,0x3f7dd34,0x3fb74e0,0x3fb7de4,0x3fed924]⟩
def words5 : Array Nat := #[0xfaaafaaa,0xffffffff,0x333300003333,0xff000000ff00,0xff33ff00ff33ff,0xf0f0f00ffffff00,0xf0f0f0fffffffff,0x8888aaaa8888aaaa,0xc888faaac888faaa,0xc8c8fafac8c8fafa,0xcc00ff00cc00ff00,0xcccccccc00000000,0xccccffffccccffff,0xf000f000f000f000,0xf0f0f0f000000000,0xfaaafaaafaaafaaa,0xfafafafafafafafa,0xffffccccffffcccc,0xffffff00ffffff00,0xffffffff8888aaaa,0xfffffffff000f000]
def page5 := pageBank words5 7 27 38 #[(readPacked [0x980ec40002403f1,0xc6a262404390000,0xc0e07d898908014,0x7d80098381de001,0x878701c640220e0,0x81f4402a2607399,0x402620073100807,0x1e099100806026c,0x990000382fe0020,0x9035e40001c0d]),(readPacked [0x803f466241c0f19,0x84026200f910090,0x01815e900605846,0x3f1000078576400,0x000a05ec4000001,0x86f440201a19e10,0x2624201f1200807])]
def book6 : Codebook := ⟨[], #[0x23,0x3fb7de4]⟩
def words6 : Array Nat := #[0xfaaafaaa,0x333300003333,0xf0f0f00ffffff00,0xf0f0f0fffffffff,0xc888faaac888faaa,0xcccccccc00000000,0xf000f000f000f000,0xf0f0f0f000000000,0xfaaafaaafaaafaaa,0xffffccccffffcccc,0xffffff00ffffff00]
def page6 := pageBank words6 6 9 37 #[(readPacked [0x0c0af0016140331,0xe85838201460000,0x121005110090402,0x824440281c0e336,0x10000605f0d8504,0x100bd])]
def book7 : Codebook := ⟨[], #[]⟩
def words7 : Array Nat := #[0x333300003333,0xf0f0f00ffffff00,0xf0f0f0fffffffff,0xf000f000f000f000,0xfaaafaaafaaafaaa,0xffffff00ffffff00]
def page7 := pageBank words7 5 2 36 #[0xc0a060310008040318]
end Step130264Sens.B10
namespace Step130264Sens.B10
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book7 page7 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 2 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer7
end Step130264Sens.B10
namespace Step130264Sens.B10
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book6 page6 page7 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 0x200600600400000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 3 0x802010290080a801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer7.safe c0) (chunkSafe Layer7.safe c6))
end Layer6
end Step130264Sens.B10
namespace Step130264Sens.B10
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x008043240a00014,0x018020080601804,0x010040e07a01806,0x2a000020c83c1e4,0x402017006032008]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x14810040080f000,0x520000c0bc09028,0xa0681a0681a0610,0x4048160681a0681,0x40202a0581]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x00c0100c030083c,0x0300c0611800403,0x0406c0700c0802c,0x0303d4060080bd0,0x201018]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x00c02034030186e,0x00c0300c0700c03,0x0381204812040a1,0x780000080a03812,0x341d0340d0340c1,0x80c2d400f0240d0,0x81e038120180e03,0x80e03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 3 (readPacked [0x010200f41a03814,0x090480d0583c836,0x415040]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer6.safe c0) (chunkSafe Layer6.safe c6)) (appendSafe (chunkSafe Layer6.safe c12) (appendSafe (chunkSafe Layer6.safe c18) (chunkSafe Layer6.safe c24))))
end Layer5
end Step130264Sens.B10
namespace Step130264Sens.B10
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x00c0300c0300896,0x054390040300c17,0x040f100c0300c03,0x048121281204812,0xbe8120880601806,0x0f0240902409020,0x030040902409024,0x09084030240300c,0x12048061c0f1024,0x120781212812018,0x24090188c812048,0x0c0300c09094090,0xf40902409024010,0x18120183a12848a,0x184a018120184a0,0x184800812018060,0x980e01804018060,0xe8060e84a0b8060,0x80601806018060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x024090240902050,0x048105f40109409,0x0481e048060481e,0x038060081204812,0x468120081201802,0x090240900c03020,0x1e00806120dd004,0x060180201802008,0x0c1b0942434a018,0x6c0300c0100c010,0x040100c03004030,0x44010040100c030,0x781e0481215810b,0x481e10806048060,0x7812018120b8120,0x080e01802048120,0x48120b802008060,0x080200812008160,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x03c090242b02154,0x03c2f00c0900c0f,0x03c0900c0902409,0x00c0101c0300409,0x02c090241700401,0x0a4010040102401,0x090ac0848a00810,0x030240303c0f024,0x090240303c0900c,0x0100c0101c09024,0x010040902417004,0x1215810a0409004,0x06048060781e048,0x1e048060481e178,0x060080e01802048,0x16048120b802008,0x6a0080200812008,0x046201c37164361,0x581091444014010,0x48060781e048121,0x480607812018060,0x180203812048120,0x08120482e008020,0x812008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x28401004251c028,0x0080212810028e0,0x010947007a00802,0x1e0481215810964,0x120180604806078,0x120481204806078,0x02008060080e048,0x0200802048120b8,0x240917408322048,0x0c0902409020050,0x2c0100c0101c090,0x717d02401024010,0x180600812048060,0x180201802008020,0x180600806018060,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x058060046d1c078,0x004011340109403,0x018da2e86caa425,0x018100180201802,0x008040380600806,0x228020180601806,0x0080e0180626806,0x018020080201806,0x0902439024083c2,0x0100c0905403004,0x0903c010040100c,0x010240900c0900c,0x120181e072e500c,0x020181a00802008,0x120080203802008,0x020080200802058,0x120381a00802038,0x020380200802008,0x240850200802008,0x0c090ac0100c010,0x040302403004030,0x3c0900c030241d0,0x04030040700c030,0x0c030040700c010,0x08120181e072810,0x080e00812008020,0x080204802008020,0x381a00802008020,0x080200802008120,0x802008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x0040900c0f0395e,0x01c010240700401,0x004090040100401,0x034010040100401,0x004070040102407,0x004010040700401,0x008120181e07295,0x008020081200802,0x008020480e00802,0x068020080203802,0x00802008020480e,0x083ea0080200802,0x0900c0100c01024,0x0900c0300c03004,0x0100c0100c0303c,0x0300c030242b00c,0x02048060781cbe4,0x020081604802008,0x020480e00802008,0x020080e00802038,0x020480e06802038,0x02008020080e008,0x840e5f20080e008,0x74030241d00c0f0,0x0c0f00c0900c0f0,0x0c0f0240900c030,0x241d0340300c030,0x0c0700c0f04c030,0x0c0700c0300c070,0x48060b8460b2950,0x4806048060b8060,0x18120a806018060,0x6806018060182e0,0x18060b81e0482a0,0x201806018060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x05c0300c030b0aa,0x0240300c0300c03,0x00c030540300c03,0x078120485604281,0x0785e018120181e,0x078120181204812,0x008020180203812,0x04802058120482e,0x1d0214080200802,0x0900c0f03c09024,0x03024090240f00c,0x07024030240f024,0x0905c0100403004,0x010040102401024,0x1e0481215810964,0x1e1780604806078,0x0e0481e04806048,0x120b80200806008,0x020081200816048,0x2409074084b2008,0x3c030240303c0f0,0x0c0903c0900c090,0x040100c0101c090,0x040900409024170,0x181e07281004010,0x181a00802008120,0x480200802008020,0x080200802008020,0x0802008120381a0,0x80200802008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x0040900c0f03940,0x0040100c0d00401,0x004010240100401,0x01c0d0040100401,0x004010040100409,0x0781c9b40100401,0x018020080204806,0x048020080200802,0x008020080200802,0x00802008120381a,0x8c8020080200802,0x0d0c4310b4290b0,0x3d0e00b0e0090b0,0x040901015c1f07c,0xa0b86e1b155e078,0xe1b86e0b86e1b02,0xc0884a1286e1b86,0xc090200a0f21201,0x10380f03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x0108d00c020301e,0x0784a0780601022,0x361b86c7343602a,0x6e1b802128021b8,0x4a0082e0086e008,0x4a128021b86c0a8,0x04030088c848098,0x0c3100c0300c010,0xa40300c0300c030,0x08020780201800a,0x080200802078120,0x980200802078020,0x581e04802008020,0x083600802008020,0x200826008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x004090040900136,0x004010040900c01,0x004010040300401,0x0040900c0100401,0x04c010040100401,0x008120025900401,0x008120180200812,0x048060380200802,0x00802008020d802,0x008020081200802,0x0d0394a80200802,0x01004010942503c,0x01004010040100c,0x010040102c0103c,0x0103c0b05401004,0x010040100401004,0x16048020721d004,0x020081600802008,0x020082600802008,0x020084201812008,0x8a0080200802058,0x840f03c0f0840e4,0x8c090942503c0f0,0x0c0f03c0103c170,0x040b0240102c0f0,0xb40100401094090,0x780604806048049,0x180607806048060,0x180607812048060,0x481201826018060,0x1806018060181e0,0x8060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x0240f0240f03936,0x0240f0240f02417,0x03c0f0240f02417,0x03c090540902417,0x0240905c0f03c09,0x0082e0026d02409,0x0082e0080600806,0x0082e0780200802,0x078020080200806,0x00802098020082e,0x080ca0080200802,0x100a4170240903c,0x5c1703c0e52a0b8,0x242b03c0903c090,0x242b0bc170240f0,0x240905c0f03c090,0x3c0f0241d03c090,0x940902409024170,0x8720402e0b8041]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x0240302019008b4,0x024090242f00c03,0x024030240902403,0x0b82e0781caa409,0x048560781207812,0x048561782e0481e,0x0485e0b81e07812,0x078120e81e04812,0x04812048120b81e,0x090e40300c0825a,0x1700c0907409024,0x6caa409024090bc,0x061b806048061b8,0x060186e15806048,0x061b86e0184e158,0x4a0480601806018,0x060e8040c8040b8,0x940016a01806018,0x04010d817008310,0x180212064874510,0xc80201806018020,0x08060089e018100,0x1806018a2018020,0x80200806018020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x0240902409020f0,0x004030040700c01,0x03c030040300401,0x00409004010ec09,0x018020481078403,0x008120180600806,0x018020180601802,0x01802008020181e,0x0100c0037201802,0x0100c030040100c,0x2500c0100c0300c,0x0100c0100c0100c,0x0204812001cd00c,0x060480600812018,0x060181201812048,0x06008021d812078,0x6c0302408642048,0x24030240303c010,0x04010240300c010,0x040100401004010,0x04070240300c010,0x040100401004030,0x040100401004010,0x18120483a042310,0x18120181e008360,0x7812018120785e0,0x180203812018120,0x80200802048020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x0240903c020683c,0x083ea078040a40f,0x0303c0f02409074,0x1d024030240903c,0x0807c0900c09020,0x09024030240f00c,0x20328120481c0f4,0x417d02021038220,0x48060404a078060,0x48120481c0e0420,0x4812048060481e0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x024090240806846,0x048100508d0940f,0x0c0a21203c1081e,0x4a122bd02409020,0x4a0e80604842018,0x060184a01812018,0x060184811812018,0x120e85e01804128,0x06018060a84a0b8,0x5c165a201806018,0xdc170cc1705c170,0x5c3303c3703c170,0xbc1703c3305c0f0,0x382f05c0f05c0f0,0x582703c1703c170,0x714103c0f014050,0x782c1381e0c81e0,0x786a0781e078120,0x832048120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x05c170240f02140,0x0240f0240f02417,0x03c090bc0f02417,0x0241d0240905c0f,0x0241703c0f0240f,0x0781c4640902409,0x0481e1082e0781e,0x0c8120481e0781e,0x370dc0907402426,0x030dc0f0dc1d03c,0x37024030dc37024,0x250dc3703c030dc,0x4020f2a0a40905c,0x03d03c250240f02,0x0242a2d20782e01,0x05c1705c0903c17,0x05c0f03c1705c09,0x10140f0240f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x05c1609c1705882,0x03c170940f05c17,0x018121517d0140f,0x0482e0b81e0481e,0x0181e0484a0481e,0x2a2d20481204812,0x0f03c0903c03024,0x090bc0903c0905c,0x810240900c09024,0x2e0b82e0481e042,0x2e0481e0481e048,0x1e078121781e048,0x1e0483a048120b8,0x120482e0781e048,0x140302082812048,0x3c0903c09024090,0x70dd0240905c090,0x78120b81e0781e0,0x20c8120481e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x1946703c0e0c032,0xe0781c3c520701f,0xe0781e0482e0781,0x4022aa0c8120481,0x4030240303c0f02,0xc0100c0900c0902,0x8041e40300c0300,0x07a338120781019,0x4080ac02]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x00c651a40900864,0x2d40f00c0303c25,0x2001c108922b88c,0x03000468101a88a,0x2100c0300c0300c,0x120181215812013,0x120180601806018,0x06018060181e048,0x060980601806018,0x060181e04812008,0x060180601806018,0x185a80601806018,0x08050f81118c5d1,0x481e0417d024171,0xc81e01806048120,0x18060483a048120,0x2048120881e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x0240303c090008c,0x1ac0900c0902409,0x0781c9b4090040f,0x0183a0780604806,0x018060181e04812,0x018060181e04812,0x0783a0181201806,0x5a8060e80601806,0x5d144471b45f170,0x1e070f109401114,0x06078120482e078,0x208283e04812078,0x24090240303c090,0x240f0243100c090,0x086e018021b1f50,0x58021b86e1b05a0,0x28120486e0186e1,0x082c1886e1b8de1,0x2120660]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x004090e4010210e,0x0240900c090382f,0x00c0903c3502409,0x00c090ec0103c0b,0x040dd0240103c21,0x008020b80200802,0x5416a0080200802,0x4c04c4f14c4a08c,0x4a308b4694160d4,0xc2018a201896010,0x6a008020189a018,0x020080200802000,0x040100401000d28,0x6c0109417004010,0x6c0100401004010,0xe1cd00401004010,0xa86e2386e3686e2,0x200e2286e1f86c0,0x284a1284a1284a1,0x20b82c1a82e1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6)) (appendSafe (chunkSafe Layer5.safe c12) (appendSafe (chunkSafe Layer5.safe c18) (chunkSafe Layer5.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c30) (chunkSafe Layer5.safe c36)) (appendSafe (chunkSafe Layer5.safe c42) (appendSafe (chunkSafe Layer5.safe c48) (chunkSafe Layer5.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c60) (chunkSafe Layer5.safe c66)) (appendSafe (chunkSafe Layer5.safe c72) (appendSafe (chunkSafe Layer5.safe c78) (chunkSafe Layer5.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c90) (appendSafe (chunkSafe Layer5.safe c96) (chunkSafe Layer5.safe c102))) (appendSafe (chunkSafe Layer5.safe c108) (appendSafe (chunkSafe Layer5.safe c114) (chunkSafe Layer5.safe c120))))))
end Layer4
end Step130264Sens.B10
namespace Step130264Sens.B10
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x17c0f11c0f11a26,0x0fc0f0241b1346d,0x0240f0240f11c09,0x0240f1b4090fc1b,0x1b4090241b0240f,0x06c0f03c0902469,0x0ac6d0240902409,0x06c0f03c090fc09,0x11c090240902409,0x1f812042a90246d,0x018123481232812,0x0d81e07806048d2,0x048120181204806,0x048120180204812,0x048120480601812,0x091b409021fe802,0x0900c0900c0903c,0x030246900c0837c,0x0903c0903c6d03c,0x01024090246d024,0x0106c0f03c0100c,0x2300c0102409004,0x0906c0100403024,0xf90240902401024,0x121b81211812042,0x120181201812118,0xca0180604806008,0x121180204812048,0x1e048120788e018,0x160481204836048,0x4c03039b8802048,0x3c090040103c010,0x4c0100401004010,0x0401004010040f0,0x04010246904c010,0x040100401004010,0x040100401004010,0x140104c13004010,0x081e0d8da07800e,0x080200806008020,0x08020081e048020,0x081600802008020,0x080200802008020,0x080203812348260,0x080200802008020,0x802058160]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x0240f1b40f11a08,0x03c470243f03c4d,0x024691940903c09,0x06c0903c0903c47,0x024091a46d02409,0x024090241b03c0f,0x0243f0242b04c09,0x024090241b03c0f,0x134091b41302409,0x04846078561f865,0x07806048460183e,0x07806048460183e,0x048060980e01806,0x1f806018060181e,0x01806078120182e,0x0180e1180601806,0x078060484601826,0x1f8060180601806,0x0f11c0f11a3a806,0x0f0240f11c1b134,0x0f0240f11c090fc,0x0f11c090fc1b024,0x090241b0240f024,0x0f0240f11c0908c,0x091b4090241b03c,0x0908c0908c0b024,0x090240906c0f03c,0x75024130240902c,0x362681e2381e234,0x121f81e0481e238,0x360481e0481e238,0x1e0481e238121f8,0x121181204836048,0x360781e0481e238,0x460581204812048,0xea0781e04846048,0x1204812368120d8,0x3c0e7fa04826048,0x3c0903c8503c850,0x246d2140903c090,0x3c0903c0903c6d0,0xb4090ac090246d0,0x147b0240f0240f1,0x24e11b4091b4092,0x24210540f020010,0xac4702409024090,0xf81e158551d4090,0x78560481e1186e0,0x5812078460483e0,0x58121d86e0481e1,0x7812078100081e1,0x48120b856048120,0xb9060d81e1589a0,0x482604812048121,0xd81e15812078460,0x812048120486e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x1341b11c1b11a62,0x06c1b06c4706c4d,0x06c6506c471943f,0x11c0f0fc1b1340f,0x06c4d03c1b03c1b,0x06c4d03c231940f,0x03c1b03c2b06c0f,0x03c2b04c0f03c1b,0x1342b03c1b03c2b,0x03c0f03c650dc1b,0x2381e2347503c13,0x04836238362681e,0x0481e238121f836,0x238121f8360481e,0x048360781e0481e,0x0481e2681211812,0x38812048360781e,0x118121181604812,0x048361581e07812,0x048120481604812,0x4d03c4703c468c2,0x3f06c0906c4706c,0x6503c0903c47024,0x0903c470243f06c,0x230240906c0903c,0x0f03c0903c4d024,0x47024090240906c,0x0f03c0908c0908c,0x090246d0241b1d4,0x1e234b102409024,0x8e0d89a0788e238,0x8e0487e07812078,0x360481e0487e078,0x8e0481e238121f8,0x46048120d812078,0x1e048460788e048,0x120481204836078,0x160484604846058,0x12048120d81e078,0x1a8081209812048,0x6c4d03c4711c0f1,0xfc0f06c1706c470,0x3c090fc0f11c090,0x1c090fc1b11c090,0x1c0903c470240f1,0x34091a4090241b1,0x6c0f03c0908c0f1,0x8c0b02409024090,0x3c0f04c0908c090,0x24091b40906c750,0xd88d22409024090,0x68360d89a0d88e0,0xd88e3287e0d8ca2,0xf836078362681e0,0xd89a078362381e1,0x78da0d81e3281e0,0x7836070060d89a0,0x78562681e078360,0x681e0b81e1582e0,0x781e3286e2c8362,0x20781e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x1940f11c0f11a12,0x11c0f11c651340f,0x03c091940903c09,0x1940903c470243f,0x0242303c0902409,0x024091941d03c47,0x11c0908c4702409,0x024471943702423,0x024090240902447,0x0d81e2381e23475,0x2381e238362681e,0x0788e0487e07812,0x0481e0488e0d812,0x3681e0481204836,0x048360781e23812,0x118160481002812,0x0d81e0484606812,0x23812068120488e,0x4689a0482e04812,0x4d03c1b03c4703c,0x0f0244d06c4d06c,0x1b0240f11c090fc,0x0f11c090fc0f024,0x09034090241b024,0x090240906c0f03c,0x2b05c090ac4d024,0x090240906c0f024,0x090340905c090c4,0x12018120781cc84,0x8e018121f81e048,0x120481e07812078,0x120481201812018,0x120d80601812038,0x060b8120182e048,0x220180604806048,0x246d06c1b03c1a8,0x6c0903c091a40f0,0x5c0d024691b4430,0x341b1d40f05c090,0x5c0f024091b4090,0x241b0240f1c4090,0x3c310240f024090,0x24170240906c0f0,0x738502409024170,0xe83a0781e070060,0x781e07812078120,0x481e1581e0781e0,0x48ca0481e0788e0,0x181a0481e0581e0,0x78061c83a0d8120,0x68120181a018060,0x20781e2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x024030240f03a1c,0x06c090380500c09,0x0240903c0900c09,0x024230240f11c09,0x11c090240f11c03,0x0240911c090241b,0x0241b00c0302407,0x00c090240303409,0x024470240303403,0x0d89a078351d409,0x1f81e0488e0d89a,0x048360481e23812,0x0481e238121f81e,0x1181e0481204836,0x048360781e26812,0x1188e1381204812,0x238363a81e0b812,0x368120681236812,0x6c8120b8120b812,0x1b1340f11c1b132,0x090fc461141b134,0x0f11c090fc0f11c,0x0f0340901c1b024,0x1b0240f02c0901c,0x0f11c0901c09024,0x1b03c0f1340901c,0x0905c0902409024,0x091b40911c1b1d4,0x0905c091b409034,0x120182d0e40905c,0x060b8360b8060b8,0x0626806328ca048,0x2e0183601812018,0x060480601806018,0x06018060181a048,0x120c8060b806018,0xda0181a0d82e3a8,0x1a0182e0181a018,0x3c648220182e018,0x3c0911c65164650,0x940903c47024470,0x240f11c0903c091,0x240f02409024650,0x2409024650740f0,0xc40f0640911c090,0x94230240d03c471,0x240d0240d0240d1,0x1812014250240d0,0x7812048060b8360,0x780604806018060,0x182e01806018060,0x181e0b8060b8120,0xb80601806018060,0x782e158120c8060,0x182e119420181a0,0x181a018da0181a0,0x20182e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x06c4d03c4706a44,0x03c470243f06c4d,0x03c090fc1b11c09,0x06c0903c470243f,0x08c0f11c0902409,0x0241b03c0f13409,0x08c461140902409,0x11c1b1d40f05c09,0x1b409034091b409,0xaf40905c0905c09,0x148420781c0181c,0x0781e0481e07812,0x078ca0781207856,0x0481c0381207816,0x0781e0788a14836,0x1c81e0789a0781e,0x471940706c1705a,0x4d03c651948306c,0x0f06c0d03c0706c,0x6503c1b1340f06c,0x4d03c1b05c0f01c,0x1b03c1b0380706c,0x1b11c0f01c0f03c,0x1b1340f06c4d1d4,0x0f03c0f03c650dc,0x8e239fa0788d314,0x120d89a0d89a078,0x1e238121f8360c8,0x121f8360481e048,0x360481e0481e238,0x1e2681211812048,0x12048360781e048,0x4e0484605812048,0x1e0981e04846058,0x12048120488e0d8,0x3c0f1197c812048,0x3c0f03c0f03c470,0x1c651940f06c0f0,0x240f0240f0240f1,0x3c0f0240302c0f0,0x240e0240903c090,0xf40303c0f03c0f0,0x781e0081e01800a,0x081e05806008120,0x081e0581e0781e0,0x781e0d81e0d82e0,0x781e428e2078360,0x81e0781e078e20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x20c0f11c65049fe,0x024090fc4719465,0x0240f0340901c65,0x01c09024650240f,0x038090240f03409,0x024090240919489,0x11c7103c4702407,0x02447024650240f,0x263990240902409,0x32836268360d836,0x07836078ca32836,0x0d81e0d81e0d89a,0x0d81e0d81e3281e,0x0781e328520d81e,0x0d89a1581e1589a,0x078ca1b83607856,0x0f11a9481e0781e,0x651340f11c473f4,0x5f03c4702465134,0x0903c470243f11c,0x090fc650240f11c,0x0903c090fc0f11c,0x4d0242302409194,0x640340f11c0903c,0x2302c0902409024,0x0f0242302c27024,0x0911c0911c650dc,0x1cc340902409024,0x360781e0700a078,0x120781e0481e0d8,0x1e0481e15836078,0x12078160781e078,0x6e0183604806068,0x9a0181e0181e078,0x3c0f1b20881e078,0x240f0240f1b41b0,0x6c0903c0903c6d0,0xc40f0240f1b4090,0xb4090240906c0f1,0xb40906c6d0240f1,0x243f0243f02c091,0x24090241b03c0f0,0xac47184090240b0,0x39fa0788d404090,0xd89a0d89a0788e2,0x788e0487e078120,0xf8360481e0487e0,0x78560481e238121,0x4846048120d8120,0xd81e078120789a0,0x58120401e048120,0x48460584e048460,0x4812238360781e0,0x482604812048160,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x11c473f40f11a62,0x0241b1341b1340f,0x0240f11c090fc0f,0x11c090fc1b0240f,0x06c470240f0240f,0x03c4d0242302409,0x0240906c0f03c09,0x08c0908c0b02409,0x11c1b03c1303c09,0x024090240b02409,0x2381e2347502413,0x0481e238362681e,0x0481e238121f81e,0x238121f8360481e,0x048360481e0481e,0x0481e2381211812,0x04812048360781e,0x048460484605812,0x04812238360781e,0x048260481204816,0x651940f03c0e57a,0x0f03c0903c47194,0x090040f03c0903c,0x0f024170240f02c,0x0300c0303c0f06c,0x0100c1303c0f00c,0x360d82e0d899044,0x1e068121f836268,0x0e0d81207012048,0x1e068120781a048,0x0e0581204836048,0x12048120d81e048,0x560788e0480e048,0x12048360481e268,0x1a0489a04812048,0x243f19465024086,0x20150240f11c030,0x243f06c0903c030,0x24030243f024030,0x240902409024090,0x24090240300c010,0x4810aa401004010,0x3806048ee328ca0,0x18360781e018122,0x481204806048120,0x980604812048120,0x481204022018100,0x2008120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x11c651940902140,0x03c0906c090240f,0x024030241b13409,0x024090240902409,0x024090240300c09,0x04810a540102409,0x0481204806328ca,0x0d89a048120789a,0x048120481201812,0x428060181204812,0x048120481204812,0x090243f02190802,0x030243f02465194,0x030243f0240f024,0x1b134090240f134,0x090240302403024,0x0300c0102409024,0x010040102409024,0x020d80207800d24,0x020080207812008,0x02038120b816008,0x2e0080200802008,0x020080200806048,0x020080200802008,0x020080205802008,0x6c1b03c00782008,0x040100c01004010,0x040103c09004010,0x345f00401004010,0xec01004070243f1,0x040b00401004010,0x04070243f02c010,0x040100401004010,0x7812043990040b0,0x0812018120181e0,0x4802008360781e0,0x78120789a048120,0x081204812048360,0x080201802038060,0x580200812048360,0x480204816048020,0x8120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x00c0f03c0902118,0x0240903c0900c09,0x06c4d0240f02409,0x00c030040902409,0x094090240100401,0x0d89a0788e0788d,0x0487e078120d89a,0x0d812078120788e,0x078120788e0487e,0x07812048120d812,0x04812048120d81e,0x07812158121f816,0x05812048120d81e,0x688120581205812,0x0908c370dc09021,0x030240900c0900c,0x09024080446500c,0x4700c0908c01024,0x1b0240f0240903c,0x010240b02409024,0x020d80201800be4,0x020080207812008,0x020080201802008,0x020080200802008,0x020080200802008,0x020080205802008,0x3c006e200816008,0x0c010040106c1b0,0x3c0900401004010,0x040100401004010,0x04010040102c010,0x243f02c01004010,0x040100401004070,0x040b02c01004010,0xf81e1581e154250,0xf81e01812118060,0x181e01812118060,0x18060181e048060,0x68120183e038060,0x3806010260181e2,0x980603806038060,0x181e01812118060,0x185601806018060,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x11c473f40f11a6c,0x0241b1341b1340f,0x03c470243f03c47,0x0243f06c0903c09,0x06c0903c0903c47,0x03c4d0242302409,0x0241b03c0f11c09,0x0242302c0902409,0x03c0f0242302c27,0x0240b024090241b,0x0781cb44090240b,0x0790a0781e8381e,0x0781e0781207812,0x0487a0481e0481e,0x04802058120081e,0x008021081200816,0x469620781200816,0x4d06c4d03c4703c,0x470243f03c0906c,0x3f06c0903c0903c,0x0903c0903c47024,0x4d024690240906c,0x0906c0f03c0903c,0x0908c0b02409024,0x1303c0908c0b09c,0x090240911c1b03c,0x9d0240902c0902c,0x362681e2381e234,0x121f81e04836268,0xca0481e0481e238,0x1e0481e238121f8,0x121181204836048,0x360781e0481e268,0x460581204812048,0x1e048460584e048,0x120481223836078,0x720481205812058,0x3c0f024091a4088,0x240f1b403024030,0x3c0900c0906c090,0x240f11c09024090,0x1c090241b11c090,0x040700c01024091,0x240906c01004030,0x0401004090040b0,0x240805c090040b0,0x388e7e81e2353d0,0x4836268362681e2,0x481e238121f81e0,0x38121f8360481e0,0x48360481e0481e2,0x481e26812348120,0x4812048360781e0,0x584e04846058120,0x782607826048460,0x48da0488e0d8ea0,0x481604816048160,0x2048260]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x11c473f40f11a80,0x06c1b1341b1340f,0x0240f11c090fc0f,0x11c090fc1b0240f,0x0241b0240f0240f,0x0240f1340908c09,0x024090241b03c0f,0x04c0908c4709c09,0x11c1b1d40f04c0f,0x04c0902c091b409,0x4540904c0904c09,0x0788e239fa0788d,0x078120d89a0d89a,0x0488e0788e0487e,0x238121f8360481e,0x048360481e0481e,0x0481e2681211812,0x04812048360781e,0x098121188e13812,0x238363a81e0981e,0x338120581236812,0x808120981209812,0x0f11c473f40f11a,0x0f0241b1341b134,0x0f0240f11c090fc,0x0f11c090fc1b024,0x090241b0240f024,0x0f0240f1340908c,0x09024090241b03c,0x0f04c0908c0b09c,0x0911c1b1d40f04c,0x091b40902c091b4,0x8d4540904c0902c,0x9a0788e239fa078,0x7e078120d89a0d8,0x12078120788e048,0x120788e0487e0d8,0x120483623812078,0x1e0481e26812348,0x120481204836078,0x1e09812118141d8,0x12238363a81e098,0x120981205812368,0x2a0881209812058,0x4c1b06c0f11c010,0x1c0f0240104c010,0x04010040102c010,0x2c0101c0a0f4030,0x040100401004010,0x0401004010040f0,0x040103c0b05c010,0x040b004010040b0,0x788d404010040b0,0xd89a0788e239fa0,0x487e078360d89a0,0xd812078120788e0,0x78120788e0487e0,0x4846048120d8120,0xd81e078120789a0,0x584e04812048120,0x782607826048460,0x48da0488e0d8ea0,0x481604816048160,0x2048260]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x03c09024690221c,0x03c6d00c0900c0f,0x024030241b02409,0x00c091a4090240f,0x06c470240903c47,0x01c090244702409,0x0241b0040100c01,0x004010240102c09,0x020190240102c01,0x239fa0788d45409,0x0d89a0d89a0788e,0x0788e0487e07812,0x0487e0d81207812,0x0481e0488e0788e,0x268123481204836,0x048360781e0481e,0x118161381204812,0x3a81e0981e09812,0x058123681223836,0x098120581205812,0x473f40f11a80812,0x1b1341b1340f11c,0x0f11c090fc0f024,0x090fc1b0240f024,0x1b0240f0240f11c,0x0f1340908c09024,0x090241b03c0f024,0x0908c0b09c09024,0x1b1d40f1340f04c,0x0902c091b40911c,0x0904c0902c0902c,0x8e239fa0788d404,0x120d89a0d89a078,0x120788e0487e078,0x8e0487e0d812078,0x120d81207812078,0x120789a04846048,0x12048120d81e078,0x26048460584e048,0x8e0d8ea0789a078,0x1604816048da048,0xca0482604816048,0xac0f0240f194645,0x24651940f194653,0x84651740903c650,0x04652101b1940f0,0x041f0240102c010,0x040100401004650,0xd83638834eb4010,0xd8120d81e368360,0x59b207836079d60,0xd81e0d836078367,0xd81e0d836078120,0x980207802098360,0x480205802048020,0x0802009300d86e0,0x8360]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x11c473f40f11a80,0x0241b1341b1340f,0x0240f11c090fc0f,0x11c090fc1b0240f,0x0241b0240f0240f,0x0240f1340908c09,0x024090241b03c0f,0x04c0908c0b09c09,0x11c1b1d40f04c0f,0x1b40902c091b409,0x4f40904c0902c09,0x0788e239fa0788d,0x078120d89a0d89a,0x0487e0788e0487e,0x238121f8360481e,0x0d812078560481e,0x0789a0484604812,0x048120d81e07812,0x11816138120403a,0x3a81e0981e09812,0x058123681223836,0x098120581205812,0x091940f1915e812,0x09194651946503c,0x0f1940f0246503c,0x0b00401194850dc,0x0103c0104c09004,0x01004011940107c,0x8e7e81e23501004,0x36268362681e238,0x1e238121f81e048,0x121f8360481e048,0x360481e0481e238,0x1e2681211812048,0x12048360781e048,0x121181613812048,0x363a81e0981e098,0x120581236812238,0x123681205812058,0x3c09024690221c8,0x3c6d00c0900c0f0,0x24030241b024090,0x0c091a4090240f0,0x3c470240903c470,0x1c0902447024090,0x241b0040100c010,0x04010240102c090,0x201f0240102c010,0x39fa0788d454090,0xd89a0d89a0788e2,0x788e0487e078120,0x487e0d812078120,0xd812078120788e0,0x789a048d2048120,0x48360789a078120,0x181613812048120,0xa81e0981e098121,0x581236812238363,0x981205812058120,0x8120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x11c473fc0f11a80,0x0241b1341b1340f,0x0240f11c090fc0f,0x11c090fc1b0240f,0x0241b0240f0240f,0x0240f134091a409,0x024090241b03c0f,0x07c0908c0b09c09,0x11c1b1d40f04c0f,0x02c0902c091b409,0xf040927c0902c09,0x00836008060b800,0x008020081e04802,0x008020080600802,0x058020580200802,0x00802008020081e,0x078163a80200802,0x008160082600816,0x008160081600816,0x312140f41c84322,0x09024360840f3b8,0x0009c010046506c,0xd2043ad19401264,0xda019aa42812048,0x360181019812078,0x1201812018126f8,0x120480604810108,0x060080e04812048,0x120405a4c802008,0x02048124c812008,0xa4087fa04802008,0x243f06c1b024091,0x3c090240f134030,0x24090240306c0f0,0x340902409024030,0xbc090240900c090,0x2c370040100c080,0x24090040b024090,0x041f02409004090,0x4812348110e4090,0x6806048060781e0,0x18120d8120481e3,0x484604812078120,0x38120481e238060,0x4836238120481e2,0xd802008060080e0,0x081200816048120,0x381200816008020,0x2048122]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x11c473f40f11a80,0x0241b1341b1340f,0x0240f11c090fc0f,0x11c090fc1b0240f,0x0241b0240f0240f,0x0240f1340908c09,0x024090241b03c0f,0x04c0908c0b09c09,0x11c1b1d40f04c0f,0x02c0902c091b409,0x9b40904c0902c09,0x018020380604810,0x0481e0183600802,0x008120481200802,0x0481e0481207812,0x0481204812428da,0x6503c47039d6812,0x090fc4703c09194,0x091946503c090fc,0x091940903c0903c,0x0f0240e04409024,0x090240902465084,0x0f0244703c471c4,0x090246d02465024,0x8e7e81e23529024,0x36268362681e238,0x1e238121f81e048,0x7e0d812078121f8,0x12078120788e048,0x9a04846048120d8,0x120d81e07812078,0x161381204046048,0x1e0981e09812118,0x1236812238363a8,0x120581236812058,0x3c650215e812098,0x240104c01024090,0x04090240102c010,0x3c0900409024010,0x146d0240f024090,0x240910409024092,0x48d2043fd024090,0xf8120181e078120,0x48120789a018121,0x1812048360781e0,0x18120b812048120,0x080e04812018120,0x48120d802008060,0x480209812008160,0x480209802008020,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x034093bd07210be,0x02465024090dc0e,0x03c012c4010040f,0x048d2043ad19401,0x048120181e07812,0x0481e268060487e,0x048120d81e07812,0x048060481204806,0x008060080e04812,0x00826048120d802,0x008020480205812,0x093ac084b200802,0x2103c0903c09024,0x0f024090240903c,0x0b0040100401024,0x010240102c09004,0xd2042f900401004,0x120181e07812048,0x1e04812078da018,0x120480604806048,0x020180203812048,0x020581204836008,0x120080200802048,0x3c0902469021f48,0x0c090fc0900c0f0,0x3c0f0240903c4d0,0x240900c090241b0,0x240900c0905c090,0x040100c0101c090,0x240102c090241b0,0x0409004090040b0,0x681d0e409004130,0x781e8381e0781e3,0x38120788e759de0,0xd81e078120781e2,0x4812078120d8120,0x481e0789a0781e0,0x0812008160781e0,0xc04a0d812008160,0x780209812008164,0x200802008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x03c090246902230,0x0240300c0900c0f,0x03c4d00c090fc09,0x0241b03c0f02409,0x08c090240911c09,0x0240900c0900c09,0x0040100c0101c09,0x02c01004090241b,0x004090041302401,0x0788d2c40900413,0x078120d836078da,0x0481e0481e048d2,0x07812078121f836,0x11816048120d812,0x098123481621812,0x058363a81e0981e,0x058120581236812,0x078120789a04812,0x04812048120d81e,0x088220482604816,0x0303c0f024091a4,0x090fc0902403024,0x0f0240903c4d00c,0x09024090241b03c,0x090240900c091a4,0x010040300407024,0x0b004010240906c,0x010240102c09004,0xda073fd0240104c,0x1e07a0e0781e078,0x8e0781e048420e8,0x120781e26812078,0x12078120d812078,0x160481e0781e078,0x120081600812008,0x16008021e8420d8,0x020781e38812008,0x340f1b40e962008,0x246903c0906c1b1,0xfc1b0240f0240f0,0x6c0903c0903c090,0x0c0908c0b024090,0x4c0f04c091a40b1,0xb40902c1b1d40f0,0x240902c0902c091,0x6c0f03c0903c4d0,0x240b02409024090,0x48d2043ad0240b0,0x18120181e078120,0x38060487e048120,0x781e078120481e2,0x480604812048120,0x08060080e048120,0x0802048120d8020,0x480205812008160,0x2008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x06c1b03c6d03a58,0x0240f0246903c09,0x03c090fc1b0240f,0x1b40906c0903c09,0x02c430242302c09,0x03c1303c1302469,0x0246d0240b06c75,0x134090240b0240b,0x0241b03c0f0240f,0x02c0902c0902409,0x048121f81104409,0x04806048060781e,0x008060080e01802,0x048120781200816,0x048460081200816,0x008020481e05806,0x04802008020d802,0x4f8020081204806,0x048020481204836,0x1b004030340075a,0x010040300401004,0x010040f00401004,0x2302c0100401004,0x0102c0100407024,0x010040b00401004,0x010040103c0b04c,0x01004010040102c,0x1e0481236811274,0x120180604806078,0x1e2380604846048,0x1e0780604846048,0x120405604812078,0x120481e26806048,0x02038120481e018,0x120483600802018,0x260480205802008,0x020480205812008,0xb40f03c6d03a4e8,0x3c210740f03c0f1,0x240908c0f03c090,0xac0f0240f06c4d0,0x24090241b0240f0,0x3c0f06c4d024090,0x04090383503c090,0xf42103c1b04c010,0x4c0f00413004010,0x040f00413024010,0x7812048d2044390,0x1812018120181e0,0x48120788e018121,0x58120481e0781e0,0x789a01812048121,0x381204836078120,0x483600802018020,0x480205812008120,0x480205812008260,0x8020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x03c090246d021fe,0x00c0900c0900c0f,0x0240f03c0903c4d,0x0240f11c0302423,0x0240906c0f03c09,0x004030040702409,0x004010240906c01,0x0040b024090040b,0x044110240904c09,0x0181e07812048da,0x0789a0181201812,0x018121181207812,0x0788e048120788e,0x048120483607812,0x008020180203812,0x058020081204836,0x048020581204802,0x69021d681204826,0x0900c0f03c09024,0x0f0240900c0900c,0x0f11c0302423024,0x0906c0f03c09024,0x030040702409024,0x010240906c01004,0x090040b00401004,0xd2044110240104c,0x060481e07812048,0x120180604806048,0x121181207812078,0x8e048120788e018,0x120483604812078,0x020180203812048,0x020081204836008,0x260480205802008,0x3c6d03a4e812008,0x740f03d0703c0f0,0x6c4d0240f024210,0x3c1b03c1b06c0f0,0x3c0f11c0903c6d0,0x3c1b11c0f03c090,0x040b03c09194090,0x6c090040b004090,0x0413004010f4210,0x74090040b0040f0,0x78da0753d03c0f1,0xe81e07a0e0781e0,0x481e3681e048420,0x78360781e0d89a0,0x781e0d81e078360,0x781e26812078da0,0x78362381e078120,0x081607812328120,0xd81200816008120,0x0826008021e8420,0x0816078020981e0,0x20781e2e8120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x03c0f03c6d03a44,0x024210740f03d07,0x06c0f0240f1b40f,0x0240f0ac0f03c0f,0x03c0f0240f03c4d,0x024650240f06c47,0x02c010240102c0f,0x0043d0841b02401,0x02c0f03c1300401,0xb940f03c4d02401,0x108421085283838,0x0788e1b0521b81e,0x328ba0481e04842,0x008422204a04842,0x008020080200802,0x008260480205802,0x09024690220886e,0x0900c0900c0f03c,0x090240903c0900c,0x0903c4700c0908c,0x0906c470240f024,0x090240902447024,0x1b0040100c0101c,0x010040100409024,0x09024470240102c,0x1e0481236811094,0x7e0480604806078,0x120481e04806048,0x120789a01812118,0x120d88e0481e048,0x020381204812048,0x120483600802018,0x120481600802008,0x120488e04802058,0x1c473f40f11ac68,0x241b1341b1340f1,0x240f11c090fc0f0,0x84090fc1b0240f0,0x240f0240f11c4d1,0xc40908c090241b0,0x241b03c0f0240f1,0x242302c09024090,0x3c130242302c270,0x244706c7503c130,0x242b02c990246d0,0x24130240b0240b0,0x78120487e044390,0x788e018120181e0,0x480604836048120,0x3806008120481e0,0x483600802018020,0x080204802058120,0x702e01812118020,0x481207032048120,0x488e048120d03e0,0x8120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x06c0100c1700258,0x0040103c0900401,0x0040305c0100401,0x02c010040100401,0x04c010040f02c01,0x0040102c0100401,0x02c230040b0040b,0x02c0104c0102c0f,0x02c0102c1f12401,0x02c0102c0102c01,0x04812368111d401,0x36806048060781e,0x048060487e0481e,0x01812118120481e,0x0481e048120789a,0x04812048120d88e,0x008020180203812,0x048020581204836,0x058120481600802,0xc28120488e04802,0x0903c09024eb021,0x09024080a40806c,0x0f11c090240f11c,0x090246511c09024,0x010240f0240911c,0x0102c0100401004,0x090040b00401024,0xfa075290240911c,0x36268360788e239,0x1e23812078360b8,0x3623812078121f8,0x120788e0481e048,0x1e0481204836238,0x120d81e07812118,0x1e2382e04812048,0x1e0981211816138,0x12238360f81e098,0x120581205812058,0x3a6281209812058,0x341b03c4711cfd0,0x3c470240f0241b1,0x241b0240f0243f0,0x241b0240f0240f0,0x3c0f0240f024090,0x5c09024090241b0,0x242302c2703c470,0x6c1f0240b03c130,0x240b0240b024470,0x240b0240b0240b0,0x781623886004d90,0x4802098020d8360,0x0802008020081e0,0x08020080e078160,0x081e00802008020,0x080200802008160,0x381e0582e008020,0x580209802038161,0x5802058020f8020,0x580205802058020,0x802058020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x03c0b11c430026c,0x03c090040106c1b,0x004010040100407,0x004010040b00403,0x01c0f02c0100401,0x004010040100401,0x09c0f02c1700401,0x02c0104c0101c0b,0x02c0102c0107c01,0x02c0102c0102c01,0x2381d1840102c01,0x0d8120d89a0d81e,0x3281e0481e23812,0x0481e0481e04836,0x0481e0481204836,0x04812048360781e,0x048160788e38812,0x0d83e0782607826,0x04816048160488e,0x048260481604816,0x130040305c0e8ea,0x0103c090040106c,0x0f04c0100401004,0x010040100401004,0x010040100403004,0x170040104c01004,0x0104c0102c0f04c,0x0102c0107c0104c,0x0102c0102c0102c,0x353640104c0102c,0x3609802098060b8,0x02008ca32802008,0x02018020089a008,0x020080209802008,0x16008020d826008,0x020080200802008,0x26008160d826118,0x260f89200826008,0x16008ce00816008,0x260081600816008,0x940f11c0e9da008,0x244703c09194eb1,0x940903c0903c470,0x240f0240f11c091,0x240f02409024650,0xb4090246409c0f0,0x9c0f11c17024080,0x2c0f04c0908c0b0,0x240911c6507c090,0x2c0902c0911c0b1,0xd40902c0902c090,0xd89a0d81e2381d1,0x481e23812078120,0x481e048360481e0,0x4812048360481e0,0xd81e078120789a0,0x382e04812048120,0x581e098120581e2,0x5812238360f8120,0x581205812058120,0x812058120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x1746503c4703a12,0x11c0911c0f02465,0x024650240f0240f,0x024650240f0240f,0x0840f0240f02409,0x1c4090240902465,0x03c130240b03c47,0x0240b1941f0240b,0x0240b0240b0240b,0x048120486e042f9,0x008020081207812,0x048160080200802,0x0481e0481207812,0x0488e048123288e,0x008120581204812,0x170023a8120488e,0x090040106c0100c,0x01004010040103c,0x01004010040f02c,0x0103c0b00401004,0x0b0040100401004,0x0b03c0b05c01004,0x1f0040b00413004,0x0b0040b0040b004,0x0b0040b0040b004,0x020182e00439004,0x0207812008020d8,0x020180200802008,0x160080200802008,0x020080207816008,0x460080200802008,0x02098020581e058,0x020583e24802058,0x020580205802058,0x0c17001cc802058,0x3c090040106c010,0x0c0100401004010,0x040100401004010,0x04010040102c010,0x3c0b04c01004010,0x040102c01004010,0x2c0b12401004010,0x69fa0d899594010,0x6a0e0d89a0d89a2,0x28b20d8360d89a2,0xd81e0d8ca328ba3,0xd81e0d89a0788e0,0x78da3281e0d81e0,0x681e0d81e0d89a0,0x681e078ca078362,0x68360f81e158261,0xe8363a81e158261,0x981e098ca3e86e2,0x81e4c81e0981e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x03c0f03c6d039e0,0x024eb3bc0f03d07,0x0841b03c0f06c71,0x03c0903c0f03c08,0x03c4d03c0f06c0f,0x02c010240102c0f,0x04c980a41b02401,0x0040f0040103c01,0x239fa0788d4f40f,0x0d89a0d89a0788e,0x0788e0487e07812,0x1f8360481e0487e,0x0788e0481e23812,0x348120483623812,0x0781e0481e26812,0x1e8120481204836,0x0981e0981211814,0x36812238363a81e,0x058123681205812,0x69021d681209812,0x0900c0f03c09024,0x1d0240e03c0300c,0x0f0240302409068,0x0903c0900c09024,0x070240911c09024,0x0906c0100403004,0x01024090040b024,0x1e1551502401004,0x361881e158567e8,0x121181e04836188,0x360481e0481e158,0x1e0481e388120b8,0x120b81204836078,0x360481e0481e158,0x7e0481204856048,0x26078260482e050,0x8e048560d8ae078,0x160482604816048,0xfc0870a04856048,0x240303c0f024090,0x0c0905c0f024030,0x040702409024090,0x240906c01004030,0x24090ac01004010,0x8c1b0240903c6d0,0x242b02409024080,0x39fa0788d594090,0xd89a0d89a0788e2,0x38121f81e238120,0x38120788e0481e2,0xf81e238121f8362,0x48120d812078121,0x38120789a048460,0x4812048360781e2,0x98121188c228120,0x38363a81e0981e0,0x981205812368122,0x81209812098120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x1746503c47039ea,0x03c470240f02465,0x0240f0246511c09,0x02409024650240f,0x024650840f0240f,0x03c4705c0902409,0x124650240f02447,0x0246d0240911c6d,0x7e81e1550102409,0x2b86e2b81e15856,0x158121181e1b86e,0x3486e0481e0481e,0x0481e0481e36812,0x158120b8120481e,0x0486e0481e0481e,0x0b8542381204812,0x3d8362b81e09812,0x05812058120586e,0x158120581205812,0x090243f02186812,0x0900c0900c15044,0x370240302417024,0x150040302049024,0x010040100401084,0x0903d07024090ac,0x11024090ac09024,0x02148420181a074,0x020080201802008,0x020080201802008,0x020580200816008,0x76008020081e058,0x164c80205802008,0x020080200802078,0x020081605802008,0x31fe80205816168,0x6c4d06c1b11c1b1,0x040101c3b194650,0x040104c0101c030,0x2c1b00401004010,0x043b0040102c010,0xec2300401004010,0x04010ec0101c1b0,0x0401004010043b0,0xd89a263fd004010,0x29060d89a0d89a0,0x7836268ca038ca3,0x981e03836078360,0x78ca07836078360,0xd816078160d89a0,0x7836078362681e0,0xd81e0d89a3a81e0,0x781e0781e3286e0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x20c6506c17059f4,0x0ec0f0fc1b03c65,0x01c1b03c1b03c65,0x03c6503c1b04c0f,0x03c0b06c4d03c1b,0x03c0f06c0f06c4d,0x13c1b03c1b13423,0x03c650dc1b13475,0x0d8994040f03c0f,0x239fa018760d89a,0x018760d8060487e,0x018060d8060487e,0x0d8060487e01876,0x0183e0180601806,0x018060d81e0489a,0x0789a0180601806,0x018460384e0d8ea,0x018d20187e018d2,0x0180e0180e0180e,0x651948282201826,0x4d1943b00c3b0fc,0x030244700c3b194,0x071940302403194,0x030fc0300c0700c,0x07194890201300c,0x0300c0300c0700c,0x6500c090fc6d00c,0x0300c0300c0308c,0x8e329063242500c,0x061f8ca018121f8,0x12018ca1f876138,0x0e0187e018ca018,0x12048060180e018,0x5e0180e01806329,0x121f8da01806010,0x8601806118ca018,0x06018060187e348,0x94eb1947aaf2018,0x243f00c3b0fd031,0x180b00c3b194030,0x0c650fc030243f1,0x0c090fc030ec030,0x7c0300c0300c650,0x0c640c408054030,0x0c020cc0300c030,0x0c3f194990dc3b0,0x1c2700c3f1a4b30,0x0c0700c6900c230,0x0c6900c0700c070,0xd81e2381e235010,0xd81e018121f8061,0x18121f88e7e8061,0xf8061d8060181e0,0x18060181e018121,0x4812238060f8060,0x1806018060181e0,0xf81e38812058060,0x180e13806348061,0x380603806348061,0x80605806038060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x07c030040902190,0x024030242300403,0x004030040300c09,0x00c0f0240300c03,0x0040700c0101c03,0x1a4030040100403,0xf540300c0300c09,0x00802048060781c,0x008160181a0080e,0x0080e0080e00816,0x008020080201802,0x008020080204802,0x0480e068020380e,0x0080e0080200802,0x03802008020080e,0x0900c0f039f4802,0x010240703401004,0x270040700401004,0x07004070040704c,0x010040102401004,0x070040700401004,0x010040901c0d004,0x0710c0100401004,0x249b4010040101c,0x0e3380e368d2388,0x0e0380e0980e068,0x0e03826038da4d8,0x26058e20380e038,0x0e0380e0380e038,0xec0f11c0f11a808,0xec0f00c090fc030,0x0c0f00c090fc030,0xfc473f4030ec030,0x0c0300c0f00c090,0x240911c0307c030,0x0c0300c0300c0f0,0xfc0f1c40902c030,0x1c0301c031a4030,0xa40308c0709c030,0x34031a40301c031,0x487e0181e4081d1,0x181211806078060,0x1826038060181e0,0x4816048ae1508e0,0x307e0180e018460,0x18260180e018460,0x180607812048160,0x18121f82e018060,0x1806018060181e0,0x8060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0x0040300409021f4,0x024230040304c03,0x1040300c0902403,0x0242b0040300c02,0x03c0900c0302403,0x004070040100c03,0x0040700c030fc03,0x00c030246d00c03,0x0781d1840300c03,0x018020080204806,0x0080e0080200802,0x00826008160488e,0x030860080e0080e,0x268020080e0080e,0x038020080205812,0x0382e0080e00802,0x008020380200812,0x0080e0380203802,0x010240303c0e782,0x010040100c01004,0x010040901c0b004,0x0102c0100401004,0x0101c0101c0104c,0x0705c0101c0101c,0x010040100401024,0x0701c9b00401004,0x1e1581e15501004,0x1e01812118060f8,0x1e01812118060f8,0x121580609806018,0x06018060181e048,0x121188e7e806098,0x060180601812018,0x1e2681205806018,0x06038061f806118,0x060580603806038,0x06058061180e138,0x1c0902507021c28,0x240900c0900c872,0x8c0302417024090,0x24030dc03024090,0x246f03c03020490,0x040702401004012,0x3c6d024090ac030,0x742502403024090,0x0802449120700e0,0x080200802018020,0x080205816078020,0x081600802058020,0x080e078162384e0,0x08160080e008760,0x08020081e0582e0,0x081600802008020,0x2008160080e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x0040900c0f03a08,0x004010040300401,0x01c010040900401,0x004070040100407,0x004070240711c27,0x004070040704c27,0x0040901c0d00407,0x004010040100401,0x0940101c0101c01,0x1f8020180204811,0x018020181e01812,0x008060980601812,0x078460180604846,0x048060184601806,0x01802038060181e,0x018020380600802,0x018123480601846,0x628060107201806,0x010040900c0f03a,0x0104c0100c0d004,0x0b0240100407004,0x0701c0100401004,0x0711c2700407004,0x0704c2700407024,0x0701c2700407004,0x010040901c0d004,0x010040101c01004,0x070183700407004,0x1e1581e15461004,0x1e01812118060f8,0x1e01812118060f8,0x121580609806018,0x06018060181e048,0x061181e26812158,0x0603806038061f8,0x8e7e8061f806038,0x060181e01812118,0x313680601806018,0x1c3b01c470fc4d1,0x1c0701c1301c0d0,0x1c0701c1302c4d0,0x4c0711c2726c070,0x1c0701c0701c070,0xb81e1581e154750,0x481e158121b8c61,0xb812078560481e0,0x481e04092078121,0x78560b8120481e0,0x486e0d81e158120,0x785626812048120,0x480e1b80e048460,0x406a0480e0480e0,0x2048460480e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0x00c230dc630da1c,0x024030dc0302423,0x0240300c030dc03,0x00c0300c030dc6f,0x00c3700c0908c47,0x00c0300c0300c23,0x04c0308c0908c47,0x01c0301c0301c37,0x08c0301c030fc03,0x048060781d18403,0x0480e0080e00802,0x048020080200802,0x0080e0080200802,0x008020480e06802,0x008020380200802,0x0080e0480e06802,0x0384e0080e00826,0x0080e0080e0080e,0x0e89a0080e0080e,0x01004010240303c,0x07004010040100c,0x010040102407004,0x0901c1700401004,0x010040100401004,0x0901c4d00407004,0x0101c1309c0101c,0x0101c0101c0101c,0x0101c0101c0101c,0xbe0788e0788d3b4,0x120788e0d89a368,0x120788e0487e078,0x8e048d20d812078,0x120d81207812078,0x1e0481211816048,0x12058120d81e388,0x1215826048da048,0x1e078121f81e238,0x120488e048120d8,0x1aa881205826048,0x340f11c473f40f1,0xfc0f0241b1341b1,0x240f0240f11c090,0x1c4d184090fc1b0,0x241b0240f0240f1,0x240f1c40908c090,0x24090241b03c0f0,0x4c0908c0a14c090,0x1c1b1d40f04c0f0,0xac0b264091b4091,0x4c0902c0902c090,0x48121f810f54090,0x3806048060781e0,0x18120d8120481e2,0x080e04812078120,0x48120d802008060,0x080200812008160,0x7096048120702e0,0x48120d09e048120,0x8120488e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0x03c09024690223a,0x03c6d00c0900c0f,0x024030241b02409,0x0240f11c090240f,0x144090240e13409,0x0240911c090241a,0x004030040702403,0x0040b0240906c01,0x0040b0040100409,0x235650240911c09,0x2681e2388e7e81e,0x1f81e0483626836,0x0481e0481e23812,0x0788e268121f836,0x048120d81207812,0x078120789a04846,0x04812048120d81e,0x118142a81e2382e,0x3a81e0981e09812,0x058123681223836,0x048160481604856,0x3f024085f204826,0x030246902465024,0x1b03c0f00c091a4,0x09024030240900c,0x090f40300409024,0x03024010240102c,0xb10040902403024,0xda2f81e2381e234,0x1e0481e23836268,0x1e0481e238121f8,0x1e2381234836048,0x12048360481e048,0xe20781204846058,0x120481604836078,0x1e2381215812368,0x120d81e078121f8,0x120581204812048,0x1c473f40f11a628,0x241b1341b1340f1,0x240f11c090fc0f0,0x1c090fc1b0240f0,0x241b0240f0240f1,0x240f1340908c090,0x24090241b03c0f0,0x285703c4705c090,0x1c1b03c0f024230,0x2c0902c09024091,0x383623425024090,0xd8360d8e2388362,0xd90a0d8e24287e0,0xa81e0d81e0d81e0,0x78da3890a078363,0x78362681e0d81e0,0x78460781e388360,0x38360788e0d89a0,0x781e1e8420d81e2,0x20781e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0x06c1a34c1b0694a,0x068d106c1b06c71,0x03c1b2141b1941b,0x03c0f0041b03c1b,0x06c0f06c1b0041b,0x043550f40f0240f,0x018361f90a42812,0x42908338ca0d8e2,0x0190a1f83607836,0x0081e4290a018ca,0x0790a388ca0086e,0x0190a420ba07836,0xad834318ca328ca,0x43d024091a8586b,0x41b134030f43f0e,0xc6d06c5503c6d19,0x8611940306c3d03,0xc0016c1b03c3d00,0xc0f0f471194010d,0x421224650085f06,0x8124287cd74210f,0x90a1f90a4290a04,0x81e1f90a0d8ca01,0x8e20790a0d8e201,0x81e4290a0190a0d,0x8ca0090a1b80242,0x8ca328064281e07,0x039b881e320c232,0x03c3703c0e38c0f,0x03c0f0240f03c09,0x03c6d0240f08c0f,0x06c0903c6d06c09,0x03c0f03c0f0f485,0x03c4703c1b13409,0x03c210240f11c09,0x0781e04810b940f,0x048020780607806,0x078360c81e07802,0x0481e238120788e,0x238360781e07842,0x0787a078360481e,0x81e0781e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0x08c1d084090217c,0x0042100c3700c21,0x08422194370041b,0x0f43d0546f0dc03,0x06c7100c0f08c21,0x03c1b03c1b19437,0x0d8351840f03c85,0x428360d836388e2,0x388360783642836,0x0d81e388363881e,0x420ba078363a81e,0x3881e0d8e207826,0x078363883e07836,0x0788e0d81e428e2,0x2f0ca0d81e23836,0x0789a0781e07898,0x1b1c41b06c1a7d2,0x0f06c8506c71214,0x1b03c1b1c40f214,0x132140f06c7503c,0x4d0c41b03c0f0ac,0x0f03c7106c0f06c,0x1b03c4706c7103c,0x0f0f42106c0f11c,0x1e073fd03c0f03c,0x12078ca0788e328,0xca0481e0481e238,0x12078120482e058,0x12238120488e078,0x2a078103481e158,0x8e0481204812108,0x120781207856048,0x8e3681204812328,0x7c0f11c468ea048,0x7c0f0240f11c650,0x240f0240f11c090,0x4c090241702c650,0x244703c0903c2b0,0xac0904c470cc090,0x246f03c081a40f0,0x241302409024092,0x943703c0903c2b0,0x340911c09024091,0x88360d8d20d834c,0xd834688360d8363,0x783642836328360,0x781e00836078360,0xd8020f836008260,0x481e0d81e0d8020,0x8021e81e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0x1c41b11c1b11a62,0x06c1b06c4706c71,0x06c8506c712143f,0x06c7103c3f06c0f,0x2140f06c0f06c0f,0x03c1b03c0f0ac13,0x06c0f1c41b1c41f,0x1340f0ac0f03c71,0x03c4706c0f11c1b,0x03c0f03c3d0841b,0x008060042503c71,0x0081e008020081e,0x348da2880200802,0x1d8020f83c36812,0x358021d8020f802,0x048021d8020f83c,0x00802008020081e,0x008020f81e04802,0x1d8023380200802,0x3b1a43a4da00876,0x3b134670ec3b1c4,0x1f1c46d0ec3b0ec,0x2b19c670ec1f19c,0x3b07c3b0786f134,0x1ccd43b11c3b07c,0x1e8381e0781e368,0x12078121090a078,0x362381e0781e078,0x1e3281e0d81e078,0x120081607806078,0x020084204802058,0x1a8a81e07802058,0xfc1b11c4d3f41b1,0x6c1b06c4d1341b0,0x6c651945d1943f0,0x6c4d03c3f06c0f0,0x940f06c0f06c0f0,0x6c0f06c4d03c2b1,0x3c1b03c1b1340f0,0x487106c4d08c0f0,0x3c2b04c1b03c2b0,0x4c0f194371741b0,0x353d03c0f04c0f0,0xd8e238836238362,0x287e0d8360d88e0,0xd81e0d90a0d8e24,0xd81e0d8e2078d20,0x58264281e0d81e0,0x88360f81e0981e1,0x78e20d8e20f81e3,0x78e2078e20d8ce0,0x788e0d8e2078560,0xe8420d81e238360,0x78e2078260781e1,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0x1841b1341b13294,0x06c1b1341b1c471,0x2141b1c4851dc1b,0x1c40f1b41b03c1b,0x03c1b03c1b03c1b,0x1c41b07c0f04c85,0x1c41b1c41f13c0f,0x1c40f1c48519c0f,0x11c1b1c40f0ac0f,0x0841b03c4706c0f,0x1cc0f04c0f03c3d,0x3a89e1183ca540e,0x338d23e83e0f846,0x098ea3883e3383e,0x098ce0983e0983e,0x0985a0f826168ea,0x6c826098821283e,0x711c41b11c1b11a,0x3f06c1b06c4706c,0x0f06c8506c71214,0x0f06c7103c3f06c,0x132140f06c0f06c,0x0f06c1f03c0f0ac,0x8519c0f06c7107c,0x7103c2303c0f1c4,0x0f11c1b03c4706c,0x1303c0f0f42106c,0x8e0788d1840f03c,0x120788e0d89a078,0x120788e0487e078,0x8e0487e0d812078,0x120d81207812078,0x260481211816048,0x12048120d81e078,0x7e0788e04856048,0x12048360781e048,0x3a0481604812048,0x3c4711cfd03c469,0x3c0906c4d0243f0,0x3c0903c470243f0,0x3c470243f06c090,0x240906c0903c090,0x3c0903c4d024230,0x24090240906c0f0,0x242302c0f11c1f0,0x24090241b03c0f0,0xd4090240b0240b0,0xd8e20788e0788d1,0x487e078360d88e0,0xd812078120788e0,0x7812078da0487e0,0x1816048120d8120,0x981e07826048121,0x481236812048360,0x487e0788e048460,0x4812048360781e0,0x812048120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 6 (readPacked [0x1dc090fc0f02230,0x0fc0f0241b1343e,0x0241b0240f11c09,0x11c4c1e4090fc0f,0x024090241b0240f,0x06c0f03c4d04c0f,0x024230240902409,0x06c0f03c4708c0f,0x05c091b40902409,0x018011840902417,0x0187e1f0ee00876,0x00876008760d802,0x008760d80200802,0x00802008761d0f6,0x2680e0d81e00802,0x008020080200806,0x008763383607802,0x00802008020083e,0x008021d876008ce,0x0f024090242a48a,0x0900c090240303c,0x0900c0900c09004,0x1b03c0f02409024,0x090240902409024,0x8e0788e368bd364,0x120d89a0d8e2078,0x1e238121f81e368,0x121f90a0481e048,0x360481e0481e368,0x160484605812048,0x160d81e078da048,0x560481236812048,0x1e0487e0788e048,0x120481204836078,0xdc3689a04816048,0xb4370dc751c0c70,0xdc371d46d0dc371,0x143706c371c4370,0xdc1b0dc7506c372,0xd43706c1b1c4750,0xdc6d06c371c41b1,0x6c4d0dc1b0dc1b0,0x6c470dc1b134370,0xd41b0687c1fc370,0x6836048d20d834c,0x7836048d20d8362,0xd81e0d8360d1960,0x4836368360d8120,0x781e0d1061b8360,0xd81e0d8360d81e0,0x8366e81e0481e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c222 : R 222 6 (readPacked [0x024852140f03a30,0x03c090fc6d17c0f,0x0240f024691b08b,0x03c090fc6d21475,0x1a46d2140903c09,0x1b4852140f02409,0x0246d024091b409,0x1940f0243f03c09,0x214090240822083,0x04810d240902408,0x238060487e32872,0x07806048d20481e,0x04812048060d81e,0x4281204812360fa,0x048da0181204810,0x048060481204812,0x0e7820481204806,0x0903c0906c1b03c,0x5f06c0903c0903c,0x0f0246d024691b4,0x091b40903c7103c,0x0f03c09024691b4,0x3f03c090240906c,0x090241b03c0f024,0x61024090240911c,0x363881e2381e234,0x121f81e04836268,0x360481e0481e238,0x363a81207812368,0x12348da048da048,0x12048360781e048,0x121181236812368,0x1e078121f81e238,0x120488e048120d8,0x740902168812048,0x207f0240900c370,0x24030240900c090,0x8c0902409374030,0x240903c4700c090,0x246d0241b0240f0,0x781ceb409024090,0x7812078120d8360,0x48da0d812078120,0x68120d8ea0481e0,0x7812048d2368123,0x68da048120d81e0,0x78121f81e048123,0x488e048120d81e0,0x812048120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c228 : R 228 6 (readPacked [0x06c1b03c0d039e0,0x0246903c0903c09,0x1d0810241b0240f,0x1b4091b40906c6d,0x06c0f03c0902469,0x024091b40902409,0x06c0f03c090fc0f,0x024090244702409,0x0d8360781ceb409,0x078120781207812,0x048121f88e0d812,0x04812048360781e,0x0781e0484607856,0x238120481204836,0x048363a81207812,0x368120488e3610e,0x0f0ac0f11a1c812,0x0f00c0908c0307c,0x030fc0303c4d00c,0x0303c0900c3b0fc,0x1300c3f00c3f00c,0x0303c090242300c,0x0300c0300c2300c,0x0f00c0908c0304c,0x0300c0308c0300c,0x9a0d835184030fc,0x1e0d89a260f20d8,0xae1d0f60788e1b8,0x8e0d81e0d81e1b8,0x1e0d81e0d89a078,0x363a83e0d81e1b8,0x1e0786e0d836078,0x362687e0d876078,0x1e1b8360d81e158,0x4a0781e2682e078,0x3c0906c0903c0e8,0x6c0903c0903c090,0xac51024230aceb0,0xc45303c4d024230,0x242b03c4d03c6d0,0x3c0903c09024470,0x7c090240906c0f0,0x6c0f03c0908c0f0,0xb40911c2b024090,0xb88e2b8ae268989,0xb88e2688e2688e2,0xb8e238856388da2,0x586a26856238562,0x388e158ae1889a1,0x88e2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c234 : R 234 6 (readPacked [0x1c40f11c0f11a44,0x0fc0f0241b1341b,0x0240f0240f11c09,0x0240f1b4090fc1b,0x02c090241b0240f,0x03c0f0240b02423,0x0246d0240902c1b,0x0fc0f11c090ac09,0x0240906c0f03c09,0x2740902c0902409,0x0d8e20788e0788d,0x0487e078120d89a,0x0d812078120788e,0x07812078da0487e,0x058120483638812,0x078e20781204846,0x048da0481205836,0x1f81e2381215812,0x048120d81e07812,0x3a8120581204812,0x1b1c40f11c0f11a,0x090fc0f0241b134,0x1b0240f0240f11c,0x0f0240f1b4090fc,0x0b0246d0241b024,0x1b03c0f0240908c,0x090246d0240902c,0x090fc0f11c0908c,0x090240906c0f03c,0x060b3ad02409024,0x120080611802018,0x0600802018ce008,0x020080201802048,0x7e008120f802008,0x020080200802018,0x260f80605826008,0x020080200802018,0x242a73200802008,0x240303c0f024090,0x040100c01024030,0x2409024090040f0,0x6c01004030243f0,0x241302401024090,0x3c090240104c010,0x24090240906c0f0,0x181e36371024090,0x7812008020d8020,0x980200802008020,0x0802008020081e0,0x08020487e098020,0x080200802008020,0x080200802008020,0x80209826008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c240 : R 240 6 (readPacked [0x1c40f11c0f11a44,0x0fc0f0241b1341b,0x0240f0240f11c09,0x0240f1b4090fc1b,0x02c090241b0240f,0x03c0f04c0902423,0x0246d0240906c1f,0x0fc0f11c0908c09,0x0240906c0f03c09,0x3b4090241302409,0x0d8e20788e078d9,0x0487e078360d89a,0x3681207812078da,0x0481e3681234836,0x048120d8da0481e,0x078e207826048da,0x048da048160d83e,0x04856048da048da,0x0781e04126078e2,0x098120481204836,0x0f11a6c81238812,0x1b1341b1c40f11c,0x0f1b4090fc0f024,0x091a41b0240f024,0x6d0240f0240f1b4,0x130240b0240906c,0x0b06c1f03c7103c,0x6d0246d02467024,0x3f03c6d0242b024,0x090241b03c0f024,0x091c40904c09024,0xe20788e078d9364,0xd2078120d89a0d8,0x1207812078da048,0xda078da048d20d8,0x12048360481e048,0x1e3881e09812368,0x1233812368360f8,0x121581236812368,0x1e078121f81e368,0x2604812048120d8,0x6c1a75a048e2048,0x6c1b1341b03c6d0,0x68b703c1b024690,0x6c0f06c6506c1b0,0x040106c0906c6d0,0x3c0104c0f06c710,0x040106c0107c1b0,0x3c0f06c0f06c1b0,0x788d314010043d0,0xd89a0d8e20788e0,0x788e0487e078120,0x48d20d812078120,0xd81207812078da0,0x782604816048120,0x48160d83e078e20,0x48da048da048160,0x487e0788e048560,0x4812048360781e0,0x81205812098120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c246 : R 246 6 (readPacked [0x06c0e2ec65020a0,0x0f07d03c1b0240f,0x464bd0041b00401,0x008403f17a1b810,0x0d8120d81e5e802,0x7106c7098a00802,0x0f06c7106c7106c,0x0f0dc750dc7506c,0x7103c6d0dc370dc,0x0f06c0f06c0f06c,0x7106c7503c710dc,0x7b06c7506c7503c,0x4d03c7103c710dc,0x1b03c4706c7103c,0x0f03c3706c1b03c,0x8d4f40f1d40f134,0x9a0d8e20788e078,0x8e0487e078120d8,0x360481e048d2078,0x1e368e040812348,0x120d81207856048,0xe20782604816048,0x16048160d83e078,0xda048da3697a048,0x7e0788e04856048,0x12048360781e048,0x120581209812048,0x6c1a3441b069728,0xb41b06c1b1341b0,0x3c1b06c0f06c1b1,0x6c710040106c1b0,0x6c1b0041b0040f0,0xf40f0240f06c0f0,0x381e234c506c010,0x4836268363881e2,0x481e368121f81e0,0x6812348360481e0,0x48360481e0481e3,0x881e09812058120,0x3812058360f81e3,0x581236812368123,0x78121f81e238121,0x4812048120d81e0,0x204816048260]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c252 : R 252 6 (readPacked [0x1c40f11c0f11a62,0x1a40f0241b1341b,0x0240f0240f1b409,0x0240f1b4091a41b,0x02c090241b0240f,0x07c0f1c40f04c09,0x1b40919c091b41b,0x1b4090ac091b409,0x06c0f03c090fc0f,0x024130240902409,0x018ca0117d02471,0x0d810468360d19a,0x0d802009084181e,0x642827897600802,0x1b038cf00c6500c,0x012140106c1b024,0x360d2bd06c01004,0x360d8360d89a0d8,0x360d81e0d836078,0x1e0d8e21b8361b8,0x6e0d8361b83e1b8,0x1e07836078360d8,0x3c4698a0d8361e8,0x6c4d06c7103c470,0x3c6d0246903c090,0x246906c0903c090,0x6c0903c0903c6d0,0x3c130240b024090,0x246d06c1f03c710,0x246d0246d024670,0x243f03c6d0242b0,0x24090241b03c0f0,0x540931c0904c090,0x48d20d83604810f,0x48d20481e238060,0x48060d836078060,0x781204806078120,0x48261b836008020,0x080207802098120,0x480604832048120,0x481604812048060,0x8020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c258 : R 258 6 (readPacked [0x1341b06c09021cc,0x1a40903c4700c09,0x00c1b06c0f00c09,0x0240900c0902409,0x04c0106c0100409,0x004090040b02401,0x0240900c0902401,0xdc4010040902403,0x04806321aa04810,0x01812348060411e,0x01812048da01812,0x00812048120710a,0x04802048025b802,0x048125d81200816,0x048120181201812,0x4703c4698a00802,0x090dc570dc7503c,0x0903c6d0246903c,0x6d0243f0dc0903c,0x090dc0903c0903c,0x7503c130240b024,0x6d0246d0dc3b06c,0x4d0246d0240b024,0x0f0243f03c47024,0x09024090243706c,0x8d3140902c0911c,0x9a0d8e20788e078,0x8e048d2078120d8,0xd20d81207812078,0x1207812078da048,0x2604816048120d8,0xda0d83e078e2078,0xda048da04816048,0x7e0788e04856048,0x12048360781e048,0x120581209812048,0x5c09024090f9688,0x3c0302403024643,0x0c0900c09024030,0xdc090040b004090,0x240900401024012,0x040900c0900c090,0xb83a04810a04010,0x081201806048061,0x480204802108020,0x1812018106e8120,0x480600812058020,0x200802048120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c264 : R 264 6 (readPacked [0x1c40f11c0f11a94,0x1a40f0241b1341b,0x03c091a40f11c09,0x1c0870246906c09,0x06c0903c0903c6d,0x03c130240b02409,0x0246d06c1f03c71,0x0246d1b4bd0240b,0x03c470242b0246d,0x0241b03c0f0243f,0x02c0904c0902409,0x0781e04810f5409,0x23806048d204806,0x07806048d20481e,0x04806048120d81e,0x0781e0081204812,0x048120980200836,0x0c8120481200816,0x048120181201812,0x09021c280204816,0x0911c0900c0f03c,0x091a40903c4700c,0x090241b03c0f00c,0x01004090240900c,0x0104c010040103c,0x09024090040b024,0x01024030240900c,0x1e0781204385004,0x8e0181234812018,0x1e0181234812078,0x120181204836078,0x020780200812048,0x160480209802008,0x120181204812008,0xd2008020481e018,0x240303c0f024087,0x1c0302447024030,0x3c03024690240f1,0x24090240906c0f0,0x04010040f004010,0x2c0900413024090,0x24030242b024010,0x2c010240900c030,0x7812043e9004090,0x4812018120181e0,0x48120788e018123,0x48360781e018123,0x780200812048120,0x981204802008020,0x581200816048020,0x481201812018121,0x80204816008120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c270 : R 270 6 (readPacked [0x00c0f03c09021f4,0x024690240900c09,0x024690240f11c03,0x0240906c0f03c03,0x0040f0040102409,0x0246d0240900401,0x0242b0240102c09,0x004090240302403,0x0788d4a4010240b,0x048360d8e2078da,0x048d20788e0481e,0x078da048360481e,0x048360481e36812,0x058860484605812,0x0782607826048d2,0x048160481607826,0x04816048da3697a,0x078121f81e04856,0x04812048120d81e,0x1a9da0481604816,0x1b06c7106c7106c,0x0f06c8506c0f06c,0x0f06c7103c1b1c4,0x8503c1b1c40f06c,0x1303c0b03c2b04c,0x1f03c6d04c4906c,0x6d06c0b03c0b06c,0x1b03c2b03c1303c,0x1b1c40f06c0e244,0x0f04c0f03c3d084,0xc60781d2740f02c,0x12078120781e071,0x360981e00802078,0x560781e00802078,0xd20783626812048,0x12078da07812048,0xe2078121e8120d8,0x12008120581e078,0x120788e07836388,0x1e1d81e10812078,0x3c09021fe802078,0x040900c0900c0f0,0x24010041b03c0f0,0x3c4700c090ac090,0x3c0f00c091a4090,0xb409024090241b0,0x0c010240b024091,0x0c090fc0903c470,0x04090240b024090,0x881e3681e234d90,0xf81e04836388363,0x481e0481e238121,0x481e36812348360,0x5812048360481e0,0xa81e3881e388120,0x381205812058363,0x381223812368122,0xd81e078121f81e2,0x38120488e048120,0x812058122]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c276 : R 276 6 (readPacked [0x00c0f03c0902276,0x03c0f0040900c09,0x0ac09024010041b,0x1a40903c4700c09,0x0241b03c0f00c09,0x1b409024091b409,0x11c010240b02409,0x0fc0903c4700c09,0x0241b03c0f00c09,0x0240b0240902409,0x114610040902c09,0x0481e0781204812,0x058020480604806,0x048120081e04802,0x0481e3680604812,0x098120483607806,0x018121581200812,0x018121f812078da,0x04812048360781e,0x048160081205812,0x0f03c09021f4812,0x010040900c0900c,0x09024010240103c,0x1b00c0903c4700c,0x010040904c09024,0x0903c4700c090ac,0x1b03c0f00c090fc,0x0902c0902409024,0x11134010240b004,0x060781e04812118,0x120181201812018,0x020180203812048,0x120480200802078,0x120d81e01812018,0xda0181215802008,0x1e018121f812078,0x120481204836078,0x12048e200812058,0x0c0f03c09021d68,0x04010240300c090,0x2409004010040f0,0x241b03c03024030,0x1c0302423004010,0x3c030243f0240f1,0x24090240906c090,0x040902c010240b0,0x181e078120435d0,0x780200812018120,0x181204802008020,0x080204836018120,0x481e23806048560,0x48120d81e078120,0x580204816048120,0x2008120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c282 : R 282 6 (readPacked [0x00c363640902212,0x004090388900c09,0x2f401004012dc01,0x00c0900c0902409,0x0040102409024f1,0x0240f11c0302423,0x06c0903c030243f,0x02409024091b409,0x0040902c010240b,0x0181e07812043ad,0x078020081201812,0x158120480204802,0x048360181201812,0x048460081205802,0x078120481e23806,0x04812048120d812,0x008120580204826,0x6106c4d06c4caca,0x1b06c4d06c711c4,0x8506c7103c6d06c,0x7103c6d06c0f06c,0x0f06c0f06c0f06c,0x0f02c1b13423214,0x1f1240f1c41b04c,0x8519c0f02c1b1c4,0x0f0ac0f1c40f1b4,0x4706c0f11c1b1c4,0x0f03c3d0841b03c,0xd94040f0940f04c,0x9a0d8e20788e078,0xda048d2078120d8,0x360481e048d2078,0xda0481e36812348,0x120483636812078,0x1e3881e09812368,0x1233812368360f8,0x121581236812368,0x1e078121f81e368,0x2604812048120d8,0x3c2a9da048e2048,0x6c7106c7103c6d0,0x3c2b0242303c090,0x240b06c0903c090,0x6c7503c7103c710,0x243f0240b0240b0,0x6c0903c0903c6d0,0xb4091b4091b4090,0xfc0f0ac0911c091,0x240906c0f03c090,0x1c090240b024470,0x7856078d9314091,0x78ca078da048d20,0x7812078da048d20,0x782604876328120,0x48da078760483e0,0x78da0487e048da0,0x481242812078120,0x487e048da048da0,0xb81e0412a078da0,0xd81223812048ca1,0x812048121]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c288 : R 288 6 (readPacked [0x1c40f1b40f11a62,0x0fc1b0241b1341b,0x0240f0240f11c09,0x0240f1b4091a485,0x02c090241b0240f,0x07c0f1c40f1c409,0x1b40902c0902c1b,0x11c090ac091b409,0x06c0f03c090fc0f,0x024130240902409,0x3681e234c50240b,0x04836268363881e,0x0481e238121f836,0x36812348360481e,0x048360481e0481e,0x3881e3881205812,0x05812058360f81e,0x158123681236812,0x078121f81e23812,0x04812048120d81e,0x3e7320481604826,0xe503c0f0ac0f024,0x030dc3703c0f038,0x4703c0303c0900c,0x0f0240102c0903c,0x0f0040103c0104c,0x0903c0303c0903c,0x0f00c0f02401004,0x063337103c0103c,0x34758360d89a0d8,0x36078360d8360d8,0x360183607836018,0x120081607836388,0x02008360083e0d8,0x36078360d802008,0x02008960781e048,0x3c2b03c030e9d68,0x240f03c0e3b40f0,0x0c0f0240f00c0f0,0x040b0240f11c0f0,0x040f0041303c090,0x240f0ac0f03c010,0xdc011cc0903c0f0,0x3c0103c090040f1,0xd83626836384c50,0xd83601812348061,0x1836018121f8061,0x181234806338060,0x880601806018360,0xf806038360f81e3,0x480603806038060,0xf80615806348063,0x18061f836078121,0x182601806018060,0x20180e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c294 : R 294 6 (readPacked [0x0040319c651519a,0x0040f024030243f,0x00c0100c0300403,0x1a4011540300c03,0x004030040700c03,0x0040300c0100401,0x0040100c0300c03,0x008061d86e44385,0x0081e0480604846,0x018060180600806,0x038060187e00912,0x018060080201802,0x018e601802011e6,0x008020180e00806,0xeea7a0180201806,0x3f00c3b2147b210,0x6900c3b21403024,0x0300c851a403024,0x091a46c22c0319c,0x0300c0300c8500c,0x0301c8519c852fc,0x031a40301c0301c,0x031a4031a469324,0x8d194090fc023e4,0x0300c3f0088f008,0x0301c030fc0300c,0x760788e078d9314,0x76078060487e018,0x0607806048d2018,0x06048d2018ce018,0xda0180601806078,0x0e0180e07826048,0xd2018d20180e018,0x7e01846018d2018,0x7e0180607812048,0x060580601806018,0x1c0f1b262806038,0x0c090fc030ec0f1,0x0c091a40319c0f0,0xa4030ec0300c0f0,0x0c0300c0f00c091,0x1c0f04c091b4030,0xa4031a40301c030,0x8c0302c0301c031,0x0c0f024090fc030,0x0c030fc0300c030,0x430d00c0700c0b0,0xb80600806008120,0x48060412a008060,0x18060187e018060,0x180600802078120,0x181e01812118020,0x180201806038060,0x2018020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c300 : R 300 6 (readPacked [0x08c0303c0f11a3a,0x0243f00c0f00c09,0x04c0700c0303c03,0x01c0902c0902c03,0x0fc3f3340301c03,0x0240305c0301c03,0x00c0300c0303c09,0x00c1300c0700c07,0x00c3f03c030246d,0x364c500c6900c03,0x118060f81e1581e,0x348063381e01812,0x368060181e01812,0x038060381e09812,0x098063480634806,0x018120181234806,0x348060380601806,0x04812118060b806,0x05806018060181e,0x018061f80603806,0x0100c01024085ca,0x0300c030040900c,0x0303c030243f00c,0x0900c0100c0b00c,0x0700c0300c0303c,0x03004030040300c,0x120b810f040300c,0x120181204806048,0x02008060497e048,0x1e0480604812008,0x1201802008e6048,0x060482e04802048,0x0601806048121f8,0x10488020180e018,0x6c6e69201806048,0x046f00c0100c010,0x0c0100c03004010,0x04010040300c730,0x0c1300c0100c030,0x3c0300c0908c010,0x1c0100c0700c030,0x34c500c03004030,0x68123481e2381e2,0x38121f81e048362,0xf8360481e0481e2,0x7812078da388121,0x382e048120d8120,0xf81e078260481e2,0x48da36812048360,0xf81e23812118120,0x48120d81e078121,0x481209812058120,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c306 : R 306 6 (readPacked [0x0fc0f11c0f11a3a,0x0fc0f0241b13409,0x0240f0240f11c09,0x0240f11c090fc1b,0x04c090241b0240f,0x03c0f04c0903c47,0x024090240902c1b,0x0242303c4702423,0x024090241b03c0f,0x234d90240904c09,0x388361f83623836,0x0787e0d8360d89a,0x3881e0d90a0d88e,0x078363681e34836,0x4281e0d8e207836,0x388360783626846,0x0783607836078da,0x0d88e07856078e2,0x0d8e2078360712e,0x078260781e1e842,0x471b40f11a8a81e,0x0906c4d0246903c,0x6903c470243f03c,0x091a41b0240f024,0x6d0240f11c71184,0x170240906c0903c,0x0f0246902c0f11c,0x0902c0906c0f1c4,0x47024230246d024,0x1b03c0f0243f03c,0x0904c0902409024,0x1e15806154b1024,0x1e01812118060f8,0x121188e1a8061d8,0x46068060181e018,0x0e0181e0488e048,0x06098061f806018,0x060181e04812118,0xda0180605806018,0x061f81e018121f8,0x0e1f80634806018,0x3c6d001f4806018,0x24010041b19c010,0x5c01004010040f0,0x040101c0307c090,0x241700401004010,0x04010040100c170,0x040f02c13004010,0x2c0100401004010,0xf401004010040b0,0x58060481215810f,0x380604806078021,0x0802048060481e2,0x4812048120081e0,0x08060080e048060,0x0802048120d8020,0x481207132048120,0x48120d1360481e0,0x812048120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c312 : R 312 6 (readPacked [0x0ec0100c17001e0,0x0040f024010041b,0x00c170040100401,0x004010040100401,0x004010040f02c13,0x124010040100401,0x004010040f02c1f,0x02c01004010040b,0x159fa0785531401,0x0fa0e0484607856,0x04846078120d862,0x0d8120781207856,0x0781e0481e38826,0x1589a3081204836,0x048360481e0481e,0x1583e0481204856,0x0d81e078120b81e,0x048122381604812,0x0f0aa5881215812,0x091a40f0ac6d3f4,0x091a40f0dc3715c,0x0f0240f0ac7114c,0x0903c6d0ec37024,0x5b0240903c0903c,0x0903c0903c6d0ec,0x1302409024090dc,0x1b03c090c40f1b4,0x4702c0902c090dc,0x3d2c40902409024,0x3e078560f89e018,0x3e0780604846018,0x0604846158a2018,0x121581601806078,0x06018060181e048,0x12018121188e7e8,0x060180601806018,0x060781204846098,0x160380603806018,0x3a0180611806018,0x3c2b07c3300c1e9,0x3c030242300c1f0,0x24230ac3500c1f0,0xac0b00c0303c030,0x0c0300c0f024090,0x0c0902423034030,0x1c0300c3f00c0f2,0xf40300c0b01c030,0x0c0f00c0908c473,0xc40300c0300c030,0x788e239fa0788d2,0x78120d89a0d89a0,0x78120788e0487e0,0x788e0487e0d8120,0x38120d812078120,0x481e36812118122,0x4812048360781e0,0x48460788e0b8120,0x4812238360781e0,0x482604812048160,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c318 : R 318 6 (readPacked [0x1a40f11c0f11a3a,0x0fc0f0241b13409,0x0240f0240f11c09,0x0240f1b4090fc1b,0x0246d0241b0240f,0x03c0f0240f11c17,0x0246d0240902c1b,0x0fc0f11c0908c09,0x0240906c0f03c09,0x234b10240902409,0x2681e2388e7e81e,0x1f81e0483626836,0x0481e0481e23812,0x0481e238121f836,0x11812048360481e,0x0781e0481e36812,0x0b8120481204836,0x0581e048460788e,0x058120488e0d81e,0x448120981204812,0x6919c1b11c1b11a,0x7103c3f06c1b06c,0x3f06c0f06c8506c,0x0f06c0f06c7103c,0x0f0ac8503c1b1c4,0x4d03c1b03c1b11c,0x0f03c7106c0f06c,0x0f11c1b1340f0ac,0x3d0841b03c4706c,0x8d2740f03c0f03c,0x9a0d8d20788e078,0x8e0487e078120d8,0x7e0d81207812078,0x1207812078da048,0x8e0b81204836368,0x360783207812078,0x12048da04812058,0x121f81e23812158,0x12048120d81e078,0x1a5881238812048,0x340f11c473f40f1,0xfc0f0241b1341b1,0x240f0240f11c090,0x240f11c090fc1b0,0x8c090241b0240f0,0x3c0f0240f134090,0x5c09024090241b0,0x3c0908c0b03c470,0x2c090244706c0f0,0x640904c09024090,0xd8e20788e0788d3,0x487e078120d89a0,0x481e048d20788e0,0x78da388121f8360,0x48360481e158120,0x48160788e0b8120,0x4812058360781e0,0x485604812368da0,0x781e0487e0788e0,0x481204812048360,0x2048160]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c324 : R 324 6 (readPacked [0x1340f11c0f11a26,0x0fc0f0241b1341b,0x0240f0240f11c09,0x0240f11c091a41b,0x024090241b0240f,0x02c0906c0f1c40f,0x0243f0246d02409,0x03c0f0243f03c47,0x02409024090241b,0x23836234b10240b,0x0d8362383634836,0x428363881e1f836,0x0d8e23a83607836,0x07836078320d81e,0x0d8da3a81e1590a,0x078362681e0d81e,0x1181e078e238836,0x0d81e238362681e,0x071384f8360788e,0x1b0695e81e0781e,0x1b06c4d06c091a4,0x1b06c0f06c091a4,0x1b0dc1b0241b03c,0x0f03c1b0dc1b024,0x0f06c0f06c1b06c,0x12042e53d40f024,0x8e018121f8ca018,0x1e0181234812078,0x1e0481201836078,0x120781204812048,0x120481204812368,0x020481201812018,0x24030dc03024085,0x24090240f0240f0,0x24093d403024030,0x240f11c03024230,0x240906c0903c090,0x58061d425024090,0x1812118060f81e1,0x78060487e2381e0,0x48121f88e018060,0x187e1f8060181e0,0x481211806098060,0x1806018060181e0,0x181211806098060,0x1806018060181e0,0x20187e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c330 : R 330 6 (readPacked [0x11c4717c0f11a44,0x0241b1341b1340f,0x0240f11c090fc0f,0x11c090fc650240f,0x0241b0240f0240f,0x0240f1b40908c09,0x024090241b03c0f,0x0242303c4705c09,0x0244706c0f04c0f,0x1d4090240902409,0x0d87e0788e0788d,0x0487e078120d89a,0x36812078120788e,0x0481e368121f8ca,0x33812048360481e,0x078da078120788e,0x048120481205836,0x0487e0788e04856,0x04812048360781e,0x0f11a4481204812,0x1b1340f11c473f4,0x090fc0f0241b134,0x1b0240f0240f11c,0x0f0240f11c090fc,0x0908c090241b024,0x1b03c0f0240f134,0x4705c0902409024,0x0f03c0908c0b03c,0x09024090244706c,0x8e0788d22409024,0x120d89a0d8e2078,0x120788e0487e078,0xda0487e0d812078,0x120d81207812078,0x120381e2382e048,0x12048160d81e078,0x8e0485604812368,0x360781e0487e078,0x160481204812048,0x944d03c6484a048,0x340f024471944d1,0x3c091940903c471,0x940903c470243f0,0x8c0f0240911c091,0x24650740f1b4090,0x3c0908c09024090,0x1c650dc0f11c710,0x2409024090242b1,0x681e0781caa4090,0x2836328ca0781e3,0x481e07836078122,0x08160781e0481e0,0x781207802228120,0x081e07812078360,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c336 : R 336 6 (readPacked [0x1a4651940902154,0x03c030246900c09,0x00c09024030f40f,0x0243d0240902409,0x00c09004090040b,0x184010240900c09,0x0d8e20788e0788d,0x04846078120d89a,0x42812078120788e,0x078120788e048d2,0x04812368120d812,0x058120d81e3881e,0x0487e048da04812,0x0781e0487e0788e,0x048120481204836,0x1b06c7078204816,0x1b2147106c7106c,0x4d06c0f2147f214,0x7106c310ac0f11c,0x1b03c8503c1b03c,0x8503c1b03c1b03c,0x0f06c0f03c7103c,0x0f2144506c0f06c,0x9a0d35d03c0f03c,0x8e0d8ca38836328,0x9a0d81e04836078,0xca328ca07836328,0x1207836078ca048,0x42328ba0d81e328,0x6e32908518ca078,0x421b8ca1b8ca048,0x243f06c651341a6,0x3c0906c651341b0,0x946506c1b194710,0x6c0f1940f024651,0x6c0f1946503c090,0xdc37194850dc0f0,0x74390dc651940f0,0x7812328ca0788e0,0x315e0789a0487e0,0xf8ca0481e0487e2,0x481e0481e268121,0x7812078da048ca0,0x414e048123214a0,0x48460788e388120,0x4856238ca1b81e0,0x81204812048120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c342 : R 342 6 (readPacked [0x03c090246902172,0x0243f0240903c0f,0x03c090240f11c03,0x024030240903c21,0x0240903c6d00c09,0x0240900c0903c09,0x078882c35d02409,0x14a0a0781e0e8da,0x07810568421481e,0x0781e228e20414a,0x238121b8545586e,0x32812078121081e,0x0a90e1088854812,0x086421b8120a842,0x0f03c0f024091a4,0x3f0240900c09024,0x090242102403024,0x0903c090240f1b4,0x09024090246511c,0x09024030240f024,0xd2043fd02409024,0x120781e07812048,0x120481e36806048,0x12018120414c518,0x060484604810558,0x1e238120481c508,0x12048ca23812048,0x060481e04812238,0x122381204812048,0x24090fc08552048,0x0c090240f03c0f0,0x240f02403024090,0xb40902409024030,0x1c0903c090240f1,0x240902409024651,0x788e238be074110,0x681e23812328ca0,0x48ca238120788e2,0x2812078121f81e0,0x481e04812238123,0x48123215a0788e0,0x181e238e2048120,0x48563286e078121,0x81204812048120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c348 : R 348 6 (readPacked [0x0dc3703c2b039e0,0x03c0903c0903c09,0x03c0903c090dc09,0x0ac4d024090dc15,0x0dc1b03c0905c0f,0x1840911c0902409,0x03c090ac0f0ac4d,0x0240911c090dc09,0x3288e3288d1d409,0x2f8ca018121f88e,0x1f8ca018121f88e,0x0487e0187601806,0x018061f80632806,0x17812348060f806,0x0180601806018ca,0x3286e0487e36806,0x01846018061187e,0x308060180601806,0x230ac370ac370aa,0x2300c1f0dc03024,0x0308c030dc03024,0x3721c090fc0304c,0x2311c0300c0300c,0x1708c3706c63024,0x3f00c0300c0300c,0x030242311c5f00c,0x0300c0300c170dc,0xfa0788d2740300c,0x9a0d87e0788e239,0x8e0487e0d8120d8,0x7e0d81207812078,0x12078120788e048,0x9a04846048120d8,0x120d81e07812078,0x1e2382e04812048,0x1e0581e04846058,0x12048120488e0d8,0x1c0f11a30812048,0x241b1341b0fc0f1,0x240f11c090fc1b0,0x1c090fc1b0240f0,0x241b0240f0240f1,0x240703c4707c090,0x240906c0f0640f0,0x3c470242b024090,0x241b03c0f0243f0,0xe40902409024090,0x881e0d90a0d8350,0x790a3b81e1f8363,0x787e0d8e2078360,0x281e0d8e23a1620,0xd862078da0d81e4,0x883607836268620,0x7836071e20781e3,0xd89a078560d1660,0x781e0781e1c83a0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c354 : R 354 6 (readPacked [0x11c6d17c0f11a80,0x06c1b1341b1c40f,0x1a40f11c090fc0f,0x0fc1b1b40903c09,0x03c6d0240f1b409,0x05c090241b1b409,0x03c130246903c47,0x1b4090241b07c0f,0x03c470242b02409,0x0241b03c0f02447,0xf04090240902409,0x3692e389a236948,0x259323697236926,0x078060480604804,0x0181e018120187e,0x0488e048060187e,0x0187e018060181e,0x0181e048120183e,0x018060180611806,0x9703cd1024a470a,0x4d024b902493024,0x0900c0302019020,0x090240100c3b00c,0x0300c3f00c0303c,0x0100c1300c0300c,0x0300c0303c09024,0x8d1840300c0300c,0x9a078120788e078,0x7e078120d89a0d8,0x120d8120788e048,0x120788e0487e078,0x1e0f812048120d8,0x120d81e0788e0f8,0x1e0487e04812048,0x360781e23812158,0x1a0481204812048,0x7c1b06c1a7d2048,0xfc1b2141b1c4471,0xc40f06c0f214850,0x140f06c7503c1b1,0xc41b03c6d06c0f2,0x3c712148506c4d0,0xdc0f06c0e3940f0,0xe41d06c0f0ac1a2,0xf4c503c0f03c0f0,0x88360481e238121,0xf81e04836268363,0x48360781e238121,0x68e05a8121f81e0,0x4812048360481e3,0x781e23832078560,0x6812068120d8460,0x581e0487e048123,0x48360781e238121,0x48120b812048120,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c360 : R 360 6 (readPacked [0x258a33aceb2386e,0x00c03024993acbd,0x5e9b6759d6470b5,0x1a84a079b40d9d6,0x1b1c44717c1b06c,0x0f06c7103c1b214,0x7503c3f06c0f214,0x6106c0f2140f06c,0x4d0c41b03c6d1c4,0x0f1a47106c0f06c,0x7103c1b03c4703c,0xba2f41b03c2b06c,0x6d0e40f03c0f038,0x6e3a86e1b86e1b8,0x6e3a8e85886e368,0xea0d90a0d86e428,0x36428e20d8da1b8,0x363886e0d8ea1b8,0x361b8ea3d86e3d8,0x6e0d86e0d89a1b8,0x860d89a1b1820d8,0x020d8360280a1b1,0x6c0903c470243ea,0x3c0906c4d06c710,0x6c0903c470243f0,0x3c6d03c710246d0,0x246d0246d06c750,0x1c091a46d03c090,0xec090241b03c0f1,0xfc091b4091b46d3,0x3c470242303c090,0x244d0240906c0f0,0x6281024090246d0,0x68ea3a8ea368e23,0x68ea368e2368e23,0xa8e2388da7d8e23,0x68ea231ce368da3,0x31886417e268e22,0x8e22]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c366 : R 366 6 (readPacked [0x0240f11c090faa8,0x0241b1341b1c41b,0x0240f11c090fc0f,0x31c091a40f0241b,0x0241b03c0f1b470,0x0640f0ac0903409,0x06c2303c7103c47,0x1b4fb024690240d,0x0243f0246d0246d,0x03c0f11c090ac0f,0x05c09024090241b,0x3695ceb4091c409,0x3697a3692e389c6,0x048040e932369d6,0x0181e0181201876,0x018060781223812,0x0787e018121f806,0x048060f8061f806,0x018060180607812,0x65298be80611806,0x653cc6539465344,0x6527c3d2d46533c,0x9900c370dc370dc,0xda4b8e2688da523,0x9e4c8da5c8da498,0x1e0181201812010,0x060181e01812018,0x060781223812018,0x060f8061f806018,0x460180607812048,0x91ae80601806018,0x4c0925c0f344092,0x7c08144092e4092,0x040304c03024080,0xfc0300c0f024090,0x7c0300c0300c030,0x0c0f02409004030,0x0c0300c0300c030,0xd8120d806332d10,0x18360d834688360,0x783601836078360,0x88120d832078360,0xd81e0d8360d8361,0xc8360781e0181e0,0x81e1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c372 : R 372 6 (readPacked [0x06c1b06c1b1c186,0x2141b06c4d06c1b,0x03c6503c1b03c1b,0x0d8bf03c1b03c1b,0x06c3103c1b03c1b,0x00c0f06c1b06c1b,0x521050e41b03c0f,0x6a976779266b9aa,0x358ca011d200932,0xf53ccd13ac90142,0xd6521052648d33c,0x32759ba759e6689,0x9a1b86e1b86e1b9,0x94d1194eb194a43,0xc4f1194eb194f31,0xdc370dc37194993,0x54370dc0306c6b0,0xd1660d8360d1d4f,0x78345b8720d19e0,0xd8e207836078720,0x719a078346081e0,0x68620d81e368360,0x781e7b836078362,0xd81e15836071da0,0x781e078720e9ba0,0x81e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c378 : R 378 6 (readPacked [0x2740f344092997c,0x31c0826c0925409,0x0040304c0927c09,0x00c0900c0905c09,0x0240300c030fc03,0x00c090040304c03,0x0d8353140300c03,0x0d8e2238be0d87e,0x1f8363881e0d90a,0x078360790a2381e,0x6381e1f836388ea,0x0790a07836368e8,0x078460d81e36836,0x078e20d81e0d89a,0x6581e0d81e2381e,0x0e8361f81e15834,0x8681e0781e07872,0xd106c1b06c1b1c1,0x1b0244d00c1b068,0x1b0240306c8506c,0x090d8c300c1b03c,0x1b0dc1b03c3703c,0x090341b0240f06c,0x12014890243903c,0x3638812238061f8,0x360181201836268,0x1201812238061f8,0x12368061f836018,0x620781201806018,0x0606812238320d8,0x061d806018d2018,0x7e018560d81e048,0x060180601806018,0x243f009d3806068,0x3c1b214843bc850,0x0c0f0fc8506c710,0x240321409214470,0x14092146d00c850,0xc46503c0f2140f2,0x14f903c1b03c851,0x64030d8cd194852,0x090fc0275b541a3,0x0f06c5503c6d0e4,0x6503c6d0e41a2dc,0x030e0d70241b11c,0xc5008bb0243911c,0x1c3541b03c09010,0x0f0e4711940f03c,0x030dc39224f706c,0x41d0e4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c384 : R 384 6 (readPacked [0x214090fc03211ae,0x03c0900c852141b,0x00c0f0fc8506c71,0x00c8521485210b9,0x2148503c092146d,0x03c0f1940f03c85,0x35c030d8cf19485,0x1f8360d4b103c64,0x428363888e2f836,0x0787e0d8e207836,0x3881e0d81e4288e,0x368e86381e1f836,0x368360790a07836,0x0d89a188361881e,0x2381e078e20d81e,0x158346881e0d81e,0x078720e8361f81e,0x23009ae81e0781e,0xbd024030741d024,0x0f04409010c9008,0x393746f3dc3703c,0x3900c390fc1b074,0x1b1c40f06c65074,0x850fc0303c23074,0x2503c0f2140f00c,0x8e2f8061f836014,0x360181201812348,0x1201812238061f8,0x12368d863836078,0x360781201806018,0xd201806018d2348,0x1e048061d806018,0x060187e018460d8,0xe20180601806018,0xdcce2949734ca41,0xd8db020f52605b2,0xb9aa6b8125226d0,0xa8125d810538124,0x08047b8124c8126,0x11b6018061f8020,0x180201806018060,0x2018060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c390 : R 390 6 (readPacked [0x00c09004023e186,0x00c0300c0300c0f,0x00c0300c0300403,0x194370240300c03,0x00c030fc0300c23,0x0fc0300c030fc03,0x5224500c0300c03,0x7790a4990a6a90a,0x4c90a459082e90a,0x0781e328c87d042,0x1b8ca328ca328ca,0xa46e21b1b47086e,0xbd0ac970c4e30ac,0x030ac990aceb1b4,0x0f00c0900c13024,0x0300c0f0240900c,0x030fc0f00c0900c,0x0f0240900c0b00c,0x1700c0300c0300c,0x9a6888e5237100c,0xda5c88e4988e4b8,0x12018120188e4c8,0x1e018120181e018,0x1e0481201806018,0x060980601806018,0x2e0180607812048,0x994a80601806018,0x0c3902409004031,0x0c0319465024030,0xe40300c0300c030,0x0c0300c0308c030,0x0c0300c0100c030,0x49a25211900c030,0x19325a99c4e92c5,0x86e0481e018060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c396 : R 396 6 (readPacked [0x024090040308936,0x00c0300c0300c0f,0x008dd004023cc03,0x0240300c0300c03,0x00c0300c0319437,0x559a25211900c03,0x01932770be49954,0x6486e041b604806,0xb724caa2b4d33b0,0x44a043700cb0184,0x060781204802018,0x060180601806078,0x060180601802018,0xca1b81201806018,0x060180601806118,0xc4e31b4a475a018,0xb4eb1b4bd1b4971,0x0c3b0240208c991,0x1c0900c0f00c090,0xfc0300c0303c091,0xfc0303c3f00c090,0x3c090240307c030,0x8c0300c0300c030,0x480604805274030,0x488e0187e428060,0x187e0789a048da0,0x7806048060187e0,0xf80634806348060,0x781236812018061,0x187e11806118060,0x48061d806348060,0x185601806078120,0xb806018060187e0,0x8060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c402 : R 402 6 (readPacked [0x0ac0300c0900990,0x00c0300c0100c0f,0x00c0300c0100c03,0x0040307c0300c03,0x00c3f00c650dc09,0x00c4700c0308c03,0x3740300c0300c03,0x5a99c4f9de68948,0xa4812018367704a,0x0f00c0900c09009,0x0303c090240319c,0x0303c030240300c,0x0303c090240300c,0x0300c0300c6900c,0x0300c0f0240900c,0x031a43f00c0305c,0x060480604805224,0x060780604806078,0x8e0488e0187e018,0x7e0187e0789a048,0x060187e018d2018,0x7e0181e048da048,0x7e1f80634806018,0x1e0481201876018,0x061580601806018,0xca01846018061f8,0x0c0900c09024085,0x0c090fc0900c1d0,0x2409044030243f0,0x3c0902403024230,0x740903c030243f0,0x242b02409024090,0x79de689484b4090,0xd1c27704c3196e6,0x812018121b8360]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c408 : R 408 6 (readPacked [0x00c0300c0302136,0x00c0303c2b00c09,0x00c0300c0300403,0x00c0f0240900c03,0x08c0300c0300c03,0x6888e5237100c03,0x5c88e4988e4b89a,0x018120188e4c8da,0x018120181e01812,0x04812018060181e,0x09806018060181e,0x018060781204806,0xae806018060182e,0x4725c4d34447291,0x472646d2e44724c,0x0f00c0900c0900c,0x0300c0f00c0900c,0x0300c0f0240900c,0x090240304c0300c,0x0300c0300c0303c,0x12018120147500c,0x1e018120181e018,0x1e0481201806018,0x461980601806018,0x1e0485604806098,0x061f80601806118,0x8e01846018061f8,0x460789a04856048,0x7e018460187e018,0x4a0187e01846018,0x3c0302403024028,0x0c0303c03024030,0x0c0303c09024030,0x240900c1300c030,0x0c3f00c0300c0f0,0x1c0308c0300c3f0,0x8c0f134090ac091,0xfc0308c030fc030,0x94030fc0308c030,0x780604806048050,0x180607806048060,0x180607812048060,0x48120182e018060,0x18d2018060181e0,0x1846018d20187e0,0x789a048560488e0,0x18460187e018460,0x8063487e0187e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c414 : R 414 6 (readPacked [0x00c023743700168,0x06c0900c0300c03,0x00c0300c2300c37,0x00c0900c0300c03,0x00c6900c0300c0f,0x00c2300c0308c03,0x0480604804e1403,0x078060480607806,0x078120480601806,0x048060180601806,0x018060180607812,0x01812018061f846,0x34806018060787e,0x868061f8562f806,0x652ac0f3440f291,0x0e1cc0e1d40f24c,0x0f00c0905c0f264,0x3706c0f00c0905c,0x170240902409064,0x3700c0905c03024,0xa2520c902409024,0xdc149dc32926779,0x8c2b291a48ca0d9,0x64472f42b25c313,0x0c0900c2b24c2b2,0x240900c0f00c090,0x240302c0300c0f0,0x0c0300c0303c090,0x5c0303c03024030,0x5948e140300c030,0x697a1592e189c61,0x480615932159263,0x480607806048060,0x480601806078120,0x18060b806078060,0x781204806058060,0xb80601806018060,0x8060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c420 : R 420 6 (readPacked [0x25c7138c6d291f4,0x2646d24c6d2f46d,0x024030ec090082b,0x024470240303c03,0x0243f00c0300c0f,0x00c3f00c0f0fc03,0x0240307c030fc03,0x00c0300c0303c09,0x04948a040308c03,0x0497a049de759c6,0x049260405a049d6,0x3580201806011c2,0x008060f80601806,0x01806018061f81e,0x470fc6d1843e502,0x4d1a4470fc7b0fc,0x4d1b46d08c3f0fc,0x230cc691a46908c,0x230fc231342b11c,0x56013d51b43f0fc,0x061b80604806048,0x060180607806048,0x060180607812048,0x1e048120183e018,0x7e1180601806018,0xbe048da01846018,0x7e018460787e268,0xfa0187e0187e018,0x240f2140f1b40e7,0x3c710240f024850,0xac1903c09214090,0x24091b40f0240f0,0x3c6d1c45f03c090,0x246d024851dc090,0x3c090fc0f0243f0,0x240902409074110,0x6948e640838c090,0x60d63697e1892e3,0x481e18932369263,0x480604806048060,0x480601806078060,0x18060181e1f8060,0x781204806068060,0x180601806018460,0x2018460]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c426 : R 426 6 (readPacked [0x40c65344653a940,0x30c6533c6529465,0x07c37004652608d,0x0dc010dc3700437,0x06c003a43700c65,0x728112741b0dc37,0x048ca118120f81c,0x261ce0483e0788e,0x0487e328120787e,0x0481e1583207832,0x76812048122381e,0x3781e0f8120b81c,0x048120481204912,0x38a02048260788e,0x048123286e07856,0xed349b881223812,0x3f33c3f2b43e2bc,0x370dc3f2c88f30c,0x010041f0dc1f004,0x010040100437004,0x0100401004363d4,0x130dc1b004003dc,0x010040100401004,0x4a42a06429a0a54,0xce4297e4299e429,0x36018c818932420,0x6e2b802328c87d8,0x6e3280232802328,0xa1ea8360086c7a8,0x24692946940ceb3,0x0033264693ac693,0x04011943b004650,0x040100465190fb0,0x04650ec010043b0,0xdc010ec010043b0,0x041f000f7000e90,0x041f00401004010,0x990e4b812742d10,0xa810488104b8124,0x580601812578101,0x080200812008060,0x181201802018020,0x080601802018de0,0x8020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c432 : R 432 6 (readPacked [0x24c7928c2b341a4,0x2a42a1c4472fc2b,0x00c0900c0900c2b,0x024030241700c1b,0x03c0900c0b00c03,0x00c0300c0300c1b,0x00c0300c1b03c09,0x11946159a0c8403,0x110ae1f98e11926,0x048020480211952,0x008020480600802,0x008020480600802,0x048020080200802,0x008020080200802,0x9308c970acd066a,0xa5088530fcc108c,0x01024010240108c,0x010040102403004,0x0b0040102403004,0x090040100401004,0x010040100401004,0x261192e159a0cd4,0x4a110aa1f982119,0x020480204802119,0x020080204806008,0x160080204806008,0x120080200802008,0x020080200802008,0x4c6925c6d341ea8,0xdc692946932c692,0x040900409000380,0x040900c3f0043b0,0x24010043b004010,0x04010043b004010,0x7c010040900c010,0x041300401004010,0x0812004250041f0,0x081201802008120,0x485601802008020,0x087600800798020,0x182e008760083e0,0x083e00826048560,0xd83e0083e008260,0x080200812008021,0x08260082e008020,0x2008260]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c438 : R 438 6 (readPacked [0x24c2325c2b3a19a,0x294220ec3f2fc23,0x024130040900423,0x004010240300401,0x004010240300401,0x024010040100401,0x004010040100401,0x498464b85674371,0x528441e87e62846,0x048260081200846,0x008020480600802,0x008020480600802,0x008020080205802,0x0f8020080209812,0x19399c280200802,0x17294692fc1725c,0x09004172641724c,0x03004010040900c,0x090040100401004,0x01004010040b004,0x010040102403004,0x0b004010040b004,0x2e4b83274349004,0x2c1f82e4987e5f8,0x12018120082e528,0x160081200802008,0x020480600802008,0x020580200802008,0x020080200812008,0x5c473a1d6802008,0x0c3f24c3f3343f2,0x8c090043f290401,0x7c0100401024030,0x7c010041f004090,0x04010040900c010,0x240100413004010,0x0401004010041f0,0x989a4b35d0043b0,0x682e528d25f82e4,0x081e0082e4c82c3,0x080604802008060,0x081e00802008020,0x480200802008020,0x5802008020081e0,0x200802008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c444 : R 444 2 (readPacked [0x2fc1724c31259a4,0x2941611c161b895,0x004030040f00417,0x004010040f00401,0x0040103c3102401,0x0240102c0100401,0x00401004010040f,0x019263592c8c401,0x01092010d20197e,0x07802010020194a,0x008020081622802,0x008020580200802,0x2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c6)) (appendSafe (chunkSafe Layer4.safe c12) (chunkSafe Layer4.safe c18))) (appendSafe (appendSafe (chunkSafe Layer4.safe c24) (chunkSafe Layer4.safe c30)) (appendSafe (chunkSafe Layer4.safe c36) (appendSafe (chunkSafe Layer4.safe c42) (chunkSafe Layer4.safe c48))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c54) (chunkSafe Layer4.safe c60)) (appendSafe (chunkSafe Layer4.safe c66) (chunkSafe Layer4.safe c72))) (appendSafe (appendSafe (chunkSafe Layer4.safe c78) (chunkSafe Layer4.safe c84)) (appendSafe (chunkSafe Layer4.safe c90) (appendSafe (chunkSafe Layer4.safe c96) (chunkSafe Layer4.safe c102)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c108) (chunkSafe Layer4.safe c114)) (appendSafe (chunkSafe Layer4.safe c120) (chunkSafe Layer4.safe c126))) (appendSafe (appendSafe (chunkSafe Layer4.safe c132) (chunkSafe Layer4.safe c138)) (appendSafe (chunkSafe Layer4.safe c144) (appendSafe (chunkSafe Layer4.safe c150) (chunkSafe Layer4.safe c156))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c162) (chunkSafe Layer4.safe c168)) (appendSafe (chunkSafe Layer4.safe c174) (appendSafe (chunkSafe Layer4.safe c180) (chunkSafe Layer4.safe c186)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c192) (chunkSafe Layer4.safe c198)) (appendSafe (chunkSafe Layer4.safe c204) (appendSafe (chunkSafe Layer4.safe c210) (chunkSafe Layer4.safe c216))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c222) (chunkSafe Layer4.safe c228)) (appendSafe (chunkSafe Layer4.safe c234) (chunkSafe Layer4.safe c240))) (appendSafe (appendSafe (chunkSafe Layer4.safe c246) (chunkSafe Layer4.safe c252)) (appendSafe (chunkSafe Layer4.safe c258) (appendSafe (chunkSafe Layer4.safe c264) (chunkSafe Layer4.safe c270))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c276) (chunkSafe Layer4.safe c282)) (appendSafe (chunkSafe Layer4.safe c288) (appendSafe (chunkSafe Layer4.safe c294) (chunkSafe Layer4.safe c300)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c306) (chunkSafe Layer4.safe c312)) (appendSafe (chunkSafe Layer4.safe c318) (appendSafe (chunkSafe Layer4.safe c324) (chunkSafe Layer4.safe c330)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c336) (chunkSafe Layer4.safe c342)) (appendSafe (chunkSafe Layer4.safe c348) (chunkSafe Layer4.safe c354))) (appendSafe (appendSafe (chunkSafe Layer4.safe c360) (chunkSafe Layer4.safe c366)) (appendSafe (chunkSafe Layer4.safe c372) (appendSafe (chunkSafe Layer4.safe c378) (chunkSafe Layer4.safe c384))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c390) (chunkSafe Layer4.safe c396)) (appendSafe (chunkSafe Layer4.safe c402) (appendSafe (chunkSafe Layer4.safe c408) (chunkSafe Layer4.safe c414)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c420) (chunkSafe Layer4.safe c426)) (appendSafe (chunkSafe Layer4.safe c432) (appendSafe (chunkSafe Layer4.safe c438) (chunkSafe Layer4.safe c444))))))))
end Layer3
end Step130264Sens.B10
namespace Step130264Sens.B10
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xd34a755ca724232,0x28ca7244792500c,0x28ca7244a323479,0x244a32347929ca7,0x28c7928ca728ca7,0x29ca328d4c02ca3,0x28ca328ca31e4a7,0x1e46a03c44ce809,0x28c6a008071e445,0x1e355f15255246b,0x32228d5a781e358,0x0e3181e0381e358,0x320381e0381e358,0x1e0381e3580e318,0xd6a680e03832038,0x320781e0380e318,0xd59f80e0380e038,0x1e0780e1b80e128,0x7e0380e0380e0c8,0x1e5380e3580e358,0x32358f00080e358,0x0e3580e5180e358,0x44792424480e518,0xe4791e495254792,0xe4bb1e4912ec8d1,0x446f2347926ca71,0xe4951bc791bc792,0xe49529d4d2ec6f1,0x9c79298151e4451,0x154d254a729ca92,0x548111479110171,0x146f1148b144792,0xc8de37ac9d64a71,0x88f20c8de188f20,0xc8de078d6188f21,0xc8de078d6372560,0x78d60c8de078d60,0x78d61881e0c8de0,0xc8de078d60c8de0,0x881e0c8de078d60,0xc8de0787e0781e1,0x787e0c8f20787e0,0x781e188320c8de0,0x787e378820781e0,0x09c20787e3706a0,0x895e0c8420c8de1,0x782a0794e078de1,0x7842078420794e0,0x31e5651bc788ea0,0xb5946f1a83d1e02,0xf1ac791ac6e0946,0x91ac6e09c6b5946,0xf5946f0fc6b1ac7,0xb0fc780bc780a43,0xe588345902a0c46,0xe0e47938c440dc3,0xa0b43f38c6b38c3,0xdbd46b38c440ec6,0x6188f2188de188d,0x23c92a188f23c04,0xe4e8d618862188f,0xa4e91e4e916188d,0x2358623c8321893,0x23c832378623783,0x2188f20c8620c86,0x2188f20c1ca4e83,0xe18832188f20c8a,0x20c8620c8620c07,0x020832228f22383,0x23c86257832228f,0xa478623c95e7083,0x2548323c93a5f8b,0x8325a8323c83]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x1bc191bc191bb5c,0x1e4191bc6e09419,0x23c9d22c191bc9d,0x1ac6f2441903c9d,0x1ac9d03c1903c0f,0x1bc0f1ac191bc0f,0x03c9d03c1903c19,0x0fc191bc0f0fc0f,0x0f41903c181140f,0x4540f03c0f03c9d,0x0fc6e1240f0fc6e,0x2fc5d23c192a40f,0x1bca73840f1bc9d,0x11c0f29c0f1bc0f,0x0c8ddb340f29c0e,0x3704e0c8de0c8de,0x0c8de188f20c8de,0x0c81e188f2188f2,0x078d60c8de078d6,0x1881e0c81e0c8de,0x0c81e078d637922,0x071ce0781e1881e,0x0c8f20787e0c8de,0x0781e188320c81e,0x1f8de7081e0709e,0x5481e1f82a2181e,0x378625783210832,0x3a81e3781e5381e,0x5381e0a81e3782a,0x6f2446f2421c81e,0x6f1ac6f24479254,0x6f1ac6f2446b234,0x791ac6f1ac791ac,0x6f244a35346b1ac,0x6b0fc7929c6f0fc,0x3f5349128ca2144,0x3f1e4451bc3f14c,0x6b1ac910fc911ac,0xde0c8ddae46b384,0xf23c0520c8f20c8,0xf2188f2188f20c8,0xd60c81e188f2188,0x8a070c60c8de078,0xd61881e0c81e0c0,0xf2078de0c8de078,0x1e1881e0c81e0c8,0x1e070d6090ea078,0x1e0781e188320c8,0xb60788a3c236078,0x420c86e0788a3c0,0xc2070b21895e0c8,0xf20795207842079,0x4a07826109c2078,0xe4951e5571e4908,0x85571e4791e4951,0xe4a71e0651e4901,0xe46f1e4911bd4d1,0xe444174a71e46f1,0x9ca72a06d1e4a71,0xe4441dc45530732,0x9c44178711e4451,0xa4a61a4441cc6e1,0x79220c8de37ac5e,0x7aae0c8de0c8de3,0x88f2188f20c8de3,0x781e35862128c61,0x58323781e358323,0x58623781e0c81e3,0x781e358323781e3,0x781e0c8de078323,0xc81e5381e078623,0x28323781c748323,0x781e188320c81e2,0x787e372060781e0,0xe88e0c8de0e8e20,0xc83a0c83a0787e0,0x794e078de1895e0,0x783a0783a078260,0x20783a0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x244191bc6f58ba2,0x55c191bc191bc6f,0x1e4311e4191bc6f,0x03c191bc0f1ac31,0x1bc191bc0f1ac19,0x03c6b0c40f03c6b,0x0646f03c6b0646f,0x03c0f0c40f0640f,0x03c3f0647903c3f,0x0c4190640f0646f,0x1b90503c0f03c0f,0x0646f0747103c3f,0x0641d03c3f04c41,0x03c6f0c4af0641d,0x03c1303c1303ca7,0xa676d03c1d03c13,0x378de48832378de,0x378deab83237832,0x358623c8623c832,0x0c8de078323781e,0x078d60c8de078d6,0x1881e0c81e0c8de,0x1282e0c8de078d6,0x1f81e078620781e,0x3781c758323c81e,0x188320c8de07832,0x0920e0781e0781e,0x0c8de0e8e20787e,0x0c83a0787e09882,0x078de1895e0c83a,0x07826078260794e,0x4cf2a0783a07826,0x6f1bd570646f1bd,0x6f1bd570646f064,0x790c4790c479064,0x6b0640f0646f0c4,0x6f03c6b0646f03c,0x3103c1903c6b064,0x6e48c191bc0f1ac,0x6f03c191bc0f1ac,0xa303c0f0c40f064,0x0f0fc150647903c,0x0f03c0f03c31064,0x1d3840f0fc12424,0x0f0fc12234191bc,0x312bc1907419074,0x0f04c0f29c0f1bc,0x0f0740f04c0f04c,0xde0c8de379219a4,0xf20c8de37aae0c8,0xde188f2188f2188,0xde078d60c81e0c8,0x1e0c8de078d60c8,0xde078d61881e0c8,0x1e0c8de078d60c8,0x7e0781e1881e0c8,0xde0788a0c8f2078,0x1e188320c81e0c8,0x7e378820781e078,0xde1895e0c83a078,0x4e078260794e078,0xd20783a0783a079,0xc4790646f1bd64c,0x3c6b0640f0c4790,0x646f03c6b0c4790,0x646f03c6b0640f0,0x646f03c6b0c40f0,0x646f03c6b0640f0,0x3c3f03c0f0c40f0,0x3c3f0640f064790,0x3c0f0c419064790,0x3c3f04c4103c0f0,0x646f2a4e1064a90,0x3c6f0c4af064790,0x3c1303c1303ca70,0xc7bd03ca703c130,0xb8623c8f2b28623,0xc8dea68623c8f2a,0xc86237862358623,0x88623c8f2a98623,0xe9164e912188de1,0x793a358de1893a4,0x58620c8623c8323,0xc8620c8623c8323,0xc8623c8322693a0,0xc86237830768620,0xc8324e8ba188f20,0x88660c88a2f26a0,0x79c20c87e3c2161,0xc88a2f8aa188f25,0xe97a2e9161895e0,0xc8f20c93e0c83a4,0x20c9660]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x1e479594311e3fc,0x244311e47955c31,0x1bc311ac311e46f,0x1e479534311e431,0x275570c46f0c431,0x0646b0c49d2754d,0x0646f0c4190c479,0x1ac6f0c4190c479,0x1e41929c9d06419,0x3bc7847c3106431,0x0c479064311bc18,0x11c190609b0c419,0x434310cc191141d,0x1e4331ec190fc1c,0x2bc191141d11c31,0x0749d3845c26431,0x074190741907419,0x3caca188f1ef419,0x188f237aae188f2,0x188d6188f23c92a,0x188f23cab6188de,0x4eaae18862188f2,0x0c8d61893a4ea9a,0x378623c832188de,0x358620c8623c832,0x188f20c86237832,0x188f20c94e4e832,0x0c8322285218832,0x2283a238320c862,0x228388786219832,0x0e8623786638832,0x508623c95e77832,0x0e8320e93a708b8,0x7a8320e8320e832,0x311e479594311e3,0x6a4ec311e479254,0x311e4311bc311e4,0x310c4311e479534,0x312749d22c9d224,0x31064311e49d1ac,0x31064311e4191bc,0x31064311e4191ac,0x311e4191349d064,0x311bc183c431064,0x190c4190c479064,0xaf064451e137064,0x8b064451e4470c4,0xa906479274bd174,0xf5064b306479064,0x623c8f2b28623c6,0x62188623c8f24a8,0x623c8dc42862358,0x624e93a4593a448,0x3a45832358620c8,0x620c8623c832379,0x623c832358620c8,0x623c8325393a0c8,0x8a188f20c8620c8,0x3218832188f20c8,0x660c88a3c2720c8,0x5e0c88a0e88e188,0x16188f2579c2189,0x3a0c83a4e97a2e9,0x8a0c83a0c83a0c8,0x3c6b1ad6503c6ae,0x94630c4790c4790,0x0c0718c6b234310,0xac0718c0f1ac6e1,0xac3101c0f01c0f1,0xac0718c071ac071,0xac3101c0f01c0f1,0xdc0701c071ac071,0x640f01c0f1e4070,0x1c071e4070fc310,0xdc0b0ec0701c070,0xbc190740f0cc070,0x84070fc0b104312,0x8c071ac071aca33,0x2c0702c0702c072,0x78d5f9407074070,0xe976078d635aca0,0x5aae0780e4ea9a4,0x78d637922038c63,0x78de038c6352820,0x5aae4e8f2038d60,0x780e078d6038c63,0x78d6038c64e80e0,0x58d64e80e0780e0,0x381c2e80e1b80e3,0x580c7a9385681e0,0x315e038d60380e3,0x980e1b8161d80e0,0x893a708ba2f81e0,0x58163680e1f8d48,0x59467080e3580e3,0x580e0580e0580e3,0x80e5180e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x1ac6b5940f1abac,0x01c3122c312a40f,0x2440718c6b55c0f,0x1bc071ac0f1ac6f,0x18c0f1bc1922c0f,0x01c0f01c0f1ac07,0x01c0f1ac0718c9d,0x1ac071ac3101c0f,0x01c3701c6b01c07,0x0c41903c0703ca9,0x0ec0701c070fc17,0x0740f04c070dc0b,0x0fc6a44c312f419,0x1ac071ac0b1b407,0x02c0702c0728c07,0xc24070740702c07,0x078d635aca078d5,0x0780e4e9164e912,0x35286038c635aae,0x4e8de078de038c6,0x37a9a038c64e8f2,0x0381e038d6078d6,0x0381e3580e3193a,0x3580e3593a0381e,0x0386e038d60380e,0x4e86a0780e070be,0x0380e038d6031ee,0x0386e3527a0380e,0x4e97a2e9160794e,0x038d60387e35172,0x039460316e03946,0x6b1ad6503c6ae62,0x072748b2748903c,0x6b03c6b1bc9103c,0x071ac9d01c0f01c,0x071ac0f1ac6e21c,0x0718c9d1ac78254,0x9d01c0f01c0f1ac,0x6b01c6b01c6b01c,0x070386301c3701c,0x3f01c072743503c,0x3f01c07018b101c,0x8b03ca701c371a9,0x3f1a92d274bd174,0x6b28ce101ca301c,0xbd01ca301c6b01c,0x1e357f901ca3018,0x3a5d81e358d6b28,0xae078d60393aa69,0xde078d6038c635a,0xd64693a0381e358,0x1e358dc2680e318,0x3a358f04b80e358,0x0e3181e3580e319,0xd60380e4e80e078,0xca0386e038d6038,0x386081e3580e070,0x0c5f80e1f80e039,0x0e1b8161d80e038,0x3a708ba2f81e098,0x0e359467e80e359,0x467080e1f816208,0x0e0580e0580e359,0xaba280e5180e058,0x9c0f1ac6b5940f1,0x8c0f01c1922c192,0xbc0f01c0f1ac071,0x1c631ac8d2746b1,0x1c6b03c6b1bd4d0,0x3c6b01c6303c6f0,0x1c070640703c070,0x1c3701c6b01c6b0,0x640f03c0703ca70,0x18c301c3f01c070,0x1c3702c3b01c070,0x64bd03c1303c130,0x2c4101ca301c6b0,0x1c6b28ce101c3f0,0x1c1301c1301c0b0,0x281e5174501c130,0x68325381e51056b,0x680eab81e03832a,0x68320381e0381ea,0x18de4880e508d6a,0x981e3780e3581e5,0x580e3581e3781c6,0x381e5180e5080e3,0x080e038320381e0,0x781e0381e5380e5,0x318e8980e038320,0x78260328a0528e0,0x318a0c9c2078260,0x387e05232039c20,0x3816038d6058da0,0x382603816038160,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x2a41d2982d04a26,0x04c0b29ca30740b,0x52ca3234e127c13,0x1c4131c40b19c6c,0x1b40b1b41d1ec13,0x02c151d4a32340b,0x02c0b02c1d04c13,0x0741304c0b2a067,0x02c6d028fd02c0b,0xb281e356e102c0b,0x378323781e358d6,0x3580e3181e03832,0xa68320381e0381e,0x318d4a680e318d6,0x3c81e3781e3780e,0x3180e3580e35832,0x0381e358de4880e,0x1b80e038320381e,0x0781e0381e3780e,0x3580c7f80e03832,0x1b8161d80e0380e,0x5481e0981e5380e,0x2080e5180e35832,0x5180e0580e1f8d6,0x6b5940f1ab8480e,0x191bc191bc0f1ac,0x0f1ac0718c0f01c,0x6f2441901c0f01c,0x1901c0f01c0f1ac,0x6e224071ac0701c,0x78274071ac0f1ac,0x071ac071ac191ac,0x0f01c0f1bc070dc,0x0701c0701c1903c,0x0a52406324070fc,0x0f04c0f04c070dc,0x0728c071ac192a4,0x0728c070fc0b384,0x0702c071aca31b4,0xca078d5e540704c,0xde0c8de078d635a,0xd6038c60780e0c8,0x320381e038c6078,0x4a0b81e3580e318,0x1a0380e0c80e078,0xd6370a6038c6359,0xd63c13e038d6078,0x6e038d6038d60c8,0x1e0780e078de038,0x0e0324a0380e0c8,0x161d80c6680e1f8,0x1e0981e0980e1b8,0x0e5180e35832548,0x162080e0580e058,0x0e359446780e1f8,0xabb680e0980e058,0xbc0f1ac6b5940f1,0x8c0f01c191bc191,0x1c0f01c0f1ac071,0x1c0f1ac0718c190,0x1c070646b1bc0f0,0xb85501c631ac8d0,0xb88b01c6b03c6b1,0x1c6b01c6b03c6b1,0x3c0703c6f01ca10,0x1c0701c070640f0,0x2c3b018d101c3f0,0x3c1303c1301c370,0x1ca301c6b064a90,0x2c4101c1301c0b0,0x1c6b288d501c3f0,0x574501c1301c0b0,0x781e358d6b281e3,0x181e03832378323,0x381e0381e3580e3,0x381e3580e318320,0x38d6358320381e0,0x70ae038c635a9a0,0x78de038d6078d63,0x386e0c8f2038d60,0xc81e0780e0794e0,0x387e0380e0380e0,0x386e05876031ae0,0xc95207826078260,0x381603946038d60,0x387e059c2038160,0x3816038d6511b20,0x2038260]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x1ac6b5940f1ab98,0x01c191f41929c0f,0x01c0f1ac0718c0f,0x1ac0718c1901c0f,0x01c1901c0f01c0f,0x55c070dc3f53407,0x4bc0f1bc070dc3e,0x0fc0f1bc0f21c44,0x0fc3e49c071ac07,0x1a4070dc071ac07,0x03c0f01c0f29c12,0x53c0701c0701c19,0x04c0f074070dc6a,0x28c071ac192cc0f,0x3740728c0704c07,0x0787db8407288da,0x0c94e0787e1faca,0x0386e0780e0c8a2,0x0c80e0780e0787e,0x0780e0787e0386e,0x090ea0380e0c80e,0x0c81e0780e070d6,0x0387e0380e0380e,0x0788a0787e3711e,0x038d60387e0c8f2,0x052aa038d60387e,0x078260783a03842,0x038d60387e0c916,0x0523a0381603816,0x359c2038d603946,0x6503c3eeb2038d6,0x450644503c3f0fd,0x070dc0f11407064,0x1901c0f01c0f0fc,0x0f01c0f0fc070dc,0x070840701c1901c,0x0f03c3f0540f114,0x7f01c0701c07064,0x3f1b87901c210fc,0x3f0647901c3f03c,0x6b01c3f01c6b01c,0x1301c2102c2301c,0x3f0647903c1303c,0x0b01c0b01c6b01c,0x4101c1301c0b01c,0x3f04ce101c3f02c,0x5eb2832537a901c,0x7eb583253832530,0x6aab8320c832a60,0x32078306087aa68,0x32078325381e518,0x1e5115a07832078,0x8a1483207832538,0x1e072420c81e0c8,0xdc3e81e5188a408,0x323781e1f8303d8,0x1e1f86a4581e1f8,0x1cac824ad81c658,0x1c98824998320e8,0x6a7083c79832708,0x1e0981e0981e098,0x1e1f8262081e098,0xfbb681e229c2708,0x9c0f0fc3f5940f0,0xdc0f01c19534192,0x1c0f01c0f0fc070,0x1c0f0fc070dc5d0,0x840701c1901c0f0,0x3c0f01c0e1b4070,0x1c0701c3f05c190,0xb87f01c210fd4d0,0x3c6f01c3f03c3f1,0x643f1e0a301c3f0,0x295d01c6b01c3f0,0x3c1303c1301c210,0x1c6b01c3f064e10,0x1c0b01c0b01c0b0,0x1c3f02c4101c6b0,0x185d01c3f0fce10,0x381e51062b281e5,0xb81e03832a68325,0x381e0381ea680ea,0x109c2880e508320,0xd80e0780c9281e5,0x39420315e038304,0x72420780e0794e0,0x318e8980e038320,0x7106039421fa9a0,0x71260387e071023,0xc14e0387e071223,0x516a0387e0c14a3,0x32be052c2031663,0xc9c207826078260,0x59c2039c2032020,0x381603816032520,0x387e05882038260,0x20387c7d1f20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x5940f0fc3f14b98,0x114191140f0fc3f,0x0dc0f0fc070dc19,0x0fc070dc0f0fc07,0x0fc070dc1901c0f,0x01c0f0fc070dc0f,0x114070840701c19,0x03c0f0fc070840f,0x1040701c0701c19,0x1e40f1140f0fc6f,0x02c071ac070fc19,0x1ac0702c0702c07,0x0fc0f0fc6f55c07,0x1ac070fc191e407,0x0fc071ac070fc07,0x0c889bd40637c07,0x228b20c88a22aca,0x0c8320c88a0c88a,0x0c8ba2e8a22e89a,0x2281e1f8322281e,0x0c88a0783207832,0x0c88a078d62e81e,0x07832072620c81e,0x12888b381e07832,0x228f2238320e81e,0x098ba4586228832,0x0981e0981e0981e,0x1f832228f2a681e,0x3581e1f8323781e,0x1f81e3581e1f8ba,0x0f0fb5c81c7081e,0x5d1340f0fc3f594,0x3f55c0f01c5d144,0x0f01c0f0fc070dc,0x0f0fc070dc5d01c,0x0701c5d01c0f01c,0x0f01c0e1c407084,0x0701c0701c5d07c,0x0f1bc070843e5a4,0x6a2e45d22c31144,0x071ac070fc070fc,0x6f534071ac0645c,0x0f1bc070fc0f0fc,0x070fc5d1e4070fc,0x071ac070fc071ac,0x7e1faca0787dbd4,0x0e0c88a0c88a078,0x0e0787e0386e078,0x6e1fa9a0c80e078,0x0e0780e0787e038,0x8a038420380e0c8,0x0e0c81e0780e078,0x14b580e03252038,0x1e0981e0980e108,0x0e3580e1f8323c8,0x0e0580e1f8d6208,0x1e1f8de4880e098,0x0e1f81e3780e1f8,0xd45d80e1f8323c8,0x0c7180e1f80e1f8,0x14455940f1ab708,0x1c19114191140f1,0x1c0f5340755c0f0,0xac0718c1901c0f0,0x1c1901c0f01c0f1,0x140718ca3534070,0x1c1903c0f01c0f1,0x940a5b40701c070,0xe40f04c0f074070,0x2c062dc0645c191,0x88da3740702c070,0xfc0f114781bc072,0xa4070fc0f1bc070,0xac070fc19114782,0x14071ac070fc071,0x78801aaca098813,0xe88e058763c8f23,0x988205876378d60,0x58760a8162f8160,0x58160e816098820,0x911a058463c8160,0x5816058160e8260,0xd816208de209fa0,0x0816368162083a3,0xe81620816368162,0x8167]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x07447080371e226,0x23c8b0741d1e447,0x04c5f154130745f,0x0744704c1d04c21,0x074130841317c13,0x04c1d04c1d04933,0x04c411e44738413,0x17c6d04c4107471,0x04c4104c6d04c41,0x370723742504ce1,0x968de3591ea6916,0x358de358dea68d4,0x358de358de35916,0x1f0b21f8d635132,0x808d61f140798de,0x1f88237a9a70188,0x458f61f882378e2,0x1f882358da1f9c2,0x200ec12872359c2,0x462f41d02c79074,0x1502c7904c13028,0x0b02c1d02c1302c,0x1302c781cc0a474,0x0b02c0b02c1d04c,0xfd02c411e073384,0xab1ecef02c4104c,0x4102c6d02c41070,0x8ab145d02c6d02c,0x7ea686eb188aa68,0x7e2986ea688a1b8,0x42a686e1b88a1b8,0x6e10888ac8883b8,0x889b848b3288af8,0x40b586c9e840b48,0x6ca7848b686e1d8,0x8a1087eb2066b28,0xa21086e1086e108,0x3a1213e101384d2,0x3b11c3b109484d4,0x5d1195a169550ec,0x35594e2519610e9,0x3b08c3b08c47088,0x53832535c95308c,0x0c8325394da8832,0x608325398255832,0x5381e5183207832,0x078320783207832,0x0781e5194e48982,0x0c81e0c88a14832,0x5481e5381e0794e,0x539825981e53832,0x5381d9681e5381e,0x078d60c81e35832,0x0781e0786a0f832,0x81cc481e3781e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x644a9244a92423a,0x2cc8d2a4a92a302,0x2a4a72a1872a49b,0x2a4a72a17f29c8d,0x2047060ca72a4a7,0x2547b29ca929ca7,0x29ca663ca929ca9,0x1b9952a49462b37,0x6118c6046e64ca9,0x4869129c6f29c6e,0x53862548325394e,0x078623c86254832,0x0c94e079460c94e,0x0c81e0c94e07946,0x0c94e079461881e,0x0c81e0c94e07946,0x538da0781e1881e,0x10a060794e07946,0x1886e0c9520c94e,0x0794e0794e0794e,0x0c94e074560794e,0x078d60c94e0788a,0x0781e078620c832,0x4881e5481e1081e,0x311e43129c3129b,0x312a4a9254311e4,0x312a41928c310c4,0x31304312a41929c,0x312a41928c31064,0x31064312a41929c,0xa943cc106431064,0x310dc190841929c,0x312a4371fc192a4,0x192a431284192a4,0x312a4191bc192a4,0x191bc312a419114,0x690f4310646f0c4,0x192a41908419064,0x4e0c94e53481a94,0x520c94e0c8de0c9,0x521895218952189,0x464f9220c81e189,0x466081e0c81e079,0x4e079460c94e079,0x1e1881e0c81e0c9,0x2a0794653a26078,0x420c9520c952078,0x3e0a8ea0794e189,0x5a0794e0794e079,0xde0736a0c94e074,0x620c832078d60c8,0x1e3781e0781e078,0x9c1929b6681e0a8,0xa41929c1929c192,0xa4312a4312a4312,0x9c0f28c1903c312,0x3c1929c0f28c192,0x8ca671c3103c190,0xbc0f0640f29c0f2,0x9d1303ca703c312,0x64a903ca703ca32,0x3ca70c4af064a90,0x9d0303ca703ca70,0x64a703c6f03ca72,0x3c6b064a703c6f0,0xbc0f03c31064190,0x3ca903c6f03c0f1,0xb94e4894e484610,0x694e519524a9517,0x194e5194e489464,0xc94653944e49525,0x6a265137a51950d,0x19525394e51946a,0xc944e0946899465,0x38d4e694e488dd9,0x5394df388dd8de5,0x94e359463]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x29c1929ca690b52,0x2a41929c191bc19,0x2a4312a4312a431,0x29c0f28c1903c31,0x03c191bc0f1ac19,0x29c0f28c3103c19,0x03c1929c0f28c19,0x40c0f03c3103c19,0x2a40f0540f1ac6f,0x054312bc192a419,0x29c0f29c0f0540f,0x1ac0e7741c77c0f,0x03c0f0c4190640f,0x0751903c6f03c0f,0x5394d627a903c15,0x538323794e48832,0x548323794eae832,0x1884a508623c862,0x079460c94e078d6,0x07832079460c94e,0x0c94e079461894e,0x5381e0c94e07946,0x0781e1894e07832,0x0e8e20794653a32,0x079460e8e20c94e,0x188660c9520c83a,0x0794e0793e07826,0x0c9520788a0794e,0x078de0c94e0745e,0x0781e078620c832,0x8481e5481e0e81e,0xa7244191bca759b,0x191bc191bc191bc,0x0f28c311e4312a4,0x0f1ac1903c1929c,0x0f03ca329c191bc,0xa3064a703ca30c4,0x0f0640f064a703c,0xa304d1d03c0f0c4,0x13064a70747103c,0x33064a90641d03c,0xa703c1303c130c4,0x6f03c4503ca703c,0x6b064a703a31064,0x0f03c310641903c,0x0f04c0f0740f03c,0x220c94e53a99db4,0xde539220c8de539,0xf2189520c8de0c8,0x1e0c94e07946188,0x323781e35832538,0x32078325381e518,0x325381e51862078,0x1e1881e0784a0b8,0xe20794653a4e078,0x0a078260c94e0e8,0x660c9520c94e0ea,0x4e0782607826188,0xde0788a0794e079,0xd60c94e078d60c8,0x1e078620c832078,0x1e0981e0e81e078,0x9c1929ca7243668,0xa4191bca755c192,0x9c312a4311e4312,0x9c0f28c1903c192,0x8c1929c0f28c192,0x3ca30c40f0640f2,0x3ca329a3b064a70,0x3c1929c0f064a70,0x8ca71b40f03c310,0x9c310cc192a40f2,0x9c0f29c0f29c0f2,0xac1929c0f1140f2,0x640f1ac1929c0f1,0x3c0f03c0f0c4190,0x56f503ca903c1d0,0x794e488325394d6,0x483237832378323,0x3862548623c8625,0x781e35832078325,0x78325381e518323,0x381e51862078320,0x78325381e518325,0x081e07862078320,0x383a8181e5183a9,0x48320e81e098325,0x981e09862198325,0x281e5381e5381e0,0x78d60a8323781e2,0x781e0781e188320,0x2078260783a0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x2a41929ca724352,0x28c1903c311e431,0x1bc0f1ac312a40f,0x03ca30640f28c19,0x03ca30c40f064a7,0x28c1929c0f064a7,0x03c3103c1929c0f,0x2a40f28c131b40f,0x2a41929ca940c19,0x04c0f04c310cc19,0x1140f29c0f29c0f,0x0640f1ac191bc0f,0x0c419064a903c6b,0x03c1d03c0f03c0f,0x3c8623c78103c13,0x4a8625494d67862,0x53862518623c952,0x3c8625495166862,0x609621894e18862,0x519461898260976,0x0c8625483253982,0x0c8625483251862,0x198320e9820c862,0x38832539528e862,0x3d8325486253866,0x4f9825986254866,0x228325483254982,0x188312286245832,0x0c8fa183d20c466,0x0e8320c8c21a862,0x311e3e88321c832,0x312a4a6b74311e4,0x3128c311e4a9254,0x312a4a8b543129c,0xa70c4a70c4311e4,0xa30c4c10c4a9064,0xa70c4190c4a9064,0x190c4a92b9b9064,0xc10641928ca70c4,0xa88e4310cc19074,0x3129c331c41929c,0x312a4331ec192a4,0xa945c3127c192a4,0x19114192a4192a4,0x6f0c4191bc312a4,0x310646f0c4a9064,0x1907419061ec7bc,0xf2188f1ae4192a4,0x461895254606188,0x2a189521894e189,0x4e18862188f2549,0x4618982189520c9,0x62548321894e0c9,0x620c86254832538,0x520c86253832518,0x660c83a60832189,0x520c94e548e2188,0x520c9521893e0c9,0xde189520c88a0c9,0x6253832378620c8,0x323086a183ea0c8,0x2a0c9520c83a0c8,0x8afb0c4790c478f,0xc4792a4950c2e72,0xc4a70c24728a4b0,0xc4790c2e87faf30,0xc48b065570c4310,0xc1e9184a30c1fd0,0xc1bb0654d0c4190,0xc4a9064a30c4190,0x641c7ec190c4190,0x64a743d0f0c4330,0x650f0c4a70cc710,0x65130c1f50cd030,0x6503065130c4650,0x62490c48b064450,0xd5430646f094310,0xe41907419064610,0x895218951c24190,0x8862189525492a1,0x8952533c6189461,0x8982189520c94e1,0x383251862548321,0xc86254832539825,0xc946189520c8620,0x08321894e573e20,0x4a1e1895e0c9526,0x78f61895e0c94e5,0x895e0c952189525,0xc8de0c9520c9521,0xc8620c8de189520,0x84060c8de183fe0,0xc8f20c8323086a1,0x20c9520]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x2a40f28c0f1ab84,0x0c425284311e431,0x29d5701c6328c8d,0x03c6b01c6303ca3,0x01ca30c40703c07,0x03ca301ca101ca3,0x01ca30c40703c07,0x01c0b01c0701ca3,0x0c433064a903c33,0x0cd0301ca302c6d,0x01c0b01c0b01ca3,0x01c4501ca301ca3,0x0640f01c6303c6b,0x01c06814071ac31,0x02c070740701c07,0x078d6078d5f9407,0x0780e60976605fa,0x539220394251aae,0x03942514a2078d6,0x60952039460794e,0x078d6038c651aae,0x039426080e0780e,0x0780e079465337a,0x0580e519466080e,0x4f9828781e0980e,0x3680e5194689982,0x3680e0580e51816,0x519468a80e51816,0x3580d8680e5180e,0xfd93a0780e3181e,0x0380e0394603468,0x0580e3580e0380d,0x0f28c0f1ab4880e,0x0f01c312a4312a4,0x0728c07284a355c,0x0f29c1929c0f29c,0x0f1ac9f24407284,0x07284c101c0f01c,0x3101c0f01c0f28c,0xa301c0728c0728c,0xa903ca701c0b01c,0xa328c6d0c49f064,0x6f01ca301ca301c,0x0f01c6303c6b01c,0x0728c068dc31064,0x071ac0701c0701c,0xd6078d5d640702c,0x0e34a9a305fe078,0x220362a51646078,0x9a514a6078d6539,0xd23094e0794e034,0x1a078d6038c6303,0x0ea68c20381e034,0xda0381e0381cdf8,0x0e0380e5180e513,0x1e0782603816034,0x4689a2630a061aa,0x1603946058da039,0x0603a2603816038,0x9e078d60363203a,0x1e9e8c21a81e034,0x1603a060380e034,0x3ca303c6ad72038,0x3c07064a7064a70,0x3c0703ca327c910,0x3ca701ca3304070,0x1ca1064a901ca30,0x640703c0703ca30,0x240728c0728c070,0x9c0702c0728ca28,0x4c192a40f29c0f2,0xb40728c0728c0b4,0x8c0728c0728ca31,0x8c0f1ac071ac072,0x1c070640f03c071,0x1c0701a1301c6b0,0x67bd01c0b01c6b0,0x081e3581e359464,0x7946039825d9818,0x194e078d6038c60,0x1946469820381e5,0x181e5194cdb80e3,0x098251950f580e5,0x780e5081e5180e5,0x39460380e6080e0,0x9a3e03816039460,0x093e60a1e079460,0x58da03816038166,0x394651a06039460,0x364a03946039460,0xe81e038c6078d60,0x38d60341a033fa4,0x38d60380e0342a0,0x2038160]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x29c0f1ac0f1ab84,0x18c0f01c1929c19,0x28c0f01c0f28c07,0x01c6328c8d304a3,0x01ca303ca329d4d,0x03ca301ca103ca7,0x01c070640703c07,0x01c0b01ca301ca3,0x0649f03ca703c13,0x02c6d01c9f01c0b,0x01ca327d0301ca3,0x01c6b01ca301ca3,0x03c0f01c6303c6b,0x85c071ac0701c19,0x02c071bc0701c06,0x07946079459f407,0x0780e0c94e0c94e,0x0780e0794603942,0x0394251a9a0c80e,0x0794e0794e03946,0x03946039460794e,0x079465338203942,0x0380e0c80e0780e,0x0794e0794e03946,0x03946039460c952,0x038d60394651a26,0x0781e038c607946,0x5180e3580e03832,0x5380e3580e0380e,0x0f1ac0f1abc080e,0x0f01c191bc1929c,0x0f01c0f1ac0718c,0x07284a2cac1901c,0xa29540f1aca7244,0x0f29c0f29c07284,0x0728c0728c192a4,0x0f01c0f28c07284,0x0702c0701c1901c,0x190740f29c0f04c,0xa344c0702c0702c,0x0728c0b1b40728c,0xa2ca40728c0728c,0x0718c0f1ac070fc,0x2501c070640f03c,0x6b46c0704c071ac,0x46079459f40702c,0x0e0c94e0c94e079,0x0e0794603942078,0x465338e0c80e078,0x0e0c80e0780e079,0x460794e03946038,0x46039460c952039,0x4e0794e03946039,0x46039460c952079,0x460394651a26039,0xd60394651a06039,0x1e038c607946038,0x0e0380e03832078,0x0e3580e5180e358,0xac0f1abca80e538,0x1c191bc1929c0f1,0x840f1ac0718c0f0,0x1ca10640703c072,0x941703ca3299c90,0x340701c1901c0f0,0x8ca67540718ca32,0x8ca87cc0728c0f2,0x2c0728c0728c192,0x740f29c0f04c070,0x4c0702c0702c190,0xb40728c0728ca34,0x8ca340c0728c0b1,0x8c0f1ac070fc072,0x1c070640f03c071,0x1a1901c6b01c070,0x573101c0b01c130,0x78325381e3581e3,0x180e3181e038323,0x08320381e0381e5,0x381e0381e5180e5,0x191a0380e0c9465,0x7946533ae038c65,0x7946533ca039460,0x381603946039460,0xc83a0794e078260,0x39460393e038160,0x3946058da039460,0x387e0394651a060,0x781e038c6079460,0x580e0380e038320,0x380e0980d0d80e3,0x80e5]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x29c0f1ac0f1ab84,0x18c0f01c191bc19,0x01c0f01c0f1ac07,0x01c0f28c0728419,0x01ca328c1901c0f,0x299d901c6328d4d,0x03ca701ca303ca3,0x01c0b064a901ca3,0x0641d03ca703c13,0x01ca301c0b01c0b,0x01ca302d1301ca3,0x01c6b01ca328d03,0x03c0f01c6303c6b,0x1ac0701c0701c19,0x02c071ac0687407,0x0794e078d5c2407,0x0780e0c94e0c94e,0x0780e078d6038c6,0x0794e039460c80e,0x0380e0c80e0780e,0x514b6038d637676,0x5347e0794e03946,0x039460794e07946,0x0394e5147a03946,0x079520381603946,0x038160c9520794e,0x0394e0394e03816,0x078d60ea9a038d6,0x038320781e034ae,0x1fa4a038d60380e,0x3f28c7ed2203a4a,0x45064a703ca303c,0x070dc0f28c07064,0x1901c0f01c0f0fc,0x0f01c0f28c07284,0xa71b40701c1901c,0x190740f29c0f28c,0x0728c0702c0702c,0x0f28ca755c0728c,0x0728c192a40728c,0x0728c0728c0728c,0x0718c0f0fc07094,0x0701c070640f03c,0x6b01c0b01c1301c,0x325369101ca701c,0x325394da8832538,0x1e518320c832538,0x320783260832538,0x32078325381e518,0x1e5398207832078,0x325395238832548,0x1e538325481e538,0x32539524a81e538,0x1e518325381e518,0x1e5381e51982598,0x1e358325381e358,0x6a0f832078d60c8,0x1e5381e3781e078,0xfb5281d1181e358,0x9c1929c0f28c0f0,0xdca355c0f01c192,0x1c0f01c0f28c070,0x1c0f28c07284c10,0x2c0701c1901c0f0,0xa40f29c0f29c070,0x8c0728ca31b4192,0x8ca72440728c072,0x8c0f29c0728c0f2,0x8c1928ca87dc072,0xfc06cc40728c072,0x640f03c0718c0f0,0x1c6b01c0701c070,0x1a2501c6b01c0b0,0x381e5181e5176d0,0x081e03832538325,0x381e0381e5180e5,0x180e50946a68320,0x480e0780e5181e5,0x394603946038325,0xc9520794e0794e0,0x1a2603946039460,0x794653386039465,0x7946533ce039460,0xc946543f2039460,0x394651416039460,0x38c607946038d60,0x580e038320781e0,0x394e038d60380e3,0x34523544e038d60,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x1bc0f1140f11348,0x1ac0f01c1911419,0x01c0f01c0e6d407,0x01c0f1bc071ac19,0x04c0701c1901c0f,0x0740f1bc0f07407,0x1bc071e40744c19,0x7741c77c071bc07,0x0640f03c069740e,0x40c0728c0701c07,0x1ac071bc0704c6b,0x2a40f1bc0f29c07,0x1ac0728c071ac19,0x1bca74640728c07,0x0787e358a603407,0x0c8de0787e35aca,0x078de038c60c88a,0x038c60787e0386e,0x038c60c80e078d6,0x078d6038c6078d6,0x058760380e0c80e,0x078d609a42038c6,0x038160c83a078de,0x038d6038d603816,0x3582a0787e0384a,0x0380e038320781e,0x2980e0580e0980e,0x3594eab80e108d6,0x358325480e3581e,0x5180e3580e5180e,0x0f80e058d62080e,0x19113c080e35945,0x6f55c191bc19114,0x0f1ac1906419114,0x7d03c19274191bc,0x0f0646f03c6b064,0x9d03c191bc0f064,0x6f444190740f04c,0x0f1bc190740f1ac,0x0f1bc0f1bc191e4,0x0e97c191bc0f094,0x3507c191bc25064,0x0f1bc0f04c0f03c,0xa75340f0946f164,0x1929c0f1ac191bc,0x0f1ac9d28c0f1ac,0x0f04c6b1040f28c,0x7dc740f1bca6884,0x9a1a60a0787e078,0x7e0386e0780e1ea,0x9a1a80e0780e078,0x0e0780e0738a03a,0x26038160380cf78,0x161aa060fa1e078,0x0603a2603816038,0xc20787e0367a03a,0x7a1aa860f81e034,0x0e8180e0380d07a,0x0e108d6ab80e058,0x0e3581e1f94ea68,0x6a5480e3581e538,0xd62080e5180e358,0x0e059468c80e058,0xbc0f0fc0f0fbc08,0xdc0f01c19114191,0x1c0f01c0f0fc070,0xac6e72c0718c190,0x1c1901c0f01c0f1,0xbc0f04c0702c070,0x2c0702c190740f1,0xac071ac6b45c070,0xdc0f0fc07094071,0x1c070640f03c070,0x2c0704c071ac250,0x84070846b534070,0x9c071ac0f1aca67,0xac192a4071ac0f2,0x04071aca2844071,0xaca34640702c6b1,0x78d6078d5a94071,0x780e0c88a0c8de0,0x780e078d6038c60,0x78d6038c60c80e0,0x380e0c80e0780e0,0x78de0783a038260,0x38d6038d60c83a0,0x567e038d6038d60,0x386e078d60384a3,0x380e038320781e0,0x680e9287e9280e0,0x380e3581e3594ea,0x59510080e3581e5,0x580e5180e358323,0x80e5180e3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x5946f1646ed5a44,0x5324518c6b14c63,0x18c6f18c6a73463,0x4746f11c6b46463,0x464634a4630ec63,0x97c6b5325cdac63,0x48c630da4e98248,0x594370b25746437,0x0dc630dc6f0dc6b,0xa94629643708c63,0x078d635aca078d5,0x0c94e2fad6038c6,0x078d6038c60780e,0x038c60c80e0780e,0x0780e078d6373a2,0x1f4ee0380e0c80e,0x534ea078de0386e,0x0387e078de07946,0x0387e1f4e6038d6,0x0794e090d2038d6,0x0380e0c81e0780e,0x078d60ea9a0380e,0x038320781e0386e,0x358d6039460380e,0xb15946f2426c80e,0xb35ac6b2346f559,0x6b55ca91aca9251,0x8b1ac6f1ac6f244,0x6f241ce74c6b534,0x6b1aca929c6f1ac,0xa72a43f2a06f40c,0xdb29ca71ac3f2a4,0x6f1bc3e9e46f531,0x6a9b43f1ac3f22c,0x212246a9bd029c4,0x2a3792248aca379,0x1a378d63c92a3c9,0xd6378d637922359,0xde358de4892a3c8,0x7e3f8d6358f2358,0xf2538de1f94d448,0x9a38946518d61f8,0xf2228de1f8a637a,0xd61f8b22c8d61f8,0x3ca2b42359c2358,0x64a701ca103ca30,0x3ca301ca103c070,0x1ca30640703c070,0x3ca703ca703ca70,0x99c101ca301ca30,0x640703c0703ca32,0x3ca329d4d01c070,0x1c070640f03c070,0x8c0718c0728ca30,0x640f03c0718c0f2,0x1ca301c6b01c070,0x844d01c0701c070,0xa9458394e4894e4,0x89464694e519524,0xf9525194e5194e4,0x494653946533869,0x194ea6a2e519465,0x9946519525394e5,0x68d62994651a5e8,0x68de538d54994ea,0x38d6518d5475214,0x25]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x1ac6b5940f1ab0c,0x01c9d22c9d2240f,0x1bc0718c6aaec0f,0x5349d22c9d22c0f,0x03c071ac0f1ac6f,0x03c6b01c6327407,0x01c6b2740703c07,0x0dc071ac0701c6b,0x0d40f01c0ea8407,0x01c071ac06ac49d,0x1aca755c0701c07,0x2745d03c070dc0f,0x01c0701c070fc6b,0x4eaca3792127407,0x47a9a4592a37921,0x5b8dea6096378d6,0x3591a458d6378d5,0x538d6378d637922,0x5187e3f8d5558d5,0x1f551578de1f53d,0x37aad52559598d6,0x80916288de1f57a,0x5a8d61f8d61f572,0x6f2446f242308d5,0xa71aca92546b234,0xa31bc6b1bc91254,0x6b1bc911ac8d2ec,0x6b2446b2a4a31bc,0xa729c3f29d571c4,0xa31aca3204772a4,0x531bd570fc5328c,0x6b0fc8b1bc6f0fc,0xf53b46b1ac6b0fc,0xf23ca6237a72379,0xfa53a0a379ae379,0x1e0787e1f8a6379,0x6e0787e0c81e038,0x320381e0381e038,0x320381e0386e1f8,0x1e038c60680e038,0x0e0380e03832078,0x1e038420780e108,0x0e0380e03832078,0x14913d1b880e038,0x1c9135c9137c955,0xdc3f0d88b381e54,0xdc3f0dc450dc3f0,0xfc210dc37114530,0x8c6318c211146b0,0x84450943f0836d1,0x146b0dc37084370,0xca8a379ea37aad3,0x3a06379ae379be3,0xc88a1f8a6379c25,0x386e0780e0787e0,0xc80e0780e0787e0,0x787e0386e1f8a60,0x380e0c80e0780e0,0x380e0c81e0780e0,0x781e038420380e0,0x380e0380e038320,0x80e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x5146f3ec6f55a62,0x40c6f35c6f3e479,0x0fc191146f3f4a7,0x0fc070dc0f01c0f,0x0640703c070dc0f,0x0643f01c0f0fc07,0x03c070840d01c07,0x0840701c0701c19,0x03c070840f0fc07,0x01c0701c070640f,0x988d6aa4c501c07,0x6a8d6a68d6aca9a,0x2e8d6709468f8d6,0x0180e1b8060386e,0x1b89e2e86e018ba,0x018ba0180e01866,0x2e93a0186e01806,0x018060184201806,0x2e862038060e806,0x01806108061b806,0x569da0180601806,0xd70fcf9115310fd,0xfb0f88d1ad210fc,0x1d01c2103c250fc,0x6f03c0301c2100c,0x0301c2100c1d083,0x0303c0700c0303c,0x2100c1300c0300c,0x0300c0303c0701c,0x2103c0300c0300c,0x2100c3700c0300c,0x62519e95940300c,0x26519ae519be53a,0x04489c251a9a51a,0xc60780603806038,0x06078de0180e018,0x0e3580e01806318,0x06318c601806078,0x1e3188a29806108,0x063186e29806318,0x060780e03806198,0x06018060186e018,0x056486d63806108,0x7c954c4913d1b88,0x81e74149135c913,0xdc3f0dc3f0d8933,0x14370fc3714c450,0x146b0fc630dc371,0x842d18c6318c631,0x8437084450943f0,0x7aad5446b0dc370,0x79f23ca8a379f63,0x79fa53a06379ae3,0x780e0787e0386e3,0x386e0787e0386e0,0xf80e1b8320381e0,0xc80e0787e0381e1,0x787e038c60380e0,0x38320781e038420,0xf80e1080e0380e0,0xc81e0780e1081e1,0x380e0380e0380e0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x4c479534793d294,0x40c7935c8b37c79,0x1143713c79381e9,0x17419064190fc19,0x14c1903c1917419,0x03c191140f0dc45,0x1641903c5d03c19,0x03c190fc0f1ac45,0x03c0f1740f06445,0x0640f0941903c25,0x03c0f03c5d0c44d,0x4aa62489fcd740f,0xf5a22489ae489ca,0x1f86e1f86c4b9cc,0x2286e1f86e2286e,0x228d61f8421b86e,0x1085a318c61b842,0x1086e1088a1287e,0x9d3ea2686e1b86e,0x9ca9c9d4c49d534,0xed40c9d4ac9d37c,0x3f01c0700c9d381,0x0303c370645d03c,0x5d03c3f17419114,0x0301c5d00c5d064,0x1b1744d1741903c,0x30b441903c5d01c,0xe90c45d0c45d00c,0xba988baa68ba7a3,0xde818ba958baab8,0x0e018baab8b84c3,0x560180e18806038,0x316986203822188,0x622e8ba0c862018,0x8a0181e10832188,0xba07832078620c8,0x34a93328a81e078,0x5d4137ca9534a95,0x889b384a9534a94,0x74191ac19064191,0x640f0646f03c192,0x646b03c6f0640f0,0x640f0646303c6f0,0xbc0f094191bc0f0,0x3c3f2746f03c191,0x3c370640f0fc190,0x3c0f03ad0b4c190,0x89227a39903c450,0x59229d9226f92a9,0x787e1b13e703e68,0x786e2286e1f86e2,0x086e1b88a1b87e1,0xf86e1088a3587e1,0x287e1085a318c56,0xb86e1086e1088a1,0x86e1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x51c794c4793da80,0x40c793655b3b479,0x11419064793b9f5,0x064451145306419,0x1741903c1917419,0x0640f0640f06445,0x03c5d03c191140f,0x03c1903c6b11419,0x0640f0940f03c19,0x0c2e10640f09415,0x0440f03c0f03c5d,0x4ea8a4ea9a4e9f5,0x4e9ae4e9be4e552,0x038064e9c230a06,0x078d60c8ba0787e,0x2281e038321f8ba,0x2e80e018ba2e832,0x2e832078ba03806,0x188620c81e1880e,0xf47d2188ba2e80e,0x57175451754d174,0xa10d5031752b175,0x0301c0317557170,0x070c40700c3101c,0x5cb840706419064,0x21064310c45d0c4,0x0f01c190fc0303c,0x0f1740f0c419114,0x4e9887e7b48903c,0x468987e6b87e7c9,0x0e0187e7887eab9,0x0e018620180e018,0x0e018060181e018,0x06018420681e038,0x420387e01842018,0x0e018260186e018,0x06018060181e038,0x061080610806018,0xac954c4913d9ae8,0xc1f743c9135c913,0xdc3f0dc3f0d8a33,0xdc450dc3f0dc450,0x84451ac3f084370,0xfc210b46318c630,0xdc210dc21114250,0x89467a5650dc370,0x99466b9466f94e9,0x114a70946a69468,0x181e0180e0180e0,0x181e37806038063,0x38d603806018c60,0x18c6318060181e0,0x38c61f8a6018420,0x18c61b8a6018c60,0x181e0380e018660,0x1806018061b8060,0x15ca1b5c6018420,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x37c954c4913d1b8,0x381f94249135c91,0x0dc3f0dc3f0d8a7,0x0dc450dc3f0dc45,0x1146b1643f08437,0x0842d18c6318c63,0x08437084450943f,0x4e9e90e46b0dc37,0x4eaae4ea624ea9a,0xfda064ea564eaae,0x038ba018664e9c0,0x2e86e0c8ba2e6aa,0x0c81e2e83222806,0x078ba2e8062e806,0x07832078ba0393a,0x2e5e218806185d6,0x4c84a2e8ba0c862,0x57275312754d275,0x03274d72754d275,0x5d00c33274e07f5,0x5d00c5d0645d01c,0x5d0644500c5d0dc,0x031745d0644503c,0x072745d1740f174,0x3100c3103c0f174,0xe8eb40f0c45d174,0xbe0ca620ca9a0c9,0x060ca560c51aab9,0x1e018be0c9c20ca,0xd60c81e07806038,0x1e038321f80e078,0x0e078060c81e0c8,0x060381e0781e038,0xd1ea81e075da038,0x7c194c419534193,0x5c1943c1935c353,0x3c0f1ac19384186,0x5c0f01c0f2740f0,0x3c0f0644503c190,0x644503c1903c0f0,0x1c0f03c5d03c0f0,0x3c0f03c1b01c030,0x8832a68327a3350,0x78326b86a6f8329,0x583270830c08328,0x381e4e81e0781e3,0x781e0c81e0381e0,0x781e2e81e0c81e0,0x781e0d80e0180e0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x4c419534193d1fe,0x44c1935c5d3e419,0x074193841955c19,0x00c0f00c0703c03,0x03c0701c0f1ac0f,0x03c210640f03c0f,0x1140f03c1911403,0x00c0703c0f03c19,0x7a50103c0f0c407,0x6f83298832a6832,0xa6832898326baae,0x078062f83270832,0x078c60781e0180e,0x078d57583207806,0x0781e0781e0380e,0x07842078322281e,0x2281e0783222806,0x078ba2281e07832,0x0781d7780e0180e,0x4d3d21c81e0788a,0x8b57c8b4c48b535,0x8b385433154d4ac,0x5d1745d1745d15c,0x5d1745d1345d174,0x5d1745d1745d174,0x5d06c5d0c45d174,0xef17431172e106c,0x5d0c41517430bb2,0xecd6c5d0c45d0c4,0xb2489da4aa62489,0x6c549dd00a06489,0x6e2286e1f86e1f8,0x421b86e2286e1f8,0xc6318c6228d61f8,0x8a1287e1085a318,0xea1b86e1086e108,0xda22a62359ed225,0x5635a06359b2359,0x060380635002221,0x060380607806038,0x0e0380601806078,0x3a0180601806078,0x060181e0380e018,0x420186e10806018,0x6e018420387e018,0x62018c601842018,0x455d2a48d2a4a89,0x34a72a3012a2c32,0x9cb1244a7234a8b,0x9c8d2a2d529ca92,0xf4a72a2d8b5adb2,0xa48529b512a4a6b,0x84a929ca9254852,0xbca91bb5729ca75,0xe54d1bc58ba2f31,0x9c6f29c6ebfb04b,0x12]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0xb0479514a33ea9e,0x40ca34aca337ca2,0x0dc1900c793f4a3,0x11419114070fc03,0x0dc1900c0700c19,0x00c0700c030dc03,0x00c030dc030dc19,0x03c1501c0301403,0x0cc0300c0300c19,0x00c370640f01c03,0x00c0300c0300c37,0x988d67a57900c03,0x6b8d66f8d55f8f2,0x018d67040a818d6,0x1f8061986e27832,0x01832228322280e,0x1b8061b8320180e,0x1b8320180e01806,0x01806018061b806,0x1b806318320780e,0x068060180601806,0x0c81e0680e0183a,0x01806018060186e,0x4d4cc6b3d294806,0x6b4ac6aaac6b37d,0x0700c6b3820740c,0x0301c030cc36d64,0x5d1740700c33174,0x0300c030dc3714c,0x030dc371740301c,0x031730901c0300c,0x02c2c030dc0300c,0x5d0c40700c1d00c,0x0300c0300c210dc,0x62609e91340300c,0x5660aae60aae60a,0xc26030660a1e60a,0x0e0793a4e6b4569,0xd61880e0393a078,0x398780e0780e4e8,0x0e01842038064e9,0xba43806078ba378,0x5e2e8ba4e8064e8,0xd28a86201612076,0x5ca335d354dca33,0x84a34d4a3454a35,0x7c62d7407008af3,0x0c9d1bc0301c031,0x3c0700c9d00c070,0x0c0318c032749cc,0x0c0718c0300c630,0x0c6300c21274630,0x2aeb1740700c330,0x0c02c2c0300c02d,0xa56500c3700c030,0xb9466f94e989467,0x0946a6946899466,0x180e0180e011667,0x7806038063181e0,0x3806018c60181e3,0x18060181e038d60,0xf8a601842018c63,0x28a601842038c61,0x380e01866078c62,0x18061b8060181e0,0xb62601842018060,0x2018421]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x37c954c4913d1ae,0x3820b4349135c91,0x0dc3f0dc3f0d8b5,0x0dc450dc3f0dc45,0x18c451ac3f08437,0x0fc210b46318c37,0x0dc210dc2111425,0x9880e7a3d50dc37,0x4780e6f80d56a9a,0x7080e8180e9580d,0x0380e008062f80e,0x03836038060181e,0x018061b8060186e,0x318060180601806,0x008060180601806,0xf484a0180601806,0xdf0d2af0d531534,0x850d50f534d70d4,0x2701c630d4e10d1,0x1d03c1b01c6303c,0x6b0c406c240f01b,0x0700b1b03c0706c,0x1b1744d01c03084,0x112931700c5d00c,0xe8f043100c1106c,0xbe035621aa62039,0xf203a26039ae039,0x02018be039c2032,0x06018060780e038,0x06018061b836018,0xba1b80603806018,0x020180601806018,0xda0180601806018,0x1ab35353101cf49,0x1d1301cd701cdf0,0x0c5f01ce101d4d0,0x0c0303c0701c010,0x2c0300c0318ad10,0x0c0300b1b00c02c,0x0c0301c3700c030,0x0c0318c03174370,0x0c3700c0300c370,0x0c0300c03004030,0x39e8d740300c370,0x39be0356a2ea620,0x316e03a06039ae0,0x380201866030060,0x1806018060780e0,0x180601802018060,0xe86e0180e018060,0x80601806018062]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x4048b34c6b3d212,0x30c6b33c6b55c6b,0x0cc0700c6b3853d,0x00c5d1345d01c03,0x00c0700c5d00c07,0x00c0300c0300c5d,0x00c0300c5d06c07,0x01c0300c0300c37,0x00c0300c0317403,0x5ba9e998d6a849d,0x818d66b8d67c8d5,0x0386e018d67e41a,0x2e8ba0387e01866,0x03806198ba1b806,0x1b806018062e806,0x2e63a0386e01806,0x018060180601806,0x108ba1880e0183a,0x018060180601806,0xb9145310fcf489a,0xb883d030fcd70fa,0x1d01c030fcdf0f8,0x0700c310c40700c,0x0700c0300c3100c,0x0300c0300c31044,0x030c41901c0304c,0x03084030dc0300c,0x030dc030c40301c,0x66489e8e140300c,0x0648a56489be4aa,0x9e1f86c5d9c108a,0x7e1b88a1b87e1b8,0x7e1086e1b88a1b8,0xc59086e3188a358,0x8a1287e1085a318,0x6e1b86e1086e108,0x7c454cc3f3d2588,0x846b40c3f4ac3f3,0x740700c3f5343f3,0x1c0303c0301c030,0x1c0300c0303c030,0x0c3700c0303c070,0x3c0701c0304c030,0x0c030841500c030,0x84070fc03084030,0x8c030840f114030,0x3a62519f5594031,0x19ae51536519be5,0x38045f9c251a065,0x186e07806038060,0x788a038d60387e0,0x38060186e0186e0,0x186e01806078060,0x380e01826018c60,0x18c6018060a81e0,0x780e03806198060,0x186e0186e018060,0x8060a806018060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x37c6f4c46b3d2b2,0x40c6b35c6aa646b,0x00c0700c6b38215,0x0cc3713c0f00c07,0x114070fc070fc03,0x00c030dc030dc0f,0x0dc0300c0f00c07,0x01c0700c030dc03,0x0dc0318c0300c0f,0x00c1d0540300c03,0x00c030dc0f01c07,0xa644d00c0300c03,0xa6982ab98298982,0xc3982879826b982,0x4e81e4e18270980,0x0393a4e81e3580e,0x0380e1880e4e93a,0x0193a0386e0193a,0x038061093a2e90e,0x2e93a0180e4e8d6,0x18806038b98e8ba,0xdf29d4528cf4aa2,0x0328cd728a9728c,0x0301c0230ce128d,0x030dc5d18c0301c,0x0f114071ac070fc,0x0700c030dc030dc,0x030dc0300c0f00c,0x0718c0700c0318c,0x0300c0300c1503c,0x0303c0701c030cc,0x0300c3700c2500c,0xd67a56500c0300c,0xd54a8d66f8de988,0xd67042e818d66b8,0xba0180e0180e018,0x0e1f8061986e278,0x061b81e2280e1f8,0x1e0180e018061b8,0x061b8061b806018,0x060181e0380e018,0x06018061b806318,0x1e0382e038060e8,0x0601806018061b8,0x353101cf46e2018,0x1d2b01a9101d575,0x1d57018c501d030,0x0c0301c1101c030,0x0c02bb40100c030,0x3c0301c0300c030,0x0c030dc0300c210,0xa46100c0300c030,0x99466f94e749467,0x994689946979468,0x180e0180e01a268,0x380e3580e0181e0,0x780603806018060,0x180e31806018060,0x980631806078c60,0x18060780e038061,0xb80601806018060,0x8061]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x31ca7344a332a4e,0x4bca344ca34bca3,0x00c07008c7324a3,0x01c0318c0f00c07,0x00c6300c071ac07,0x00c0303c0701c03,0x03c6300c0718c03,0x01c030cc0318c03,0x00c3700c0303c07,0x00c3700c0300c03,0x6f94e9894e7a5a1,0x8194e9594d45aae,0x4e81e071967094e,0x1f80e1b81e0381e,0x1b81e2280e3581e,0x0681e0381e3780e,0x0780e4e80e0780e,0x2c81e0381e1f80e,0x3580e3180e358d6,0x0780e1b80e038d6,0x1062d9381e0386e,0x0380e0380e1f80e,0x294c46b3d26c80e,0x6b35c6b3846b37c,0x0700c6b46ca29b4,0x030cc0f00c0700c,0x0300c0303c0701c,0x1d00c0303c0301c,0x0301c070340700c,0x0300c370db3300c,0x0700c0300c21054,0x210540300c0f01c,0xe97240300c0300c,0x56519be53a62519,0xc251a065150e51a,0x0e018be03804669,0x060382a0181e018,0x7e0186e01806078,0x6e0788a038d6038,0xc61b8a60186e018,0x0e018be018c6018,0xc6018061081e038,0x0e0186601806318,0x06018060181e038,0x42018061b8061b8,0xbd311acf4b1a018,0xaa851acd71acdf1,0x1c031a8ce865031,0x1c0303c0301c030,0xdc4f00c0303c030,0x1c3f01c3f00c330,0x0c3700c3703c450,0x1c0300c3700c370,0x0c0300c0303c070,0x740500c3700c630,0x0c3703c0701c030,0x8c0300c03054030,0x3a8a519e95e4031,0x150651a56519be5,0x3804689c251a065,0x380607806038060,0xb8060181e318060,0x280e3580e1f8061,0xb8061b8061b81e2,0x680e01806318061,0x1806018420780e0,0x380e01866018063,0xb806018060181e0,0x18d6018061b8061,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0x37ca7534a73d2b2,0x40ca6a04a74acad,0x2740f038d3384a7,0x01c0f01c0f01c0f,0x01c372740703c6b,0x03c6f01c3703c3f,0x03c0701c6b01c37,0x1ac0f01c0f0fc07,0x01c6301c6b01c07,0x03c070dc0f01c37,0x01c3701c0706c11,0x7a58d01c0701c3f,0x6b8d66f8de988d6,0x6a436818d53f8d6,0x0180e0180e018d4,0x0181e0180e0181e,0x1f8061986e27806,0x1b81e2280e1f80e,0x1b8061b8061b806,0x0181e0380e01806,0x1b8063180601806,0x0381a038060e806,0x01842018061b81e,0xf4aa2018c601806,0xd728cdf29d3128c,0xe128d0328a7d28c,0x0301c0301c0235c,0x0303c0301c0303c,0x070fc030dc0318c,0x030dc070fc071ac,0x0318c030dc030dc,0x030340f01c0700c,0x030cc0300c6300c,0x0300c0303c0701c,0x0300c3700c2100c,0xde988d67a58d00c,0xd53d8d66b8d66f8,0x0e018d46c43a818,0x0e0181e0180e018,0x9e0186e0181e018,0x7e0387e018661b8,0x6e0186e0788a038,0x060186e0186e018,0x06018060780e038,0x3a0186e018c6018,0x061b81e0380e018,0xc60180601842018,0x3d3101cf4912018,0x1a6f01cd701cdf0,0x1805018db01d250,0x1c3701c0100c330,0x0c3700c0301c030,0x3c0701c0300c030,0x0c1300c0300c030,0x0c0303c0701c010,0xd40301c0300c030,0x0c0300c0300c0eb,0xe88a7987e6d44d0,0x28d53887ea487e6,0x180e0187ea487e9,0x180e0181e0180e0,0x3806098060181e0,0xa8060180e0382a0,0x780e03806018060,0x380601806018060,0x18060181e108060,0x20186e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x37c454946b3d226,0x3746b40c6b35c6b,0x00c0700c6b494a2,0x00c0700c0f00c07,0x01c030cc0300c0f,0x0dc0300c0701c37,0x01c0700c1d00c03,0x00c0300c0300c0f,0x00c0303c3700c07,0x989467d60500c03,0x349466b9467c94e,0x011be7e9450f945,0x07806038062f80e,0x0181e0180e31806,0x1f8062f84223806,0x1080e1f80e1280e,0x318c5a48061b806,0x018be108061b806,0x1b8060780e3580e,0x01866018c601806,0x018060181e0380e,0x1b8061b80610806,0x4529cfab9201806,0x6729cd72b4df29d,0x0e384e129a2129a,0x0f1ac0703c9d03c,0x0703c6b01c0f01c,0x4903c3f01c21274,0x2103c4501c63094,0x6301c6303c3701c,0x0718c6b03c0701c,0x071ac0703c0703c,0x0f1ac0703c06d7c,0x070940701c1b044,0x5101c07094070dc,0xd66f94e988d67a5,0x468c8d5328d66b8,0x0e0180e018d6709,0x1e0180e0181e018,0x0e1f80610806018,0x061080e1f80e358,0x061b806108061b8,0x1a0780e03816018,0x060e80601806018,0x06018060780e038,0x6e0186e01842018,0xc4a33d2da806018,0x8ca34aca337ca74,0x08e3384a3464a29,0x0c0f00c0700c070,0x840300c0f00c070,0xfc071ac070fc030,0x1c030dc03084070,0x0c0318c0318c20d,0x0c0f1140701c3f0,0xcc0300c6318c030,0x0c0303c0701c030,0xdc0308403054030,0xa55100c030dc030,0xb9466f94e989467,0x0944d79468c9466,0x180e0180e071d27,0x181e0180e0181e0,0xb80e038c6018060,0x1806318060181e0,0x38d60387e018420,0x186e018420788a0,0x1866018c6018420,0x18060181e0380e0,0x080610806018060,0x8061]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0x37ca74c43f3d29e,0x5a4a34743f35c3f,0x00c0700c3f3843f,0x00c0700c0f00c07,0x01c0b00c0300c0f,0x00c030340303c07,0x084070fc0308403,0x0dc030840f11403,0x04c030dc0308403,0x00c0303c0701c03,0x00c2100c0300c03,0x989467a5b500c21,0x939466b9466f94e,0x011d670946a6946,0x0780603806038c6,0x0181e0180e0180a,0x3580e3187e01806,0x31806018060780e,0x3187e2980610806,0x1081e228061080e,0x1b806318061b806,0x0780e0380619806,0x018060180601806,0xf4af20184201842,0xd70fcdf115310fc,0xe10f9ad29d190fc,0x0301c0301c030fc,0x0303c0301c0303c,0x0303c0701c0300c,0x130844700c0300c,0x3f01c2501c3f00c,0x2100c3700c2101c,0x3700c6300c3700c,0x0701c0304c2100c,0x030dc0300c0303c,0x467a53d00c03084,0x466b9466f88a989,0x8a70944d5946909,0x1e0180e0180e018,0x060181e0180e018,0x060780e03826018,0x7e0184201806018,0x420788a01842038,0x6e018420186e018,0x1e0380e01866018,0x6e0180601806018,0x92018420186e018,0xb4df29d3129cf4b,0x99a929d1d29cd72,0x3c9d03c0e3b4e12,0x3c0703c0703c070,0x1c0f11407274070,0x746f01c0f1ac450,0xfc070840701c6b2,0xac4514c071ac0f0,0x849d21c070840f1,0x3c070dc071ac070,0x1c1b0440f01c370,0x1c2101c07094070,0x894e7a62d01c2b0,0xc94e6b95a6f94e9,0x71de7094cd194d1,0x381e0381e4e81e0,0xf93a0381e0381e0,0x280e3581e2280e1,0x78de038d6078d62,0x3842038d6038d60,0x28a6038d60787e0,0xe90e03842078d62,0x386e038d6038c64,0xd8220780e1b81e0,0x38d60384a0380e0,0x2038560386e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0x37c0f4c40f3d1fe,0x67c0f43c0f35c1f,0x01c0f3840e6240e,0x03c0301c6301c07,0x06c9d03c0301c63,0x03c0701c0701c07,0x01c2101c070c407,0x01c1100c0708403,0x7a60501c0703407,0x6b8a26f88a9888a,0x70888d04468788a,0x0381e1881e0788a,0x0381e0381e0381e,0x0784a0381e03862,0x1088e0380e0780e,0x128920787e0382a,0x0c8420788a0382a,0x0387e038421889a,0x126c20386e038d6,0x0382a1281e0382a,0x1f80e188321581e,0xf4b6a0380e1f80e,0xd72b4df29d3129c,0xe12999929d0f29c,0x0703c9d03c0e3c4,0x0703c0703c0703c,0x6b1140703c07274,0x071ac0f01c6b03c,0x6b03c3f01c2101c,0x2103c6b1145301c,0x6b01c212748701c,0x070dc0f01c3701c,0x0701c0706c1103c,0x07094070dc071ac,0xae0fa62a69e8fa4,0x1a0fa1ea69ae0fa,0x0e0faae0f1e60f3,0x560180e016860c8,0x123464e01822188,0x2215806088360d8,0x0e0780e078ba0c8,0x06038420380e4e8,0x8cf4b6a0c80e358,0x8cd728cf929d312,0xd4e128d5728d132,0x740301c0301c023,0x0c0303c0301c032,0x0c0f01c6b01c030,0x0c6300c03084150,0x0c2101c3f00c210,0x0c2103c63114530,0x0c6300c630dc530,0x1c0700c3300c370,0x0c0300c0300c0f0,0x840308403084030,0xf9be22a621f9e96,0xf2f912a261f9ae1,0x3806038061f9c21,0x780603806078060,0x780e03806018060,0x088e01806018060,0x384a0387e018261,0x186e018420788a0,0x18c60186e018420,0x1826106c60186e0,0x18061081e0380e0,0x1806108061b8060,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0x55c514c43f3d29e,0x55ca344c3f35c3f,0x00c0700c3f3843f,0x00c0700c3100c07,0x2740700c0300c31,0x00c0300c2100c9d,0x00c2101c3f00c21,0x00c3700c210c445,0x00c1300c3700c21,0x00c2100c3106407,0x00c2100c0300c03,0x989467a58d00c21,0x899466b9466f94e,0x011ee70944bd946,0x0181e0180e0180e,0x018060181e0180e,0x1b8060780e3580e,0x01842018c601806,0x228a6018420387e,0x0186e01842078c6,0x018660186e018c6,0x018060181e0380e,0x0186e0186e01806,0x31534f46e201842,0x13534d755cdf535,0x370fc365c4e089d,0x370fc37114370fc,0x6b1ac210dc37114,0x6518c370dc211bc,0x37084450943f083,0x650dc370dc20d14,0xd66f8de988d67a5,0xe6708d6898d66b8,0x0e0180e018d6a62,0x06038061b81e018,0x060186e0181e228,0x060181e0387e038,0x0e0183a0186e1b8,0x06108060181e038,0x8e0184201806018,0xc6018420386e355,0x26018420786e375,0x1cf4a2a0186e1b6,0x1cd701cdf03d310,0x1d4d0197501d130,0x1c0303c03018fb0,0x1c0100c5f00c030,0x0c6300c0303c070,0x240300c0300c030,0x0c0eb940300c06b,0x0c1d00c03084030,0x0c0303c0701c010,0x0c0300c0300c210,0xf9e99540300c210,0xf9ae1f9be22a621,0xf1f21f2ed14a261,0x780603806038061,0x180607806038060,0x18060780e038060,0x18261088e018060,0x788a0384a0387e0,0x068e0186e018420,0x18c60186e0182a1,0x1826106ce0186e0,0x788a0384a0387e0,0xa8420186e018420,0xb806108061b8060,0x8061]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0x37c454c43f3d320,0x534a344c3f5343f,0x00c0700c3f3843f,0x094030840f00c07,0x0840f0a40308407,0x01c0700c0308403,0x0840318c0300c0f,0x084070fc0308403,0x14c030840f11403,0x18c0318c0308437,0x03c0701c0304c03,0x0841500c1500c03,0xccc030840300c03,0x519e97740308420,0x519ae519be53a62,0x7f1fa512de51a26,0x078060380603804,0x018060780603806,0x0181e038d603806,0x10806318060186e,0x298061080e1f806,0x1b8061081e3188a,0x198061b80631806,0x018060780e03806,0x1b842018060186e,0x1086d998061b806,0x4d4c4073d24e806,0x0744c0735c0755d,0x0755c0640407534,0x0300b4300ad300c,0x2100c0301c2100c,0x0300c2100c030c4,0x0300c0300aef004,0x0301c0300c03084,0x0300c0318c0303c,0x030840300c2100c,0x8a9887e7a50100c,0x468987e6b87e6f8,0x0e0187e7087ea69,0x0e0181e0180e018,0x06018420181e018,0x06018060780e038,0x421f8a601842018,0x42228a601842038,0x1e0380e01826078,0x060180601806018,0x06108419a806108,0xac44c9445112128,0xac450fc450fc451,0xc4451ac450930d1,0x1424dac6b1ac6ec,0xa424c633d114251,0x4c6b46424cfc3ec,0x54251644555c251,0x331f2342555c452,0xad195343f234255,0xf88aa287e7d5f11,0x145e8187e6b87e6,0x381e0587c1087c8,0x78420180e0183a0,0x78420180e108060,0x380e01826018060,0x9806018060181e0,0x788a0380e1f8060,0x1806018061b8060,0xf80609842168060,0x081e2280e1280e1,0xb806108061b8061,0x80635806108061]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0x37c454c43f3d2c6,0x4123140c3f35c3f,0x0740700c3f5a43e,0x01c0303c0301c03,0x01c0300c0303c03,0x00c0300c0303c07,0x1140701c3f00c13,0x00c0300c1500c0f,0x00c130842d00c03,0x03c4500c2101c3f,0x00c2100c3700c21,0x00c3700c2100c37,0x7c88a9887ea65a1,0x838d68187e6b87e,0x038420187ea687c,0x018160780603806,0x018060181e0180e,0x018060780e03842,0x038160182601806,0x0a806018060780e,0x098421680601806,0x228061080e1f806,0x108061b8061081e,0x1b806108061b806,0x454c43f3ead0806,0x6b40c3f35c3f3e4,0x0700c3e07c3e424,0x0303c0301c03074,0x0300c0f00c07084,0x0303c0701c0304c,0x0b00c1300c0300c,0x0300c0303c0701c,0x210b4030840300c,0x03084070fc0304c,0x030dc030840f114,0x030dc030dc03084,0x621f9e94f40318c,0x061f9ae1f9be22a,0x061f03a1f21519a,0x060786203806078,0x060180607806038,0x06018060780e038,0x8a0380e01826018,0x06018061b806078,0x0e1f80610806018,0x061081e2280e128,0x061b806108061b8,0xeaa88061b806108,0xac3f37c454c43f3,0x6c3e4346f40c3f4,0x0c0700c0f00c3e0,0x0c0f01c0700c0f0,0x0c0f01c0700c030,0x0c1300c030fc030,0x0c0303c1501c070,0x840300c030dc030,0x1407094070fc030,0x84030dc030840f1,0xac030dc030dc030,0x2a8a229f56d4031,0x7a06229aeab9be2,0x781e220322221e3,0x381e1280e078620,0x880e0784a0381e0,0x381e0382a0780e1,0x780e0a80e0381e0,0x88320784a0a80e0,0x080e1280e0380e1,0x980e1281e1f80e1,0xb80e1081e1288a2,0xb80e1b80e108621,0x80e3580e1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0x55d4d4c43f3d2e4,0x4423540c3f4ac3f,0x00c0700c3f55c3e,0x00c0700c3100c07,0xcbc0700c0300c31,0x00c02d2c0300c30,0x0c2f10640700c13,0x0dc0300c210dc03,0x04c210b40300c03,0x11403084070fc03,0x0843714c0308431,0x084030dc0308403,0x1f9e9544030dc03,0x1f9ae1f9be22a62,0x1f0261f2251ba06,0x078060380603806,0x018060780603806,0x018060780e03806,0x0380e0182601806,0x018061b8060788a,0x018420186e01806,0x0788a018420387e,0x018420186e01842,0x0186e0186e0186e,0x570c53101cf47d2,0x1701d0301cd701d,0x010180701d57019,0x0300c0300c030c4,0x0300c0303c0301c,0x0301c0300c030dc,0x030840300c31084,0x0300c2100c0300c,0x7e7a55100c03084,0x7e9587e6f88a988,0x7c0887c8c8d6818,0x1e0180e0180e018,0x060181e0180e018,0x060181e0380e018,0x0e01826018061b8,0x2a018060181e038,0x061080610806018,0x1e228061b80e1f8,0x06108061b806108,0x06318061b8061b8,0x7c454c43f3d23a8,0x846b40c3f35c3f3,0x0c0700c3f5343f3,0x0c0700c0f00c070,0x1c0700c0300c0f0,0x4c0300c0300c0f0,0x0c0303c0701c030,0x0c2100c0300c030,0x3c4500c2101c3f0,0xa38300c6300c210,0xb9367c92a9892a7,0x223e70348d392a6,0xf88a3588a4388a2,0x290e1f88a1f88a1,0x38d6228b23588a1,0x788a1285e358d64,0xf84a268562284a1,0x1a084a1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 6 (readPacked [0x3e4a74c4a73d2a8,0x55ca663ca735d57,0x2740f03921384a7,0x03c071ac0f01c0f,0x2730f01c0f1bc07,0x1ac072740703c07,0x01c0f1ac0701c6b,0x2746b01c0f1ac45,0x0dc071ac6b16407,0xd0c0f01c3703c07,0x01c0701c070fb1a,0x489e8e64070fc07,0x489ae489be4aa8a,0x1f86c919c11da06,0x1b88a1b87e1b89e,0x1b88a2986e1f8a6,0x3188a3587e3186e,0x1f841b78c6318c6,0x1b8421b8422284a,0x4528cf4af23586e,0x1328cd728cdf29d,0x02494e128d4d28d,0x0f00c0700c5f01c,0x0303c631badf00c,0x071ac0700c0318c,0x6318c0300c0303c,0x0301c630fc0300c,0x0300c6300c0f18c,0x030cc0318c3714c,0x3700c0303c0701c,0x3700c0300c0300c,0x4ea287e7a50100c,0x4e8c87d3987e6f9,0x0e0187e7087e6b9,0x29b881e0180e018,0xd5a980e12806098,0x060a80e1280e318,0x1e0380e01806108,0x1e0180e01806018,0x260180601842018,0x060181e0380e018,0x06108060186e0a8,0x7d4d5154d3d1c28,0x854d35a3d45d573,0x842508425081273,0x546f1ac6b054290,0x542905425054210,0x537318c63083110,0xdc210542905c250,0xa56505345054210,0xb8d66f8dea28d67,0xb252708d6a68d68,0x180e0180e018d66,0x780e1f80e0181e0,0x180e1b806018060,0xe8061b8060786e0,0x18060780e038060,0x182a10806018060,0x78de0180e0186e0,0x18061b8c5908060,0x168e018061b8c60,0x20182a3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c222 : R 222 6 (readPacked [0x35c8737ca33d276,0x66ca3464a29d4a3,0x00c070c487384a2,0x17c14ddc3100c07,0x1ac190a40709403,0x0840318c62d4c07,0x00c0700c0700c03,0x00c3100c0700c03,0x01c030a40300c03,0x05403034030c419,0x7a35d00c0300c37,0x889026b9326f902,0x2525e70900ce47e,0x318963184a1084a,0x0a8c6318d63184a,0x318420a8f23184a,0x2585212829bc8c6,0x0a82a3186e1082a,0xd71ccdf1acf49da,0x331a9931ad111ac,0x0301c5d1a8144c1,0x0301c031740301c,0x0700c0300c3701c,0x030dc031744b00c,0x030440901c02dec,0x150840300c0300c,0x031740301c0300c,0x0300c3718c0300c,0x993640305463124,0x9a439be22a6222a,0xea2226922a3222a,0x0e0e8620e842229,0x620381e0381e128,0x4a0381e1080e1b8,0x260380e18832078,0x1e0382a0784a038,0x0e0380e038620c8,0x4a0381e1280e098,0x0e0380e18832078,0xe5311e54c962038,0xe4d724cdf1e4f51,0x64191e4e091d1f1,0x640f06445174330,0x644503c330645d0,0x740f0640f0640f0,0x140f0643703c6b1,0x3c1903c1903c191,0x3c2503c250540f0,0x3c0f1743115c190,0x888aa648903c0f0,0xc88a6b9726f88a9,0xe88a7a8889b4928,0xe81e0381e128620,0x381e0381e1280e0,0x381e1080e1b8620,0x380e0780e0784a0,0x88322d80e0a84a0,0x380e4980e0380e1,0x380e038620c81e0,0x80e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c228 : R 228 6 (readPacked [0x37c8d3d4954c1ae,0x3824b47c8d35c8d,0x0cc450cc450c93b,0x0cc330cc450cc33,0x0745f074451ac33,0x0b4450945f17c33,0x0cc1d0cc1d0cc1d,0x5d92e984b10cc33,0x6b8c67a8c66f8c5,0x1b8c67049a8f8c6,0x008ba008ba1f8ba,0x2e80200802198ba,0x198020086600866,0x2f8ba1380200802,0x008020080219802,0x198ba1880200802,0x008020083a0083a,0xb94c24e80200802,0x3735c3737c36af4,0x373d4364f24f464,0x310043109431084,0x010740107431004,0x330c4a50041d004,0x01004010041d004,0x13074310645b004,0x010cc0100401004,0x010040104c31004,0x9a9839900401004,0x1a9591a7a91ab4a,0x0e19282704a28f9,0x66198664389e199,0xb61986619866438,0xba2f83a1983a436,0xb20e6aa258be2f6,0x660e8660e85a196,0x7c914c1ae866198,0x7c8d35c8d3d48d3,0xcc3f0c943382534,0xcc3f0cc330cc3f0,0x743f18c330cc330,0x845f17c5f074330,0xcc1d0b4330743f0,0x84b10cc330cc1d0,0x68c5498c66f8d69,0xa288a38c68c8c69,0x08061b80e008c67,0x08020e8020e8061,0x080e018020080e0,0x380600866198020,0x083a00826008020,0x380200802008020,0x083a00826008020,0x80219802008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c234 : R 234 6 (readPacked [0x35c8d37c914c1ae,0x52a554648d3d48d,0x0cc3f0cc3f0c94c,0x0cc330cc3f0cc33,0x17c330743f18c33,0x0743f0845f0745f,0x0cc1d0b43307433,0x6f946984ed0cc33,0x8c86d3b86e6b86e,0x0086e7086e7a946,0xbb8020080e0080e,0x09806108062f829,0x09825b88020e802,0x0080e018020e802,0x008060080200802,0x018020080200802,0x0083a008020080e,0x008020e80219826,0xd70dcdf2dd309b2,0x4e95d190da790dc,0x0101c010dcf50d9,0x29053790040101c,0x1d0041300c2100c,0x1d0041304b73004,0x010040101c03004,0x330040724c03004,0x1d04c0107401004,0x010040101c01004,0xd69853d00401004,0xc5358c66b8c67c8,0xc67d2a0a98c52c8,0x020080e0080e008,0x0209806108060a8,0x0219865ba8020e8,0x02038061b8020e8,0x0600866008020e8,0x260080200802038,0x020083a0083a008,0x02008021980e008,0xba00826198022f8,0xfcd71fcdf205306,0x5ce11fcf496d191,0x741d0941d0941c5,0x7c5f07413094630,0x741307413094131,0x74130941517c130,0x4c2d07433074130,0x29be35a61404130,0x532a35a32359aeb,0x3806359e8ac2b63,0xa81a2e806038060,0x18061b80e0180e0,0x18262e896018260,0x480e016f60186e0,0x9806018060194a3,0x18060a841b08060,0x1806018ba1880e0,0x182a018260186e0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c240 : R 240 6 (readPacked [0x35c213e46b4c276,0x574215946347421,0x00419004213d420,0x0140700c0100407,0x004130040100413,0x0041301c130942d,0x0040101c030041d,0x004130040100401,0x01c010041304b63,0x004010040100401,0x985a10041300413,0x948c66b8c66f8d6,0x7a2bcb08c6a68c6,0x0387e0080e008c6,0x038061b80219802,0x098021986600802,0x0980e1984a16802,0x018021983a16802,0x008020e8020080e,0x0e6ce0082600802,0x008020380200826,0x09802008020083a,0x80802198bdb4802,0x2535c8337c2552a,0x253ec2459a5f464,0x0301c1500c2405c,0x02dec1900c07054,0x2500c0301c0301c,0x030645b03c07054,0x070540300c0300c,0x0300c0300c1903c,0x0304c190740304c,0x02d7c0304c03074,0x613140304c0304c,0x32109ae10aca41a,0xca109ea102d130a,0x020c8020c80210a,0x02008020c8d2008,0x260e8322d81e008,0x020080200802008,0x0200802098020c8,0x321280209802008,0x02098020e802098,0x0209802098020e8,0x342137c254c2768,0xd4205ac37464215,0x040700421534213,0x040700c01004070,0x1c0300401074010,0x040104c0b004010,0x040100407004010,0x041300401004130,0x742d0041301c250,0x043300413004130,0x84d900413004130,0x186e6b86e6f84a9,0x786e7a848b686e9,0x080e0080e0086c0,0x08020080e018020,0x08020080e018020,0x38020083a098020,0xe80200802008020,0xe84a16802098020,0x98020e8020980e0,0x9802098020e8020,0x8020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (chunkSafe Layer3.safe c6)) (appendSafe (chunkSafe Layer3.safe c12) (appendSafe (chunkSafe Layer3.safe c18) (chunkSafe Layer3.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c30) (chunkSafe Layer3.safe c36)) (appendSafe (chunkSafe Layer3.safe c42) (appendSafe (chunkSafe Layer3.safe c48) (chunkSafe Layer3.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c60) (chunkSafe Layer3.safe c66)) (appendSafe (chunkSafe Layer3.safe c72) (appendSafe (chunkSafe Layer3.safe c78) (chunkSafe Layer3.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c90) (chunkSafe Layer3.safe c96)) (appendSafe (chunkSafe Layer3.safe c102) (appendSafe (chunkSafe Layer3.safe c108) (chunkSafe Layer3.safe c114)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c120) (chunkSafe Layer3.safe c126)) (appendSafe (chunkSafe Layer3.safe c132) (appendSafe (chunkSafe Layer3.safe c138) (chunkSafe Layer3.safe c144)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c150) (chunkSafe Layer3.safe c156)) (appendSafe (chunkSafe Layer3.safe c162) (appendSafe (chunkSafe Layer3.safe c168) (chunkSafe Layer3.safe c174))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c180) (chunkSafe Layer3.safe c186)) (appendSafe (chunkSafe Layer3.safe c192) (appendSafe (chunkSafe Layer3.safe c198) (chunkSafe Layer3.safe c204)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c210) (appendSafe (chunkSafe Layer3.safe c216) (chunkSafe Layer3.safe c222))) (appendSafe (chunkSafe Layer3.safe c228) (appendSafe (chunkSafe Layer3.safe c234) (chunkSafe Layer3.safe c240)))))))
end Layer2
end Step130264Sens.B10
namespace Step130264Sens.B10
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x1f0091f8211ea7c,0x0b00b1e82b1f007,0x0d80d1e8351f016,0x040411e8220e018,0x118241101a1080e,0x130120504b1e82e,0x14830140261381c,0x180541985e1a03a,0x18829180561801f,0x0f05b1803318058,0x52fc91805c1903e,0x447224378f8428f,0x44c8f83d120388f,0x4431383e134398f,0xc3f1483a0ec518f,0x4568e0491504414,0xc458d4578d8408d,0x4598dc4a8d4588d,0x03c8f45a3284f8d,0xc5d1185c1045b18,0x63817e351405e12,0xc8ae338ae3d53d5,0x58ae2e8ae2f8b23,0x682a1c02e300f63,0x18761387a118761,0x18761687a1184e1,0x184e1e8461387a1,0x32ce118461687a1,0x484e238661387a2,0xb88e2388e0585a2,0x38160e84e1e814c,0x181611816168221,0x315c7c9b2248221,0xd15c5f1647915c6,0xa064601f46b15c5,0xd09c2309c3d08c3,0x30ec2d08c230ec3,0xd08c2708c270f42,0x70f40a5a42308c2,0x302c2d1242702c2,0x70f40a6644711c2,0xb0b41109c0b06c2,0x108c2308c0b08c0,0x23a8ae3b8ae3d50,0xe358ae2e8ae328b,0xe1e8461d036340f,0xa118761387a1184,0xe16846138461387,0x61185a118460a81,0x60584e1e88cb584,0xe1181616892131a,0x61387a053362388,0x60585a0884e0583,0x294846118460584,0x47b1e47b19c7d1f,0x0811ac7d1747d19,0xc270f42d0f81d1a,0xc270f4230ec2711,0x1b30b42309c2236,0xc2309c3d08c3a36,0x42308c2d08c2634,0xc470b44911c3109,0x8d70299d11c4711,0xc2d04427028dd09,0x44908c2302c2302]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x1e47b18c7d1f262,0x1ac7d1747d17c7b,0x0f42d0f81f18083,0x0f4230ec2708c27,0x0ec2d08c2708c27,0x08c2708c270f423,0x35c465bc2308c2d,0x02c2d1242702c26,0x02c1b0344711c23,0x08c0b08c0b0b411,0x3d8b23151508c11,0x398b62f8b23a8b2,0x1d0463010e358b2,0x1687a1685a1e85a,0x138a61d87a168a6,0x1385a1f84e1d85a,0xb885a088a61385a,0x1687e2485a1e890,0x08386248922989a,0x0f85872820cf85a,0x138221b82e16822,0x7b16466aa217822,0x731f45f16475164,0x3a094602246b164,0x2d0f42d0b43d0b4,0x2d0fc490ec2d14c,0x3b0f42d09c2d124,0xaf0b41114c2709c,0x490b43d121730f9,0x483b44b1242d0fc,0x106842d0441d124,0xeb0b4110742d0fc,0x151241109c103a0,0xb23c8b23d8b2335,0x16358b2398fa2f8,0x5a1e85a1d04e301,0x921d85a2985a168,0x4e1687e2485a1e8,0x4e1687a13876168,0x5a088a61385a1f8,0x922589224866158,0x20d185a0883a248,0xea161e20885a1e8,0x522482213820791,0xec751ec7b1ec62a,0x346b1ec5d1f45f1,0xb1c50e9c80a4602,0xb1010b42d0b43d0,0xb4370b0e50dc3b0,0xb43f09c3b0b4270,0xb4103fc270b4270,0xc1070b43c411790,0x190242c364242c3,0x3411074150b4107,0xbc1109c110dc164,0xd8b23a8aa314d90,0x58aa398aa2f8aa3,0x682a1c05a341223,0x087616842118421,0x684211842108761,0x084210876108761,0x486216892238121,0x288a108122222a0,0xd85a08846048322,0x4842048408b8120,0x842108420]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x1f47b1d45518a9e,0x1ac551cc551f455,0x73c230802f18093,0x0ec230f4210e43a,0x08423084530fc21,0x0ec530842308453,0x1491b08c090843b,0x0ec090843b1117d,0x024191144447421,0x0ec08690ff0d423,0x084090811902421,0x3a8aa314ed08421,0x2e8aa2f8a8688b6,0x100623012a358aa,0x208461e8421d88e,0x22846108461e892,0x1d89622846108a6,0x10876108421d842,0x188522589223812,0x118120c88a2288a,0x108760434e1b84e,0x108421081210812,0xcf1ec751ec62a52,0x6b1ec5d1f45e330,0xd108c200cc6025c,0x3d08c3d081cb0e9,0x230812f0d8e50dc,0xe90842308437084,0x19084210ec210e8,0x823c92508c09081,0x29084090843a499,0x3705c23021cc489,0x2b08409021304b4,0xf63a8aa3d551081,0xaa2e8aa3d8aa3e8,0x761006e30136358,0xa6108461d87a118,0xa61d87c738421d8,0x4229842118421c8,0x121087610876108,0x42048a49d8446d8,0x8a228889b812188,0x108086a118120c8,0x409c8120d840978,0x8a6c84210842048,0xf4551945b1e4551,0x809d1ac55174551,0xf42308423080391,0x8c3d0843b14c3b0,0x84211242108c210,0x8c090843b0843b0,0x243111409124470,0x2419114451113d0,0x6c210243708c230,0x8c21024204fc090,0xd8ea3d8c5364210,0xd8e4641963e8be3,0x38881d8c04f8d63,0x28762488a2388a2,0x387a232a22387a2,0x388a22876228762,0x388a2288a2488a2,0x22862288a2488e2,0x184623840e9888a,0x287610354912808,0x223842228422]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x17c571d45518a8a,0x1ac551745431c55,0x084230803e0f0a1,0x0e43a7542708423,0x0fc230f4230f421,0x084210ec210ec27,0x024210842708423,0x63c210242711c23,0x06445114210ec44,0x0840909c0b08c09,0x081490840906c1b,0x2f8ae3a8aa31529,0x358aa3d8aa3d8aa,0x1c846100863014a,0x0a81e1384211842,0x1d8421084e10846,0x1d84e1d87c77842,0x23846048421d842,0x22888da8420484e,0x048322229604862,0x048420484e05846,0x10840a68120d842,0x571e45518a80842,0x551ec551745517c,0x2308045180a71ac,0x230842708423084,0x3b0842109c3b0f4,0x3b08c3b0f0d5084,0x4708c090843b084,0x31114451140909c,0x23024191114f024,0x21024210242702c,0x470842054c0906c,0xbe2b8ea2a8c5364,0xd62a8f62a8ba2a8,0x4211840238c0548,0x421184213842118,0x421d8421d876138,0x4e1f8421d8461e8,0x420484e23846048,0x88aa810c988a228,0x1213816118120c8,0xae0435a10812108,0xec62ac210842102,0xec5d1f45f1ec751,0x24602ac70308c51,0xbc2108c21124201,0x84211244708c210,0x88d7021d70c1dd0,0x8c3d119bd0c9bf0,0x31b90843b021810,0x24090843b021b66,0x1c4708409124471,0x242f08c23021d91,0x715b08149024210,0xa23a89e314ed585,0x5a3889e2e89e2f8,0x660409a3089e3d1,0x120881205812238,0x4a0481208812058,0x12008222388e188,0x221f8021888a228,0x02188121d802188,0x0605802098121d8,0x420480204802088,0x2002da00836048]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x17c7b1d47b18a7e,0x1b0af1b47b1747d,0x4ec491204f1806a,0x11c4911c4911c48,0x0ac491191b11c49,0x119b11244712433,0x0c4490f4470c447,0x51c470c44d10447,0x089c11242277c46,0x08c47089245e907,0x501745dc2306c47,0x8fa328f63a8f631,0x8fa3e162378f62e,0x81604816040a230,0x892048160489a04,0x8922388e0081204,0x8622288a2286214,0x1f2008620587a00,0x87600326241ee1f,0x21211816003c204,0x812108120081200,0x18aec800bf8020d,0x1747d17c7b1d47b,0x1847b1e8b31bc7b,0x114471144711053,0x3b44511c446d449,0x11c451111d11448,0x50c4511449119b1,0x0f0e11143111144,0x0f8fd11431118df,0x0e92111193120fb,0x08c47081e31111f,0x114206e9286410b,0x619850841b11c21,0x8ea1e8f5596218a,0x8d61e8ba1e8ca1f,0x8321e8f42a0bc5b,0x836048320583a04,0x836048320881205,0x826048120881205,0x80208846051ba00,0x8160d81a1084204,0x812008120082201,0x8221f8020d81204,0x8020d8121d8020d,0x840af8020d8121d,0x17c3f1e43f19a8a,0x180b91ac3f17443,0x0d4110443e01056,0x0440b0441f08c11,0x00c3502c110740b,0x09c230442270411,0x05411009e508c23,0x02c0305c050441d,0x0443d00c1b08c03,0x00c1b0d43b00c1b,0x0896100c1b02c3b,0x3e8f63a8f6314ed,0x31176358f62e8fa,0x04816048fa3e0b0,0x048160482e04816,0xbd81600812041d6,0xf3280c8812001e8,0x9682c8680a05800,0x043520480204260,0x008360587a00836,0x048760035a0b87e,0x2042c600836]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 3 (readPacked [0x17c7b1d47b18a8a,0x180bd1ac7b1cc7d,0x0240b0247b1e85b,0x0240b024110240b,0x08c0b0040902411,0x084206ec0900411,0x0041100c0b001e9,0x024090241b06c09,0x0041b02c3d0041b,0x0e933001ad0443f,0x081650041b02135,0x2f8f63a8f631501,0x3217e358f62e8fa,0x1082210004000b8,0x108461082211846,0x118461084210822,0xf58421084210822,0x953520880608810,0x0d2b0ae2b610810,0x878120d84471812,0x1d8120d8208887c,0x8e8421d8120d842,0x7b1747f17c7b1d1,0x7b188661a0c11c4,0x190641d061c3064,0xd278c187841c77c,0x187a1cc799c6791,0x1901c1d019d87ac,0x1db01c1901c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer2.safe c0) (appendSafe (chunkSafe Layer2.safe c6) (chunkSafe Layer2.safe c12))) (appendSafe (chunkSafe Layer2.safe c18) (appendSafe (chunkSafe Layer2.safe c24) (chunkSafe Layer2.safe c30))))
end Layer1
end Step130264Sens.B10
namespace Step130264Sens.B10
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x00c0d02c0d019a9,0x010030240d0040f,0x080060780405801,0x0a8100a0080980e,0x0c8120c00a0b818,0x03036100220d01a,0x0903c0703a05038,0xb03e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 10 2) := Layer0.safe 0 _ (by decide +kernel)
end Step130264Sens.B10
namespace Step130264Sens.B9
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0xcb,0xd3,0x14b,0x18b,0x193,0x1a3]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 12 1 9 #[0x1fb]
def book1 : Codebook := ⟨[], #[0xb,0x13,0x17,0x1b,0x23,0x25,0x27,0x2b,0x33,0x43,0x45,0x47,0x4b,0x53,0x83,0x87,0x8b,0x93,0x97,0xa3,0xa7,0xab,0xc5,0xc7,0xc9,0xcb,0xd3,0xe3,0x103,0x10b,0x113,0x117,0x123,0x127,0x12b,0x143,0x147,0x14b,0x153,0x183,0x187,0x189,0x18b,0x193,0x1a3,0x1c3,0x1c5,0x1c9,0x1d1,0x203,0x213,0x223,0x243,0x249,0x303,0x323,0x343,0x391,0x124830,0x1248a0,0x430824,0x8a20c0,0xa2c34c,0xa3aeb0,0x114c32c,0x114d2c8,0x124d1c4,0x1679c30,0x1924830,0x19248a0,0x1a6d924,0x1a79c30,0x1c30824,0x1c308a0,0x21c514c,0x23cf75c,0x24b3ce0,0x2e38a2c,0x2ea20c0,0x2eaa2c8,0x2eb3ce0,0x2f3c75c,0x34c20a0,0x35c514c,0x36c924c,0x375d678,0x3cb2e38,0x3cb2ea8,0x3de5924,0x3e79c30,0x3f7dd34]⟩
def words1 : Array Nat := #[0xffffffff,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff000000ff000000,0xffff000000000000,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000]
def page1 := pageBank words1 11 25 14 #[(readPacked [0xa15e85fa0fe82fa,0xfa27689fa1ee87f,0xffb37c8dfa2fa8b,0x57ed3fb47ec]),(readPacked [0xb77edbfb67ed7fb,0xf39fee5fb8fedff,0x21])]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x17,0x1b,0x23,0x25,0x27,0x29,0x2b,0x2f,0x33,0x43,0x45,0x47,0x49,0x4b,0x4f,0x51,0x53,0x57,0x63,0x65,0x67,0x69,0x83,0x85,0x87,0x89,0x8b,0x8d,0x8f,0x91,0x93,0x95,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xc3,0xc5,0xc7,0xc9,0xcb,0xd1,0xd3,0xe3,0x103,0x107,0x109,0x10b,0x10f,0x111,0x113,0x115,0x117,0x123,0x127,0x143,0x147,0x183,0x185,0x187,0x189,0x18b,0x191,0x193,0x1a1,0x1a3,0x203,0x207,0x20b,0x213,0x215,0x223,0x243,0x249,0x251,0x283,0x289,0x291,0x2a1,0x303,0x311,0x321,0x403,0x124830,0x1248a0,0x1248a4,0x34d0c0,0x34d1c4,0x430824,0x4308a0,0x75d678,0x8a20c0,0x8a61c4,0xa2c34c,0xa3aeb0,0xa3afb4,0xaaaeb0,0x10c20a0,0x114c32c,0x114d2c8,0x114d2cc,0x11c61a4,0x124d1c4,0x155f7cc,0x1679c30,0x18e3cb0,0x1924830,0x19248a0,0x19248a4,0x192ca38,0x192caa8,0x1a6d924,0x1a6d9a4,0x1a79c30,0x1a79c34,0x1a7dd34,0x1c30824,0x1c308a0,0x1c308a4,0x1c38a2c,0x20a0824,0x21c514c,0x22c924c,0x23cf75c,0x24b2e38,0x24b3ce0,0x2e30824,0x2e38a2c,0x2ea20c0,0x2ea8a2c,0x2eaa2c0,0x2eaa2c8,0x2eb34c0,0x2eb3ce0,0x2f2c34c,0x2f38a2c,0x2f3c75c,0x2fa61c4,0x34c20a0,0x35c514c,0x35c61a4,0x36c924c,0x36ca0a0,0x36ca2a8,0x375d678,0x37cd24c,0x3cb2e38,0x3cb2ea8,0x3db6f38,0x3db6fac,0x3de5924,0x3e79c30,0x3f79c30,0x3f7dd34]⟩
def words2 : Array Nat := #[0xffff,0xff00ff,0xf0f0f0f,0x55555555,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffff0000,0xffffffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0xaaaa0000aaaa,0xff000000ff00,0xffff00000000,0xffff0000ffff,0xffffffffffff,0xff000000ff0000,0xff00ff00000000,0xff00ff00ff00ff,0xffffff00ffffff,0xf0f00000f0f0000,0xf0f0f0f00000000,0xf0f0f0f0f0f0f0f,0xf0f0f0fffffffff,0x3333000033330000,0x3333333333333333,0x33333333ffffffff,0x5555555555555555,0x55555555ffffffff,0x5555ffff5555ffff,0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xcccccccc00000000,0xccccffffccccffff,0xf0f0f0f000000000,0xf0f0f0f0ffffffff,0xf0f0fffff0f0ffff,0xff000000ff000000,0xff00ff00ffffffff,0xff00ffffff00ffff,0xffff000000000000,0xffff0000ffffffff,0xffff00ffffff00ff,0xffff5555ffff5555,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff0000000000,0xffffff00ff00ff00,0xffffff00ffffff00,0xffffffff0000ffff,0xffffffff0f0f0f0f,0xffffffff33333333,0xffffffff55555555,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000]
def page2 := pageBank words2 10 165 23 #[(readPacked [0x1fe8002fd0003fa,0x9120afa0013e400,0x017f4482fc89057,0x7e89067d000bf20,0x000ffa241df4003,0x25f20047e89087d,0x40]),(readPacked [0x4fe5409fca013f9,0xd3a13f96c27f2c0,0x825f5084bea0097,0xbea5097d4812fa8,0x5012fa9c27f5384,0x25f5584beaa097d,0xb8]),(readPacked [0x4beaf097d5c13fa,0xd0013f9c827f590,0x825f5c84beb8097,0x7eb709796e13f2e,0x0019fa002ff4005,0x3af4006fe900dbd,0x40]),(readPacked [0x7fe900fbd001dfa,0xcb021f95043f200,0x443f2d887e5810e,0x7ea110bd40217a7,0x46217a8842f5108,0x42f52085ea410fd,0x98]),(readPacked [0x85ea910bd4e217a,0xd7021fa0043f350,0x842f57885eae10b,0x5eb810bd66217ac,0x6e21f2e842f5c88,0x4b74008feb710b9,0x50]),(readPacked [0x9fe9413dd0025fa,0xd4229ba80537400,0xc537520a6ea214d,0x6eac14dd5429ba9,0x6429babc537570a,0x5375c8a6eb814dd,0xe8]),(readPacked [0xb768015fd6e29b2,0xd302fda005bf4c0,0x463b500c768017f,0x76a418ed4431da8,0x5c31daa863b538c,0x63b590c76af18ed,0xd0]),(readPacked [0xc76b918ed7031da,0x50033fadc63a5d0,0x06fd400d7e9b1af,0xfaa21bf54237ea8,0x5437ea9c6fd520d,0x6fd578dfaae1bf5,0xc8]),(readPacked [0xdfab81bf56a37ea,0xd6e37e2e86fd5c8,0x477e500efc801cf,0xfca41df9443bf28,0x5a3bf2a877e538e,0x77e578efcae1df9,0xc8]),(readPacked [0xefcb81df96c3bf2,0xd003dfae877e5c8,0x097f4011fe801ff,0xfe8028fd004dfa0,0x0059fa00aff4014,0xcff40183ec02dfd]),(readPacked [0xb7e8035fd0069fa,0x6df200c77601])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x15,0x17,0x1b,0x1f,0x23,0x27,0x29,0x2b,0x2f,0x33,0x43,0x45,0x47,0x49,0x4b,0x4f,0x51,0x53,0x63,0x83,0x85,0x87,0x89,0x8b,0x8f,0x91,0x93,0x97,0xa1,0xa3,0xc3,0xc7,0xc9,0xcb,0xd1,0xd3,0x103,0x107,0x109,0x10b,0x111,0x113,0x121,0x123,0x143,0x183,0x191,0x203,0x124830,0x1248a0,0x1248a4,0x34d0c0,0x430824,0x430834,0x4308a4,0x75d678,0x8a20e0,0x8a61c4,0xa2c34c,0xa2e34c,0xa3aeb0,0xa3afb4,0xa3c75c,0xaaaeb0,0x114c32c,0x114d2c8,0x114d2cc,0x114e32c,0x124d1c4,0x124d1cc,0x1679c30,0x1924830,0x19248a0,0x19248a4,0x192ca38,0x192caa0,0x1a6d924,0x1a6d9a4,0x1a79c30,0x1a7dd34,0x1c308a4,0x2124830,0x21248a0,0x21e594c,0x234d0c0,0x23cd14c,0x23cf75c,0x2430824,0x24b3ce0,0x2e30824,0x2e38a2c,0x2ea20c0,0x2ea20c4,0x2ea20e0,0x2eaa2c8,0x2eb34c0,0x2eb3ce0,0x2f2c34c,0x2f38a2c,0x2f38a3c,0x2f3c75c,0x2f3e75c,0x2fa61c4,0x35c514c,0x36ca0a0,0x37cd14c,0x3cb2e38,0x3cb2ea8,0x3ce20a0,0x3db2e38,0x3db6f38,0x3db6fac,0x3de5924,0x3de594c,0x3f79c30,0x3f7dd34,0x3fed924]⟩
def words3 : Array Nat := #[0xffff,0xf0f0f0f,0x55555555,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffff0000,0xffffffff,0xff000000ff,0xff00ff00ff,0xffffffffff,0xf0f00000f0f,0x333300003333,0xaaaaaaaaaaaa,0xff000000ff00,0xffff00000000,0xffff0000ffff,0xffffffffffff,0xff000000ff0000,0xff00ff00ff00ff,0xffffff00ffffff,0xf0f0f000f0f0f00,0xf0f0f0f00000000,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xf0f0f0fffffffff,0x3333000033330000,0x3333333333333333,0x33333333ffffffff,0x5555555555555555,0xaaaa0000aaaa0000,0xcc00ff00cc00ff00,0xcccccccc00000000,0xccccffffccccffff,0xf0f0f0f000000000,0xf0f0f0f050505050,0xf0f0f0f0f0fff0ff,0xf0f0f0f0fafafafa,0xf0f0f0f0ffffffff,0xf0f0f0fff0f0f0ff,0xff000000ff000000,0xff00ffffff00ffff,0xff0fff00ff0fff00,0xffff000000000000,0xffff0000ffffffff,0xffff00ffffff00ff,0xffff555555555555,0xffffccccffffcccc,0xffffff0000000000,0xffffff00ff00ff00,0xffffff00ffffff00,0xffffffff0000ffff,0xffffffff0f0f0f0f,0xffffffff33333333,0xffffffff55555555,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xffffffffffff0000]
def page3 := pageBank words3 9 122 31 #[(readPacked [0x01901ec801002f9,0x0440bf200000fe4,0x080478802207f10,0x2011e4884027c51,0x80469001009f100,0x013e2008827c660,0x04e9000009f2007,0x15d488402be4026,0xc020]),(readPacked [0x03005f500220bf9,0x0441bf2884033e4,0x1907fc80320dd90,0x2423f200003fe40,0xd087c801810f900,0xc21f2006847e400,0x087c801e11f9003,0x21f3088843e4010,0x8c44]),(readPacked [0xc11083cce2210f9,0x04423e3c88843e6,0x1308fcf02210f1e,0x5423f200a843e40,0x9086c802e10f900,0x023d200d847e791,0x08fc804410f9c07,0x23f2014847e4022,0xa8]),(readPacked [0x03008fc805c11f9,0x0d021f2019847e4,0x3a087c807210f90,0xe023e2019042e80,0x00add007010f100,0x437b200005be800,0x0ef900001bf9006,0x3ff200c87f64000]),(readPacked [0x91711ecd2282339,0xc6446b200b88fe5,0x1911ecc23223d97,0x6447b3a8c88f663,0x911e8e6322359e4,0x846f200d08fe781,0x119d003a23f9006,0x46d401088fe4020,0x8884]),(readPacked [0x02711fc804623f9,0x0d847f201a88fe4,0x2d11bc807223f90,0xc444f401708de40,0x811f88064233a00,0x04bf200e097a403,0x15ec806228ba000,0x5bb40000afe4019]),(readPacked [0x02219ec800031da,0x0c465b401a0cfe4,0x2b19cd006833d90,0x706bd20190ce680,0x11bf5000035f900,0x471d40110e7a402,0x1e79006439aa00c,0x83740190f6c8031]),(readPacked [0x00022fc804443ea,0x000af740001a7e4,0x0028ed00004bda0,0xdc93a401b187a80,0x37f900005ff200])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0x13,0x15,0x17,0x23,0x27,0x29,0x43,0x45,0x47,0x49,0x4b,0x51,0x83,0x85,0x87,0x91,0x93,0xa1,0xa3,0x114c32c,0x192ca38,0x192caa0,0x23cd14c,0x37cd14c]⟩
def words4 : Array Nat := #[0xcccccccc,0xffffffff,0x333300003333,0xf0f0f0f0f0f0f0f,0x33333333ffffffff,0xcc00ff00cc00ff00,0xcccccccc00000000,0xccccffffccccffff,0xffffcccc33330000]
def page4 := pageBank words4 8 11 29 #[(readPacked [0x400c07d260402e9,0x900602dc803012e,0x24018133300e04e,0xb900805f4c03827,0xfa80201fd20000d,0x4])]
def book5 : Codebook := ⟨[], #[0xb,0x13,0x23,0x29,0x49,0x51]⟩
def words5 : Array Nat := #[0xffffffff,0x3333ccccffff]
def page5 := pageBank words5 7 2 19 #[0x2f4c02e9]
end Step130264Sens.B9
namespace Step130264Sens.B9
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 2 (readPacked [0x194050240501028,0x80e0080601814]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer5
end Step130264Sens.B9
namespace Step130264Sens.B9
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x044110441000078,0x02c0500c1104423,0x058140184c4b411,0x0580a0181605816,0x408360281602802,0x0100c0100c19001,0x010040107401004,0x01004010440b004,0x0100c0100401004,0x01004010040d004,0x16148147d401004,0x0a0882205816058,0x02048160580a058,0x3a0080200802028,0x408c80200816058,0x7c110441100c010,0x44110041d004110,0x880201820a04110,0x080201802008020,0x080201802008020,0x580200802008420,0x0802008020a8220,0x200802008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 5 (readPacked [0x004010040105878,0x004230040100401,0x05006058445a401,0x028220582e05816,0x028160181605816,0x0502c045020b80a,0x0502c0504411044,0x2502c050440502c,0x050141102c0b014,0x0b02c0502c05064,0xf10140501405044,0x0a0881605816050,0x260280a05816058,0xac0f0b4050c8a08,0xbc0400c050c4050,0x4070040100c050]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6))
end Layer4
end Step130264Sens.B9
namespace Step130264Sens.B9
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x00c0705c0304a1c,0x00c2105c3f01c2b,0x00c030bc0301c17,0x0741101c1700c0b,0x00c0b00c0300c03,0x00c0301c0301c17,0x02c1300c0300c03,0x00c1d0840304c03,0x00c0300c0300c03,0x0386e0e8851d403,0x0383a0386e01866,0x0386e018661b88e,0x018660180603806,0x018060e8060386e,0x018062982601806,0x01806018060180e,0x0e8220184202806,0x01806018060184a,0x3a8060980a01806,0x5b12c110f4110f2,0x1101c110f41d10c,0x1101c110f4070dc,0x110f4070dc1d01c,0x0701c1d01c1101c,0x110440701c2502c,0x1301c0701c07074,0x11044070dc070ac,0x0701c0701c07074,0x221e39901c0b04c,0x22088220887a088,0xa21a8220e822088,0x22038220380e088,0x2e0380605822038,0x061d80601822038,0x0e0882208806018,0x22088b203822038,0xf41116a62806018,0x0c1d17c11074110,0xf4070dc1101c1d1,0x5c1101c1d01c110,0x1c1d01c1116c071,0x7c1106c0716c070,0x34070341d094111,0x2c0716c0716c070,0x443d01c2b01c370,0x1c0701c07074110,0xb49d01c0d01c170,0x58061280e0d8060,0x285e0180e0180e1,0x38060b806128061,0x182e0181a0e8220,0xe80603806018060,0x18060182e0181a0,0x38560182e018060,0x184a0387a0184a0,0x182e0182e0186e0,0x20182e0182e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x044110f41104230,0x0741d0741104443,0x04407044070441d,0x044070440704407,0x044110ac0701c0d,0x0441101c0701c1d,0x01c0305c070440b,0x0442f00c1100c25,0x01c030941100c11,0x06940cd40700c25,0x0b9061291a1e9da,0x038060b8f60b8da,0x0380e0181a0e806,0x0180e0180601822,0x018060180601822,0x018060180e0180e,0x110723a80601806,0x070f41d10c1d10c,0x070443d01c37044,0x3d01c3704407074,0x0701c0707407044,0x110444301c25044,0x2701c0701c07074,0x610441701c250f4,0x0d01c5b01c3d074,0x1701c1701c5b01c,0x7a7681a5434901c,0x2e3a82e4184a738,0x060381a0182e3d8,0x06068060880e0e8,0x060880603806028,0x0e0680601806018,0x06018060180e018,0xf4110f26c806018,0x0c1d17c11074110,0x1c370440716c1d1,0x4407074070443d0,0x74070445b01c570,0x441b01c0d01c070,0x1c0d074250445f0,0x1c5b01c5b01c0d0,0xf4070ac070dc0b0,0x1c0701c1d044110,0x64070340705c070,0xe8860e87a0e8853,0xb83a288860e87a0,0x18221b83a2f8221,0x18221b83a0883a2,0x883a218221b83a2,0xf8221583a088a20,0x883a218222d83a2,0x8856098220883a0,0x88560e886088560,0x88222885e0e8860,0x2088220]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x25c4339425281b8,0x26c5b3543d2543d,0x01c03094070443d,0x0440301c0304403,0x0440701c0300c03,0x04c0500c0300c03,0x00c0300c1101c03,0x129dce140300c03,0x1e92a1e94a219ca,0x128221e9522d9aa,0x018420884a0180e,0x01806018220180e,0x018060880e0384a,0x038060984a01806,0x018060180601822,0x170042f081e0806,0x030042f0bc030bc,0x2f004030bc2f0bc,0x59074010bc2f184,0x1d00c010bc2f074,0x0d0042f04c2f0bc,0x0701c1101c03044,0x0701c070742f314,0xe2089306942f0bc,0xd62090e0e926089,0x220e0020e98a0e8,0x222880608806118,0x743d0741d179f48,0x741d07411044110,0x441101c1d074430,0x7411044070741d0,0x1c2501c1d16c1d0,0x441d3140300c1d0,0x041d0740300c030,0x74010441d044110,0x39b47340300c3b0,0x892a1492e089420,0x8932080060898a0,0x18020385e0380e0,0x80e0a8060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x074170041d0499a,0x074030041d07403,0x19c59074010741d,0x00c010741104403,0x0340101c1307411,0x01c070440700c11,0x0741d01c0701c5d,0x0887a088221e35d,0x0e8220882208822,0x03822038a21a822,0x038060582203822,0x1d806018220382e,0x088220880601806,0x08822038220380e,0x1d10c4289a01806,0x1d0741d0dc1d10c,0x1d1441d0dc510cc,0x1d10c110cc1d044,0x510441d0441d044,0x1d0441d0dc1114c,0x11044510a41d044,0x430ac110442b10c,0x510bc1d0442b074,0x78dc41104411044,0x22088221e822088,0x3a288a208822088,0x0e1b80e0887a088,0x0e0180601822088,0x0e088060880e088,0x0e0380201806088,0x02008220880e088,0x443d0443c84a008,0x440707443074430,0x44070443d01c370,0x443d01c37074070,0x1c0707407044070,0x1c0707411044070,0xac070dc0b01c070,0x1c0707411044070,0x2c0702c0702c070,0xe82208879364070,0x88222d822088221,0xe83a088220887a0,0x880e0883a0887a0,0xf80e0880e0887a0,0x7822038220883a2,0xe80e08822038221,0x980e0887a088220,0x080e00816088020,0x082608822178020,0x200802008220]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x0040305c1d17a3a,0x004130041300c17,0x0042104c3f0bc01,0x074110040100413,0x004010040102c05,0x04c0102c0300401,0x004010040100401,0x0040b0140300401,0x014010040100401,0x304750040100405,0x0184a008060b85e,0x008020082600826,0x00802008421085c,0x00842008162e8b2,0x018020080200802,0x008020084200816,0x018020080200802,0x00802008020980a,0x10802008021080a,0x1d10c5c87200802,0x5f0741d0443d074,0x03074110441d074,0x3b0d41d0741d070,0x1d01c1d0441d01c,0x1d00c1100c1d044,0x01084070743d074,0x130041100413074,0x011643b0bc11004,0x021046100401004,0x260182e008060b8,0x421780200826008,0x220080200842008,0x0200826008160e8,0x061280200802008,0x021980200802098,0x260180200826008,0x020080200802058,0x020980209802008,0x443d044110f2128,0x44110445b044110,0x1c1d0741d074110,0x745f01c1101c110,0x44070442f044110,0x04130441101c110,0x040b0440104c070,0x44110bc01004070,0x040100411004130,0x28020e842104750,0x9802098261f8061,0x08021085e008020,0x583a08802008021,0x080200802098020,0x980205806008020,0x080200802008020,0x983a09842008020,0x080200802008160,0x200802008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x0bc2f0bc2f0b9f4,0x0842f0040b01c01,0x0042f0040b0bc01,0x0bc2f0b8090bc07,0x0742f0042f07455,0x00c0700c010042f,0x00c050042f08403,0x00c2f00c370bc01,0x08820eb42f0bc03,0x088ce2a82208822,0x00826038020580e,0x008020380205822,0x088220383a0385e,0x01822008020880e,0x098062c8060180e,0x018020180a00822,0x11041e082208806,0x671545904411044,0x0b0441101c1100c,0x010440104c07004,0x0104c010440104c,0x010041104407044,0x031640300c0700c,0x130040304c0300c,0x013641104401044,0x06128060e842098,0x020080e00802008,0x020080e01802008,0x420080200802008,0x020080200802038,0x060582600802008,0x260281e00826108,0x260283200842008,0x0a008260080a008,0x0a0084209992008,0x4411044106e2008,0x4411144350ec110,0x1c0304407044070,0x0c0300c3b00c030,0x040b0441d044110,0x04010440104c070,0x040500401004010,0x244d00c0104c030,0x880e0386e0380e1,0x180e01822088220,0x280e0180e0180e0,0x880e0382e018060,0x580e03806018060,0x880e008160180e1,0x58020080e0383a0,0xd8060381a018020,0x380603806038222,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x07403034110f262,0x01c0104c0104c1d,0x0040102c0101411,0x02c010140300401,0x02c010040100401,0x0140104c110ac01,0x02c010140102c01,0x0440b05c0102c01,0x004010040b00405,0x004050040100401,0x088221e3ad0040b,0x088b6088220887a,0x0e83a0e82208822,0x038220382203822,0x0e8220380e08822,0x0980e0081608822,0x0080e0081608802,0x008020882217802,0x170041289a00802,0x0104c0305c0100c,0x0102c2f0040104c,0x1d0440100401084,0x010040104c0102c,0x130840300401004,0x010040100401004,0x0104c2100c01004,0x010040100401004,0x78f04010041304c,0x22088221e822088,0x3a08822088222d8,0x0e0880e0e80e0e8,0x0e0883a0880e088,0x16088220883a088,0x16088020980e008,0x22178020080e008,0xb20080200802088,0x745f0741d17c5e9,0x74130741317c3f0,0x845f0fc67194670,0x441d0441d04c670,0x443d10c1d0b4250,0x44670441d0445f0,0x441d04c1102c1d0,0x445f044670441d0,0x74130440b074110,0x441119c3b074110,0xe88621461044110,0xe83a0e8860e83a0,0x883a288a2268a20,0x883a0883a0883a0,0x883a088a20883a0,0x88a21483a0883a0,0x18c20e886308220,0x283a028220983a2,0x9822028a2028220,0x82202822028220]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x07443074110f23a,0x0f41d0745f0741d,0x0741d17c110441d,0x01c3b0d4110441d,0x0743d0741107411,0x0441d0441d04407,0x04c110744307403,0x004110041304401,0x1643b0742f27c01,0x083fd0040100401,0x088b608822088b6,0x038220385211822,0x088560882208822,0x0883a0880e1b80e,0x088062880601806,0x008160080e08932,0x008021d8520080e,0x218060080a00802,0x030940096208822,0x0b004010bc01084,0x3f0040b0bc61004,0x01164550042104c,0x0102c0108401004,0x01004030040104c,0x050040b00421004,0x0100401004130c8,0x21004130040100c,0x010040108421004,0xbe0e47500401084,0x3a0e83a2f83a0e8,0x3a0e8860e80e1b8,0x6a1883a0887a038,0x3a0e8220880e0e8,0x3a088221700e038,0x260e83a0e83a088,0x5c0480200822008,0x5e2d822008260e8,0x02008022a86a038,0x1c0715c066e2008,0x1c3701c03044110,0x440701c110f4030,0x1c0301c07044110,0x040501c0701c030,0x1c0707401004030,0x1c0102c070040b0,0x33ad00401004010,0x18220880e038ae0,0x180e1b80e0180e0,0x38220380e0887a0,0x880e0180e0383a0,0x080a0380e0380e0,0x380e0e802008060,0x580e00816008020,0x200802038020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x0440701c5701a12,0x0445b00c0700c11,0x01c0301c1d01c07,0x0f40301c2501c07,0x074110440701c11,0x0040501c0701c07,0x01c070740100403,0x00401004070040b,0x01c0104c070040b,0x08822088b6083d5,0x038460f822089e2,0x088220882203822,0x088221e80e08856,0x0880e2880e0880e,0x008160080e00816,0x008021a8460e80e,0x2180e0081600802,0x0715c0691208822,0x0301c030441101c,0x070740701c1116c,0x2501c070440700c,0x0701c110f40301c,0x1d0f40701c110f4,0x0501c070f40701c,0x070740100403004,0x01004070040b01c,0x070f4070040b004,0x020182e0846101c,0x020880e008020e8,0x220980200802008,0x020080200802008,0x0200806038ae098,0x020080200802008,0x2600816088260b8,0x160084200826008,0x160081600816008,0x421280209826008,0x1c51124510443d0,0x1c110f4070f4110,0x1c1101c5101c110,0x1c0701c5101c110,0x1c5108c1101c110,0x443d17c0701c070,0x1c0b0441301c0b0,0x1c0b01c0b144210,0x043901c0b01c0b0,0x08020e8020182e0,0x0802008020880e0,0x080200802018020,0x881600816008020,0x080200802008020,0x58220584a008020,0xf80205802098020,0x580205802058421,0x80205802058020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x37c1328c2b3a1c2,0x1ac133241320421,0x0740100c0d00413,0x004010440700401,0x0040100c0100401,0x02c010040100401,0x004010040100411,0x15461004010040b,0x128061082215822,0x12806108220180e,0x09806018220180e,0x018220380e15806,0x2180e1580601806,0x028061b80612822,0x1b8060280602806,0x0180e1287a76806,0x018060180601822,0x3d0dc4310936806,0x130140d01433014,0x1302c4301405014,0x2726c0501405014,0x050140504c050f4,0x567438501405014,0x863488a44886388,0x2208886358be5c8,0x0e15822038220e8,0x0e0e80e0880e088,0x0e0e8220880e088,0x0e0b82203816038,0x0e0380e0e822088,0x4c910f4e86e2038,0x4cad04c810848b0,0x04030340104cb10,0x041101c010041d0,0x0c1700401004010,0x040100401004010,0x04010040100c010,0x147500401004010,0xb8061980e1b8ce3,0x18a62b80e3380e1,0x186601806038060,0x180633806038ae0,0x18061080a018060,0xb80a018060180e0,0x1842018062b8061,0x186e208520386e0,0x1806018061b8060,0x2018060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x17c1d0f41d0f23a,0x19c370741d0745f,0x07411074670745f,0x074110745f04437,0x0ac1319c1107411,0x10c210441d04411,0x0441117c1d0441d,0x0443d0744304425,0x0d423074110f41d,0x5035d0441104411,0x4a87a4b8867184a,0x0187a4c8b66087a,0x018220180e0180e,0x01806018220180e,0x01806018220380e,0x0880e0380609806,0x018060180601806,0x3301c3700c528c2,0x5301c1d01c3700c,0x0301c0301c3700c,0x0315c1d00c5700c,0x5315c0315c0300c,0x0300c0301c0300c,0x2100c5700c5700c,0x370741101c3700c,0x030dc0300c0300c,0x221e46100c0300c,0x3a2183a2f8221e8,0x221e80e1b822038,0x0e2d83a03822038,0xb60383a3080e088,0x220380e2b8b6038,0x0e2d80e0383a088,0x221e80e1280e2d8,0x0e0e8220880e1b8,0x0e0380e0387a038,0x741d17c5f072268,0xbc2f0bc1d0741d0,0x441d0441d0441d0,0x7c2f0441d0441d0,0x4c1116c5f0445b1,0x841d1841d084110,0x441104c1104c1d0,0x74110f41d0441d0,0x4413044110bc1d0,0xe806293c1044130,0xe83a0e83a0386e0,0xe80e0183a2b83a0,0x38060e8ae288760,0xb83a038060e8220,0x080e008420183a2,0xe80220802008020,0x88220383a0883a0,0x802008ba0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x0443d04411169f4,0x0441116c1104411,0x0741116c510d411,0x044070441101c11,0x16c110440704407,0x004110041301c11,0x04401004010ec01,0x0445901c1101c11,0x038051840100411,0x05802108060280a,0x008060680602802,0x008020180600816,0x008020080a0080a,0x028720080203806,0x028020080a0080a,0x0080e0080200802,0x028020280202802,0x008020080200802,0x5300c0100c00782,0x3b00c070dc0100c,0x0d00c0300c5701c,0x0300c0100c01008,0x57004010040100c,0x0300c010140300c,0x0100c0300c01014,0x0100c0300c5d00c,0x2208822083ad004,0x0e018a62886a088,0xae038220880e1b8,0x0e018060180e018,0x020080601822088,0x222b8021d802008,0x220880600826018,0x020383a03822038,0x44110441066a008,0x0401044070bc230,0x441100429004010,0x040704407044070,0x1c5701c03084010,0x0c0300c03044110,0x0c1300403014110,0x882208820dc4010,0x08020880e178460,0x882200852008020,0xd80e088220880e0,0xb80e01842008021,0x18220883a0880e2,0x180a08806018060,0x200806098020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x0740700c0700a8a,0x01c0301c0314c07,0x01c5700c5700c03,0x00c0315c1d00c57,0x01c5716c0315c03,0x07457084d100c05,0x00c570143900c05,0x00c570143900c05,0x00c370741101c03,0x00c030dc0300c03,0x00c050dcd300c05,0x1980e1b80615489,0x1980e0180e12806,0x018220180e1b806,0x1b80e0980605806,0x1b8061b80602806,0x0380e1b80609806,0x028060180601822,0x1b8060980605806,0x01806018220380e,0xf48061b80602806,0x1116c110443d171,0x1116c1104411044,0x070741d14435044,0x1101c110441d044,0x070040b0441101c,0x3b004010441d17c,0x070441100401004,0x11044070441d044,0xbe0082527401004,0x7e00826018020e8,0x42018b200826098,0x020080200842008,0x02098060b84a018,0x160e82200802008,0x020080200826008,0x060080209802008,0x020081600826108,0x020082609802008,0x443d17212802008,0x741d0741d17c1d0,0x700f0441d16c110,0x74110741d0741d0,0x7407074110ec070,0x442f17c11004130,0x74010841d004010,0x74110741d004010,0xec1100c11074070,0xe8bc08371004010,0xa8c6578c23b8c23,0x183a0e9863c8c25,0x785e0e8220e83a2,0xe8221785e178221,0x78220e8220e8220,0x883a088560e8221,0x8220885e0e83a0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x0740715c1d071e0,0x0740715c1d07443,0x0441d0741c04c11,0x01c1d0441d01c1d,0x0441d17c010041d,0x004210741100413,0x0441d074010041d,0x00435044070441d,0x178fa0e02478401,0x2c96a179ae1798a,0x0e806178de178ee,0x0885e0e8220e83a,0x3101c0670a1a802,0x110f40301c57144,0x110440301c5701c,0x0700c0701c03074,0x350040101c0701c,0x0102c0701c5b004,0x0301c070040101c,0x010040701c0301c,0x06288620380cfa4,0xb60180e1b80e038,0x0e088b60380e088,0x0e0180e0e8b6038,0x6a008020380e038,0x0e0081600802008,0x060380e0380e2d8,0x0e0380e2a806038,0x1c066ba00802038,0x1c0301c030bc1f0,0x040100423004010,0x1c0301c0301c070,0x0c0709401004070,0x1c1101c070443d0,0x2c0701c0701c1d0,0xa40101c0b004070,0x88221582208820f,0x8822038220880e0,0x080e08966008020,0x880e08822008020,0x0802118220880e0,0x88222d80e088560,0x380e0883a0880e0,0xf802038160380e0,0x2088222]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x00c2f07c07019a4,0x08c010040700c07,0x00c0701c0100401,0x0040701c3500c07,0x0443d00c0709401,0x01c1d01c1101c07,0x01c0b0040702c07,0x0e83a088011d401,0x008020180200802,0x008020880e00802,0x0584a0080200802,0x058261f80205822,0x058021080209802,0x058020580205802,0x02806038ae09802,0x008020080200802,0x4e8020581600802,0x1101c1d07411042,0x1d01c1101c1101c,0x0716c1101c5716c,0x5b01c1d18407044,0x0702c1116c5f01c,0x1d0841117c1104c,0x5b16c0702c0702c,0x1101c370440701c,0x070f40701c1d044,0x7101c0b01c0b01c,0x426b8263f8b6743,0x2e5882664826698,0x020083a0e822008,0x020080200806008,0x020080200822038,0x020280603802008,0x160080200802008,0xf45b3a1c2802008,0xe4133442132c131,0x741100417324172,0x0403004010041d0,0x041101c01004010,0x040b00401004010,0x04010040500c070,0x040b00401004010,0x0822158221e4890,0x98220180e128061,0x18220180e1b8061,0x28220980e1e8060,0xb8061b806028060,0x380e128060b8061,0x580601806018220,0xb80609806028060,0x1806018220180e1,0x8061b806028060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x10c3311c030ca6c,0x0dc3d38c030cc1d,0x0dc030cc0700c07,0x0cc0300c1d00c07,0x00c070dc3d12c03,0x02c0300c0300c1d,0x00c030741101c43,0x0dc2100c0300c03,0x00c030941d04407,0x014030140300c03,0x088793640300c13,0x0386e0887a1e9da,0x0880e0e8861988e,0x0880e0887a0386e,0x2189e0386e0e80e,0x0e80e0880e0887a,0x03822218260380e,0x0380e0383a08822,0x0384a0887a1080e,0x0380e0383a08822,0x0380e0981603816,0x8f10cb70f4e86e2,0xad17cc910cab114,0x070441d0441110c,0x070440704407044,0x110440704407074,0x1101c1701c07074,0x07074110440705c,0x062944d01c0701c,0x0e1b8061980e2b8,0x0e1b8062980e0e8,0xae2d8060180e018,0x06018060e806038,0x0e0180e2b8b6018,0xae2b80601806018,0x0e1b80610806018,0x06018061b83a088,0x9a0180601806018,0x1c570443d0443c8,0x1c3704407074430,0x7407044070443d0,0x1c1101c1116c5f0,0x445b17c0701c1d0,0x1c0707411044070,0x1c2501c0716c5b0,0x441101c370443d0,0x1c0701c0701c1d0,0x99de1e9d0dc4070,0xb9a21b92a199ba1,0x1802018221b9022,0x082200842008020,0x080600802008020,0x380200802008020,0x080200802098220,0x200802008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x374333bc3d3a1ae,0x204572d43725433,0x004030040304437,0x004010041100401,0x004010040300401,0x04c1101c0100401,0x004010040100401,0x29806334b100401,0x008a60080201802,0x1988e0086633886,0x0080233802008a6,0x058021980229802,0x0080600802298a4,0x108021080229802,0x11802008a600866,0x068020080219876,0x008021980210800,0x07019b880200802,0x010040101c07044,0x0700c070040700c,0x0700c0700c01004,0x070940701c0701c,0x1101c070443d00c,0x3d00407084510bc,0x0701c0701c0701c,0xba199de1e9d0dc4,0x022b9a61b956199,0x0201802018221b9,0x020080208802008,0x020080201802008,0x260880e00802008,0x020980200802008,0x0c1084a00802008,0x44010040100c010,0x0c0100401004010,0x040100401004010,0x040100413044070,0x042100413004010,0x444300421004210,0x042100433004210,0x043300421004330,0xe9d0dc401084530,0xb8d2199ba199de1,0x18221b9022b9a21,0x080200802018020,0x080200802008221,0x080200802008060,0x080209822038020,0x080200802008020,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x374213bc2b3a1c2,0x204251a45734421,0x004030040304425,0x004010040300401,0x004010441300401,0x044070040100401,0x00401004010040b,0x2149d0041300401,0x25806198a2218a2,0x1e80e0180e1b87a,0x0186e288060386e,0x0180e1b80619806,0x0186e01806018a2,0x2085e038ae01842,0x018060180601806,0x128a21780e1b8b6,0x018061286e01806,0x3c93a0180601806,0x430443d0f44b044,0x430440714443144,0x07044070f4110f4,0x070443d01c37144,0x070f40714407044,0x1101c1116c07094,0x0701c0701c5108c,0x1101c250443d17c,0x0701c2b0f4510bc,0x248740701c0701c,0x3a0e9ae0e9ae0e0,0x3e0e9ae0e9121d9,0x220380c0a8220e9,0x0e0880e08822088,0x7c1d07276846038,0xcc47074330745f1,0x9c1d17c110745f0,0x44670cc110cc1d1,0x4433074110745f0,0x9c1107453184eb0,0x7411074110ac131,0x7c1d0441d10c2d0,0xf41d17c11044111,0x74330442b074110,0x4411044110d4230,0xe8665e886743710,0x58ae6b86e4786e6,0x0822008060086e4,0x080200822008020,0x080200822038020,0x982203802008020,0x082600802008020,0x802008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x374212f42d3a1c2,0x37c252245732c25,0x004110040300425,0x004010041101c01,0x004010041100401,0x044070040100413,0x00401004010040b,0x743710041300401,0x5b87a778865e87a,0x0187a488b63f87a,0x018220180e0180e,0x01806018220180e,0x01806018220380e,0x0880e0380609806,0x018060182e01806,0x2d2f42b3a1c2806,0x2b1c45b1f42b3bc,0x0700c0700c2b28c,0x1101c0700c1100c,0x1100c0700c0300c,0x0b00c0300c1700c,0x0300c1101c0700c,0x7100c1700c0300c,0xc2758be708be5d3,0x0c028be618bc058,0x3a0e83a03822030,0x3a0382203822038,0x220880e1e822038,0x220384a0380e0e8,0x0e0383a08822038,0x3c1d2f10480e038,0x64340341d35c1c0,0x441c0241d2fc1d3,0x440707411044110,0xc41f01c07044110,0xe8960e86e0e8392,0xf8220e8ce0e8be1,0x88ce1e8221b83a2,0x886e0e8be0883a0,0x38220e8b6300220,0xe85a088b60e8223,0xf83a0883a2185a0,0x883a0887a088222,0xe86e088560e0260,0x8822088221883e0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x00c0700c0700a12,0x00c1100c0700c11,0x00c1101c0700c03,0x01c0305c0300c03,0x15c0300c0304407,0x0940315c030dc03,0x10c070ac070f403,0x094030dc0309411,0x00c570dc030dc03,0x4b8866e87a50371,0x4c8b66487a4a87a,0x0180e0180e0187a,0x018220180e01822,0x0880e038060184a,0x018260180601806,0x01806018220380e,0x3d281ae80601806,0x3d2543d25c43374,0x0700c3d2645b2fc,0x0700c1100c0700c,0x0700c0300c1100c,0x0300c0300c1101c,0x030440701c0304c,0x7100c0300c0300c,0x7a4b8866b87a503,0x7a4c8b66387a4a8,0x220180e0180e018,0x4a018220180e018,0x060880e03806018,0x0e0182601806018,0x060180601822038,0x5c07368f0806018,0x6c072cc07224152,0x0c073c407264073,0x0c030240100c1d0,0x599cbe403008150,0xb90a128e61294e1,0x3802129da1294e1,0x380600802038020,0x380600802008020,0x080200802008020,0x080200802038020,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 2 (readPacked [0x1c42529c2b2f1ae,0x28c253b4571f425,0x004070040700425,0x004010040700c01,0x004010040300401,0x0040700c0100401,0x04c010040100401,0x538566633500401,0x5086e3e84a3884a,0x0080e0084a7684a,0x0080e018020080e,0x0080e0180200802,0x008020080200802,0x00802008260080e,0x200802]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c6)) (appendSafe (chunkSafe Layer4.safe c12) (appendSafe (chunkSafe Layer4.safe c18) (chunkSafe Layer4.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c30) (chunkSafe Layer4.safe c36)) (appendSafe (chunkSafe Layer4.safe c42) (appendSafe (chunkSafe Layer4.safe c48) (chunkSafe Layer4.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c60) (chunkSafe Layer4.safe c66)) (appendSafe (chunkSafe Layer4.safe c72) (appendSafe (chunkSafe Layer4.safe c78) (chunkSafe Layer4.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c90) (appendSafe (chunkSafe Layer4.safe c96) (chunkSafe Layer4.safe c102))) (appendSafe (chunkSafe Layer4.safe c108) (appendSafe (chunkSafe Layer4.safe c114) (chunkSafe Layer4.safe c120))))))
end Layer3
end Step130264Sens.B9
namespace Step130264Sens.B9
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x4949d4a4734eac6,0x43c9d48c9c00c7d,0x11c0f11c7c0049d,0x11c1d13c7317c0f,0x11c090fc0f0240f,0x0fc1d0240f0240f,0x0240f0240f11c09,0x0242502c090241d,0x024090740f03c09,0x0fc090ac1302409,0x024090740f03c09,0x0240b04c0902409,0x998f27688e9d5a1,0x878f2918f2718fa,0x2381e238f27293a,0x0481e2383a2781e,0x238121f88c7481e,0x2383a0481e0481e,0x0e812078120487e,0x0788e048da04812,0x048120e81e07812,0x0484a05812048e6,0x0483a0781e0484a,0x048122381604812,0x793b4474eabc812,0x7937c794f48b4cc,0x0f11c793900743c,0x0f11c6713c0f11c,0x090243f11c0f024,0x470243f19c0903c,0x0919c0903c0903c,0x0903c4702425024,0x090240919c2303c,0x090940909447024,0x730246721c3703c,0x09024090240911c,0x8248a4a2fa74d74,0xb4049924697e46a,0x7e2387e2389e769,0x7e2787e2387e278,0x4a278e6238da1f8,0x48798be368da1f8,0x7e1287e1289e158,0xf4173e2c687e1f8,0x2c3f4d4253ec794,0x5c2531425304253,0x241700c21074130,0x0c1700c250dc030,0x241700c0b05c4b0,0x0c1700c0d0740f0,0x241700c0b00c030,0x0c1700c0d074030,0x0c0b00c0300c030,0x0c0d02403024170,0x0c0300c0300c170,0xf9f67633500c030,0xc9ce669ce6b0229,0x283612016639ce5,0xc8e60d818098fa1,0xc81a0d81a1281a3,0xd81a0681a1281a3,0x681a1282e1582e0,0x20681a0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x38c7d4e4473b29e,0x0700d4847949c79,0x11c1d13c1d13c0f,0x03c470243f03c09,0x0243f03c0907409,0x024090740903c47,0x03c4f0242503c09,0x02409024090740f,0x03c170242511c27,0x02473024470747d,0x02417024730240d,0x9e88e9d60502417,0x6f8f2788fa998f2,0x278f27c93a878f2,0x238121f81e2383a,0x238121f88e2f81e,0x0481e238121f81e,0x1f81e238121f83a,0x0483a0481e23812,0x1281e2381212812,0x0483a0781e23812,0x0484a0581204812,0x0788e0484a0584e,0x04812048120e81e,0x374fcec6e204812,0x214fcdf4fce205d,0x1b11c4e044e6055,0x470fc4f0fc470f8,0x470943f0fc4f0fc,0x6d1b43f0944f1cc,0x2513c2b0943309c,0x290fc2b0fc250fc,0x4a6d8fa9d8fa725,0x4a5b9627094a9a9,0x6e0b86e0903a629,0x6e1084a1b8fa1b8,0x6e3c9260586e1b8,0x3a1b92649926438,0x6e0b83a0586e3e8,0xfa0e86e0e86e0e8,0x4a0e8164983a1b8,0x3e1b83a1b83a1b8,0x3a0e86e0e86e0e0,0xd47d3dc4f4eabc8,0x3c7d48c8b38c7d4,0x1c1d11c7d390214,0x1c670fc1d0741d1,0x744f03c1d19c1d1,0x740f0744703c3f0,0xb46703c1d13c0f0,0x8c1d03c1d13c0f1,0x3c0f0740f0740e0,0x740f0ac0f0ac130,0xdc5d0744f03c130,0x640f03c0f03c670,0xf9b63ca763c9c93,0xf96e4f99e589aa4,0xe82e0e8241298a4,0xc9261083a3c83a0,0xb83a079264983a3,0x981e0e81e078360,0xe81e0e82e078164,0x781e4981e0e81e0,0xe81e0e82e078160,0x781e4988a0e81e0,0x20781e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x494793b4474ea94,0x43c7948c780a48b,0x11c0f11c7939027,0x0240f11c6713c0f,0x0fc670240f0240f,0x0240f0240f11c09,0x11c090940902467,0x0246708c0f0240f,0x0242511c0902409,0x11c670dc0f02425,0x024090240911c09,0x3e05a120cd3b409,0x729961fa6a1f9b6,0x018261f98a1f96e,0x108121583a0482e,0x0186e0181212806,0x078120b80605806,0x05806018060183a,0x0e842018120b806,0x018060180601806,0x018060181e05826,0x9e8060180601806,0x7d4cc7d3b44e392,0x9f43c7d4882b38c,0x0f11c0f11c7d394,0x0f0241d13c1d13c,0x0f0240f11c090fc,0x0f11c090fc1d024,0x090241d0240f024,0x090241d03c0f024,0x2b0243f02c09024,0x090241d03c0f024,0x0b0240b0240b024,0x4800876724c5024,0xf2108f612016108,0xfe1d0b00e876109,0xf012082108261d8,0x2610826108f6099,0x6e099ca128261d8,0x261d82610826100,0x321f98a09976098,0x86109761098a098,0x2e0983209a2e1d8,0xe0b71820998a09a,0x749d1f0050749f1,0x749c030150749d0,0xdc9f07479074790,0xdc7d0d85b0d8210,0x7027038a30740f0,0x740f0747903c730,0x749d03c990dc0f0,0x740f070390385f0,0x58ab03c0f0dc0f0,0x749f11d0f03c990,0x75130742503c170,0x3c1703c170dc3f0,0x806703d0f03d170,0x74790803b03c4f0,0x742103847048490,0x38450d83d074210,0x3c1303c130383f0,0x804303c2504d0f0,0xc8f2468c103c170,0xc83a3c8f29d83a3,0xc83a3c8f29f83a3,0xe86e3e83a3c83a3,0x783a3c86e3e86e3,0x983a3c81e3983a0,0x783a0783a3c81e3,0x881e398f26f86e0,0xe81e3c83a3c8fa4,0xc86e4081e3c83a3,0xe81e2381e3c81e3,0x78382581c3083a3,0xf81e0786e0e83a0,0x38262581e9181e6,0x583a3c8427281e2,0x083a1081e238262,0xe81e3c86e5283a1,0xd81e278267281e4,0x081e0981e3c8263,0x81e1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x4f41d1e47834460,0x4fc1d1e41d1e479,0x1e41d1e41d1e479,0x21c9322c932b41d,0x38c1d03c1d1e493,0x1e47c0a40f1cc79,0x1e41d1b40f1e41d,0x1e40f1cc931b40f,0x03c1d1e40f1cc1d,0x1e40f1b49303c1d,0x11c1c0ac0f11c0f,0x1141d03c1d1e40f,0x03c0f1e40f13c93,0x1440f11c793940f,0x11c1312c1d1e49e,0x2bc671a41d0840f,0x38c0f13c7814c93,0x04c0f04c0f1e49d,0x3040f2740f04c0f,0x3e9221b8fa3ea76,0x3e02e1b8fa1b8fa,0x1b8f21b8f21b8fa,0x3ea6a1b8fa3e922,0x1b8da1b8da1b8fa,0x0e8e6499164990e,0x0e8da1b9261b916,0x1b8fa0e8f21b8fa,0x1b83a1b8fa0e8e6,0x4983a1b8fa0e8da,0x0e89e1b8fa0e93a,0x0e0ae1b83a1b0aa,0x0e83a1b83a1b8fa,0x1d8fe0e89e3e9ca,0x0e89e108a21b8fa,0x0e89e108a21b876,0x339161b8fa529ca,0x0e8420e8424995e,0x3d0e20e8420e842,0x791e48d074791e5,0x3d074791e48d074,0x7d0dc7d074791e5,0x730747903c730dc,0x7903c730747903c,0x730747903c73074,0x730dc0f0747903c,0x7903c730747903c,0x0f0747903c73074,0x7d03c4703c0f0dc,0x470747903c47074,0x0f0dc1d0747903c,0x4704cf903c0f03c,0x4b074790847b03c,0x79084ed03c4704c,0x790dca507421074,0x1303c1303c9d03c,0x2903c2103c1303c,0x427d8427c8f29e5,0x425b842658769a8,0x060b80209842628,0x421b8020182e008,0x1e0080200826008,0x1600826008160e8,0x060080200802008,0x020980205826258,0x020080200826008,0x020580e01802008,0x020080200802008,0xb421394794f28a8,0xdc2132c3b354213,0x741304c21314212,0xdc0100c17074130,0x040100413004210,0x04130040b0740f0,0x740100401004010,0x0401004130040b0,0x0c0100401004010,0x0401004130040b0,0x040100401004010,0x294a6d8fa9d5790,0xb95e7094a7294a7,0xb8fa1b07a6294a5,0xe8162186e128421,0xe86e1286e0986e3,0x99264186e1b86e3,0xb8fa498161b9264,0xb83a1b83a1b83a1,0xb83a1b8420e8161,0xb83a1b83a4983a1,0xe83a1b8260e8261,0x83a0e86e0e86e3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x3549d36c734eabc,0x2dc9d38c9d394af,0x03c730383f3149d,0x1b47303c0924c93,0x04c091b40b10c09,0x1b4931f49304c0f,0x03c091cc0f1e409,0x03c0903c0924c09,0x0240b0240b24c09,0x0240f024091cc09,0x02c0902c930f40f,0x594090240902409,0x579aa4e9b639a79,0x4e96e4e0a24e996,0x4981e3981c2098a,0x0d82e078124990e,0x49812078123981e,0x078e60989604816,0x498e61089604816,0x498120781207812,0x058120581239812,0x1e81e0481e04812,0x058120581204926,0x5d4ea6c81204812,0x1332c2135413368,0x13314132dc12134,0x010740100c0d004,0x010040103c09004,0x0b00c170040b004,0x130041300413004,0x010040b0040b004,0x01004010040100c,0x010040100c01004,0x0102c0b00401004,0xc60ea6a079d9184,0x1e07a460709e079,0x1e048123681207a,0x060487e04806078,0x1e078120481e238,0x060480604812078,0x060080e04812048,0x16048120e802008,0x020480205812008,0xcd3aa5200802008,0x4ccb084d504cdb1,0x4cc504ce504cb70,0x041d00403034010,0x04010040f024010,0x040103c0b05c010,0x040b00401004010,0x040b0040b04c4b0,0x040b0040b0844b0,0x040100c010040b0,0x040100401004010,0xd5b50040b0040b0,0x584275842778e69,0x1842728425b93a6,0xe8020182e078402,0x080207812008020,0x081e09802008020,0x580200802008020,0x08160584e0484a0,0x08160985a008260,0x081600816008260,0x081600826050da0,0x0802018260484a0,0x080200802008020,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x3541336c474ea80,0x2ec132dc1333c21,0x00c17004120ec13,0x03c090040107401,0x00c010040100401,0x004010040100401,0x004010040f02c13,0x02c010040100401,0x04c0102c1312c01,0x02c0102c0108401,0x4040102c0102c01,0x109aa109b431a75,0x109761096e24996,0x008060b80210066,0x2287a008020e03e,0x018020080200802,0x008020080200802,0x098260080201802,0x008020980200802,0x008160e8f200826,0x008d20081600826,0xec98a0082600816,0x23114e307057074,0x0f0703507513075,0x0e08c0f03c0f1cc,0x0903c0908c1f03c,0x0f0ac0f03c0f03c,0x0f0240f03c47024,0x0102c0f02467024,0x1d0240102c01024,0x01004010043d08c,0x0f03c4f0240102c,0xaa099b623a75404,0x2e0996e099c2109,0x06068020906209a,0x1e048020083a008,0x060080200802008,0x020080200802008,0x020080200806008,0x160080200816058,0x2600816078f2008,0x161089600816008,0xba0081600816008,0x84d504cda1953ab,0x4d1704ce504ccb0,0x04030340104ce50,0x040f024010041d0,0x0c1700401004010,0x0421004010040b0,0x04030040102c010,0x04010040104c010,0x2c0102c0102c0b0,0x2c0102c0f02c791,0x2c0102c0102c131,0x2c0102c0102c211,0x79d95e40102c0b1,0x79be079c60ea6a0,0x68120705e07a2e0,0x48060781e048123,0xe8120481e398060,0x481207812018120,0x481e238060484a0,0x38120481e238120,0x4812238120483a2,0xe802008060080e0,0x081200816048120,0x381200816008020,0x2048122]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x4f0114fc7923280,0x1cc7d4ec7d24479,0x1cc794ec734f479,0x234734ec7d1cc79,0x1cc7d1cc791cc79,0x11c7c0b4474ec73,0x1947311c7c18c79,0x394461bc4a1c05c,0x1a47d3944f14479,0x1dc473947339446,0x4f4733944e1ac73,0x45a6a3c9da23a75,0x22a1e3ca463c0a6,0x3381e2381e3c9c8,0x0488e07812338ba,0x33812078120788e,0x338120781207812,0x078120781204812,0x048120481233846,0x098120581e238f2,0x058ce108120581e,0x058120581205812,0x133bc474eab2812,0x133941332c214d4,0x0d0041739413314,0x09004010740100c,0x0b004010040103c,0x010040103c0b004,0x0100c0100401004,0x0b0040100401004,0x0b03c0b05c01004,0x210040b00413004,0x0b02c4b0040b004,0x510040b0040b004,0x426a8266d89e9d5,0x268782668826708,0x020182e0082c008,0x0207812008020e8,0x020180200802008,0x160080200802008,0x020080207816008,0x4a0080200802008,0x02098020581e058,0x020584225802058,0x020580205802058,0x8c4f4e294802058,0xb0474844737c473,0x840f0ac0f0ac473,0x840f00c09094030,0x0c0f00c09094030,0x24090ac0304c030,0xac0300c0300c0f0,0xfc030940f13c090,0x1c0301c0301c030,0x9446064030fc030,0x0c0300c0f00c090,0x7a74d740300c030,0x59b2259c6289b83,0x789e269b42497a2,0x680e1d80e2387e2,0x780e0380e0980e0,0x380e0380e098162,0x38260388e1301e0,0x80e0380e0380e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x4949d3b4994eb34,0x45c9d37c9d38c9f,0x11c731782f3949d,0x13c7317c0f11c0f,0x3ac0f0240f11c1d,0x0240f11c090fc72,0x0246d1cc1d0240f,0x0747d0240f02473,0x0246d1cc091cc09,0x0241d03c7903c09,0x17c091cc7302409,0x0fc0f11c0909473,0x024090740f03c09,0x634090240902447,0x4fa4a3ca5223a75,0x4ea2e3c9be3c9e2,0x0788e0788e3c062,0x0788e0e89e238be,0x048121f8d207812,0x238121f8ce0481e,0x0483a0481e0481e,0x078120484a05812,0x048d2058120e81e,0x0788e0484a04812,0x0483a0781e0484a,0xc68120481204812,0x9f4949f4349d4ea,0x9f44c9f4b4a81dc,0x1d11c1d118340cc,0x3f0741d074791e4,0x0f074930747924c,0x0f0747903c3f074,0x1324c0f0740f074,0x2103c1d03c0f0ac,0x0f1e41d03c1d13c,0x470744f03c2503c,0x230740f11c1d03c,0xed03c0f03c0f0f4,0x4a8193a9e82e874,0x4a8484a8287e8a8,0x420e8260b856628,0x060486e0482e018,0x120b806058060b8,0x06018060183a078,0x3a078120b806058,0x060180601806018,0x3a018120b806058,0x060180601806068,0x1d3aa7a01806018,0xe4f11f5251e5291,0xe4f92750f1e4df1,0x1c0903c470744f1,0x240f11c090fc0f1,0x1c090fc1d0240f0,0x241d0240f0240f1,0x240b0242502c090,0x24090740f03c470,0x3c4702425024090,0x241d03c0f024250,0xa40902409024090,0xfa064e0fe4e1594,0xf9864fa0a52a024,0xe82e0e826879764,0xb84a1b8fa0e83a0,0x78160e81e1b86e1,0xe81e0e81e0e82e0,0xc81e398f21b81e0,0x786e4081e0e81e3,0xe82e07816078f20,0xe83a0788e0e81e0,0x781e2781e0786e0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x4949d4a4994eabc,0x43c9d4bc9c1f49f,0x11c0f118380dc9d,0x0241d13c1d1e40f,0x0240f11c090fc0f,0x03c091cc1d0240f,0x024730241d1f409,0x03c0f024091b473,0x1cc091cc090241d,0x0fc0f11c0909409,0x024090740f03c09,0x404090240902447,0x129924ea760b155,0x1298612a0a52a4a,0x018260b89615976,0x018420e8060482e,0x018061b86e0484a,0x048060482e01816,0x018160180601806,0x018060e81e0482e,0x098420180601806,0x01806018060681e,0x3aaa20180601806,0xe327d251e4ed11d,0x3b2750f1e4df1e4,0x4703c4711c5f1e0,0x090744f0744f03c,0x0903c470243f03c,0x470243f0740903c,0x090740903c0903c,0x0f024090fc13024,0x09024090241d03c,0x090740f03c09094,0x130241302409024,0x3a4e9385e885024,0x3a3c83a4e93a9d8,0x3a4e83a4e83a3c8,0x6e4f86e3e86e4f8,0x1e3983a0783a4e8,0x3a4e81e4c83a3c8,0x3a9d86e0783a078,0x3a4e93e9781e4c9,0x1e4e83a4f81e4e8,0x1e4e81e4e86e528,0x3e8c81e4c938568,0x3a1081e0983a4e9,0x1e0986e1d83a4f8,0x1e4e93a8c81e098,0x1e2781e4e938408,0x3a4e81e3983a3c8,0x1e1b83a0e81e398,0x420793a078f2078,0x748d10a07826078,0x74792753d074792,0x749d07479074790,0xccad2cca70749d0,0x740f0749d2cc9f2,0x649103c7325d3d0,0x749703c9d074792,0x3c992cc9703c970,0x749d03c990749d0,0x3c972cc0f0740f0,0x3c9904c7703c9d0,0x3c130749d0851f0,0xcc952cca9074210,0x4c7b03c9704d1f2,0x3c9d03c9d03c970,0x38a507479038c50,0x4c1d03c73070850,0x3c0e22c0e23c712,0x140f04c0f1e40f0,0xb90a4c9e24b9213,0xb1864c93e4c9e24,0xb92e4c92e4c9124,0xf92e4c0fa4b9c64,0xb8f64b92e4b92e4,0xb10e4b8de4ca3e4,0xb1224b8de4ba0a4,0xc9c6361924ba0a4,0x692e361244111a4,0xf8da8292e361123,0x92e8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x1e4371f49f24442,0x1f4371f43727c9e,0x354372743727437,0x1f49f2443727c9e,0x2743725c3725c37,0x27c1d2643727c1d,0x27c1d25c372cc37,0x2643727c1d27437,0x25c370743727c1d,0x1ecb30743727c1d,0x27ca54541d27421,0x454370ec1d08437,0x27c3b1fc1d2749f,0x27c372541d27c37,0x27c1d13c1d27c1d,0x1e43727c1c29c37,0x0dd25074790dc1d,0x074210741d1c445,0x3c93a9e8710749f,0x4683a3c93a4683a,0x3c93a9483a3c93a,0x4c86e3e86e4f83a,0x4e81e4c83a4e81e,0x4c83a3c81e3983a,0x4e81e4c83a4e81e,0x4e81e4c86e0783a,0x4c83a4e81e4c83a,0x0786e0783a4e81e,0x3d81e4c8268781e,0x4c8263b83a4e842,0x4f83a4e8428581e,0x0981e0986e1d83a,0x2781e4e81e4e81e,0x4e81e3983a3c81e,0x0e83a4e81e3983a,0x1081e0781e0786e,0x9d4f2bc81e0981e,0x3b4542142c2143c,0x25314214242021c,0x17074130741304c,0x130042100c3700c,0x0b0740f00401004,0x010040b00413004,0x1312c1d03c01004,0x130040104c0102c,0x010040100401004,0x0b004130040b074,0x010040100401004,0x1e4ea7931401004,0x0a1da2a1099210a,0x421298a10a1210a,0x6e018020182e008,0x020082600842018,0x260081601802008,0x1e0080200802008,0x0200826008160e8,0x020080200802008,0x02008020580e018,0xa25880200802008,0x243749436264374,0x74360f4374bc702,0x744f074091b41d0,0x840f074091b41d0,0x241d03c1d0741c3,0x041d0241d03c1d0,0x041303c1d1e4010,0x041d004210740f0,0x3c1d03c1d074010,0xa4010043d03c090,0xda2a1d9904ea754,0xda123aa0a1da021,0xb8e6018021f98a1,0x0842058860184a1,0x08061b13e008260,0x580200806008020,0xe80200802108020,0x0802058020086e0,0x080200802008021,0x981600802098060,0x080200802208020,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x454a53249e38abc,0x424af414a5454a5,0x094370dd0f314a5,0x0dc0b0dc370dc2b,0x0dc1d0dc7d04c4b,0x02c371f41d0dc93,0x0dc1d1e49304c1d,0x02c371f41d0dc1d,0x074371e48026c1d,0x0dc1d13c3707493,0x02c1d04c3627c1d,0x1d41d0746b0f437,0x0712a38a4a07a51,0x0707e07a5e07116,0x048da3387204812,0x048da0481e23806,0x048060e81e07806,0x048120481201812,0x048e60087a00802,0x008020480205812,0x048060480604812,0xa14ea9480200812,0x1225c7540413320,0x173141330c1347c,0x01004031ac03004,0x0b10c0305c091cc,0x0104c0104c0101c,0x0102c0300401084,0x0103c0900401004,0x0b0040b00401004,0x030040102c01004,0x0b004010040101c,0x79454010040102c,0x3e4fa02099924ca,0x8a09a1209a3e09a,0x020e83a078020b9,0x020081e058d2008,0x020980205802008,0x1e0480210802058,0x160080200802008,0x160589600816008,0x020080e01812008,0x020580200802008,0xea9480200802058,0x149f4049d324994,0x149c2049d43c9d4,0x241d0740f03d0f3,0x240f0240f0240f0,0x240b0246d1cc1d0,0x3c1303c7903c130,0x246d0240b0240b0,0x740903c0903c790,0x243f03c09024090,0x2c090241d03c0f0,0xb4090240902c090,0xfa4a4ea524ca753,0xea324ea124ea0a4,0xe8f20781e8798a4,0x481e0481e0483a0,0x78e63c83a0481e0,0x48120e812078120,0x481607826048160,0x4816048160e8420,0x781e0487e078120,0x5812048120483a0,0x812058120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x46c133249d4eada,0x43c1330c1347c9f,0x0740f0041610c13,0x00403004010041d,0x0040f0240100401,0x04c010040100401,0x0040702c430246d,0x0043b04c4b00413,0x0040b0040b00413,0x0040b0040b028b1,0x0040700c210246d,0x004010040100401,0x9e93a464c50040b,0x4c93e4893c7193a,0x4c93a469329e93a,0x3f9329d93e4c93a,0x4c93e4c93a4c938,0x8993a879323b932,0x3b9328b93e3f93a,0x72932879328b932,0x4e8e45993a9d8f0,0x4c8e4501504e8f2,0x288724ea3639a1e,0x2f0388f1152503d,0x09038070384503d,0x03024030dc1f024,0x010042300401024,0x030240302409004,0x2500401024090f4,0x090240f11c03024,0x0b024090740903c,0x510040902c01024,0x3e8a93e6493a9d5,0x3e8993e61952829,0x3a3c83a0ea265d9,0x3a0783a0e83a278,0x1e3983a0783a498,0x1e0e81e0e81e0e8,0x1e0583a2784a498,0x263481e0583a098,0x3a0781e3c81e059,0x3a0788e0e81e238,0x1e0581e0787a118,0xa4994eaa881e098,0x241347c9f494134,0x041745c1745c134,0x2c010041d0740f0,0x04010040f02c010,0x04010040f024010,0x3c0b05c01004010,0x040b004130040b0,0x040b0040b0844b0,0x040700c090040b0,0x040100401004010,0xb40102c0102c010,0xfa4a4ea524ca758,0xea2e4ea324e1224,0xe8f20781e8ba2e4,0x481e0481e0483a0,0x98123983a0481e0,0xe812078123981e3,0x98f2048e60483a3,0x9826258120581e3,0x9842258120581e3,0x9816258120583a3,0x78121f81e048123,0x488e048120e81e0,0x588c57812058120,0x8120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x404213247839276,0x314214251f41421,0x074030042543c25,0x0040f0240100403,0x0040f0240100401,0x084010040100401,0x004010040b03c13,0x004130040100401,0x00413004130040b,0x0040b0040b00421,0x9d4ed0040b0040b,0x828928082664152,0x8782e8782684826,0x008061e8060082e,0x008020080600802,0x008020081e04802,0x038060080200802,0x058022080200802,0x008160080200816,0x00826008160182e,0x008160084200816,0xc91cd3aa2a00816,0x0904d050850104c,0x0105d0f05cc504d,0x010040100c1d00c,0x09004010040100c,0x01004010040f13c,0x0101c0300401004,0x0b0040100401004,0x0f1e40102c0102c,0x0102c0104c0102c,0x0b12c0102c01084,0x0639a755440102c,0x123ca0a10a0210a,0x0212a1e12a1e10a,0x12008020183a018,0x120080200802078,0x020080200802078,0x160782600826008,0x020080200802008,0x16078260b802008,0x960081600826008,0x160081600826108,0xa20081600816008,0xcd2f1c8931e524a,0x3c471c808118491,0x242500c2103c2b0,0x243f00c3b03c030,0x244700c0303c030,0x0c0700c0703c130,0x0c1700c3f00c3f0,0x0c0303c09024250,0x0c0700c0b00c030,0x3c030243f00c130,0x0c0700c0300c030,0x01669d32100c3f0,0xe89661896828a28,0x382e2789a64a425,0x388e1f8260381a0,0x581a0580e038260,0x380e0380e038260,0x380e038260388e0,0x80e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x2d4793b4734eaf8,0x43c7937c7938c9e,0x1ec0f11c793949f,0x16c090fc0f11c46,0x0fc0f0241d13c3b,0x0240f0240f11c09,0x11c4f18c090fc1d,0x0241d0240f0240f,0x03c0903c4f04c09,0x02409024090740f,0x03c090940f11c21,0x02c09024090740f,0x3b4090241302c09,0x4f97e4ea764ea75,0x4fa124f96a52a0e,0x0e89e0e89e9196e,0x0e89e1b8ae0e83a,0x0788e0e81e0e86e,0x0e81e0e81e0e89e,0x0781e398f21b81e,0x0781e1b83a3e83a,0x0e81e0e89e07856,0x0786e0e83a0788e,0x994ea9e81e0781e,0x9d38c9f4cc9d3b4,0x4b3949d4649d4ec,0x1d13c0f11c0f118,0x090fc0f0240f11c,0x1d0240f0240f11c,0x0903c090246d1cc,0x7903c0902409074,0x091cc090241d03c,0x0f11c09094091cc,0x090740f03c090fc,0x290240902409024,0xfa5f8f29d8f26f5,0x3e8c8fa5a902698,0x3a2789e318fa5b9,0x9e3183a0e83a278,0x3a1b83a2786e2b8,0x3a2781e2383a078,0x6e0783a0783a078,0x3a0783a2781e398,0x1e0786e0e83a078,0x3a0785607856098,0x1e0781e0786e0e8,0xcc793b4734eabc8,0x647937c7938c7d4,0x1c4717c793949d4,0x3c4717c0f11c0f1,0xfc0f0240f11c1d1,0x240f0240f11c090,0x3c09024250ac1d0,0x246d02409074090,0x740f03c0903c470,0x242502409024090,0xac090241d03c0f0,0xa4090240902c090,0xe97e3e9be3ca794,0xfa123e96a40a0e3,0xe89e278c63e96e4,0xb83a0e89e0e89e0,0x783a2786e2b83a1,0x781e2383a0783a0,0xb81e0e81e2383a2,0xe81e1582e0e81e1,0x583a0781e0786e0,0xe81e1583a2781e1,0x781e0781e1b83a0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x2fc7d37c794f262,0x4247d2d48134c7d,0x13c1d13c7d2dc9f,0x15c1d0dc1d0741d,0x03c1d03c1d13c37,0x03c1d13c0f11c1d,0x1cc1d03c3703c1d,0x0741d03c1d13c0f,0x05c1d03c0f03c37,0x03c0f0dc1d03c2b,0x5f8fa9d52903c0f,0x5a902699026f902,0x1b9025ba5e848ea,0x2f86e2786e2b86e,0x1b86e2786e2b88e,0x3386e3386e1b86e,0x0e86e2b8ce2386e,0x3c86e0e86e0e86e,0x1b8ae0e86e2783a,0x0e85e1b83a1b83a,0x1b8820e85e1586e,0x734ea9483a0e8ce,0x7937c7534c792fc,0x792dd2f30c792d4,0x0f0240f19c0f03c,0x4717c0f13c0911c,0x6713c0f13c090fc,0x4703c0911c6715c,0x0f024670240f024,0x091cc670140f024,0x0f024090240911c,0x4719c3703c09094,0x754a409024090ac,0x6a4f9a64e97e4ca,0x6e4e1024ea464e9,0x120783a0781e919,0x120781207812078,0x1223812368e60e8,0x1e2781e3c81e278,0x123681223812238,0x3a0781e0481e3c8,0x121f81e04812048,0x56048120e81e078,0xca048120488e048,0x7cd31e4bf1cd3aa,0x7cc31e4df1e4b52,0x3c1d03c0f1e4b72,0x3c0903c0903c090,0x24250ac53074090,0x24250ac5303c4f0,0x3c730bc5503c4f0,0x24470242b03c4f0,0x740f03c0903c090,0x940f0242b024090,0x24090740f03c090,0xca754a40911c2b0,0xe96a4f9a64e97e4,0x196e4ea5e4e9864,0x78e60e81e078e69,0x481e39812078120,0x78e63c83a0481e0,0x48120e81e078120,0x78f20789e048560,0x488e048560e8ae0,0x78121f81e0487e0,0x4812048120e81e0,0x204856048560]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x34c9f2fc9d4ea80,0x4b49f30c9b2d49f,0x0741d075232dc9f,0x24c1d24c1d0741d,0x0747d03c1d03c1d,0x03c1d0bc2f0740f,0x0ac1d13c0f1e41d,0x2040f0ac1d13c0f,0x0740f11c1d03c93,0x03c050141d03c47,0x4040f0bc0f0ac0f,0x4f9a6279fe23a75,0x279be4ea12279be,0x0783a0781e2796e,0x078120781207812,0x07812078121b812,0x15812158360e81e,0x278121581e27812,0x158ae318121581e,0x078120b81e0483a,0x04812048120e81e,0x3ac5a0485604856,0xdf27d33274ed265,0xe5274df27519274,0x730740f03c7337c,0x0f1cc0903c0903c,0x091cc1d0240f024,0x0f1e40f0240f1cc,0x0f1cc7902409074,0x0f1cc4f18c090ac,0x1d1cc5718c090ac,0x091cc4718c090ac,0x0f0243f03c090fc,0x09024090241d03c,0x090ac462e4090ac,0xa6279da23a753b4,0x4697a12279be249,0x6e0781e279be27a,0x120781207812078,0x12078121b812078,0x12048121b80a078,0x820e81e0482e078,0x12048121588e1b8,0x121581e27812158,0x6e2b8121581e278,0xeab281223812158,0x8c5741c4f3b4474,0x8c4f394794244f3,0x240f0740f03c4f4,0x240f0240f0240f0,0x3c0903c090fc1d0,0x242b024090740f0,0x3c0f0241703c2b0,0x3c09024090241d0,0x3c4f0242b03c2b1,0x242b074570242b0,0x242b0242b11c630,0xf8e69d501024730,0x48f25a8ae698f25,0x78f2918ae688f28,0x481e0481e0e81e0,0x483a0481e0481e0,0x483a0781e0481e0,0x78121281e048120,0x3856048120e81e0,0x581e27812158122,0x18121581e278121,0x38121583a238ae3,0x8122]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x2d46534c5f4e990,0x2fcdf3652f30c63,0x0942b0942b0bc63,0x05c2f11c470fc2f,0x05c2f06c2b05c25,0x05c2b05c2509425,0x5943f05c2505c2f,0x4fa4a4ea164ca75,0x4ea1e4ea464e176,0x0788e0788c2709a,0x078120e89e048da,0x078120788e0487e,0x0481e398f20e812,0x3c8120483a0481e,0x0e81e07812078e6,0x04812398e604812,0x0487e0788e0484a,0x048120483a0781e,0x974f28a81204812,0x974cc97504794f4,0x7d32c9947c992d4,0x09074090fc030ec,0x1d00c090fc030ec,0x030ec6c32c0300c,0x030746900c090fc,0x0f1a41300c0300c,0x0300c0300c0300c,0x1d03c091b403084,0x0300c0300c030ac,0xe69e56500c0300c,0xf29e93e998f27b8,0xf27c93a8f8f26f8,0x3a2781e2381e238,0x4a3481e0481e238,0xce3381207812048,0x120788e0487e231,0x12238120e812078,0x123483a0781e048,0x121281204812058,0x1e078121281e238,0x1204812048120e8,0xe53d1e4e2aca048,0xf4b523d331f5411,0x3c5b1f4ca20d1f1,0x744f0743f0743b1,0xfc670ec4f16c1d0,0xec1d03c1d19c1d0,0x744f03c1d0fc0f0,0x3c6919c0f0740f0,0x740f0740f0746d0,0xac1703c0f19c290,0x2c370740f0ac0f0,0xd40f03c0f03c672,0x5a663c9da39a796,0x2a363c9be3c9c64,0x788e238be3c0a04,0x389e238be0788e0,0x2856078120788e3,0x381207812238121,0x78120788e0487e3,0x681223812338120,0x181e0481e238123,0x281204812048ce1,0x58ce4386e078121,0x481204812398121,0x8120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x3cc693c4794f294,0x21c6d2d4694cc69,0x0fc1d13c6d32c96,0x00c0100c3f07403,0x004010043b0043b,0x0043b0ec5b07401,0x004010ec010043b,0x0042101c0300401,0x0740f0040100401,0x004210043b00421,0x004010040100401,0x349c63ca7931401,0x3696a34a66349ea,0x0e89e369964ba0a,0x018020183a0187e,0x008020087600876,0x00876008760e802,0x018020080200802,0x008020087600842,0x0e81e0080200802,0x00802008021080e,0x874ea9480200802,0x693a46938c693d4,0x6d380894146d2d4,0x030fc671740319c,0x010ec010ec3b16c,0x670040100403004,0x010ec010ec01004,0x010040300401004,0x3b004010ec011a4,0x6722c3700401004,0x010840b00401084,0x755e40100401004,0xc6459d23c9ea39a,0xc445a3e3c96a3c9,0x1e3381e0788e3c9,0xb60484a1581e048,0x76078760487e1d8,0x1e2381233876338,0x121d8ce0481e048,0x1e0481e048121d8,0x1234812348ce118,0x1e3c81212812048,0x123386e07812128,0x653a9b204812048,0x58bb25533255412,0x8ccb25d0525cb52,0x040100c0100c0f3,0x043b00c3f004690,0x043b004690043b0,0x04010040103c010,0x04010040100c010,0xec0f024011a4690,0x042100401004010,0x0401004010043b0,0x492a7a8e69d5650,0xf92e7192e5a92a7,0x0806078f26592e8,0x081e00802008060,0x681215802008020,0xd80234842288063,0xd80234842288021,0xd80234840668021,0x080200806008021,0x281e04802008020,0x980200802008021,0x200842108020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x38c95504a14ea80,0x1dc97414972d495,0x0040324ce332c96,0x004930040100403,0x004030040100401,0x004690042104c01,0x0849313c011a401,0x1a401084010ec01,0x004010ec2905401,0x00401004010043b,0x544010840108401,0x4aa664aa8223a75,0x4b9e24ba3e4b9be,0x078020181e279c2,0x008020780200802,0x078d2008d200802,0x008020080200802,0x1d8021081e348da,0x348762d80210802,0x048021d80210802,0x00802008021d81e,0x008420080200802,0x412653abba00842,0x9125cdf25533255,0x0f38ccb25ce3258,0x690040100c0100c,0x01004011a40f004,0x0100403004011a4,0x011a469004011a4,0x0f1a44e2fc01084,0x011a43b16c01084,0x011a43b16c01084,0x01004010ec0f024,0x01004010043b004,0x010843a31c01084,0x6627a8223a75364,0x9c46a0a279be30a,0x6e0781e27052279,0x120781207812078,0x12078121b812078,0x2e048121b82a078,0x3a078120b81e158,0x5604812048121b8,0x760484207876048,0x420488e048421b8,0x1d3aa7a048d2048,0x3cdf1853313ced1,0x3d3d1385223d051,0x3c0903c3703c0f1,0xdc0903c0903c090,0xdc1503c0903c090,0x3c2b0242b024090,0xdc5d0740f024170,0xac4f02409024090,0x840f0ec090ac0f0,0x1c09084370ec090,0x54091a409084091,0xda661da8223a754,0xf99636a0a1f9c61,0x18020181e1f9c61,0x080207802008020,0x080201802008020,0x480200876008020,0x0802008020981e0,0x080200802108260,0x081e1089c608021,0xd802108021d8021,0x80234802108021]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x4cc3b504734ea80,0x3846d4143f2d43b,0x0040303c3e00c3f,0x0040f0040100403,0x004030040100401,0x024010040100401,0x004010040104c0f,0x084010842100401,0x0ec010840f13c01,0x0843b16c0108401,0xc84010ec0108401,0x2f96a2d9d22fa74,0x2fa82719c449a0a,0x1084215842128ae,0x1d8761087615876,0x10826108261582e,0x108261582e12826,0x3ab6a1d82610826,0xe3228cf1e4ed1cd,0xe4250971e4df1e4,0x4711c5f03c471e4,0x0919c4f19c4f03c,0x0911c0f11c4f03c,0x470243f19c0903c,0x0919c0903c0903c,0x0f1cc090940911c,0x090246708c0f024,0x2503c471e409024,0x2b11c670dc0f024,0x090240902409024,0x1a4fa764f1a95e4,0x2a4fa0e55a664fa,0x763c8b69a9aa4fa,0x760e83a0e87e0e8,0x3a3c81e0e87e498,0x1e1d8f22d83a498,0x1e0e8f20783a368,0x1e158264981e0e8,0x1e3c83a0783a078,0x1e0e87e07856078,0x520e81e2383a3c8,0x920781e0781e228,0x7d2527cf7278e2b,0x7d1527d232a4e32,0x74471e45e154e52,0x740f1cc73074470,0x4c1d11c930fc1d0,0xe45f0747903c1d2,0x740f0747303c3f1,0x3c9303c1d1e40f0,0x3c1d0840f1cc1d0,0x3c2b03c0f1e41d0,0x3c1d03c47074470,0x3c0f0f423070d30,0x28fa9e52903c0f0,0x38da998d2868d29,0x78da9a92e8a8da8,0x0806008061f83a2,0xd8021d8021d83a0,0xd8b60e802008021,0xd80200876008761,0x383a07802008021,0x080200802008420,0x0876008420e81e0,0x080200802008420,0x802008020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x434694cc7d4f262,0x4546d34c6d4cc69,0x0fc1d13c6d35497,0x0ec1d0040300403,0x00401004010ec01,0x004010ec010ec1d,0x1a41d03c0100401,0x00401004010ec01,0x01c1d03c0100401,0x004010040100421,0x928fa9d57900401,0x69916748fa928fa,0x0e8fa72a4a808fa,0x1d8b6078561583a,0x0e81e0e8760e89e,0x0e89e338760e8ce,0x078760e81e0e81e,0x6981e3381e0e89e,0x1d81e3983a07838,0x1581e0783a0783a,0x0e81e1583a1781e,0x0781e078ce1b8ba,0x693f4874ea9481e,0x6d34c6d3a46c33c,0x030046d35525404,0x3b16c6713c6711c,0x67004010ec010ec,0x0119c01004010ec,0x010043b0043b004,0x01004450dc010ec,0x01004010ec011a4,0x01084670dc01004,0x01004010843b004,0x1a4ea7536401004,0xa64ba4a4ba664aa,0x029a9aa4ba024b9,0x8e0080207802018,0x7600876018da048,0x020087600876008,0x120080200802078,0xd20080200802078,0x021d81e04802348,0x760084200802008,0xca0080200802008,0xb4e91a50d2753aa,0x751b1b0b51b4d31,0x3c0100c011b4eb2,0x040103c01004010,0x246d0ac53004010,0x04210845100c3f0,0x043b004210043b0,0x043b00421080d90,0x04010040103c090,0x042103c09004010,0x043b00401004010,0xea75544010ec210,0xe9a6519c64ea1a4,0xb9aa4ea4a4ea2a4,0x7926078120781c2,0x981207812078120,0x7812078e60488e4,0xc812048e6078120,0x787604842078e63,0x484249902048420,0xf81e041da048e60,0x48121182a078121,0x485604842048120,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x4cc3b4449d4ea80,0x494974943f34c3f,0x004030043f3543f,0x0040f004010040f,0x0040f0240100401,0x004010042102c01,0x03c2113c5b00421,0x004210043b00421,0x0041303c090043b,0x004010040100401,0x774010840108401,0x4ba664aa1a4ea75,0x4ba4a4ba4a4ba66,0x07802018029a9aa,0x3481e008d200802,0x048023480200802,0x0080200802078f2,0x2d80210802348d2,0x2d8021081e3489e,0x2d8021080234876,0x1d81e0480234876,0x008760080200802,0x6b8021080200802,0x4f4ea9480210874,0x4f34c614cc4f434,0x4f4d44f4d525404,0x3703c350240f03c,0x0f0240f0ac0903c,0x0903c0905c37024,0x170240903c0903c,0x3503c0905c0f0ac,0x090240902437074,0x090840f0ec09084,0x090ec09084370ec,0x753b4091cc09084,0xa61fa661da1a2ea,0x661fa6a92a021f9,0x021b802018021fa,0x02008021b802008,0x02008021483a008,0x6e0e86a00802008,0x021087600802098,0x021080200802008,0x021d8021086e278,0x02108021d802108,0x344f4ea8a8021d8,0x043f41c3f4cc3b4,0x043f4cc3f4d46d4,0x04010040f004030,0x2401004010040f0,0xec01004010040f0,0x041303c09004010,0x042104c01004010,0x3c4f00421004010,0x04210043b004210,0x0421004210ec5b0,0x689e9d501004690,0x08da698da998d28,0x08da9289e6a8da8,0x08020081e008060,0x4802008020081e0,0x0802008020081e0,0x08021081e048020,0xd84200802008020,0xd89e2d802108021,0x08021d8021081e1,0xd802108021d8021,0x8021]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x34c5f3a4634e990,0x49539375254045f,0x0842b084570845f,0x0ec2104c4705c21,0x04c2104c2b05c3b,0x04c2b04c2108421,0x6d43b04c2104c21,0x3ea4a3e9da3ea75,0x4ca2a3e9be459c6,0x278be0e88e3e9c8,0x0e83a2789e0e88e,0x338ce2e81e1f83a,0x2781e1f83a0783a,0x0783a0783a0783a,0x0783a3981e158ce,0x0e81e0e89e0783a,0x1583a2784a0781e,0x0e81e158260e81e,0x0781e078ce1b8ba,0x793dc794f2bc81e,0x792fc793cc7d434,0x25094793ec9d42c,0x470744f03c09024,0x090fc0f0243f03c,0x470241d0240f11c,0x470243f11c5f03c,0x25024090740903c,0x090740f03c13024,0x0f0242502409024,0x1d03c0f11c09094,0x090240902409024,0x1a3c9da3ca794a4,0x923c97e3c9ea3ea,0x4a121e63c9da4e9,0x8e0e89e07812048,0x8e0487e07812078,0x7e078120e812078,0x120e8120788e048,0x8e048da07812048,0x12048120e81e078,0x1e078260484a048,0x1204812048120e8,0xf4ed1f53aa52048,0xf4bf21cf51f5251,0xfc5b1f4db4a4c91,0x741d074470744f0,0x744f19c3f19c0f0,0x3c3f0740f0740f0,0x9c0f0740f0744f0,0x744703c730740f1,0x3c1d03c1d13c0f0,0xac170740f0ac0f0,0x3c0f19c371640f0,0xe8e69d52903c0f0,0xf8e67a8e67690e7,0x18e66da52648e65,0x38061d87e2d8120,0x18ce278ce238122,0x4806338060488e0,0x187e0187e338060,0xf812018061f8060,0x18061f806368ce0,0x480610806018060,0x18061287e3386e0,0x806018060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x5049d434994ea6c,0x324992fc9942c99,0x00c0900ced36c99,0x11c030fc0f00c09,0x0fc0911c091cc09,0x00c0900c030fc03,0x0240900c0300c0f,0x00c6d1b40300c0f,0x00c0f0240900c3b,0x00c030fc0309403,0x39a755940300c03,0x3997e399ea4ea1a,0x399de4e992399da,0x078060480604806,0x018060780604806,0x0488e01842121e2,0x0488e048da158a6,0x121ba0187e0184a,0x048060187e0184a,0x018060180607812,0x0181e0481201842,0x1f84a0187e01806,0x4f434474ea76806,0x9940c472fc47504,0x6d00c4736c474a4,0x0303c0302403024,0x0b00c0303c03024,0x0300c0f02409094,0x0f13c030940300c,0x03094030fc03094,0x090240304c030fc,0x0300c0300c0303c,0x0100c2500c2500c,0x42a093a8693a9d5,0x3a8693a6493a5f9,0x260481e079da6d9,0x1e0481e0481e049,0x560d81e04926048,0x12048e607812078,0x121281e23812128,0x123981212926408,0x1e0487e078121f8,0x12048120483e088,0xea8081215812128,0xfc475049d444474,0x6c474a4994a4473,0x0c0900c0900c473,0x0c0f00c0900c370,0x340f0240900c030,0x0c2500c0300c250,0x3c5f00c25024470,0x0c3f00c2503c251,0x0c0f0240900c130,0x940300c0300c030,0xca7577403094030,0xc9da4ca824ea1a4,0x69b64c9da4ca524,0x780604806048067,0x78f201812398060,0x981201806368060,0x68da01806078123,0x688e2f806128063,0x689e2f806128123,0x687e2f8061281e3,0x7812048061d8063,0x18060187e018060,0x287c6d806128060,0x8061]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x5044f434474eac6,0x3b473324472fc47,0x09403084474f447,0x00c090940308409,0x00c09094030840f,0x0940304c0300c0f,0x00c0300c0f02409,0x03c090242502c03,0x00c0300c0300c03,0x00c2503c4f00c25,0x00c2500c250fc5f,0x00c3f00c2500c3f,0x768ba8688e9d4ed,0x76a526488e7688e,0x018120188e7688e,0x018120186e01812,0x08812018060186e,0x09806018060186e,0x1f86e2c83a04806,0x01806018060184a,0x0184a0488e0184a,0x0187e0184a1b89e,0x3aa2a0187e0184a,0xed11d4113d0d11d,0xed11cef1ccc911c,0x03024030240311c,0x0303c030240303c,0x0303c090240300c,0x0304c0300c3f00c,0x1700c0303c09024,0x030940300c03094,0x0f13c030940911c,0x030943f17c03094,0x75404031b403094,0x7e39a8227a1a39a,0x52279b639a06399,0x06048060480639a,0x060780604806078,0x060781204806018,0x120182e01806018,0x06018060181e048,0x8e0184a0187e128,0x7e278be0184a048,0x4a0187e0184a078,0xe53caca0187e018,0xe4e31f5331e4ed1,0xe4e52750f1e4df1,0x243f03c47118191,0x243f03c090744f0,0x740903c0903c470,0x3c0903c470243f0,0x242502409074090,0x740f03c0903c730,0x1c1302409024090,0x3c0f0242502c0f1,0x2409024090241d0,0xc9ee3ca796d4090,0xc9be3c9e23ea4a3,0x388e3c9f24ea1e3,0x483a278121f81e2,0xf81e238121f81e0,0x487e0e812078121,0x38120788e278c60,0x98120483a0481e2,0x7812128160788e0,0x4812048120e81e0,0x484a0788e0484a0,0x48120483a0781e0,0x812048120]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x4ec9e3549f42ae4,0x43c9f4aca630c9f,0x0fc1d0705a1649f,0x24c1d1e44717c1d,0x03c3f0747903c1d,0x1e40f0740f24c47,0x1cc7c37c0f0fc1d,0x1cc1d03c9303c1d,0x0744f0bc1d0bc0f,0x11c0f03c790740f,0x0ac1c3840f0740f,0x03c3907c1d0fc0f,0x399d96d40f03c0f,0x39a7a399c643a6a,0x399c851a1e399be,0x018120187e04806,0x1f88e2f8061f8ce,0x1f89e2f8061f812,0x018ce01812018ce,0x0187e0187e0187e,0x018063383e04806,0x01806018da0184a,0x339061b81201842,0x1f8da018da0184a,0xb28060180601806,0x734f49d494733da,0x9943c7337c734f4,0x0900c0900c733e4,0x0911c030fc6700c,0x0900c0f13c030fc,0x3f00c3f00c0f00c,0x0300c3f0fc5f00c,0x0d00c2503c09024,0x0300c030fc0d00c,0x0303c0902403084,0x0300c3f00c2500c,0xe67657900c0300c,0xe66f8e6718f2998,0xe672932878e69d8,0x1e0181201812018,0x060181e01812018,0x121f88e2f8061f8,0x1e1f89e2f8061f8,0x12018061f8061f8,0x06018060181e048,0x061080636806128,0x4a0180607812048,0x061f82e0182e018,0x94993b29e806018,0xec994ec9938c9d4,0x085f3949943c994,0x0c0f00c0900c090,0xfc0300c0f00c090,0x3c030fc0911c030,0x0c030fc030fc0f1,0x0c0303c091cc090,0xb46d00c6d00c6d0,0x3c09024030ec031,0x0c2500c0300c030,0x655100c0300c3f0,0xf88e7193a9288e7,0x288e9d9305588e6,0x1812018120188e7,0x181e018120181e0,0x181e04812018060,0xf80612806018060,0x7812158121288e2,0x28061f8061281e2,0x4806098061f8061,0x180601806078120,0xf84a0184a0187e0,0x8061]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x38c9d494993b2bc,0x1fc982b49937c99,0x00c090086139498,0x024031b40f00c09,0x00c6d00c0f1e403,0x00c0303c0902403,0x00c2500c6d00c6d,0x03c4f0247302447,0x1b46d00c3f00c25,0x03c09024030ec03,0x00c0300c3f00c03,0x4f4030940309403,0x239e227a4a239d9,0x23a7a4ca1e239be,0x0181212806239f2,0x018120181e01812,0x12806128060181e,0x018060181e04812,0x0184a0484a23806,0x0187e0184a0789e,0x018260187e0184a,0x018060181e04812,0x128061280601806,0x4e35c46369b8806,0x722bc462e44631c,0x0900c0900c461d4,0x0f00c0900c0f00c,0x0f0240900c0300c,0x0304c0300c0300c,0x1700c0303c09024,0x154f40300c0300c,0x446219227a4a27a,0x5a270ce3ca1e27a,0x060480604806270,0x060780604806078,0x060781204806018,0x120182e01806018,0xda018060181e048,0x4a018da0187e018,0x9e048560488e018,0x4a0187e0184a078,0x063687e0187e018,0x8c5d494473b2948,0x90a543c4737c473,0x0c0900c474ec473,0x0c0900c3700c090,0x440900c0300c370,0x4c0300c0300c370,0x0c250dc1d024030,0x0c0300c0300c250,0x0c250244700c250,0x94030943f0dc4f0,0xfc03094030fc030,0x7a4a279ed5e4030,0x3a1e27a462e9c62,0x781e27a76279c85,0x481e158120786e0,0xb812078560481e0,0x481e041da078121,0x78120b8120481e0,0xe86207856048560,0x2812048120486e0,0x78562781e238121,0x484a1b87e0484a0,0x48e60484a0487e0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 3 (readPacked [0x3c44f494473b302,0x3e47343c4737c47,0x09403084474f447,0x00c090940308409,0x00c09094030840f,0x0940304c0300c0f,0x00c0300c0f02409,0x0940304c250cc03,0x00c0300c0f02409,0x0242511c0300c03,0x00c2503c4f00c25,0x00c2500c250fc5f,0x00c3f00c2500c3f,0x6685c6c8546e385,0x36854398e458854,0x018120181201854,0x0181e048120181e,0x0181e0181201806,0x01816018060182e,0x018060181e04812,0x1c66a0182e01806,0xc93b4bf3b4f53dd,0x214fd3f3b4ed4c4,0x3f084210ac210ac,0x170ec3b084130ac,0x1708413084130ac,0x203bc130ac13084,0x42104c2104c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (appendSafe (chunkSafe Layer3.safe c6) (chunkSafe Layer3.safe c12))) (appendSafe (appendSafe (chunkSafe Layer3.safe c18) (chunkSafe Layer3.safe c24)) (appendSafe (chunkSafe Layer3.safe c30) (chunkSafe Layer3.safe c36)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c42) (appendSafe (chunkSafe Layer3.safe c48) (chunkSafe Layer3.safe c54))) (appendSafe (appendSafe (chunkSafe Layer3.safe c60) (chunkSafe Layer3.safe c66)) (appendSafe (chunkSafe Layer3.safe c72) (chunkSafe Layer3.safe c78))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c84) (appendSafe (chunkSafe Layer3.safe c90) (chunkSafe Layer3.safe c96))) (appendSafe (appendSafe (chunkSafe Layer3.safe c102) (chunkSafe Layer3.safe c108)) (appendSafe (chunkSafe Layer3.safe c114) (chunkSafe Layer3.safe c120)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c126) (appendSafe (chunkSafe Layer3.safe c132) (chunkSafe Layer3.safe c138))) (appendSafe (appendSafe (chunkSafe Layer3.safe c144) (chunkSafe Layer3.safe c150)) (appendSafe (chunkSafe Layer3.safe c156) (chunkSafe Layer3.safe c162))))))
end Layer2
end Step130264Sens.B9
namespace Step130264Sens.B9
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x20c93210492c1a9,0x1ec8b1dc8b1fc8b,0x04c480200b1081f,0x10c3e0583310c3e,0x10c3f110391243f,0x0683d0fc3f1243f,0x0f8431203e0ac24,0x72b829232e4d045,0x127023290252202,0x00380c044411582,0x10f446054471644,0x10f4400643c4bc4,0x115c3c4cc470f44,0xd0f4470f4410f44,0x108c46074224dc3,0x611c3d08c461044,0x00b422144241483,0x212c460bc270a44,0xd0fc221343c0c42,0x16343c0ec2613c3,0x4340d43694c3795,0xa338ac1003c3395,0xa348b23425a330b,0xa338ae32262338c,0x23226a348ca338c,0xa348ca338ca330c,0x6330e23287e328c,0xe3211a348923311,0xe321023211e3287,0xe1e132330ca2027,0xa1e0f4440ea208c,0x1ae8cc428784b8c,0xc9f2549d1f0872c,0xc9d1eca1264a325,0xc430fc4a1e05b10,0xc490fc430fc441f,0xc490fc430f85e20,0xc24268622443f0f,0x8941f0921dc281c,0x8e2568de4658d0f,0x046450ce508de44,0x88e2c8822b8822b,0x87a2a8821e8822b,0x88e1e8821e8822b,0x87a2b8822c87a2b,0x87a2b87a2b88e2d,0x882118cc508c89c,0x8c85c87a1188e33,0x88052846198c857,0x8462384e2084619,0x87a1e8ae1117a1e,0x2c4792c4b06ae1e,0x2ac9921c7529481,0x1645b1645929477,0x164571645716457,0x29c4c278b316c57,0x28c35158b7168b4,0x2e8ab0d8a90d0c0,0xb02f8ac]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x21c732b46f232c6,0x158252286928c6f,0x15c6d1744115c41,0x1443d15c410f441,0x1546d1443d15c41,0x0f4410f44115c3d,0x12c3d15c3d1446d,0x1ac4108c4031c23,0x1943d15c2236c6d,0x0cc4032c2250465,0x088e114c4f10423,0x0f43d0f4230f0d3,0x5691e5a96658357,0x3f0d64b9123a912,0x288aa2f8aa2c912,0x288a2288b2288a2,0x6c19a2418a268a2,0x731906f1a86e8a0,0x281c46885c6785c,0x91238921636b1ca,0x9143693e3894a39,0x8a2238ae238ac13,0x8be208aa238a223,0x8b2338a2238da34,0x882238b2208aa23,0x882238b2208a223,0x84e341da1389a36,0x8ce238b2331f623,0x8b213286338ce34,0x84e1a88e1386a23,0x882138a61888c79,0x26cb12c1ab8ce13,0x254ad204ad2b4a7,0x14455144af20ca7,0x144591445114461,0x120eb1345114451,0x400f63fc503f0ef,0x3d1023c42e42458,0x4a6af3e10714104,0xc9d1bcb11bc8f1c,0x4570f4540a4921b,0x455104570f45510,0x4570f455104570f,0x4570f45511c3d10,0xc3d104570f45510,0x4570893b0f43d11,0xc671010d08c4b10,0x945194650f42311,0x10f08c331045708,0x4230f42311c2710,0x962583590f43d0f,0x91a3c91a5a9224d,0x8ae2a91a429523e,0x8ae2a8b22a8ae2a,0x8ac8c8aa2a8b22a,0x2288f8a88e8b08d,0x2448886a2b240a4,0x8b24e2a24889]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x3bc40434404aa94,0x1c44029c4033446,0x08c1309c400ac66,0x08c030840900c09,0x04c030240308409,0x0242300c2108c33,0x00c1300c0908c03,0x04c0900c1901403,0x00c1900c0300c03,0x0240900c1902423,0x00c0300c0300c13,0x2021e2025131403,0x201522019e231e2,0x0984e2005a330e6,0x018420480604846,0x098060480604846,0x048060484601842,0x018760180609806,0x098120480604846,0x0c80a0180601806,0x018060182604806,0x464429480601806,0x52344463cc4642c,0x460b8741dc462ac,0x1308c1309c210bc,0x39084130e41304c,0x13024130241309c,0x130241309c09084,0x090f41302439024,0x0904c270241308c,0x130241b0240904c,0x390742d0241b03c,0x254a40902409024,0xa61e1d2291ea1e2,0x603d0fa1e15a1e1,0x3e1085e018021e0,0x4e1c84601846008,0x7200806008421c8,0x021087200806008,0x020084200802108,0x42008761c82a018,0x2e0080200802008,0x32108720e806008,0xb20080200802008,0x90d5198f7191149,0x9081190af190c31,0x0c0100c000d8351,0x0c2300421024010,0x042100c2300c3d0,0x240100c01004210,0x240300c01004010,0x7c010ec3b004010,0x04010240300c010,0x040100421004190,0xc8788b565004010,0xe878588786b8cc7,0x08781d8cc428784,0x081200806008060,0x480200812008060,0x5806118020b8321,0xc806118061d8361,0xc830a3802108020,0x180600802108020,0xb80200802008120,0x080204806018020,0x08420c802108020,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x364663ec6646a80,0x1646622c662d46a,0x18c09020400fc66,0x00c0900c0900c09,0x0440900c6300c09,0x00c3d024030241b,0x0640908c0306403,0x0f4030646313c03,0x00c210240308403,0x00c0300c1502c09,0x4040306c0306403,0x111b6331fa11239,0x110ae3211a1116e,0x018020180211086,0x04802018020e802,0x048060180200802,0x0c802008020c80e,0x198020c80611802,0x108020c8120c84e,0x048060180206802,0x008020080200802,0x1ebba0083200832,0xb9190dd198ff191,0x45190551908f190,0x0100c0100c00118,0x41004030043b024,0x03004010ec01024,0x3b00401024030f4,0x230cc01064010ec,0x270cc01064030ec,0x210cc01064090ec,0x0300c0107c010ec,0x010042100401024,0x204f40106401004,0x06112453b401064,0x2611176111c2182,0x021100a11094441,0x020e80201802018,0x02008020e802018,0x02008020e816018,0x5a098060081a008,0x02008020c8420e8,0x06118020c802008,0x020c83a138020c8,0x02108020c802108,0x8c26414224928a8,0x343c254222f4223,0x04030042200c221,0x040300409004030,0x0c0300401004090,0x040108401004090,0x040900c030040d0,0x04010041903c010,0x041900c23004190,0x843300419024270,0x043b00419004190,0x284c83878935010,0x78784b8785f8787,0x0806008780084c2,0x080600812008060,0x180600802008120,0xb80200802008120,0x080204806018020,0xc80210832008020,0x98020c806118020,0x08020c8121084e1,0x802108020c8021]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 1 (readPacked [0x3043239c3442190,0x018501489826c32,0x05c1b05c1b05c32,0x07c170341b08417,0x034170341b03c1f,0x0341b0341705c17,0x41f0341703417]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer2.safe c0) (chunkSafe Layer2.safe c6)) (appendSafe (chunkSafe Layer2.safe c12) (appendSafe (chunkSafe Layer2.safe c18) (chunkSafe Layer2.safe c24))))
end Layer1
end Step130264Sens.B9
namespace Step130264Sens.B9
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x0381004814059a9,0x00004018080280c,0x01c0901c0901802,0x01c0b01c0901c0b,0x09c0a0901901407,0x06c000c0200a406,0x0182c0782a07402,0x882f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 9 3) := Layer0.safe 0 _ (by decide +kernel)
end Step130264Sens.B9
namespace Step130264Sens.B8
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x4b,0x53,0x67,0x8b,0x93,0xa3,0x10b,0x113,0x193,0x1a3]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 12 1 9 #[0x1fc]
def book1 : Codebook := ⟨[], #[0x13,0x17,0x23,0x27,0x2b,0x43,0x47,0x4b,0x4f,0x53,0x63,0x67,0x6b,0x87,0x8b,0x93,0xa3,0xc3,0x107,0x10b,0x113,0x123,0x127,0x143,0x147,0x187,0x18b,0x193,0x1a3,0x1c3,0x223,0x243]⟩
def words1 : Array Nat := #[0xffffffff,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555]
def page1 := pageBank words1 11 8 12 #[(readPacked [0x7bb57b5fb3fb2fb,0xdf3beb9db])]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x33,0x43,0x47,0x4b,0x4f,0x53,0x57,0x63,0x67,0x6b,0x83,0x87,0x8b,0x8f,0x93,0x9b,0xa3,0xc3,0xcb,0x107,0x10b,0x10f,0x113,0x117,0x123,0x127,0x143,0x147,0x183,0x187,0x18b,0x193,0x1a3,0x1c3,0x20b,0x213,0x223,0x243,0x283,0x124830,0x1248a0,0x12596c,0x32ca38,0x32caa8,0x34d1c4,0x34d2c8,0x430824,0x638a2c,0x63aeb0,0x831c78,0x8a20c0,0xa2c34c,0xa3aeb0,0x114d2c8,0x11c61a4,0x124d1c4,0x155d678,0x155f7cc,0x1679c30,0x1924830,0x19248a0,0x192ca38,0x196da78,0x19e7db4,0x1a6d924,0x1a7965c,0x1a7dd34,0x24b2ea8,0x24b3ce0,0x2ea20c0,0x2eaa2c8,0x34c20a0,0x35c514c,0x36c924c,0x375d678,0x3cb2ea8,0x3db6fac,0x3f7dd34]⟩
def words2 : Array Nat := #[0xaaaaaaaa,0xffffffff,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0xffffffff55555555]
def page2 := pageBank words2 10 32 20 #[(readPacked [0x6047a003f3402f3,0x6057a605fa604fa,0xa04da805ba804ba,0xc05eac04eaa05da,0x005fae05f2e04f2,0x807ba]),(readPacked [0xa075aa07da8073a,0xe07f2c076ac07ea,0xa099a007fae0772,0xc0bcae09b2c09aa,0x001fae0de2e0bd2,0x11f3])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x33,0x43,0x47,0x4b,0x4f,0x53,0x63,0x83,0x87,0x8b,0x93,0xa3,0xc3,0x103,0x107,0x10b,0x113,0x123,0x143,0x124830,0x1248a4,0x32caac,0x34d2cc,0x430824,0x638a2c,0x63afb4,0x8a61c4,0xa2c34c,0xa3afb4,0x114c32c,0x114d2cc,0x1679c30,0x167dd34,0x1924830,0x19248a4,0x1a6d924,0x1a7965c,0x1a7dd34,0x25b7de4,0x2f38a2c,0x2fa61c4,0x2fae3cc,0x3db6f38,0x3db6fac,0x3f79c30]⟩
def words3 : Array Nat := #[0xaaaaaaaa,0xffffffff,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0xffffffff55555555]
def page3 := pageBank words3 9 26 28 #[(readPacked [0x280402b26040272,0xf2c0402e2a0402d,0x3b2006037200402,0x03e200a03d20080,0x605b900003f200c,0x060559a0605d980,0xe0605f1c0605e9a,0x604f9]),(readPacked [0x200005f900605f9,0xf900a07d901004f,0x9b2010077200007,0x0de20100bd20100,0x11f2010])]
def book4 : Codebook := ⟨[], #[0xb,0xf,0x13,0x1b,0x23]⟩
def words4 : Array Nat := #[0xaaaaaaaa,0xffff0000ffff,0xf0f0f0f0f0f0f0f]
def page4 := pageBank words4 8 1 27 #[0x6040351]
end Step130264Sens.B8
namespace Step130264Sens.B8
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x0140101c0500140,0x014050140101401,0x024050140100401,0x00c030040100401,0x004010040500401,0x40100401]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer4
end Step130264Sens.B8
namespace Step130264Sens.B8
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x16415194131219a,0x1841b1242710413,0x00c0700c0700c1b,0x04c0300c0f00c07,0x00c0303c0701c03,0x03c0301c0300c03,0x00c0300c0300c03,0x2c8562982621335,0x308362384e1f826,0x0180e0b80e01836,0x09806018460180e,0x018060b81e03806,0x038060380601806,0x018060180601806,0x590a45702c4c66a,0x4904c4702c5104c,0x1705c0700c0b04c,0x0300c0f00c0700c,0x0300c0f00c0700c,0x0700c0700c0300c,0x0300c0300c0300c,0xb2148d2058d4cd4,0x820987e098a20d8,0x160382e03806098,0x060181e0380e018,0x060181e0180e018,0x0e0180e01806018,0x060180601806018,0x44291b40b1699a8,0x24130f4131341b1,0x2c1700c0700c131,0x0c0303c0701c030,0x0c0303c0301c030,0x1c0301c0300c030,0x0c0300c0300c030,0x386a36816253710,0x482630824008363,0xb80e0180e0182a2,0x3806038060580e0,0x780e03806018060,0x280a01806018060,0x18060180e018060,0x806018060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x13c291b41f109b8,0x0f4371842b0ec2d,0x05c0f05c0f03c2b,0x03c0703c0707c0f,0x03c0703c0705c07,0x04c0901c0705c0f,0x01c1703c0f01c07,0x0d8bcdc40701c07,0x14876138d2148da,0x078361489a1a002,0x0180e0180e0180e,0x018060181e0180e,0x018060180e0180e,0x0780e0182202806,0x018060180601806,0x690ac6d06c626e2,0x510d4670a44f0a4,0x0700c1b01c0f0a4,0x0f00c0700c0f00c,0x0f01c0700c0300c,0x110140300c0300c,0x0300c0303c0700c,0x362d37100c0300c,0x52298522b856348,0x0e078522c86a328,0x0607806038060d8,0x060180607806038,0x06018060780e038,0x1e038060880a018,0x060180601806018,0x5c3705c170aa588,0x5c1705c1705c170,0x8c1705c1705c370,0x3c1703c2308c230,0x1c2703c03044170,0x8c0300c2305c170,0x3c010640300c030,0x440100417004190,0x5c2f0040103c010,0x042500c01064170,0x380e038652c4030,0x38060b82e0380e1,0x38060381e1a8060,0x380603806038060,0x580601822038060,0x1806018060380e0,0x080a0380e0180e0,0x182e03802048060,0x38020080e008121,0x480600812008020,0x2018020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x0640702c0306280,0x0140700c0706c03,0x00c0702c1400403,0x02c030140300c07,0x00c0300c0701c07,0x01c0702c0301403,0x00c0300c0300c0f,0x06c070440302403,0x02c050340309c03,0x02c030140302403,0x2c4030140302403,0x0380e1980e0384d,0x1a8060b82e0b82e,0x03806038060381e,0x038060380603806,0x0380e0d8060180a,0x018060180611806,0x04806008220380e,0x008120082e03802,0x008020380e0080e,0x018020c80600812,0x0f0d40f03c28962,0x0f03c0f0d40f03c,0x0705c1705c1703c,0x0703c0703c0703c,0x0706c0700c0903c,0x0300c1700c0303c,0x070041103c0f00c,0x070040903c01044,0x0103c0f08c01004,0x010640300411004,0x06098020c4c500c,0x220082201826008,0x320083211802008,0x120b81e00802008,0x020080200822008,0x220081201802008,0x020080200802008,0x0a0184e00822008,0x0a0083200832008,0x220080a00822008,0x3c2896200822008,0xd40f03c0f0d40f0,0x5c1703c0f03c0f0,0x3c0703c0705c170,0x0c0903c0703c070,0x0c0303c0706c070,0x3c0f00c0300c170,0x3c0104407004110,0x8c0100407004090,0x04110040103c0f0,0x450100c01064030,0x581e148523681e1,0x381e0382e1582e1,0x381e0381e1480e1,0x381e1480e1382e0,0xd80e0382e0381e0,0x781e0381e1580e0,0xe80e0380e0382e0,0x881e0880e0d8120,0xa80e1482e1c81e0,0x480e0480e0480e1,0x80e0880e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x134111ac1b169b8,0x164091240910c09,0x0040700c0f0040b,0x004010040700401,0x004010040300401,0x01c0502c0100401,0x004010140100401,0x018613140100401,0x0384e0184a03866,0x0384e018620382e,0x018620180603806,0x018060b80603866,0x038320182201806,0x018660180a0180a,0x01866018660180a,0x0b81e0386601832,0x01806018060184e,0x628060880602806,0x170dc0f0a40f0a2,0x0709c0f01c170ac,0x1701c0f01c0f0a4,0x0f01c0f0d4070cc,0x070240701c1701c,0x170640f0dc0f044,0x070d40702407024,0x0f0a40707c070d4,0x0705c0f03c0709c,0x0901c1101c0701c,0x222584e2d33501c,0x1624812218122e8,0x060080607816328,0x020080e01802008,0x020080600802008,0x060080200802008,0x020080a00802008,0x844506c5a66a008,0x7c430a44307c550,0x1c0301c0f07c530,0x3c0701c0303c030,0x3c0701c0300c030,0x1c0300c0300c030,0x0c0304c0303c030,0xc8ba0d8b4cd4030,0xd89a138ba0d8aa0,0x3802018020d8ae0,0x080201802008020,0x080203806008020,0x880200802008020,0x0802008020080e0,0x8020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 2 (readPacked [0x1141b1741f1699a,0x1a41b1ac2712c1b,0x00407004070041b,0x004010040700c01,0x004010040700c01,0x004070040100401,0x004010040100411,0x218362f83e31335,0x368362d84e25836,0x0080e0080e00836,0x008020080e01802,0x008020080e01802,0x0080e0080200802,0x008020080200822,0x2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c6)) (appendSafe (chunkSafe Layer4.safe c12) (appendSafe (chunkSafe Layer4.safe c18) (chunkSafe Layer4.safe c24))))
end Layer3
end Step130264Sens.B8
namespace Step130264Sens.B8
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x01c3004c0a0919a,0x0041200c120141a,0x02c1700c0700c12,0x00c0303c0701c03,0x00c0303c0301c03,0x01c0301c0300c03,0x00c0300c0300c03,0x078680883419371,0x048800586006860,0x038060d80e07860,0x078060380607806,0x0780e0380601806,0x0880a0180601806,0x018060181e03806,0x9f279ae80601806,0x2f1bc1d1b01f234,0x1b0ac1d2741d1e4,0x050640506801014,0x13014050242b0c4,0x05014050241107c,0x050641102c11014,0x8d0140501405014,0x563f83241040145,0x020c832328323e8,0x220182600806098,0x321480200822008,0x1e0080200832008,0x0200822008120b8,0x120180200802008,0x020080200822008,0x5a0082200802008,0x32008320080a018,0x0a008220080a008,0xa20082200822008,0x58170a01b0581ca,0x040f03c31058150,0x3c0f1040f03c0f1,0x5c1705c1703c0f0,0x3c0703c0703c070,0x6c0700c0903c070,0x0c1700c0303c070,0x041103c0f00c030,0x040903c01044070,0x3c0f0a401004070,0x640300411004010,0xd040115c900c010,0xe8340c85a508363,0x880e0d806088364,0x180e09828058060,0x480e0d8060c80e0,0x9806048060180e1,0x18060180e0180e0,0x780e09806048060,0x1806018060182e0,0x680e0c8060c8060,0x28060c8060580a0,0x980609806168060,0x80602806088060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x20447234a3221ae,0x2744b1d44f1ac4b,0x068030641b06465,0x0642b1342b06419,0x064111244506411,0x0b4110ac1106411,0x0ac190641106411,0x38888115c904411,0x4e8923189a4d892,0x1a82e1a82e1a02a,0x0b82e1a8680682e,0x148521b8521b82e,0x1a81e1882e0782e,0x0782e0782e0782e,0x0782e1b81e0f852,0x078520b82e0782e,0x1082e0c81e0881e,0x0c82e0c81e0f822,0x2281e1a8522682e,0xae81e0c81e0881e,0x3f24c472348b229,0x7d1e4431d43f1fc,0x190280501449124,0x050240510405024,0x050640502c05014,0x0502c0501405014,0x050140501405024,0x7a4c888115c9014,0x2c0c8823187a478,0x061582e1a82e1a0,0x0e0b80e16860078,0x0e0180e16806158,0x0e1680615806018,0x06018060182e018,0x0e0180e168061d8,0x060180601806018,0x0a0e82e2481e1a8,0x0602806028060d8,0x0602806028061e8,0x91ae80602806028,0xfc3f21c4b234ab2,0x247f1bc431ac431,0x2405028070141b1,0x1405064051043d0,0x14050640502c050,0x641106c05014050,0x140501405014050,0x787a56890115c90,0xa036508824d8824,0x88061582e1a82e1,0x580e0180e168600,0x182e0180e168061,0x180e16806158060,0xc806018060182e0,0x182e0780e1a8060,0xa80601806018060,0xd80a0e82e0c81e1,0xe80616806028060,0x280602806028061,0x806088060]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x21c4723495251ae,0x1b4472044724c4b,0x1241904c3304483,0x044091144104409,0x0440904c0906409,0x06c090240906409,0x024090641104409,0x56888115c902409,0x3d88a3888a4c892,0x188621c81e1803a,0x0382e1a82e1a81e,0x0381e1880e1681e,0x1880e1682e0381e,0x0382e0381e0381e,0x0381e1a80e0d80e,0x0380e0382e0781e,0x0880e0d8101280e,0x1882e2481e0881e,0x0480e0480e2080e,0xe480e0880e0480e,0x4522c492ac45252,0x0f0c02127c4528c,0x170d40f0c43004c,0x070b40f01c170d4,0x1701c0f01c0f0c4,0x0f01c0f0c4070b4,0x0706c0701c1701c,0x1703c0f01c0f0d4,0x090740701c0701c,0x0f0440f0440706c,0x07104070c417124,0x070240702407024,0xe22e05163407044,0xca2f8c63090a2f8,0x6a0b88a0b8880a8,0x920b82e0b86a0b8,0x1e0b8521486e148,0x1e0b86a078620b8,0x8a1481e0b81e0b8,0x32078220b892078,0x22148560b8920b8,0x6a0784607822078,0x2e078620b81e0b8,0x1e0c81e078520b8,0x7ca9221ae81e088,0x8c4f19c4b1c4472,0x64491249d2744b1,0xac2d134190641b0,0x441b04419044190,0x642b04419044190,0x6411084190441b0,0x458d044110ac190,0x18b2488b24b8b81,0xe8061d02e3e8b63,0xb80e168061580e1,0x180e168061d80e0,0xe8061d8060180e0,0x18060182e0180e1,0x280e0c806088060,0x28061e806028060,0xc8061e8061e8060,0x682e0780e1e8060,0x180601806018061,0x2018220180a0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x25c4727827229ae,0x1e44318c3f1dc3f,0x0640b0141b06019,0x014090ec0b0f409,0x01419014410f405,0x0441b0140501405,0x014050140507419,0x528bc1458d01405,0x3f8b6428b6488b2,0x1582e2282e1a036,0x1580e0180e16806,0x0182e0180e16806,0x0180e1e8061d806,0x08806018060182e,0x028060282e2481e,0x1e8060280602806,0x168060f8061e806,0x018061682e0780e,0x018220180601806,0x9f294a46ba0180a,0x6710c770fc7b12c,0x05124192846f10c,0x0502c050240502c,0x051043d014050ec,0x110140501405064,0x050141d0641102c,0x516340501405014,0xe22e92e2f94a2e0,0x62078600e9062e8,0x0e0b86a0b88a078,0x0e078620385a078,0x820387a0b80e078,0x0e0b80e0780e078,0x8a0782203812038,0x12038120b832078,0x3e0388203882038,0x1e0385a07862038,0x0e0380e0382e078,0x51ae80e0480e088,0x5c4b1ec4727ca72,0x447b1b4471c4472,0x24110241b124130,0x041902411024130,0x241902411024451,0x44080ac13044090,0x240902409064110,0x38be528ba5358d0,0x80400f8ba548b81,0xa82e2281e1881e1,0x880e1681e0382e1,0xe82e0381e0381e1,0x381e0381e2080e1,0x880e0480e0382e0,0x482e0c81e2281e0,0x080e2080e0480e0,0x681e1880e0f80e2,0x380e0b81e0780e1,0x3812038220380e0,0x20]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x2bc5522451229ae,0x1d46318c511a451,0x0dc310b4310dc63,0x0b4310f4310b431,0x06c410f4410f42d,0x08c3106c2d0f42d,0x0b41b0b41b09c37,0x448a25235d0f41b,0x338a6348a2398ae,0x168621b9363590a,0x168621686216862,0x118821e85a16892,0x0d85a0d85a0d892,0x168361386e11862,0x946ba1685a16836,0xaf15c731548914c,0x351c4811c471154,0x310d4310d4370d4,0x410dc310d4310d4,0x1f0dc450d41f114,0x350782d0d41f0c4,0x310c43107c3708c,0x2e2791628948d74,0xfe488ee288d2279,0x561685a1e856478,0x561585618856158,0x321d8321e876158,0x32188361d876158,0x560c8560c84a158,0x2c53251ae8760c8,0x5c512bc4f25c4f2,0xec350ac9924c972,0xac350ac2b0ac2d0,0x643d0ec2b0ac2b0,0x7c3b0ec2b0ec2b0,0xac190ac180bc350,0xa35d0ec190ac190,0x98a24b89e528aa4,0x595a4394a3d8a23,0x58561588a1585a1,0xf856158561586a1,0xd8560c8560c88a0,0x58301886a0f8761,0x585615832158321,0x21]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 2 (readPacked [0x22c5529453251ae,0x2302927c5322453,0x0b4310b4310b023,0x0b4350b4310b435,0x06c351043106c2d,0x0c41b0943d0f42d,0x0b41b0b41b0d41f,0x1783c183350b42d,0x128581583416834,0x0080e0083409834,0x0080e018020080e,0x0080e0180200802,0x008020080200802,0x00802008220080e,0x200802]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (appendSafe (chunkSafe Layer3.safe c6) (chunkSafe Layer3.safe c12))) (appendSafe (chunkSafe Layer3.safe c18) (appendSafe (chunkSafe Layer3.safe c24) (chunkSafe Layer3.safe c30))))
end Layer2
end Step130264Sens.B8
namespace Step130264Sens.B8
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x0542c0601c0f1ae,0x0142c0342c04430,0x0bc0d0200101806,0x01c030ac2901c03,0x01c030240303403,0x03c0300c0303403,0x00c030340701c03,0x0b8540d5c900c03,0x05854078540985c,0x0f83c0180a0f010,0x00816108161080a,0x0080a0f8020e80a,0x0f8020e8160080a,0x008160080a0080a,0x0080a1080207802,0x00802008160280a,0x038020780608802,0x0f8161780a0380a,0x018020180214802,0xc68020380201802,0x3c08c3e09c3c0aa,0x050780801c3c07c,0x0b0840b0ac0507c,0x0507c0107405004,0x0109c0b00405004,0x0b00405004050a4,0x0501c0100c01004,0x0100c0b034050ac,0x010a4010a40100c,0x010740507c0104c,0x010040102c05014,0x5d0040300407004,0x60148581605c1e3,0x140285810858128,0x0e0181e17812030,0x1a0180e01812018,0x1a0180e01856148,0x060881203806018,0x06018060680e038,0xe0350d83c6ba018,0x78210e0310e8330,0x8423084200380c0,0x841f0841f0841f0,0x84130ac2908c1f0,0x841307c1308c2b0,0x4c230542104c190,0xb078d741f07c1f0,0xa0621906e190721,0xe840090201104a1,0x08360d8360e84a0,0x384a0d8360d8361,0x284a0d84a0d81a1,0x68360682e108261,0x84a06836068360]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 2 (readPacked [0x0dc320ec380f1ae,0x050260a4340cc34,0x06c2b06c1d06816,0x06c1b06c2106c1b,0x0341b0342b04c1b,0x05c2104c250941b,0x06c0d06c0d06c0d,0x1d86c1e35d06c1b,0x1686c1a86c1c870,0x0e83e0e0340c054,0x0e83e0e8420e83e,0x1483e0783a0e842,0x1f84e1383a07842,0x0e81e108260f81c,0x20e83a0e81e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer2.safe c0) (chunkSafe Layer2.safe c6))
end Layer1
end Step130264Sens.B8
namespace Step130264Sens.B8
open Step130264Sens Step130264Sens.SixInputPrefix Step130264Sens.SixInputCompact Step130264Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x02c1203410039ae,0x0000401c1002410,0x01c0901c0901802,0x01c0b01c0901c0b,0x0040b03c0900407,0x024010140d03407,0x01c0101c0102c03,0x101c07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 8 4) := Layer0.safe 0 _ (by decide +kernel)
end Step130264Sens.B8

namespace Step130264Sens
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SixInputPrefix MorningSuffix
def witness : Circuit := ⟨[⟨.or, [0, 5]⟩,
  ⟨.not, [5]⟩,
  ⟨.or, [7, 2]⟩,
  ⟨.and, [7, 1]⟩,
  ⟨.and, [2, 3]⟩,
  ⟨.or, [10, 6]⟩,
  ⟨.or, [1, 4]⟩,
  ⟨.or, [3, 4]⟩,
  ⟨.and, [13, 11]⟩,
  ⟨.and, [8, 12]⟩,
  ⟨.not, [15]⟩,
  ⟨.or, [9, 16]⟩,
  ⟨.and, [17, 14]⟩], 18⟩
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085155307816548864 : Nat).testBit (tableIndex x)) 13 := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, witness]
theorem lower (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085155307816548864 : Nat).testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have eq : ∀ r : Fin 64, (1085155307816548864 : Nat).testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (eq i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  have fit : (b ≤ 10 ∧ u ≤ 2) ∨ (b ≤ 9 ∧ u ≤ 3) ∨ (b ≤ 8 ∧ u ≤ 4) := by omega
  rcases fit with fit | fit | fit
  · exact B10.final ⟨b,u,fit.1,fit.2,run⟩
  · exact B9.final ⟨b,u,fit.1,fit.2,run⟩
  · exact B8.final ⟨b,u,fit.1,fit.2,run⟩
end Step130264Sens

end PEqualNP.Outside.V_meta_130264__k13_aux

theorem PEqualNP.Outside.V_meta_130264__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085155307816548864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085155307816548864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_130264__k13_aux.Step130264Sens.upper, PEqualNP.Outside.V_meta_130264__k13_aux.Step130264Sens.lower⟩
