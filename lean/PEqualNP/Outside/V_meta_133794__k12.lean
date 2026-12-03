import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_133794__k12

namespace Core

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
def target : Nat := 6148915421931271934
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
  simp only [pass,ite_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,ite_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,ite_true]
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
      simp only [f,ar,aq,Bool.false_eq_true,ite_false,ite_true,zero_add]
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
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,ite_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,ite_false,zero_add]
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
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootClique : List Nat := [12297829382473034410,18374966859414961920,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 7 u).words rootClique (rootState 7 u).bin = true := by
      change Matrix.binateClique roots rootClique 7 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 4) (xs := [20, 21, 23]) run (by decide +kernel)
    have two : successiveDrops target 4 [20, 21, 23] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 8 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end MorningSuffix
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

end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0x14b,0x143,0xa7,0x147,0xf,0x1b,0x127,0x27,0x57,0x1755410,0x824b0c,0x1208004,0xb0d344,0x826984,0xab,0x1410008,0x283,0x1208010,0x130cb24,0xb26984,0x13,0x23,0x17,0x243,0x43,0xa3,0x1869208,0x153,0x130cb28,0x2904008,0xb3,0x12b,0x5b,0xb24830,0xb04010,0x1871410,0x33,0x2b,0x117,0x1755470,0x11b,0xb248a0,0x107,0x10f,0x8f,0x4f,0x213,0x1410080,0x203,0x10b,0x20b,0xb,0x193,0x13450c0,0x18b,0x183,0xcb,0x4b,0x6b,0x97,0x9b,0x87,0x93,0x83,0x8b,0x2f,0x103,0x7,0x47,0x33c9208,0xb29208,0x831410,0x8a2984,0x207,0x1208080,0x829208,0x2924828,0x113,0x123,0x63,0x53,0xb269a0,0x223,0x1755430,0x13471c0,0xc3,0xb092c0,0x29871c0,0xb26980,0x13c1208,0x13c1268,0xb0d3c0,0x1b69208,0x293,0x28b,0x24b,0x2987144,0x1345410,0x1355410,0xf36980,0xb24880,0x1345080,0x1b65410,0x31d1410,0xf35410,0x2b29208,0x31c1208,0x31c1410,0x3b69208,0x303,0xb69208,0x13c9208,0x37,0xf31410,0x1355208,0x73,0x1d,0x1655410,0x67,0x15,0xb35410]⟩
def extraWords : Array Nat := #[0x5555555555555555,0x3333333333333333,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff,0xffff0000ffff,0xffffffff,0xffffff00ffffff00,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xffffffff55555555,0xff000000ff0000,0xff00ffffff00ffff,0xaaaaaaaa,0xff000000ff,0x55555555,0x33333333,0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xffaaffaaffaaffaa,0xaa00aa00aa00aa00,0xffccffccffccffcc,0xaaaa0000aaaa0000,0xff000000ff000000,0xaaaaaaaa00000000,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xff00ff0000000000,0xffffffffffff0000,0xffff000000000000,0x5050505050505050,0xff55ff55ff55ff55,0x5500550055005500,0x5555000055550000,0x5555555500000000,0xaaaaffffaaaaffff,0xffffffff0000ffff,0x55005500550055,0xffffaa00ffffaa00,0x5555ffff5555ffff,0xaaaaaa00aaaaaa00,0xfffffffffafafafa,0xeeeeeeeecccccccc,0xffffffffeeeeeeee,0xaaaaaaaa88888888,0xfffffffffcfcfcfc,0xffccffcccccccccc,0xffffff00ffff0000,0xffff,0xffffaaaaaaaaaaaa,0xffffff00ff00ff00,0xdcdcdcdcdcdcdcdc,0xffffffff50505050,0x5454545454545454,0x5555550055555500,0xff55ff55ff00ff00,0x55ff000055ff,0xaaaaaaffaaaaaaff,0x555555ff555555ff,0x50505050,0x5555555577777777,0x555555555555,0xffffffffdcdcdcdc,0x5555555554545454,0xccccccccdcdcdcdc]
def p8u3d0 := pageBank extraWords 11 1 8 #[0xff]
def p8u3d1 := pageBank extraWords 10 12 12 #[0x9f78ff7bf6fe67e5be4fe4de3ee2f61fe1fa]
def p8u3d2 := pageBank extraWords 9 33 21 #[0x405cf480f9a007dce03ae8017b380ada403ed001fa0057f3806f840dfa204fd900f95007e9c0374001fd,0x9043b803ff801d7d206768033f0037f9c0c7cc0d7e902db4016f80197ce049e005df2016f6409ad004de,0x10f6]
def p8u3d3 := pageBank extraWords 8 18 30 #[0x904014d80000ebd90401158018049d90400d9a410017200083af6402067500003ff5c02049d00082ef40020df900083ae401201f5004007e400e01bd,0x4041d80120f76]
def p8u3d4 := pageBank extraWords 7 2 30 #[0x483dd64100171]
def p9u2d0 := pageBank extraWords 11 1 8 #[0xfe]
def p9u2d1 := pageBank extraWords 10 21 13 #[0x4ff27db3fc8fec7f1ff8f7d7feb7f57fa9fd3ee97747f8bfa1fd,0x1efeeff73fb7fdaee]
def p9u2d2 := pageBank extraWords 9 78 23 #[0x2803fac007f4700fe8e01bd0045fab007f5500fea801fd5003f20887f6000fea601ed4803da9007a410ff6a201f9,0x4bfa3816f5702de800cfd0049faf007f5d00feb801fd6c03fad007b4900fe9201f56403fa4007f4800fc8223fd,0x1d7a00a3f4013df0e149e004dfa484f98809f70e13ae2425cc404bb8709572812ee2423ec3846f8902fa9005fd,0x6811dc4823d89043f1208762032fc403ff4007fe8029fe001dfad81e79a03d71207be240f6c401ef8714df0e0ebd,0x19ef0032fe0063fa00c2f8017fb002dfeb813cc48b7dac04fb121e766c12ecd02798015fb5408ee]
def p9u2d3 := pageBank extraWords 8 111 32 #[0x36ed242401e5202401e91c2401ad502401e9242401e1282401e91c2401a9802401e924021fe520021fe9006a01ed1c021fad006801e5242201f11c2201b9,0x7001dd001001f9201401796c0e019d680e01ad240e01bd240e01b5200e01b9000e37bd004e01bd1c28019d1c2801991c02219d242601e5202601e91c2601ad,0x6001bd005e01f5b81201e5b01201f1243c01756c120175681201e5005601f52410017520320179a81001e9681001e9241001f1241001792410017124022375,0x240e13a6200e13ae00260ead2410126600240fed00240ead1c28128e002426ed240e11b600220ebd2410057500122575005205bd000e0c9d006601dd006401f9,0xe3bbd00520ebd000e3abd00360e9d00340ead00120ebd00120eb500100ebd00180e9d00740ebd000039bd00280e9d000e269d00262de62410136600260fed,0x540fed24100f7500340fed00120ff500120f7d00120f75001e3ced00003bfd000e2dbeb81207a6240e2db6b01207b66c1207162410073e24100736000e0fbd,0x3efd00003dfd005c2de600123df500123356001232766c5c09666c122d766c5809766812086600102d7ab812086624102d72a812086600102b76]
def p9u2d4 := pageBank extraWords 7 72 41 #[0xb0120700d8b609038045490401c027248200e013124101300b09207098069480384c035200001236e524101200b08e1409006249040043ec200206a016900003f00f280081a007840038d0034a481c2201b1,0x2812074680070909a340048441d6a000018299d0000092072800919805540048c802e2d8b81201656c580900b8800815805c5a0482002c37024100161a8120800b080091c0055400482002e370240e01a5,0x2d075e802e0483a940048b41d6a00b0120eb5003609070a800904038f40048201c6a0000263de500101316b100090983d9400384c5b4c48200e1326000e1307d680090983a9400404c1d5a0024240f65,0x340907b2802e0483d9400483c78ca00006a0f6d00004107f28000038f6f401701c5b4c00240e3db56c5c0903833609038b459b160240e2c00200e2d3ab8120803931208038b4c800481c1e7a00240e0f35,0x2e1ef28000048f9d400d8b85acc006c123d750000081ebc802e040b5880048207ae200a8120f65]
def p9u2d5 := pageBank extraWords 6 32 50 #[0x816838e4017024100e2500120816838c4000020263d61000007098f69400401c262d220012070983c9400004c5a0ea5001208098389400006c1240650000090390295b170240e01056c58090380446e048200e012124100709804840000fc100161,0x1b170f5940000b8103d610000001f83d940000b80e3da500362e038b41800d8240e3d15000008038f4e40170200e2d22001208038f4c40170240e0f250000001e83af00000b85a0ea50000091e83ad000d8b8120e05003609168385400d8b0120e15]
def p9u2d6 := pageBank extraWords 5 12 41 #[0x6c5c071e82dc08038f4840170f41d48d8b85a0e056c123d070a00081e838e2e040b41c4248207a0e30200e131e9080131e83a908098b41c42d8240e4005]
def p9u2d7 := pageBank extraWords 4 3 41 #[0x362e1e83812e040f41c40404c7a0e20]
namespace Cp8u3d4
def R := chunk book p8u3d4 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u3d4 i n := chunkSafe noNext ok
theorem c0 : R 0 2 0x2148560e8fe408f6158560781c3242d19c291ec8919ca112c7f0a064 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp8u3d4
namespace Cp8u3d3
def R := chunk book p8u3d3 p8u3d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u3d3 i n := chunkSafe Cp8u3d4.safe ok
theorem c0 : R 0 4 0x2058160581605816258ce4089214892058160589605892248160581205896319022489205892059364289231892152e50a42b0a42b0a42b1fc2903c290a80112c3112c29214550b4630b455154631540f03c2b0b44b0ac0b0394a812028120480e3380a0880e198c6058ce14854008c6338ce15850694290a4850b46702c670a4090a4090b4090a40902c2b02c092142d024290240b0ac0b024552146321140 = true := by decide +kernel
theorem c4 : R 4 4 0x852158600185a158ce148520581a0581218852008560e80e00806168587342b2144b0a4490a4290ac0b0ac0b0ac312144b02c2b02c490c44902c632149b214490ac4b0b42b1240b12154856428961489214896188960589205856058521590a25816158162486224816158c64293642892318924d2a90a42b0b44919c290a40b0240b024310ac0101c29014010c42d0b0d2 = true := by decide +kernel
theorem c8 : R 8 4 0x20585233902398ce3f85215966158461588a4288615846159646442d19c291ec8919ca112c7f0a42b07c2b05c2b064850942b08c2b2c8dc8561590a2585224852258161581624862248161485642896058560589218892058c6429364289215892152a90ac310ac310ac032048518c4b26c4b0c46318c9b18c2b1cc730c44b28431124730c4310c47303c310c0032815e = true := by decide +kernel
theorem c12 : R 12 4 0x8961485639852408fe158625b8620c90a5a862228620c8565919102c0b02c0b02c0b12c67204490a44902c0b02c4b02c4902c0b02c0902c4b18c811240b02c4902c9b2144918c490a9728124390e4090e3e8fe438ce1c8ce128ce5a90e2190e1290a5919102c0b02c0b02c4b19c81124291240b02c0b02c6302c9b02c4902c4912c632044902c0b1240b26c851240b1240b12972 = true := by decide +kernel
theorem c16 : R 16 2 0x204812439064390e338564383e4396e43872439664383e15964644290ac1d1fc811ec2b0ac0f03c3107c31064850943108c3105c2b2c8dc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16))))
end Cp8u3d3
namespace Cp8u3d2
def R := chunk book p8u3d2 p8u3d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u3d2 i n := chunkSafe Cp8u3d3.safe ok
theorem c0 : R 0 4 0x85a168aa1681e16812158521685a1681e3d9120785a04896258522a8aa3d81e168c61681e168c62a8960581e2582a2582e258323182e2582c02824eb409024090146701c05014070ac670a48102c670ac290a0090a4910a4190a4170a4170c4150a48a4da048120481204812048121690e3d81633812048aa04852048120485a0481605812168aa3d816058123190a058360500e0582e0591e3182800918e64290a4290a42100c33084300142b0b42800c2b02c2922c290a0010842f0842f0842d0bc0d0840b0bc0d0842f084290ac2d0a4090ac0b0a4090842100c2101c2101c0301421004030742101c2101c2100c210042100aa8 = true := by decide +kernel
theorem c4 : R 4 4 0x81204812028ce0380a0280e158c6058ce148c6338ce158ce148261492a148321484a148461883e1482ca54290a4850b46702c670a4090a4090b4090a40902c2b02c092142d024290240b0ac0b02455214632142b09c2a04c2a0342b23c61259a490e4390e438aa158f6448aa188fc0889618896148561389218892148564a8562581624816158522581624816158523f8960585605892188920584218806109023f8fa3f84243806148561501215896168561501e158920557921c2b0ac6112c29124290ac290ac2b0a80d12c0b1240b0ac3002c2924c9324c8712c3112c0b0ac0b124311240b0ac0b1844b02c2b02c490c44902c21084651845d184210a42b1240b0ac4b0b42b1240b0ac4902a9e = true := by decide +kernel
theorem c8 : R 8 4 0x8120e812048024383a208060e90e2a90e338524390e338ce0f8ce0f8ce1d8ce1c8ce1a90e0f86209281024090240902409024090b48702c8122409024870249b024090242d0240902c090b4090240b02c632146302c9702c9902c1f02c9725c1518c8c7321485614856148563f852078521502a2586225852428aa168c6168aa2a8c62a81e078561689615816078620f860088620c8c2128621135d024050240901c670141101c3318c0b19c290a81518c6719c2b0a42905c2909c29064290942908c3107c290495e = true := by decide +kernel
theorem c12 : R 12 4 0x89224892508523e93e1593e2493e249424d8fa4f8922493e2493e248924e90a4f8924f9364f8925093e4d93e2993e2193a1c84a0b892098900c39902c0b18c0b0ac291240b0240b02c0b12c811cc490a0171240b0246318c8126c0b1240b26c631240b1244b0b4490d44911c491149b10c2305c4b049d68160e816058021986e3383a088521502e4d8563385233852158461588e1588a158861886a1584614824a540b02c0b02c0b12c67204490a44902c0918c0b0ac0b1240b12c0b1240b02c4902c9b2149b02c091244b0b44923c4910c4908c9b25c8f23c0b231cc = true := by decide +kernel
theorem c16 : R 16 4 0x20581605816058963390224852248160581625816248920581604816258c6408920581624816059364289231892318922f89212892119360f0160b8160c3d51240b1244912449124a10a49b27c2b27c491240b27c491245112451284511240b27c9f1244927c9f1240b120192845d26c9f1244927c691246d27c492946127c691240b27c4927c492844b27ca127c491201d27c48aa204812048120490e439360481204812048120485a43036058163181204936049363e8c6168120481604936318161c816128162785a2184a0b8c6093ad02c5915c871645b15c7b1240b21c872181b154870ac8721c670946728c6713c8710c870e487094290494a = true := by decide +kernel
theorem c20 : R 20 4 0x231896398960586215942258e6408e639896059421503e50896258e62593631936318f6508e6259423994231942579425693627942228320c896093ad02c0b1b4291c4751b4ab1a40b0a42b0c01f26c2b19c310a42b0642b2a42b13c2b1147f0ec2b064290494a8120481204812048121690e3d81633812048122a812318120481216812058160485a2a8f605812048c64281635816098140c816228c61d8320c39902c0b02c0b02c4b19c81124291240b0240b02c6302c2b02c4902c4912c632044902c0b1240b26c851240b1244b0b44917c4929c4908c9b0780d05c0b231ea = true := by decide +kernel
theorem c24 : R 24 4 0x8122d812048b2148b6418b24485215852188521590e338524d856588565485651856238fe0f85613852092a90a42b0b42919c290a40b0240b024310a40101c29014010c42b17c2b0642b0942b11c7f07c2a024292294a812048120490e0489204812048120485a048120581604812048121681204816058121690e0585a058562585a2985a2f85a4785a4b84e0d816463990ac0b0240b0247f0ac311e4590ac5b19c791fc4b03c311ac3114c3111c8507c312442b04c2b25136 = true := by decide +kernel
theorem c28 : R 28 4 0x85a338523d912338fe1485411854108540f9080d8540b8540a1910a42b0c0210b42b19c290a40b0340b024310a4010ac1d01c0100c2d0b42b2c42b0642b0942b08c7f07c2b05c29049728160581605816058963390224852248160581625816248160581604816258c64089205816248164d90a248c624856248a62494e248864d9300900e05918f544b12c6312c7312c0b0c42b2841d1046318c811cc4b26c4b2844b12c7312c9b18c9b12c2d2847312ca1124730c47303ca107ca12b49b094a11181105c4b049f4 = true := by decide +kernel
theorem c32 : R 32 1 0x409024090240902409024090b48608c4b0448302409024090242d0240b024090242d0240b0242d0240902c0b1cc310c42d07c2d2bc2d0e42d0d41f0544b049f4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (appendSafe (cs c28) (cs c32)))))
end Cp8u3d2
namespace Cp8u3d1
def R := chunk book p8u3d1 p8u3d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u3d1 i n := chunkSafe Cp8u3d2.safe ok
theorem c0 : R 0 4 0x20581605816008940e8900d86e0e822058140c8021f8921f86e1f802058920586e1f86e0186e0080a1b8020288e2386e228462186e1a8460b802093ad02409024090041d1042c05c0b0741102408054010fc2d0fc370fc010fc2d0240b0fc370041d0dc3d004030041f07c370ec1f0e4370d41f05401049d68521485214842018661086009856168500885605850078521401a1085e1085e1085a1781a108161781a1085e108521585a1481215816148121084201842038420380602842008060e8420384203842018420084201016138420c01212842118420f619024090240901c050440703807028050240800c07034070340b03407034070240b0240701c050041d01c0100c1706c010641705c0105c0105001049d6 = true := by decide +kernel
theorem c4 : R 4 4 0x204810198b22d8b22d85a2d816048b22d8b20485a04816048b22c8b63b8b22d8f2208b23b8f63c88205062258ee358be298ee238ee0f84e0d826093ad02c0b1b4711d46d1c82f1202d1240b1b4011b40b1240b1240a0ac6d1b4711a46d1c4691b4691bc691b46912c191a82513c69114690ec1906401049d681605816048160581605816258ce318921489205816048160581605814148160589605892058920589013816048162b8162b8962b816048922481605896328c6248160589200816038ba30892008160489205896168922f89012892118ba0f0120b6190240915c5916c57020230b02102c0b15c5715c57154571201f02c5715c59134571645115c4d154510244912c2514c5113c4d10c4d0e42505c13049d6 = true := by decide +kernel
theorem c8 : R 8 4 0x21685a2a85a0785a048561485a1685a078f64481e16812258501f8aa2a8f60785a3185a0785a318aa2581e16894208941c894178c4118940e024033ad024050240901c670141101c3319c290a83f18c2919c2b19c280f4280dc280b4280842806c3005c280414a8120481204812048120485a438f6058ce048122a812148120481216812058120485a2a8f605812048c642814198141d814148140c8c40a0180139902c0902c0902c0902c0902c5902c0b16c8312c591cc4b1c839124490a03702c0b02c0b02c4b02c4902c4902c0b0240b02c4b02c4902c4902c0b0244b204731240b02c49004490740b01c7d1fc7d0042d0740b0242a0d44b0b449064490944911c7d0780b05b2a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c4) (cs c8)))
end Cp8u3d1
namespace Cp8u3d0
def R := chunk book p8u3d0 p8u3d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u3d0 i n := chunkSafe Cp8u3d1.safe ok
theorem c0 : R 0 1 0x1024090240901c050440703817028150240804c07034070340b03407034070240b0240701c0500407014010081003c000300a0240001c0001002001d6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp8u3d0
theorem close8u3 : ¬Possible full target (MorningSuffix.rootState 8 3) := Cp8u3d0.safe 0 _ (by decide +kernel)
namespace Cp9u2d7
def R := chunk book p9u2d7 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u2d7 i n := chunkSafe noNext ok
theorem c0 : R 0 3 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u2d7
namespace Cp9u2d6
def R := chunk book p9u2d6 p9u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u2d6 i n := chunkSafe Cp9u2d7.safe ok
theorem c0 : R 0 4 0x5000028000150b00a = true := by decide +kernel
theorem c4 : R 4 4 0x805000028010140080a = true := by decide +kernel
theorem c8 : R 8 4 0x20140080a008010280100a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c4) (cs c8)))
end Cp9u2d6
namespace Cp9u2d5
def R := chunk book p9u2d5 p9u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u2d5 i n := chunkSafe Cp9u2d6.safe ok
theorem c0 : R 0 4 0x9a2430293bc0f2181e9120702921c6719c672240f12c0b0c05a = true := by decide +kernel
theorem c4 : R 4 4 0x8e4018940f40e00014910009dc0f4873c486004172303c = true := by decide +kernel
theorem c8 : R 8 4 0xc0202905803394960183282e4402800c720101e = true := by decide +kernel
theorem c12 : R 12 4 0x4060291280b1981e0140402919ca1128070a032 = true := by decide +kernel
theorem c16 : R 16 4 0x901c0403d19c6719c67198111984689408894070511980a = true := by decide +kernel
theorem c20 : R 20 4 0x280402922416050060080a01002c4a04828 = true := by decide +kernel
theorem c24 : R 24 4 0x9ca4b0220b02c1943005c4a0382800c0602925c1602ce405032 = true := by decide +kernel
theorem c28 : R 28 4 0xb01519c6719c670a4670a01414214852148e6188e64485a160b4058140481e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (cs c28))))
end Cp9u2d5
namespace Cp9u2d4
def R := chunk book p9u2d4 p9u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u2d4 i n := chunkSafe Cp9u2d5.safe ok
theorem c0 : R 0 4 0x214852148ce148ce14862168ce1400205856058ce3f8f63d9023d8f63d9023d1f502411024091eca12040b19c280048119c66232148fe168ce058ce14812148121585a048520481615816048f63f9023f1cd024312181e = true := by decide +kernel
theorem c4 : R 4 4 0x85a338521486233942258fe148503746719c7f19c670cc811fc0b028648ce148ce14002408e650892338fc37409024092040b19c280048119864 = true := by decide +kernel
theorem c8 : R 8 4 0x216852088ce148523d9123d8ce5089401850464172343000c6721c6721c6616a449123d0041442b02467024811cc2912c8719c2d0b078 = true := by decide +kernel
theorem c12 : R 12 4 0x90c030291fc3103c3103c311fcd1038090580738c8d0c4890c489224890c40f1cc3112c884123d9100103d2180538c7b0c48903c312ac811fc7f1f882 = true := by decide +kernel
theorem c16 : R 16 4 0x8ce3385225812338ce1589605860374290ac290ac291fc7b0b4810b47f2247f1ec0f03c2b0b44b0ac0b038dc85a338523d91233942258fe140c92180b05c8c0200519c871985a = true := by decide +kernel
theorem c20 : R 20 4 0x85a759124300c194672040b19c2b0a42a11a338123389614896048ce4481e258161810521c6719c6719c293a40919c8319c6721c8712c0a010aa = true := by decide +kernel
theorem c24 : R 24 4 0x2158ce0485204850068ce149d21590c058120412d0ac310ac310ac7f1fc7b1fc7b1ec8920489224890c40f1cc3112c88372438ce148f63d8ce508963f942140dd21cc52180d05cb8024872185a = true := by decide +kernel
theorem c28 : R 28 4 0x852148fe148fe140790a47f19c290a47f1ec7a142058623303d0a4291fc670a40b0a40b0a47f02429024291f896 = true := by decide +kernel
theorem c32 : R 32 4 0x9902408fc144811981119c671cc4b2046603c8119c6721c67198a08e639900070510a42b0747f0ac7f0ac0f0385a = true := by decide +kernel
theorem c36 : R 36 4 0x23302a148560b8560c9ca128561a8540c1050a42b0c4170742a04c811ec2b2042b0b40f0389602a44928089ca4b82c0b0a12201503c8c0480f3148e0085a = true := by decide +kernel
theorem c40 : R 40 4 0x23989639896188962594225896398cc12044109423394239896508e6508607848007c72038288cc0e036188e625862408fe3f8fe3f8fc414290a42a06431040170ac1d0ac2b0a878 = true := by decide +kernel
theorem c44 : R 44 4 0xf90205022058141508d19c671982919c67198240746719c871988205011036339024004c2346608014 = true := by decide +kernel
theorem c48 : R 48 4 0x2070624391e460580e988020b40c4970581b2cc8e0b84682c099000f02d05c811fc811fc7f1ec7f1fc7b1e878 = true := by decide +kernel
theorem c52 : R 52 4 0x90e4390e4390e4306e3398a3391e3391a330480482c5540e0dc0f04c9608c8f0583416a43826469181091c0308c0541607cdf23c960c846 = true := by decide +kernel
theorem c56 : R 56 4 0x2148541d85a158ce14852058ee05812408661685850033028170282a0c81b0620792e460527282c1c0b40e0340bc812048009846 = true := by decide +kernel
theorem c60 : R 60 4 0x852168520585614882188e64485a160f10a4290a42919c2b0b4290ac17104280b46721c2d0b0aa8563e852150763f8fa4089625856158b4414290a83b0b41d0a40b0242d0b064 = true := by decide +kernel
theorem c64 : R 64 4 0x214852198e41985615032158543246719c660c4293942905c29064e5094280f08c852338501e852158ce1485417850374290a42b0a4410c4290c42d0b064 = true := by decide +kernel
theorem c68 : R 68 4 0x85214852148561407e338501e85641072148504b4290ac811fced2047b0ac2b03c0e1b81b9ca728327282c1f08d1f83e0d4891c832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (cs c12))) (appendSafe (appendSafe (cs c16) (cs c20)) (appendSafe (cs c24) (appendSafe (cs c28) (cs c32))))) (appendSafe (appendSafe (appendSafe (cs c36) (cs c40)) (appendSafe (cs c44) (cs c48))) (appendSafe (appendSafe (cs c52) (cs c56)) (appendSafe (cs c60) (appendSafe (cs c64) (cs c68))))))
end Cp9u2d4
namespace Cp9u2d3
def R := chunk book p9u2d3 p9u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u2d3 i n := chunkSafe Cp9u2d4.safe ok
theorem c0 : R 0 4 0x21590a2585224852148560585605896058560589218892058c6429364290a1500614852042450a4290a4290ac2a01c2b0b4280142b02c2922c290a00300c9d00c2d2740900c0b274090ac290ac2d0a4090ac0b0a40900c7b00c3300c8100c327321481e1881214856158563f85207806148600081e168aa1681e0785616856258948247f1fc091f80102409214850240921409154851ec852149b18c9b210dc = true := by decide +kernel
theorem c4 : R 4 4 0x812198ce3390a4e812338ce338ce0480e338960590a058145f42b0a42b0a4290a8070ac7f12c290a80b12431124290a48518c6326c6318c6326c630ac2b0b12c8160e816058c6199362486e3386608852150164d852338500485215850021e10a42a01c2d19c330440b00c0b19c290a4290b4670a00902c2b02c670a42d0240b0242d0240b024870ac670a95e = true := by decide +kernel
theorem c8 : R 8 4 0x812338ce428ce068ce3301a0181a0393a018c6338063390a058146942d0b4870b40f0b4090ac290b42d0b40f1ec8903c2d0244b12c29154551ec0f0b42b0b4550b4672142b0b40a57a4e8122a866338ce0480e158ce148c6148ce158ce14155024090240902409024090b4871ec0b19c09024550242902409024091545518c8119c551547b0a40902c632115e = true := by decide +kernel
theorem c12 : R 12 4 0x23190231902318cc0886215936339ae318c6408c63193631936318c63193631936319363e8063e9363180a408220180a0230d0a42b0a42b0a42b1fc2903c290a80f12c3112c292142b0b42b0b487214672142b0ac0a4623380a2a8ce018ce028220386631816338ce14854078c6338ce158ce141cd0a4292142d19c0b19c29024290245519c28034630ac8119c850a42b02c55214632110e = true := by decide +kernel
theorem c16 : R 16 4 0x856428561485614852158c6158c642896318564089218892318c6429364285214810874030a42b0c4170a42b0a42b2e42b1fc9f0a40f0a42a05c4b0c44b0a01521c2d19c2d21c8719c8721c0f0ac2d19c2a0440e61a2a80a2a8f62a852028221580e028664e8e6148521502e4e85409856151cd1fc7e0548604c6734c85214552145521455154851ec632148115455154851ec6321481154552147b214632148523172 = true := by decide +kernel
theorem c20 : R 20 4 0x8521490a338164385604812148120585605812428121481205812428162a812042090a4292142d19c0b19c290a429024290242d024290240b0ac0b024850b4090a40902c2b02c091548518c84552148524285a33816338521481214812148560590a168ce1401a05856058ce2a90a319088c4090240902409024090242d21c7b02c67024090240902455024290240902409154090a40902c2d1547b02c0b19c632117c = true := by decide +kernel
theorem c24 : R 24 4 0x23f85a04852048161581604852148fe168ce058ce1481214812168121481205856058123d8fe408fca047f05c7f2148d1f81b19c871981521c672180119c8c2a81082c0f9c64690a3f8fc0e8fe2a90a420323190a4090a428aa428aa2a8aa428f63190a408aa2a8aa428f63190a408a8be4550240919c090240919c09024551fc6302c6719c672101a0646319c670a0130a104 = true := by decide +kernel
theorem c28 : R 28 4 0x2148561804a168ce058ce1485a0481604852048520486216812148120585605812448623986096409014090240719c05044070cc6302c670a42a08c6319c670ac2834a338ce028ce318163385633856140dd0a42902429024290acd1024290a47f1f81d0b46702c670a4090a4091fc2d024290240b0ac0b0247b1fc811f95e = true := by decide +kernel
theorem c32 : R 32 4 0x85a148ce148aa168aa3d81e3385a048fa25852148563f85633850158fa159421490a1423103c2b014290ac2b1547b0a42b01c290cc7206c2b0a42b0a42b0ac2a05c2b0ac2a4121485a148521490a148561405215826148523d852428fe448561404e159422590a420321585215852158524290a150161530d0ac310ac310ac8518c4b26c4b0c431214632146321430094731cc3112ca10c4491cc310ac2a08936 = true := by decide +kernel
theorem c36 : R 36 4 0x8561485614856148563f852158622590a15852158524290a4290a158561501e15856598549142926c4b0a4310a42b0c4280b43119c6620a148ce14902338223d8ce02942408163385013902338cc5a4090446704429204292040904409024052848102c670a02b20467198dc = true := by decide +kernel
theorem c40 : R 40 4 0x214856148561490a2a85a3185a3f9081a852078521506625862258522a8aa318aa0781e1585a258560581caa42b2147f2247f2247f214132247e0c4160bc132e47f1f81d1ec7b2047b1ec7f2247b2047b1fc891ec7b1fc892047f1cc7a61a1485a0485204816158160485233852338521885a338501581615816338fe3d812408123d8f6408f4a04290ac2d19c280b40b0ac0b19c290b40902c090b40902c090c42d024290240b0ac0b024310c4310a940 = true := by decide +kernel
theorem c44 : R 44 4 0x8fa14856168ce058ce1485a048160485a0481604862168121481205856058122a862318609142b27c2903c2912c290c4890b4730b4291542918c29224891cc8903c0f0ac2d12c2b02c0e48a148521481214812148541b812148560b8ce148ce1497214062168ce1405205856058cc1090e048ce0490e438ce432e50b42d1542d03c670b4090a42b19c290a4280bc670a81f0a0be = true := by decide +kernel
theorem c48 : R 48 4 0x21585642852248ce14816158920585638852150724281615816348da158e2428d2408921589215894a04090240902409024090242d21c7b02c67024090240902455024280e409024090245502463024090b4551ec0b0240918c8461a3e852188fc1a85a3381633852148121481216812058123f85a048520481615816048f63f9023f26d0246719c290a83320409034090240719c0d1dc072748102c672042b0a0e6 = true := by decide +kernel
theorem c52 : R 52 4 0x2048624391a460760991e460003247f1fc0b1f83b02c0b214852140b18c85204852144902c9b26c85210dc896158561485615852158c6408564085215852318f64290a18856188564290a1585615856152590b42d0b42d0b42d1542d03c2d0242b0a42d0b42d1547b2240f0b44b1547b154551ec0f0b4632042d03c2d18c5512c0f0b186 = true := by decide +kernel
theorem c56 : R 56 4 0x214852158602085a158ce148521481a318ce188061583a038020185a161cd02c0b02c0b02c0b12c67204490a44902c0b02c6318c9b0a03f02c0902c6318c811240b26c85124631242b0295e8ce338fe338ce3f8522f8501f8501e8524790a4b850061690a48502c670a4280f429034291542b19c292140301c0100c55150d2 = true := by decide +kernel
theorem c60 : R 60 4 0x2438f6430963d90e4481e3d90c2490e4390e3391a3391a3308a3398a3391c0a82c824892247a120472c0433148f230121ba31902398c6408e6318cc2285021936338c6408c6318c64d8c6408c63d9024d8c640936319363e90a4d8c640936422e50b4670a4290c4671fc2b2cc2a1042b064850942b08c2a038be = true := by decide +kernel
theorem c64 : R 64 4 0x205816058160589633902248522481604816058c60585605816248160589631902248501e89205936428923185616858be4290a42a13c2d0ac1012c2b0742b0c4950c419394250c4350c4170c05039a16852088ce14854278f6448f633092148566f854268560c98a12856238540b1f50ac2b0c04d2247f0ac3011c63034631543118c31204070c40100c310cc89220fa = true := by decide +kernel
theorem c68 : R 68 4 0x2058160581605816258ce40892148920581605816318164d8160589631902248160589205936428923189205854b442b0ac8512c810a44902c2b02c0b0ac0b0a42b2144902c0b0ac0b26c0b2144b12904816058160581605896339022485224816058162581624816058920581205896319022481605892059364289231892152f902c0b02c0b02c0b12c67204490a44902c0b02c6302c4902c0b12c63204490a03f1240b26c85124631242b0295e = true := by decide +kernel
theorem c72 : R 72 4 0x205816258e63989205816248160581605896338e6248522481605896058920581605812058fa3f89240892152bd02c0b02c672047217c7f1246719c811cc6718c621546718c6319c8719c6319c66114670a03b26c6650231902318cc2e0b42c936338c6408e6390ae3190239936420a64d8c6408c63193631902318f640936319024d8c64d908be40b0a40b02c0b0a40b02c631fc49204290a4841505326c2b0a42919c2810c290a104 = true := by decide +kernel
theorem c76 : R 76 4 0x85214852428ce0590e04852148560485204816158160490a0485204816158160490a318aa058149b42b0ac850a44919c2902c2b02c4902c2b02c290a8392140b0ac0b1240b0ac0b2149b18c490ac2b0a9408521490a168f6338521585604816048520481214812428160481214812318124220902c0b12c0b0ac0b02c4902c0b02c0b02c4b19c731c857124291240b02c4b204731240b02c4902c7d1fc49204490a972 = true := by decide +kernel
theorem c80 : R 80 4 0x912079124481e4481e1881e0790e07912430dc360d6449121891239912078e60991a4b8e42b8e64703a0b2a91e8692204923062154df23c8c0686e90c330ca3d8624481e188fe3f8fe4692e420c2420a6429664291e42030734290a429210621842d0ac670a42918c090a40b0ac0b020470a40b0ac0b024632142d0b118 = true := by decide +kernel
theorem c84 : R 84 4 0xd23d81025812049282f8264792e0b0e84148721c872187321c872186e19c8719c8f19c8d19c8d1985d19cc408416398390d83290e3d8f64b9182d8264782c381052186b2348d2305904c8e0785a = true := by decide +kernel
theorem c88 : R 88 4 0x2158623f82e0086031862158c6188562a862188602686218862188021883a189124421d0ac2b2142b0c42a1f43105c2b0c41d0ac85210610c42b0c42b0c4810ac310ac85214852147b0c430104301ec310c40f03986856180f62586214856148543c8562487e248164d806188543b89625856158587d4290a4292146702c870a4290242902c2b024090a40b0ac0d214090a4090042b07407214012240b02940 = true := by decide +kernel
theorem c92 : R 92 4 0x2158521583a148544085a158ce14852148ee408ce0e866168586442b0ac290ac2b0a42b0ac851fc310a42a204850ac29214850ac2b0acb30ac2b0aca043a1585a148161583a08852150fe1685633852148163b8160483a1985a161cd0a42b12c290ac2b0c47f0c4290a87f03c310ac290ac8518c2d18c550ac4b0ac0b03c0f03922 = true := by decide +kernel
theorem c96 : R 96 4 0x2438ce338ce338ce048ce418ce1410a4390c3385262852598503e8520c98a128501421d0a4670a085198650a42b2cc2b05c2b064b30942b08c2a208be8ce048ce33856188521185259850408520c8fe128501316919c670ac670ac2925429064290942908c3137c280b0aa = true := by decide +kernel
theorem c100 : R 100 4 0x244114368e6448260f8320988e0b1103c42d224861ac132e4b9064131182e1ba33812338963381233912078621488e1483e140fe148323f84a140546e4290a0690ac2a13c2b0ac3105c31064df0943108c3107c30218c8 = true := by decide +kernel
theorem c104 : R 104 4 0x8521511e1485615862151121485215106258622585838896168c62a856258560581e158549147b03c8903c8903c2d0c42b1ec7b2248903c7f1ec8922481224732240f1cc1f204251cc191cc460d41652a438ce148f63d8ce3f9ce1485659854468560c90a1285611854191a521c0921c8721c8721c8622c872186f19c6731467314672e4670646731031058fa = true := by decide +kernel
theorem c108 : R 108 3 0x4290ac302342d004670a42d02c0d02c090c4290042b07407004030b42c39a1585615860438163f8083a8020481604862180a2188021883a038621880218812188608c4290a4290a08b19c28214090a4821cc2b3942b3942b064e50942b05c2a238f0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (appendSafe (cs c12) (cs c16)) (appendSafe (cs c20) (cs c24)))) (appendSafe (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))) (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (cs c52))))) (appendSafe (appendSafe (appendSafe (cs c56) (appendSafe (cs c60) (cs c64))) (appendSafe (appendSafe (cs c68) (cs c72)) (appendSafe (cs c76) (cs c80)))) (appendSafe (appendSafe (cs c84) (appendSafe (cs c88) (cs c92))) (appendSafe (appendSafe (cs c96) (cs c100)) (appendSafe (cs c104) (cs c108))))))
end Cp9u2d3
namespace Cp9u2d2
def R := chunk book p9u2d2 p9u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u2d2 i n := chunkSafe Cp9u2d3.safe ok
theorem c0 : R 0 4 0x2148521485214806198421803a1585a14036158161499e148500c84217842178420185e068420185e0685217842148562a8500b856318526684210806108060183a1080e1080610802108052c40902409024090141101c0e0540a04c090201101c0d01c0d00c0d0240d01c0f1880f01c07014030141d0040257a1585615856108600686225854058622485645842150121585403842178422585e058422485e058421784215862258560586224856058421584231842018424d84201842108060100a1080601809364310c47f2142100c331fc0900c330843000c7f0c461180010842f084070bc0d0842f0842f0842f184090bc0d0843118461084070840700c050842100c2100c2108437004210dc2100a44 = true := by decide +kernel
theorem c4 : R 4 4 0x204812048120481204812048120485a438aa058ce048120481a0481204810148120485a0481604812038120692603812068520481604812498121481204812169262a816058ce328c12242b1842b0a42b0a4210a42b0a8270ac650ac650ac2f0ac0312c3112c290a42b02c6112c650ac631243112465084211946117461084210a429021cc85201852148c2168ce058ce17852148521681205812148420185e1085214856168520485204852158163085a33850078161581633926308ca303990c4311fc851fc030cc210c0251fc890c0231fc730c48b18460084210bc210bc211542f0342118c2f034610bc210c461154611546118c61154211542101c030142118c0207c2101c2101c030142100c210042100c032e2b2 = true := by decide +kernel
theorem c8 : R 8 4 0x816058160581605816258ce318921489205816048160581605816258ca248921781a0581632816158162481605812258ca3189210806248020580e2e842248023280e1781a064610a4030a42b0b46702c670bc290a42d0240b024210bc930ac550242f0346508463024290242f2949302465024310b4890a40f02c2b02c8924c3119430782158563085614856148561485615856498421485416856328521585a24862248523081e498562a84210856018921889232926308423f8ba3085214810f04290a4291842d19c0b19c290bc290a02b0b40902c090842f0842f0a42b02c290ac2d0a4090a4091842d19c2805c0b0ac0b19c9318465181b8 = true := by decide +kernel
theorem c12 : R 12 4 0x21785214806148420180610862148561685215852338501d852158161485233852338523385233862148ce1402614856458ce1886218860dc4210a4291842d19c0b19c290a42d0240b0242d0ac2d0240b02429024210bc210bc2d08407024290240b0ac0b0242f024610b4090a40902c2b02c0924c61194607fa1480614852148523085a338163384217842148521582e0485e0685210806048520485214852148561485a1585a048520481615816048520485a048520481615816048c216812148120585605812498c2328c14a4290a4290a0390a4280dc2a0d0330ac2d0a0310ac0b0a4d30a429184290ac170a4090a82f0a4090a4290ac290ac2d0a4080a8290ac0a09cd10a4090ac600842b0b429020180442b028072342902461154600046118c61232bc = true := by decide +kernel
theorem c16 : R 16 4 0x856188521509a24862248521581e1684214892058561685614856058fe0785a1585a108421580624862248163f8fe108fe150a23f8fe14852453990a4030a4290842900c33084030a42b02c290ac3013c290a84d0a4670a48b0a42919c2919c2919c2919c310a4670a01b0a42b2e4670c4310c430732338123380a33812338123380e33096028221880e15866148c6058ce338ce338ce33092148542308821852318cc1d8ce33062338ce148ce148ce338ce148ce148ce1486011850058ce188612c42b0c47e1044b0c44b0a4290ac0b0ac4b02c4902c2b0bc2b00c2b02c2b02c210a42a0fc7f12c0b0ac0b124311240b084210ac031fc7f1fc7f084210ac030a4280f208 = true := by decide +kernel
theorem c20 : R 20 4 0x8520184201842018521080604852048521582604806029363e852429082a85a3381633852140721681205812168561681205812148124285a048520481615816048aa428c642461274330a43300c330cc030b433044330440302c032e433044290a4290a4030a8530ac2d0a0490ac0b0a4d70a4280dc03274030b49d1dc0302c9d1dc030a42b0b4290242b02c2902403014030cc03074030ca8a85e148520184215806198623f82e158061986210806158625c8624285618842448561808a398fe398541a8621590e078ce078621590e438ce43862188601291244862078e618896449121881e18860018e618896188625c5790ac2b1842b0c42a16c3105c2a1643104c2b2e42a15c2b0c484154310a8530c40f0a846138430c44a104130acd5184600cc310ac311542b0b43118c2b0b4310ac61154611546118c611543103c310381c054311280d2e43103ac6 = true := by decide +kernel
theorem c24 : R 24 4 0x85a1685a1685a1685a0790e2a81e1685a048961485a1685a1685a0792625816258962585e0685a16926168960585a048561681e498aa258021680e25842018ca0085a038ca1046126c9b0a42b0c0570b46702c670a42d0240b024210a42818c210a42f274210ac2f2742d0840719c281840b0ac0b19c2f2742d0240b024310b4090a40902c2b02c09224311cc308c214806108061085216856168120180a0584205812148124d93614856168ce058ce1485a1585a04816048520485a04816048621681214812058560581244862398610449b1f4290c42d19c0b19c29084290a05f0b40902c090b40902c09084290bc9d084310c05d0b42b0b4670bc9d02c21004670a4d91fc2d024290240b0ac0b024931fc651fa1c = true := by decide +kernel
theorem c28 : R 28 4 0x204812048120481204812038120285a03812028160581204812048120481204812048121681e1681c348163381204812048121681205816048120485a048160485a4481e05812048e61849d02c0b02c7102c0b02c0b02c0b12c6718c490a44902c0b0240b1b40b004651b40b02c2a19c0b0044902c4902c0b12c0b1240b02c4902c0b0240a1944b194631240b02c4902c0b0245d1844902c0b0244902c4b0b29e8922489224892508524d93e1593e348920593e24816248922e892188924f8d224816248e24f892059422e9364f9b63793e34892368923893e2494a6d93e348ba3694a249b6349422594225895314090240902409024090240902409024090b4871540b19c090240902409024090206502409024090b42d0240902c0b024090240901c050240d24c070240d1946302409024090b40902c0b0242d24c5502c0902465182a8 = true := by decide +kernel
theorem c32 : R 32 4 0x21481e1881214856188563f85207806148543781e168aa1681e07856168561897218826188320984a1888e1897218004be47f1fc091f86f02409214850240921409154851ec852146318c8d254601b46104c6123c6123461234600015489625896258ca258e62581618856508962585a258962583225896398c6408e62581650854359422589616894348ca318ca318e639896258ba4d896258e6258ba328ba318ca2a94239896508963981e50896328a94f42902c0b0a4011c40b02cbd0a401074bd00c292ec0119c0b024290a4290ac301ac5d0ac2919c290a4290a42b0a42b0a42919c310a42919c2919c290a1e0 = true := by decide +kernel
theorem c36 : R 36 4 0x85a1690e1681e16812158521685a1681e3d9120785a04896140f22a8aa3d81e16856168aa168ce428960f896618960c8c612896110380a37119c051546700c670141101c3319c670a42a1e4630a4670ac281dc292c429064290942908c3107c280694a8120481204812048120485a438f6058ce048122a8121481204812048aa2a8c6330e62a8aa3d8c6428162f8143a81661816478c64b030083710246719c8519c0d19c661cc03034072746700c292142917c29064281c4290942908c6107c2805936 = true := by decide +kernel
theorem c40 : R 40 4 0x816058160581605816258ce31892148920581604816058160510e058162581624816248160581a05816328161585a248160581205896328c6248503889200816038ba30892008ca03856168593142d0b4870b40f0142d0242a214290b42d0b40f21c8903c0f0b40912c2820c872187f03c2d19c2d21c2d19c8719c0f0b44b2e44b3144b064c50944b11825059f48aa028aa3d8aa1480a088560380a19852148544193a180fa158561810218962188326284a1888e1897218044af4871ec551ec891547b224552187f1987d154551547b15485154551ec551545518c551ec631547b18c812148d254621ec633146323c6323021059cc = true := by decide +kernel
theorem c44 : R 44 4 0x81605132058144b8944a1262412224816058162581624814448160c11e258c43d892050ea248164d0da248c624118b940b02c0b02c0b02c0b02c4b19c63124291240b02c0902c0b02c0b02c4b194490bc0d0044902c4902c0b1940b0ac0b1240b1545902c0d12c6518c4908403124011241d02c07174211740102c0708401002808120481204812048120485a438f6058ce0481204812048122a812148120481216812058120485a2a8f605812048c6428164a8144581609816238c66e05a0b3e9024090240902409024090b4871ec0b19c090240902409154090a40902409024550242d1547b02c661cc632140b2540a2240a21c0b23c632582a0a1d6 = true := by decide +kernel
theorem c48 : R 48 4 0x90e3d8aa3d8aa43158551522a8f63d8aa3d9124414e2a8f6448c6421462a8aa428aa2a8aa318aa3d8c62a8f64692e3191a31126318263191c1982ceb4550240919c090240919c09024551fc6719c67210a428c630a4671987d19c28284292c4282442904c2923c8d25c280c17c85214852428ce0590e048520485204816048520490a0485204816048520490a318aa1592a1513a158261591e3092e1582e1513ccd40b02c0b02c0b02c0b02c0b02c4b19c63124291240b02c0902c0b02c0b1946302c0b0a89d02c0b02c0b12c0b1240b02c0b0240a1944b194631240b02c4902c0b0245d1844902c651544902c2a26a6c = true := by decide +kernel
theorem c52 : R 52 4 0x8160581605816058160581605896338c6248522481605812058160581605816058160589625816058922481605816048160581625816248160581604816258ca3189205816248020580e2e8c2248023291224816158055940902409024090b4090a4090240902409024090242d21c89220a702c67024091ec090a4090b47b2240b024092047f02c1302cc90289902c8f204960e4167aa04812048121691244816048120481204812048121690e44816338f6048520485a0481604812408fe0591e0591a0512e058264092c1b82cdc487024090240921c7b220af1fc8721c7b2248715454294871545515487154872187f21c661bc6723467234662546704c6723c6723035059b8 = true := by decide +kernel
theorem c56 : R 56 4 0x214852188521486218850608564a8560c85612856118fe6f85426856131cd0a4290a4290a4290a0bf1fc310a42b0c0bd0a42b19c2922c290a4670a4670c4290a42b2e4670c4310a4291895e852148521485214176158605c16c5a8561692a148524592a1485050852148561485614856058520685214856148561485605852048563f102158503b856001660e852038fe3f8fe008fe01856168593b4290a4292146702c870a4290242902c090a4090242902c090a405214090a409004070a405214012242b17c2a19c2b04c2b11c6107c2b05c2a2c1cc = true := by decide +kernel
theorem c60 : R 60 4 0x812088ce08852408ce0482204812029423385065902148ce1488e141761498e148321484a1583e14090a542d0a4670a4550b4551ec0f19c2d024290a42b1fc2b19c2832c7d0ac850a42b07c2a2e42b04c2b064610942b11c2a1197c81e1580a14856181922a8f61485603850528561485614856158544185615856189be1816e188326f84a18846189be18088c34290b4290a429214290ac2831c2a314290a47b0a4851fc890ac2830c85210a30ac290ac290ac29214850ac2a1e4b32c8bc2d06b064b3094b30884e109e0 = true := by decide +kernel
theorem c64 : R 64 4 0x23d85a448f63d9123d9123f912448f6448f6449123d90c6819c668f63d9124414e3d8f6408f63d8f6408e63d9023d912408265c83e40832408264088c2a82cfa40902409024090b40902c09024090247b0242919c09024090b48903c0b198cb1ec7b22481024811ec0b11c0b07c0b04c0b0648109053059b88120481204812048121681e168163318204812048120485a04816048120485a048160485a4481e0581204862188162f8160c81612816238e60f0a20b3c10a4670447b19c05284670a0c32042919c2908c282fc292c429064290942b07c281290e = true := by decide +kernel
theorem c68 : R 68 4 0x812048124381204852048120481243812141b233812048121690c688163318e4390c568ce048ce43816628165c816628160c98a120b60b3710a42a364290ac2a33c290a42a3144b0b42b0b0ab12c2d18c550ac4b03c2b0b43107c3104c31064130943111c3105c303598685a168aa1681e3385a048ce148561419a3385054852159721597215826158320984a1588e150b09b42d0b4550b40f0b4090ac29154551ec0f0b4630b40f154891e8d503c2d0244b0a0d303c2d18c5512c0f0b44b07c4b0644b04c630944b11857059cc = true := by decide +kernel
theorem c72 : R 72 4 0x816288a2058160581605816258e6258921481604812058160581605896058922481605812058160589605892058920581604896408e6248160589200816038fa3f892008160489205896164b1024090240916c09024090b40f0b40b19c0902409024090b40902c09024090b40902c090b48903c0b0240918c3102c5f02c1902c2502c471cc3417c167821685a1685a1681e079c20785a048961485a169120781e0785a3985a4485a0785a048c61481e168e6448960785a258be258322583e3984a2588c2e82cf042b0ac2b0c0c902c0f0c4042bc010240b024310c0850c40101c31014310c401224310247f17c7f064130947f11c7f07c7f05c7e369a4 = true := by decide +kernel
theorem c76 : R 76 2 0x81204812048b6048120485a4481e441aa058ce04812048120485a04852048120485a048160485a3d91205812049023f8162f816128160c816239021a0c60b3e90246719c290a8d320409034090240719c0d1dc07274672042b19c2917c2837429064290942911c3107c281815e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c4)) (appendSafe (cs c8) (appendSafe (cs c12) (cs c16)))) (appendSafe (appendSafe (cs c20) (cs c24)) (appendSafe (cs c28) (appendSafe (cs c32) (cs c36))))) (appendSafe (appendSafe (appendSafe (cs c40) (cs c44)) (appendSafe (cs c48) (appendSafe (cs c52) (cs c56)))) (appendSafe (appendSafe (cs c60) (cs c64)) (appendSafe (cs c68) (appendSafe (cs c72) (cs c76))))))
end Cp9u2d2
namespace Cp9u2d1
def R := chunk book p9u2d1 p9u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u2d1 i n := chunkSafe Cp9u2d2.safe ok
theorem c0 : R 0 4 0x8120481204812028220381c2781426812040960381a0381a0181a0481a0381e310920380e02802019862f8020c98612802118020f00c023710c4311fc85084030cc7f024030cc210c0471fc3118460114210bc2101c2f034210bc210bc210bc610242f034210c4611842101c2101c0301421084030842100c210040104c5f0841904c2508447084b9084b908000aa20583205982058165e8020e97a3908624082248260507e058320507a5e8da5f8025e8da5f802240765f8025e97e5e8162481624826050725e97a009765e8025d8025e80e5d8425d8025e80e5d8022506d400340c8300bc210082d0802a0a02705824088210481f2281c068190842f0842f084170bc0d080170bc0d0842f0801404c160400e0341202cb9084200242101c210180601421000032e42101c2101c2000421004212e2a8 = true := by decide +kernel
theorem c4 : R 4 4 0x204812048120480a04812048120485a0785a058ce0481a0481204812048120485a048160481203812068ca3181206812049260689a3281216912078164481e32862058be05832059720584a0588e398680a82d4a40b02c0b02c0b02c0b02c4b19c630ac291240b02c0902c0b02c0b02c0b194650ac651240102c090285b02c0b12c650a40902c4b194631246518c490040b01c0b0145d18449004652244917c490644904c4911c5d0781305c4904ad081204812048120481204812048121690e2a81633812048120681204812040b20481216812058120480e0481a4980e0481a0481249812148120585a498aa058cc248ca308162f8160c8142b81612816238ca0f0200755103c0f2247b2240504407038551c85315454144070340703463034550340703c631546301c050041d00cc517c01064c50940111c012e009059c2 = true := by decide +kernel
theorem c8 : R 8 4 0x81204812048120381204812048121690e2a816338120481204812168120581204812168120581604812038120685a0381206816008120485a498aa05812048ca308162f8160c8161281609816238ca0f03a0b529024090240502409024090240902409024090b4871540b19c0901c090349301c09024281c409034090240902409024090b42d0240902c0b02409024090b40902c090242d24c5502c09024651840b17c0a1bc0a0f40b04c0b11c650781b05aee81204812040da0481035858340ce050ca048122a810318120481216812058102c85a2a0a205810258c42291a4a0c02f8260991a4791a4b0320b39902c0b02c0b02c0b02c0b12c6718c490a4490040b0240b02c0b02c0b12c650bc0d0040b02c6502c2b02c490040b0240b0144b194631242100c490040b01c0b0145d084490046501c4917c480ec490944911c5d07c2105c48172c6 = true := by decide +kernel
theorem c12 : R 12 4 0x81e0681e0490e0481e029120381e1680a08860488561981e0781e4490e3d9120785a4481e038e6150f64390c34912079120781e168ce07912079120781e168ce43912079120781c2a8e64481e398961808e3997239826398320984a3988e399701582d8b42d0b4550b40f0b08e2308b0b0890b40f1e88703c2c2144a1f0791545419c0f0b4630b40f0b4631544b0384f2e41f04c1210c1904c2504c460a41675a0581605816058160589639896148c43b8160581605816258162481624802058120581625816158162481605812259023989205816248020580e0580a3f8fe248024091205106248be248322484a2488e3e83c1382e248255e4670246701467024670246701c66204050443101c2b0cc6719c6719c671987f0a42a1f07a1e4291887719c661946719c2919c2919c6719c2919c2919c290c0530a466134310c0741cc132c041064130941311cb90782408abc = true := by decide +kernel
theorem c16 : R 16 4 0x8120481202812038120285a038120481605812028122c8b204812048120485a0785a058ce04812048120485a0481605812048121681205812169120781604812398620512e05996059820584a0588e3983c1982d4f409024091645b024090242d2240f02c67024090240901c0902408254090242d0240b024090242d0240b0240901c090240d1dc2d01c8903c0e24c0b02c672742d1ec8902c09024651fc0b17c0b0640b0940b04c0b11c810783105ad08120481202812038120285a03812028520181204812048122c8b6048120485a438f63d10e058ce0481204810368120485a04816048120485a0481605812168aa3d816048123190a058260599205832058260588e3183c1782d6347704409044050441102c110440902409024050b0850287f024081ac051dc0b1dc050240b0241d0cc1d11c1331c1d064130941d0782d059b8 = true := by decide +kernel
theorem c20 : R 20 1 0x4091645902409024090242d03c2d0388902c6702409024090242d0240b0240901c090240826c0901c090240d1dc2d01c0f0b40d1dc0b00466264090242d0240b0242d2240f02c09024730c40b17c0b0640b04c0b0940b11c730783505ae4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c4) (cs c8))) (appendSafe (cs c12) (appendSafe (cs c16) (cs c20))))
end Cp9u2d1
namespace Cp9u2d0
def R := chunk book p9u2d0 p9u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u2d0 i n := chunkSafe Cp9u2d1.safe ok
theorem c0 : R 0 1 0xa0260902301c04084060781c068180581404c07034070301103407034060380c02c07018090040601c000141317803064130941311cb907801059d6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u2d0
theorem close9u2 : ¬Possible full target (MorningSuffix.rootState 9 2) := Cp9u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness12 : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [12, 16]⟩], 17⟩
theorem upper12 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148915421931271934 : ℕ).testBit (tableIndex x)) 12 :=
  ⟨witness12, by simp [witness12, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_133794__k12

open PEqualNP.Outside.V_meta_133794__k12 in
theorem PEqualNP.Outside.V_meta_133794__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148915421931271934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148915421931271934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  refine ⟨upper12, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h0 : b ≤ 8
  · apply ExactFront.close8u3
    exact ⟨b,u,h0,by change u ≤ 3; omega,run⟩
  apply ExactFront.close9u2
  exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 2; omega,run⟩
