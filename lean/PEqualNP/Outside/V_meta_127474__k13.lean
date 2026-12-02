import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127474__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
    have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
    have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
    let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
    let preW := fun p : Nat => pre.foldl stepW (x p)
    let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
    have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
      intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
    have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := not_eval_anti g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := not_eval_anti g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
      have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 3526372316402430192
def w5 : Nat := 4919131752989213764
def w6 : Nat := 13889313184910721216
def w7 : Nat := 3472328296227680304
def w8 : Nat := 13455272147882261178
def w9 : Nat := 17294086455919964160
def w10 : Nat := 1012762419733073422
def w11 : Nat := 17216961135462248174
def w12 : Nat := 723401728380766730
def w13 : Nat := 5497853135693827148
def w14 : Nat := 9838263505978427528
def w15 : Nat := 18085043209519168250
def w16 : Nat := 5787213827046133840
def w17 : Nat := 17197820544983690922
def w18 : Nat := 17365019232399323388
def w19 : Nat := 14699973487531969536
def w20 : Nat := 57421771435671756
def w21 : Nat := 1080880403494997760
def w22 : Nat := 17506321826814554866
def w23 : Nat := 12731870419501494448
def w24 : Nat := 17072280789786094828
def w25 : Nat := 3038287259199220266
def w26 : Nat := 12153149036796881064
def w27 : Nat := 3617008641903833650
def w28 : Nat := 2459565876494606882
def w29 : Nat := 11574427654092267680
def w30 : Nat := 15914838024376868060
def w31 : Nat := 18446462603027742720
def w32 : Nat := 9982943851654580874
def w33 : Nat := 3963228146148325120
def w34 : Nat := 3673304496252531450
def w35 : Nat := 14468034567615334600
def w36 : Nat := 3674993371882992384
def w37 : Nat := 6124988953138320640
def w38 : Nat := 13522827173100698538
def w39 : Nat := 15875430926332779600
def w40 : Nat := 18226345803934399728
def w41 : Nat := 6075448601311466576
def w42 : Nat := 4991190446555546948
def w43 : Nat := 17149969068787297792
def w44 : Nat := 1224997790627664128
def w45 : Nat := 4899991162510656512
def w46 : Nat := 13474975696904305408
def w47 : Nat := 18014673391583296000
def w48 : Nat := 15982393049595305420
def w49 : Nat := 9857404096456984780
def w50 : Nat := 6076574518398440532
def w51 : Nat := 18158790778715962368
def w52 : Nat := 12587190073825341102
def w53 : Nat := 17510262536618963712
def w54 : Nat := 12658122850304700330
def w55 : Nat := 14973571339666640844
def w56 : Nat := 13892690936171643084
def w57 : Nat := 18229723555195321596
def w58 : Nat := 868082074056920076
def w59 : Nat := 10127624197330734220
def w60 : Nat := 5692636791740321536
def w61 : Nat := 14482108531202509050
def w62 : Nat := 12610271374108307200
def w63 : Nat := 17651002172490708212
def w64 : Nat := 360293467831665920
def w65 : Nat := 5764695485306654720
def w66 : Nat := 17721934948970067440
def w67 : Nat := 11596945995831746800
def w68 : Nat := 16927600444109941482
def w69 : Nat := 4539697694678990592
def w70 : Nat := 18062524867779689130
def w71 : Nat := 12297641735351828480
def w72 : Nat := 17361376567555522560
def w73 : Nat := 187647121205930
def w74 : Nat := 264913582878960
def w75 : Nat := 57420895262343168
def w76 : Nat := 1085086035472220160
def w77 : Nat := 15625327215327596624
def w78 : Nat := 10344486871501832192
def w79 : Nat := 6148909172203540560
def w80 : Nat := 8102099357864587376
def w81 : Nat := 18446586229366419568
def w82 : Nat := 8608349214746279936
def w83 : Nat := 18389041707765399552
def w84 : Nat := 3472540227093983472
def w85 : Nat := 14757170082422194176
def w86 : Nat := 2459715994191571626
def w87 : Nat := 3617229403222899450
def w88 : Nat := 14699749187159851008
def w89 : Nat := 18028748214163929850
def w90 : Nat := 3673524398578137850
def w91 : Nat := 15914683491453522000
def w92 : Nat := 9838113388281462784
def w93 : Nat := 6076570103172059216
def w94 : Nat := 3746713415867891712
def w95 : Nat := 8102240645108789488
def w96 : Nat := 18446727516610621680
def w97 : Nat := 15046614663075745872
def w98 : Nat := 3038428546443422378
def w99 : Nat := 3529961122356326640
def w100 : Nat := 18172289414253834480
def w101 : Nat := 14974187289516638208
def w102 : Nat := 18443349816889307376
def w103 : Nat := 5788339726953238608
def w104 : Nat := 8101975731525910528
def w105 : Nat := 71776119077928960
def w106 : Nat := 123626338676848
def w107 : Nat := 9259665749612490992
def w108 : Nat := 10344636989198796936
def w109 : Nat := 12659524727630441130
def w110 : Nat := 6872211557990727680
def w111 : Nat := 16493484348232999072
def w112 : Nat := 18390167607672504320
def w113 : Nat := 56570947004070650
def w114 : Nat := 18389041681995595770
def w115 : Nat := 14771812278772696320
def w116 : Nat := 3745587515960786944
def w117 : Nat := 3673303637259072050
def w118 : Nat := 14901859258551110154
def w119 : Nat := 8318992938620354560
def w120 : Nat := 12659337080509235200
def w121 : Nat := 18229710309516177648
def w122 : Nat := 14699974363705298124
def w123 : Nat := 9838338564826909900
def w124 : Nat := 6148820867675914240
def w125 : Nat := 47851476196393130
def w126 : Nat := 8102028714242486320
def w127 : Nat := 11574515958619894000
def w128 : Nat := 17216886076613765802
def w129 : Nat := 3529961173895934204
def w130 : Nat := 2517136889453914794
def w131 : Nat := 66991774617174186
def w132 : Nat := 18384537738769792938
def w133 : Nat := 18388478689092370416
def w134 : Nat := 12731941063123595504
def w135 : Nat := 16927529800487840426
def w136 : Nat := 13889101254044418048
def w137 : Nat := 12153140206344118432
def w138 : Nat := 14915938461998386944
def w139 : Nat := 4557626262566203632
def w140 : Nat := 12316969680893815466
def w141 : Nat := 17365019180859715824
def w142 : Nat := 11576679453906477216
def w143 : Nat := 17307598285597372656
def w144 : Nat := 1139129231013249024
def w145 : Nat := 58265320192671744
def w146 : Nat := 17940362863843014904
def w147 : Nat := 69806859392385272
def w148 : Nat := 4557361348983324672
def w149 : Nat := 18376092776501935876
def w150 : Nat := 6510615555426900570
def w151 : Nat := 70369817935872250
def w152 : Nat := 17072196900484849824
def w153 : Nat := 4919056694140731392
def w154 : Nat := 23925373025976320
def w155 : Nat := 56295854348697800
def w156 : Nat := 14467813806296268800
def w157 : Nat := 3978648796731473920
def w158 : Nat := 18084767257870336000
def w159 : Nat := 14468089757945101050
def w160 : Nat := 3689292520605548544
def w161 : Nat := 14701099404618943492
def w162 : Nat := 70368744194048000
def w163 : Nat := 18376093858833694720
def w164 : Nat := 14468038982841715916
def w165 : Nat := 18376374234298842880
def w166 : Nat := 5787125522518507520
def w167 : Nat := 19140590478557252
def w168 : Nat := 47850746051952640
def w169 : Nat := 14468025737162571968
def w170 : Nat := 70369774986199280
def w171 : Nat := 6727546665606908940
def w172 : Nat := 65866149587976426
def w173 : Nat := 17578393774649966592
def w174 : Nat := 17343626807746818224
def w175 : Nat := 18427322304606961664
def w176 : Nat := 12315844055864617706
def w177 : Nat := 18392419407486713856
def w178 : Nat := 12298955299560008366
def w179 : Nat := 18443084903306428416
def w180 : Nat := 18084954904991541930
def w181 : Nat := 13889326430589865164
def w182 : Nat := 16204128072107073696
def w183 : Nat := 70932724939751664
def w184 : Nat := 17940354033390252272
def w185 : Nat := 18432387754677305088
def w186 : Nat := 12259548785631472298
def w187 : Nat := 11574438692158220970
def w188 : Nat := 14467963923993233544
def w189 : Nat := 70369474338488490
def w190 : Nat := 17316605484854210800
def w191 : Nat := 17339123482996306160
def w192 : Nat := 4629771061636907072
def w193 : Nat := 289360691352306692
def w194 : Nat := 361695345157406720
def w195 : Nat := 17723071912712929280
def w196 : Nat := 18085032171453214960
def w197 : Nat := 5787390436101386480
def w198 : Nat := 17723336826295808240
def w199 : Nat := 868068828377776128
def w200 : Nat := 54044020174749888
def w201 : Nat := 3377751260921868
def w202 : Nat := 11574251045037015040
def w203 : Nat := 868294004923223244
def w204 : Nat := 67553994426286080
def w205 : Nat := 4222124651642880
def w206 : Nat := 768438411859724970
def w207 : Nat := 922126094231669964
def w208 : Nat := 12288259087233755784
def w209 : Nat := 14754017507706719424
def w210 : Nat := 1084258154755919628
def w211 : Nat := 18432388630850633676
def w212 : Nat := 3435921408
def w213 : Nat := 4539908800911572736
def w214 : Nat := 18446744072277895850
def w215 : Nat := 4557642819311413930
def w216 : Nat := 3472540230529904880
def w217 : Nat := 18229710306080256240
def w218 : Nat := 14757183328101338124
def w219 : Nat := 18229723554993208572
def w220 : Nat := 14703140132560309260
def w221 : Nat := 2863311530
def w222 : Nat := 4340622301150903548
def w223 : Nat := 18446744069414584320
def w224 : Nat := 4294901760
def w225 : Nat := 18446744069616700428
def w226 : Nat := 18446462598732840960
def w227 : Nat := 3435924492
def w228 : Nat := 18446744072850505728
def w229 : Nat := 14757170078986272768
def w230 : Nat := 14757183324867529740
def w231 : Nat := 3675217675677662976
def w232 : Nat := 18446744070223098096
def w233 : Nat := 18229710308707663872
def w234 : Nat := 14757170083230707952
def w235 : Nat := 4323732720212573184
def w236 : Nat := 4340622300342389772
def w237 : Nat := 868082074865433852
def w238 : Nat := 14974203843129114624
def w239 : Nat := 3459028400889462528
def w240 : Nat := 868082077290728460
def w241 : Nat := 17361641481340514544
def w242 : Nat := 17361641477904593136
def w243 : Nat := 18229723551961513212
def w244 : Nat := 4323719526073036800
def w245 : Nat := 4340609055471759600
def w246 : Nat := 16889529398722800
def w247 : Nat := 14757395255531719884
def w248 : Nat := 3472540230580433136
def w249 : Nat := 14757395255733783564
def w250 : Nat := 18446744072648392704
def w251 : Nat := 13889114499723561996
def w252 : Nat := 225179981368524
def w253 : Nat := 18158777584576425984
def w254 : Nat := 3675217672255110912
def w255 : Nat := 17294086456121290752
def w256 : Nat := 18374966856193736448
def w257 : Nat := 14757170079996899568
def w258 : Nat := 12297829380317162154
def w259 : Nat := 67818908009165040
def w260 : Nat := 18446744069616697344
def w261 : Nat := 14757170079188385792
def w262 : Nat := 18446744072850508812
def w263 : Nat := 3233808384
def w264 : Nat := 3689573990428314636
def w265 : Nat := 3689573990428311552
def w266 : Nat := 808513776
def w267 : Nat := 17361641477096079360
def w268 : Nat := 4042322160
def w269 : Nat := 17578661995559780352
def w270 : Nat := 3472540226285469696
def w271 : Nat := 17578661998793588736
def w272 : Nat := 17361641480329887744
def w273 : Nat := 4244435184
def w274 : Nat := 14757395255733832908
def w275 : Nat := 4042260480
def w276 : Nat := 18446462598985482240
def w277 : Nat := 3689292523839356928
def w278 : Nat := 225179779255500
def w279 : Nat := 3472540230327791856
def w280 : Nat := 13889101254852931824
def w281 : Nat := 14757395255531670540
def w282 : Nat := 18446744073456906480
def w283 : Nat := 14757395258967591948
def w284 : Nat := 18374966859364626432
def w285 : Nat := 3435973836
def w286 : Nat := 4293980400
def w287 : Nat := 14757395258765528268
def w288 : Nat := 18446744070475677696
def w289 : Nat := 18446462601966649344
def w290 : Nat := 3233857728
def w291 : Nat := 18446462599793934336
def w292 : Nat := 4092788736
def w293 : Nat := 18446462598934953984
def w294 : Nat := 18446744073456844800
def w295 : Nat := 18446744069667225600
def w296 : Nat := 14757170082220081152
def w297 : Nat := 3689573991236825328
def w298 : Nat := 18446462602775101440
def w299 : Nat := 17361641477096141040
def w300 : Nat := 2315026818062655648
def w301 : Nat := 9982802564410378762
def w302 : Nat := 18446744073659019504
def w303 : Nat := 17361376567757635584
def w304 : Nat := 18446462602825629696
def w305 : Nat := 202116108
def w306 : Nat := 1085086038706028544
def w307 : Nat := 264916816687344
def w308 : Nat := 3233860812
def w309 : Nat := 18446744069616749772
def w310 : Nat := 14757395258765475840
def w311 : Nat := 18374686483949813760
def w312 : Nat := 18446744073692774400
def w313 : Nat := 14757395255733780480
def w314 : Nat := 18374686483965604080
def w315 : Nat := 18442505391958978800
def w316 : Nat := 18446744069430374640
def w317 : Nat := 3472328299461488688
def w318 : Nat := 252641280
def w319 : Nat := 225176545447116
def w320 : Nat := 18446744072648442048
def w321 : Nat := 17361641481340517628
def w322 : Nat := 17361641477904543792
def w323 : Nat := 18446462599591821312
def w324 : Nat := 18446744073441177600
def w325 : Nat := 18446744069666246400
def w326 : Nat := 14757395258765525184
def w327 : Nat := 4026593280
def w328 : Nat := 18374966855388368640
def w329 : Nat := 17361641481391042800
def w330 : Nat := 4278255360

def s0_T : Nat := 15060266955363635456
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[8,12,14,15],[0,6,9,10,13])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [256,4096,16384,32768]
def s0_QM : List Nat := [1,64,512,1024,8192]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 4 5 32 33825 1048575 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 16782920098433788136
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64]
def s1_QM : List Nat := [2,4,16]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 8391460049216894068
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 4 2 4 85 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 8376823127086232640
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(18374966859414961920,3,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[2]],[6,10,12,13,14],[2,4,5,7,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [64,1024,4096,8192,16384]
def s3_QM : List Nat := [4,16,32,128,256,512,2048,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 255 5 8 256 4311810305 1099511627775 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,4,3,1,8,9,6,7,5]]
def s3_d_2 : List (List Nat) := [[w4,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w5,w6,w2,w3],[w7,w5,w2,w3],[w4,w0,w1,w3],[w8,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 1) (nx := s3_x_2) (decHints s3_P 2 [50]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 4 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w5,w1,w2,w3],[w0,w6,w1,w2,w3],[w7,w0,w1,w2,w3],[w0,w1,w9,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 4) (nx := s3_x_3) (decHints s3_P 13 [317167284790016]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 4 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 4) (nx := s3_x_4) (decHints s3_P 17 [8522034325076587232,321]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 14033993530586874562
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,64,128]
def s4_QM : List Nat := [1,4,8,16,32]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,2,1]]
def s4_d_1 : List (List Nat) := [[w10,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w1,w11,w2],[w12,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 16987837008263048128
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[3,1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[6,7,8,11,13],[0,2,3,4,5,10,12])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [64,128,256,2048,8192]
def s5_QM : List Nat := [1,4,8,16,32,1024,4096]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 127 5 7 128 270549121 34359738367 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 13599952493558414524
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,128]
def s6_QM : List Nat := [1,2,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,3,1]]
def s6_d_1 : List (List Nat) := [[w13,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w14,w1,w2],[w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1446803456761533460
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16]
def s7_QM : List Nat := [1,8,32,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 2 4 16 17 255 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w11,w15],[w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w0,w1,w15],[w5,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12306]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 17385285739964854596
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (14757395258967641292,3,[2,3,0],true) := mkSlice (w := 2) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(1085102592571150095,4,[0,1,3],false),(14757395258967641292,3,[2,3,0],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,2)]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,6,8,12,13,14,15],[0,3,4,5,7,9,10])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,64,256,4096,8192,16384,32768]
def s8_QM : List Nat := [1,8,16,32,128,512,1024]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 127 7 7 128 4432676798593 562949953421311 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,4,5,2,3,6]]
def s8_d_3 : List (List Nat) := [[w1,w17,w2,w3],[w0,w1,w18,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w19,w1,w2,w3],[w20,w0,w1,w2,w3],[w21,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 8 [1141969666]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 11 [27832295693884384]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 1736164148113840152
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,16]
def s9_QM : List Nat := [1,2,4,32,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s9_d_2 : List (List Nat) := [[w14,w11,w2],[w0,w1,w22],[w0,w23,w1],[w0,w24,w2],[w25,w1,w2],[w26,w1,w2],[w27,w0,w2],[w12,w16,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 8 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w14,w0,w1,w2],[w0,w1,w11,w2],[w28,w0,w1,w2],[w29,w0,w1,w2],[w0,w1,w2,w15],[w12,w0,w1,w2],[w7,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 8) (nx := s9_x_2) (decHints s9_P 10 [581519483136]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 7 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 7) (nx := s9_x_3) (decHints s9_P 12 [451118976617130256]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 5017086539555947936
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[5,7,8,14],[0,1,3,4,6,9,12,13,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,128,256,16384]
def s10_QM : List Nat := [1,2,8,16,64,512,4096,8192,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 4 9 512 134480385 68719476735 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [53216]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 6723976843408465232
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[4,6,8,10,11],[0,2,5,7,9])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [16,64,256,1024,2048]
def s11_QM : List Nat := [1,4,32,128,512]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 5 5 32 1082401 33554431 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 8536140394893047414
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,16,32,64]
def s12_QM : List Nat := [1,8,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,1,3]]
def s12_d_1 : List (List Nat) := [[w0,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w0,w1,w15],[w7,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 1 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [12321]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 6796035536974798416
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,2,1],false) := mkSlice (w := 8) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,4,[0,2,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[4,6,9,10],[0,1,2,5,7,8,13])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,64,512,1024]
def s13_QM : List Nat := [1,2,4,32,128,256,8192]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 4 7 128 2113665 268435455 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 4846510100879393602
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,5,[1,2,0],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,5,[1,2,0],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,8,14],[0,3,5,10,12,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,256,16384]
def s14_QM : List Nat := [1,8,32,1024,4096,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 3 6 64 4161 262143 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [53216]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 8603132461567997796
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s15_B s12_B s12_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[2,5,8,9,10,12],[0,1,3,4,7,11])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,32,256,512,1024,4096]
def s15_QM : List Nat := [1,2,8,16,128,2048]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 6 6 64 1090785345 68719476735 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1504]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 8585378372432258084
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,5,[3,0,2,4],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (281470681808895,6,[0,3,2,1],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (17361641481138401520,5,[1,4,0,3],false) := mkSlice (w := 4) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,5,[3,0,2,4],false),(18446462603027742720,6,[3,2,1,0],true),(281470681808895,6,[0,3,2,1],false),(1085102592571150095,4,[0,3,1,4],false),(17361641481138401520,5,[1,4,0,3],false),(71777214294589695,6,[1,0,2,4],false),(18374966859414961920,5,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(2,1,3),(1,4,2)]),(3,[]),(4,[]),(5,[]),(5,[(1,0,1)]),(5,[(3,0,1)]),(2,[(2,0,3)]),(1,[(3,2,3)]),(5,[(0,1,2)]),(6,[]),(1,[(0,1,3)]),(2,[(0,0,2)]),(1,[(2,1,3)]),(2,[(3,0,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,5,13,14,16,18,21,25,26,28],[0,3,6,9,11,12,15,17,20,22,23,27,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,32,8192,16384,65536,262144,2097152,33554432,67108864,268435456]
def s16_QM : List Nat := [1,8,64,512,2048,4096,32768,131072,1048576,4194304,8388608,134217728,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 17 17 8191 10 13 8192 (ofL [4504149450301441,144132782409646112]) (ofL [1152921504606846975,1152921504606846975,1023]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,5,4,6,2,1,17,12,7,8,18,19,20,21,3,9],[10,11,13,14,15,16]]
def s16_d_5 : List (List Nat) := [[w28,w0,w11,w2,w3,w31],[w0,w1,w24,w2,w3,w31],[w0,w1,w30,w2,w3,w31],[w0,w8,w1,w2,w3,w31],[w32,w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 5 [242768]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 5 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w0,w1,w11,w2,w3,w31],[w28,w0,w1,w2,w3,w31],[w29,w0,w1,w2,w3,w31],[w16,w0,w1,w2,w3,w31],[w7,w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 5) (nx := s16_x_5) (decHints s16_P 123 [9813925367232988672,11038904467386029379,25696686353700163,3613975024358301713,13236661033505215043,3635269124201976344,1957581162705732948,1465151089367061170,555614466]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 5 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 5) (nx := s16_x_6) (decHints s16_P 36 [2180273400013589088,3765101660393877520,129675378993]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 6944656592455360608
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [32,64]
def s17_QM : List Nat := [2,4,16,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 15 2 4 16 17 255 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,3,2]]
def s17_d_1 : List (List Nat) := [[w29,w6],[w7,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w29,w1,w2],[w7,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [16]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 4 [4896]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 8520940514218899008
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s18_B s12_B s12_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(17361641481138401520,3,[0,1,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(2,[(3,0,2)]),(3,[(1,1,2)]),(2,[(3,1,2)]),(2,[(0,1,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[6,9,10,12,13,14],[0,1,2,4,5,7,8,11,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [64,512,1024,4096,8192,16384]
def s18_QM : List Nat := [1,2,4,16,32,128,256,2048,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 11 11 511 6 9 512 35253226045953 18014398509481983 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,2,1,3,11,12,15,16,21,13,14,20,6,5,18,19],[23,45,17,22,9,4,7,24,25,28,29,31,32,33,36,10],[47,8,26,27,30,34,35,37,38,39,40,41,42,43,44,46],[48,49,50]]
def s18_d_2 : List (List Nat) := [[w33,w5,w15],[w34,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 2 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w27,w5,w2,w3],[w5,w35,w15,w3],[w27,w5,w15,w3],[w5,w19,w15,w3],[w36,w5,w15,w3],[w36,w5,w37,w2],[w33,w0,w1,w2],[w33,w0,w1,w15],[w34,w0,w1,w3],[w38,w1,w15,w3],[w36,w16,w37,w1],[w0,w1,w39,w3],[w36,w0,w1,w40],[w41,w0,w1,w3],[w42,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 2) (nx := s18_x_2) (decHints s18_P 4 [21588]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 15 = s18_d_3.length := rfl
def s18_d_4_0 : List (List Nat) := [[w5,w1,w11,w2,w3],[w0,w19,w11,w2,w3],[w36,w0,w11,w2,w3],[w0,w1,w43,w2,w3],[w44,w0,w1,w2,w3],[w45,w0,w1,w2,w3],[w0,w46,w1,w2,w3],[w5,w1,w2,w15,w3],[w5,w1,w15,w3],[w5,w37,w1,w2,w3],[w5,w0,w19,w2,w3],[w36,w5,w0,w2,w3],[w0,w35,w1,w2,w3],[w27,w0,w1,w2,w3],[w0,w1,w2,w47,w3],[w0,w35,w1,w15,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 15) (nx := s18_x_3) (decHints s18_P 41 [10741366865715601408,83231962557346666,628007182142132]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w27,w0,w1,w15,w3],[w0,w19,w1,w15,w3],[w36,w0,w1,w15,w3],[w0,w1,w47,w15,w3],[w16,w37,w1,w3],[w16,w0,w19,w1,w3],[w36,w16,w0,w1,w3],[w0,w1,w48,w2,w3],[w49,w0,w1,w2,w3],[w36,w37,w0,w1,w2],[w50,w0,w1,w2,w3],[w0,w1,w2,w51,w3],[w0,w52,w1,w2,w3],[w0,w1,w2,w53,w3],[w0,w1,w17,w2,w3],[w0,w19,w1,w40,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 15) (nx := s18_x_3) (decHints s18_P 38 [1957577102193764609,1405557947836903858,410128841437638658]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_2 : List (List Nat) := [[w0,w1,w40,w3],[w4,w0,w19,w1,w3],[w36,w0,w19,w1,w2],[w0,w38,w1,w2,w3],[w21,w36,w0,w1,w2],[w0,w54,w1,w2,w3],[w0,w1,w55,w2,w3],[w0,w56,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_2 : LevelN true s18_T 4 s18_d_4_2 := levelStep_fast (nl := 15) (nx := s18_x_3) (decHints s18_P 18 [1204062151417932978,5329912475]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := (s18_d_4_0 ++ (s18_d_4_1 ++ s18_d_4_2))
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append s18_l_4_0 (LevelN_append s18_l_4_1 s18_l_4_2))
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 40 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w1,w11,w2,w3],[w5,w0,w1,w2,w3],[w0,w1,w2,w15,w3],[w0,w1,w15,w3],[w16,w0,w1,w3],[w37,w0,w1,w2,w3],[w0,w1,w2,w57,w3],[w58,w0,w1,w2,w3],[w0,w19,w1,w2,w3],[w36,w0,w1,w2,w3],[w21,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 40) (nx := s18_x_4) (decHints s18_P 236 [11610870628759912448,8877563681588659763,13261693547917082688,12763782990213954312,2539381555555250725,13990363935535313632,156264584107441848,1953185703106306305,5103642709787436,14051283668631027888,2458422314237296931,2387207070461148609,58583152608869427,2509099910676002903,7724575805567340861,13346049305667986640,16387362760149880760,1404321342234101185,302459165676049]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 11 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 11) (nx := s18_x_5) (decHints s18_P 26 [12785772535452028992,36364196170634167]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 1261027137410830720
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s19_B s9_B s9_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[7,8],[0,3,5,6,9,10,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [128,256]
def s19_QM : List Nat := [1,8,32,64,512,1024,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 127 2 7 128 129 16383 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [53216]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 10484539913901478272
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,4,[3,0,1],false) := mkSlice (w := 4) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,4,[3,0,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[7,8,12,15],[0,3,4,5,6,9,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [128,256,4096,32768]
def s20_QM : List Nat := [1,8,16,32,64,512,1024,2048,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 1023 4 10 1024 1074791425 1099511627775 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 8970181431921507452
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,32,64]
def s21_QM : List Nat := [1,2,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 7 5 3 8 4681 32767 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,3,1]]
def s21_d_1 : List (List Nat) := [[w59,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_1 : LevelN true s21_T 1 s21_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 0) rfl rfl (by decide +kernel)
def s21_x_1 := toC16 s21_d_1
theorem s21_n_1 : 1 = s21_d_1.length := rfl
def s21_d_2 : List (List Nat) := [[w14,w1,w2],[w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 1) (nx := s21_x_1) (decHints s21_P 1 [0]) s21_cfg s21_l_1 s21_n_1 rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 2 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 2) (nx := s21_x_2) (decHints s21_P 4 [12321]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 1679868293765142352
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],true),(3689348814741910323,3,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,1)]),(1,[(0,0,1)]),(1,[(3,0,2)]),(0,[(3,0,2)]),(1,[(0,0,2)]),(0,[(1,0,2)]),(0,[(1,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,6,8,9,10,12],[0,1,2,5,7,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,64,256,512,1024,4096]
def s22_QM : List Nat := [1,2,4,32,128,2048,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 11 11 511 6 9 512 35253226045953 18014398509481983 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,2,1,3,15,8,12,19,20,11,18,6,24,25,14,17],[21,22,49,4,13,16,7,9,23,10,27,28,29,30,31,34],[35,43,47,5,26,32,33,36,37,38,39,40,41,42,44,45],[46,48,50]]
def s22_d_2 : List (List Nat) := [[w21,w34,w0],[w21,w41,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 2 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[w60,w0,w1,w2],[w16,w35,w2,w3],[w33,w0,w2,w3],[w34,w0,w2,w3],[w21,w0,w19,w15],[w0,w61,w2,w3],[w0,w62,w19,w2],[w36,w16,w37,w2],[w21,w16,w37,w1],[w21,w16,w0,w19],[w41,w1,w2,w3],[w21,w4,w0,w1],[w41,w19,w2,w3],[w21,w0,w19,w40],[w21,w4,w0,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 2) (nx := s22_x_2) (decHints s22_P 4 [26265]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 15 = s22_d_3.length := rfl
def s22_d_4_0 : List (List Nat) := [[w0,w1,w2,w63,w3],[w0,w23,w1,w2,w3],[w0,w46,w1,w2,w3],[w5,w16,w1,w2,w3],[w16,w1,w2,w15,w3],[w0,w35,w2,w15,w3],[w0,w35,w2,w3],[w27,w0,w2,w15,w3],[w0,w19,w2,w15,w3],[w36,w0,w2,w15,w3],[w0,w1,w9,w15,w3],[w21,w0,w1,w15,w3],[w0,w1,w2,w47,w3],[w64,w0,w1,w2,w3],[w65,w0,w1,w2,w3],[w0,w62,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : LevelN true s22_T 4 s22_d_4_0 := levelStep_fast (nl := 15) (nx := s22_x_3) (decHints s22_P 32 [7548145300413649184,4767816960341291827,4927491]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_1 : List (List Nat) := [[w16,w37,w1,w2,w3],[w16,w0,w19,w2,w3],[w36,w16,w0,w2,w3],[w16,w0,w1,w9,w3],[w21,w16,w0,w1,w3],[w0,w1,w2,w66,w3],[w67,w0,w1,w2,w3],[w36,w37,w0,w2],[w21,w37,w0,w1,w2],[w0,w1,w68,w2,w3],[w69,w0,w1,w2,w3],[w0,w52,w1,w2,w3],[w0,w1,w2,w53,w3],[w0,w1,w17,w2,w3],[w0,w1,w2,w40,w3],[w4,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : LevelN true s22_T 4 s22_d_4_1 := levelStep_fast (nl := 15) (nx := s22_x_3) (decHints s22_P 40 [2522445780506843041,248437611809190667,7710465319347770115]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_2 : List (List Nat) := [[w21,w0,w19,w1,w2],[w0,w19,w17,w2,w3],[w0,w19,w2,w40,w3],[w4,w0,w19,w2,w3],[w21,w0,w19,w2],[w0,w1,w2,w70,w3],[w21,w0,w1,w9,w2],[w0,w54,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_2 : LevelN true s22_T 4 s22_d_4_2 := levelStep_fast (nl := 15) (nx := s22_x_3) (decHints s22_P 25 [1157904333945531136,2320112162972893872]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4 : List (List Nat) := (s22_d_4_0 ++ (s22_d_4_1 ++ s22_d_4_2))
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := (LevelN_append s22_l_4_0 (LevelN_append s22_l_4_1 s22_l_4_2))
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 40 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w5,w0,w1,w2,w3],[w0,w1,w2,w15,w3],[w16,w0,w1,w2,w3],[w37,w0,w1,w2,w3],[w0,w6,w1,w2,w3],[w58,w0,w1,w2,w3],[w0,w19,w1,w2,w3],[w0,w19,w2,w3],[w36,w0,w2,w3],[w0,w1,w9,w2,w3],[w21,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 40) (nx := s22_x_4) (decHints s22_P 240 [2317578180091912736,16952184661225782050,2487968327226012651,3459648637432982363,2460130546480655138,2394837600835439611,12836028714997985283,2720539331727073583,991094283769688780,1369097739540901936,3606574267127500737,216222474130501637,3836317844518273027,26235254181250421,13886861648175312400,12876474276886883857,12817661383523971781,1707166625311718695,8868005578518117483,273]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 11 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 11) (nx := s22_x_5) (decHints s22_P 26 [304873862747820546,410135910662058155]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 8680820740569200760
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [8,32,64]
def s23_QM : List Nat := [2,4,128]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 7 3 3 8 73 511 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,3,1,2,5]]
def s23_d_1 : List (List Nat) := [[w14,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 1 = s23_d_1.length := rfl
def s23_d_2 : List (List Nat) := [[w14,w0,w2],[w14,w2],[w28,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 1) (nx := s23_x_1) (decHints s23_P 1 [0]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 3 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 3) (nx := s23_x_2) (decHints s23_P 5 [274960]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 8649295062133929992
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[3,11,13,14],[1,2,5,6,7,9,10,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,2048,8192,16384]
def s24_QM : List Nat := [2,4,32,64,128,512,1024,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 4 8 256 16843009 4294967295 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1248]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 6796002208028573696
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,14,15),(1,12,14),(2,10,14),(3,6,14),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18374966859414961920,7,[0,2,1,4],false) := mkSlice (w := 8) s25_B s18_B s18_L (by decide +kernel)
def s25_Z : List SliceD := [(18374966859414961920,7,[0,2,1,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[14,22,25,26],[6,9,10,12,15,17,18,23,24,29])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16384,4194304,33554432,67108864]
def s25_QM : List Nat := [64,512,1024,4096,32768,131072,262144,8388608,16777216,536870912]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 1023 4 10 1024 1074791425 1099511627775 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 : List (List Nat) := [[w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [110560]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 9181221436107931712
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,16,24),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (71777214294589695,5,[1,2,0,4],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
def s26_Z : List SliceD := [(71777214294589695,5,[1,2,0,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[6,14,19,21,26,28],[2,3,4,5,7,10,12,15,18,20,23])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,16384,524288,2097152,67108864,268435456]
def s26_QM : List Nat := [4,8,16,32,128,1024,4096,32768,262144,1048576,8388608]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2047 6 11 2048 36046397799139329 (ofL [1152921504606846975,63]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1760]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 6365935209750747224
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [8,16,64]
def s27_QM : List Nat := [1,2,4,32,128]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 31 3 5 32 1057 32767 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_1 : List (List Nat) := [[w0,w22],[w26,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 2 = s27_d_1.length := rfl
def s27_d_2 : List (List Nat) := [[w14,w0,w2],[w28,w0,w2],[w0,w2,w57],[w58,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 2) (nx := s27_x_1) (decHints s27_P 2 [16]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 4 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 4) (nx := s27_x_2) (decHints s27_P 4 [12816]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 8466896494044149120
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[7,8,13],[0,3,5,6,9,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [128,256,8192]
def s28_QM : List Nat := [1,8,32,64,512,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 3 3 63 3 6 64 4161 262143 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2]]
def s28_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 8 [33062158999008]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 8432287166528585856
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,20,28),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (14757395258967641292,6,[0,3,2,4],false) := mkSlice (w := 2) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (11574427654092267680,4,[4,3,1],false) := mkSlice (w := 5) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (3689292520605548544,3,[3,2,0],true) := mkSlice (w := 16) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (71777214294589695,6,[0,2,1,4],false) := mkSlice (w := 0) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
def s29_Z : List SliceD := [(14757395258967641292,6,[0,3,2,4],false),(11574427654092267680,4,[4,3,1],false),(3689292520605548544,3,[3,2,0],true),(71777214294589695,6,[0,2,1,4],false),(18374966859414961920,6,[0,1,2,4],false),(3689348814741910323,4,[0,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,1,2),(0,1,3)]),(4,[(0,1,2),(0,2,3)]),(3,[(0,0,2)]),(4,[(0,0,1)]),(5,[]),(3,[]),(4,[]),(3,[(0,0,3)]),(4,[(0,0,3)]),(3,[(0,1,2)]),(4,[(0,1,2)]),(3,[(0,1,3)]),(4,[(0,2,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[7,15,16,18,24,28,29,30],[0,2,3,5,6,8,11,12,13,14,17,20,21,22,25,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [128,32768,65536,262144,16777216,268435456,536870912,1073741824]
def s29_QM : List Nat := [1,4,8,32,64,256,2048,4096,8192,16384,131072,1048576,2097152,4194304,33554432,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 16 16 65535 8 16 65536 (ofL [281479271743489,4503668347895824]) (ofL [1152921504606846975,1152921504606846975,255]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[1,0,2,8,7,9,5,12,16,17,6,14,15,3,4,10],[11,13,18,19,20,21]]
def s29_d_5 : List (List Nat) := [[w14,w71,w2,w3,w31],[w0,w6,w72,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 22 [1288067143142866961,2336524251681]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 2 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w14,w0,w2,w3,w31],[w71,w0,w1,w2,w3,w31],[w73,w0,w1,w2,w3,w31],[w0,w6,w2,w3,w31],[w0,w1,w72,w2,w3,w31],[w74,w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 2) (nx := s29_x_5) (decHints s29_P 145 [2604319091694895377,1243039876020996320,4469857815431945732,16159218938336194050,5621088283989987889,2626852099296583714,7742294079455944740,793197103403845600,12731715592450585907,2690094845012483585,2336464822323]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 6 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 6) (nx := s29_x_6) (decHints s29_P 31 [8865620653378756993,698149215563516688,86913195]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 16136643690510737392
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s30_B s6_B s6_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[4,5,6,8,9,10,12,15],[0,2,13])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,64,256,512,1024,4096,32768]
def s30_QM : List Nat := [1,4,8192]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 7 8 3 8 2396745 16777215 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [2784]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 16091607007031779152
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[4,6,8,9,10,12],[0,2,5,7,13])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [16,64,256,512,1024,4096]
def s31_QM : List Nat := [1,4,32,128,8192]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 31 6 5 32 34636833 1073741823 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 17906585351233796224
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s32_B s1_B s1_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[7,11,13,14],[3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [128,2048,8192,16384]
def s32_QM : List Nat := [8,32,64,512,1024]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 31 4 5 32 33825 1048575 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [736]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 16075405703192727632
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,0,4),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (71776119077928960,4,[0,1,2],true) := mkSlice (w := 16) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (13889313184910721216,3,[3,4,0],true) := mkSlice (w := 6) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (18446462603027742720,6,[3,1,0,2],true) := mkSlice (w := 16) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s33_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (12297641735351828480,3,[3,1,2],true) := mkSlice (w := 17) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_12 : SliceProp true s33_R s33_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s33_B s22_B s22_L (by decide +kernel)
def s33_Z : List SliceD := [(4919131752989213764,4,[3,2,4],false),(14355442858917939,3,[0,2,4],false),(57421771435671756,4,[0,2,4],false),(14757395258967641292,6,[0,2,3,4],false),(17361376567555522560,3,[3,1,0],true),(3674993371882992384,3,[0,2,4],false),(71776119077928960,4,[0,1,2],true),(13889313184910721216,3,[3,4,0],true),(18446462603027742720,6,[3,1,0,2],true),(18374966859414961920,4,[0,1,2,4],false),(23925738098196565,4,[1,2,4],false),(12297641735351828480,3,[3,1,2],true),(71777214294589695,7,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_12
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(1,[]),(2,[(3,0,1)]),(3,[(3,0,1),(0,2,3)]),(0,[(0,0,2)]),(4,[]),(3,[(3,2,3)]),(0,[(0,0,2),(3,3,1)]),(5,[]),(6,[]),(2,[]),(7,[]),(2,[(1,0,2)]),(8,[(3,0,1),(0,1,3)]),(0,[]),(9,[]),(3,[]),(8,[]),(8,[(0,1,2),(3,4,3)]),(10,[]),(8,[(3,0,1),(0,1,2)]),(2,[(3,0,2)]),(11,[]),(10,[(0,0,2)]),(12,[(0,0,2),(0,0,3)]),(12,[]),(12,[(3,0,2),(0,0,1)]),(8,[(0,2,3)]),(12,[(3,0,2),(3,0,3)]),(8,[(3,0,1)]),(8,[(3,1,3),(3,0,1)]),(3,[(2,1,3)]),(3,[(0,1,3),(1,4,0)]),(12,[(0,1,3),(3,4,2)]),(12,[(0,1,3),(1,4,2)]),(3,[(2,1,3),(1,4,2)]),(8,[(3,1,2),(1,4,0)]),(8,[(3,0,1),(3,1,2)]),(8,[(0,1,3),(3,4,2)]),(8,[(3,1,3)]),(8,[(3,1,3),(1,4,0)]),(8,[(0,1,3)]),(12,[(1,0,2),(0,4,1)]),(12,[(0,0,1),(1,4,2)]),(12,[(0,0,1),(3,4,2)]),(8,[(0,1,2)]),(12,[(0,0,1),(3,4,3)]),(12,[(3,0,2),(1,0,2)]),(12,[(1,0,2)]),(2,[(1,0,1)]),(12,[(1,0,2),(0,1,3)]),(12,[(3,1,3),(1,0,2)]),(12,[(0,2,3),(1,0,2)]),(12,[(1,0,2),(0,4,3)]),(12,[(2,0,2)]),(12,[(3,0,2),(0,4,3)]),(12,[(3,0,2),(3,4,3)]),(12,[(3,0,2),(0,1,3)]),(12,[(3,1,3),(3,0,2)]),(12,[(3,0,2),(0,2,3)]),(12,[(3,2,3),(3,0,2)]),(12,[(3,0,3),(1,4,2)]),(12,[(3,0,3),(3,4,2)]),(3,[(0,1,3)]),(12,[(0,1,2),(3,4,3)]),(12,[(0,0,1)]),(12,[(2,1,2)]),(12,[(0,1,2)]),(12,[(0,1,3),(1,4,0)]),(12,[(0,1,3),(3,2,3)]),(8,[(3,1,2)]),(12,[(0,2,3),(1,4,0)]),(12,[(3,2,3),(1,4,0)]),(12,[(3,0,3)]),(12,[(0,0,3)]),(12,[(3,2,3)]),(12,[(0,2,3)]),(12,[(3,0,1)]),(12,[(3,0,2)]),(12,[(0,1,3)]),(12,[(3,1,3)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[4,6,12,14,16,17,18,20,24,25,26,27,28,30,31],[0,1,2,5,7,9,10,11,15,19,21,22,23,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [16,64,4096,16384,65536,131072,262144,1048576,16777216,33554432,67108864,134217728,268435456,1073741824,2147483648]
def s33_QM : List Nat := [1,2,4,32,128,512,1024,2048,32768,524288,2097152,4194304,8388608,536870912]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 81 81 16383 15 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,65540]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[5,1,0,16,17,9,22,14,15,10,11,8,25,6,29,27],[4,28,48,41,30,39,13,81,20,54,45,2,104,19,23,78],[83,87,96,108,73,79,90,93,94,102,105,106,107,85,86,89],[91,95,103,109,24,63,69,75,76,97,101,18,202,42,74,84],[88,92,111,118,130,134,154,158,160,174,31,186,199,82,98,99],[100,113,123,125,126,138,141,142,143,151,157,168,173,183,197,12],[114,115,116,121,122,124,127,132,133,140,144,145,150,153,155,161],[162,166,170,172,176,177,178,185,187,191,196,198,210,215,218,110],[112,120,129,135,136,139,146,147,148,149,156,159,165,167,169,171],[33,180,181,182,189,190,193,194,200,201,204,206,207,209,211,212],[219,67,117,128,131,137,26,152,163,175,179,35,184,192,195,203],[205,208,216,217,220,221,223,233,234,44,65,66,3,21,119,164],[34,188,213,214,222,225,226,229,230,231,232,235,57,62,238,70],[278,80,32,37,40,224,227,228,43,46,50,56,59,60,236,237],[239,240,241,242,68,243,247,250,251,254,258,259,260,262,265,268],[269,270,271,272,274,277,282,283,291,293,294,295,301,302,303,72],[77,7,36,38,47,49,51,52,53,55,58]]
def s33_d_2 : List (List Nat) := [[w75,w76,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_2 : LevelN true s33_T 2 s33_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 1) rfl rfl (by decide +kernel)
def s33_x_2 := toC16 s33_d_2
theorem s33_n_2 : 1 = s33_d_2.length := rfl
def s33_d_3_0 : List (List Nat) := [[w75,w78,w0,w2],[w20,w79,w80,w31],[w75,w80,w78,w0],[w75,w80,w0,w81],[w16,w82,w2,w83],[w84,w77,w3,w31],[w75,w77,w2,w31],[w76,w85,w77,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3_0 : LevelN true s33_T 3 s33_d_3_0 := levelStep_fast (nl := 1) (nx := s33_x_2) (decHints s33_P 4 [13315250]) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_d_3_1 : List (List Nat) := [[w75,w76,w86,w15],[w76,w87,w0,w88],[w76,w0,w85,w89],[w76,w90,w0,w85],[w75,w76,w0,w91],[w75,w76,w16,w92],[w93,w85,w2,w83],[w94,w93,w85,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3_1 : LevelN true s33_T 3 s33_d_3_1 := levelStep_fast (nl := 1) (nx := s33_x_2) (decHints s33_P 2 [52171]) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_d_3_2 : List (List Nat) := [[w75,w95,w0,w96],[w75,w95,w78,w0],[w75,w76,w0,w97],[w75,w98,w2,w96],[w75,w76,w98,w2],[w76,w93,w88,w85],[w75,w76,w93,w85],[w76,w99,w0,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3_2 : LevelN true s33_T 3 s33_d_3_2 := levelStep_fast (nl := 1) (nx := s33_x_2) (decHints s33_P 0 []) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_d_3_3 : List (List Nat) := [[w76,w0,w85,w100],[w99,w0,w101,w2],[w75,w84,w0,w102],[w103,w85,w2,w83],[w75,w76,w103,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3_3 : LevelN true s33_T 3 s33_d_3_3 := levelStep_fast (nl := 1) (nx := s33_x_2) (decHints s33_P 0 []) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_d_3 : List (List Nat) := ((s33_d_3_0 ++ s33_d_3_1) ++ (s33_d_3_2 ++ s33_d_3_3))
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := (LevelN_append (LevelN_append s33_l_3_0 s33_l_3_1) (LevelN_append s33_l_3_2 s33_l_3_3))
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 29 = s33_d_3.length := rfl
def s33_d_4_0 : List (List Nat) := [[w20,w104,w0,w2,w31],[w20,w78,w0,w2,w31],[w78,w0,w85,w2,w3],[w105,w78,w0,w1,w2],[w75,w80,w0,w2,w31],[w80,w0,w2,w83,w31],[w20,w80,w0,w72,w31],[w20,w80,w0,w31,w96]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_0 : LevelN true s33_T 4 s33_d_4_0 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 8 [9554807868928715]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_1 : List (List Nat) := [[w74,w20,w80,w0,w31],[w20,w76,w80,w0,w31],[w76,w80,w0,w85,w3],[w20,w104,w80,w0,w31],[w20,w80,w78,w0,w31],[w80,w78,w0,w85,w3],[w105,w80,w78,w0,w1],[w75,w80,w0,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_1 : LevelN true s33_T 4 s33_d_4_1 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 9 [14127537979691639052,5]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_2 : List (List Nat) := [[w80,w0,w83,w31],[w20,w80,w0,w31,w81],[w106,w20,w80,w0,w31],[w20,w107,w0,w2,w31],[w20,w16,w82,w2,w31],[w16,w82,w85,w2,w3],[w82,w0,w2,w83],[w75,w16,w14,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_2 : LevelN true s33_T 4 s33_d_4_2 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 15 [2446030827908324187,194800439564]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_3 : List (List Nat) := [[w16,w14,w2,w83,w31],[w20,w16,w14,w72,w31],[w20,w76,w16,w14,w31],[w84,w16,w14,w3,w31],[w76,w16,w14,w85,w3],[w20,w108,w0,w2,w31],[w20,w14,w109,w2,w31],[w75,w110,w0,w85,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_3 : LevelN true s33_T 4 s33_d_4_3 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 6 [723649069]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_4 : List (List Nat) := [[w85,w111,w2,w3,w31],[w0,w1,w2,w112,w31],[w0,w35,w2,w83,w31],[w0,w35,w2,w112,w31],[w0,w1,w2,w89,w31],[w0,w85,w2,w15,w83],[w113,w0,w1,w2,w31],[w20,w84,w0,w15,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_4 : LevelN true s33_T 4 s33_d_4_4 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 5 [35049233]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_5 : List (List Nat) := [[w20,w87,w0,w2,w31],[w87,w0,w19,w2,w31],[w85,w77,w2,w3,w31],[w86,w84,w15,w3,w31],[w75,w86,w2,w15,w31],[w76,w86,w85,w15,w3],[w75,w84,w0,w15,w31],[w87,w0,w88,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_5 : LevelN true s33_T 4 s33_d_4_5 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 15 [15474662043148053565,12928201068324]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_6 : List (List Nat) := [[w75,w87,w0,w2,w31],[w76,w87,w0,w85,w3],[w87,w0,w2,w114,w31],[w87,w0,w115,w2,w31],[w0,w85,w2,w89,w31],[w75,w76,w0,w85,w15],[w76,w0,w88,w85,w15],[w116,w0,w1,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_6 : LevelN true s33_T 4 s33_d_4_6 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 8 [125081494277152188]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_7 : List (List Nat) := [[w117,w0,w1,w2,w31],[w75,w0,w118,w2,w31],[w20,w119,w0,w2,w31],[w59,w0,w2,w83,w31],[w75,w0,w120,w1,w2],[w20,w0,w120,w85,w2],[w0,w120,w19,w85,w2],[w0,w120,w85,w121,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_7 : LevelN true s33_T 4 s33_d_4_7 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 2 [102235]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_8 : List (List Nat) := [[w84,w0,w120,w85,w3],[w0,w120,w88,w85,w2],[w75,w0,w120,w85,w2],[w0,w120,w122,w1,w2],[w20,w16,w123,w2,w31],[w16,w124,w1,w2,w83],[w16,w0,w85,w2,w83],[w20,w0,w91,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_8 : LevelN true s33_T 4 s33_d_4_8 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 1 [91]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_9 : List (List Nat) := [[w20,w84,w16,w0,w31],[w20,w76,w16,w0,w85],[w76,w16,w0,w19,w85],[w75,w0,w91,w2,w31],[w76,w0,w85,w91,w3],[w84,w16,w92,w3,w31],[w75,w16,w92,w2,w31],[w76,w16,w92,w85,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_9 : LevelN true s33_T 4 s33_d_4_9 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 14 [992696078015709730,14438642]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_10 : List (List Nat) := [[w75,w84,w16,w0,w31],[w75,w76,w16,w0,w85],[w125,w76,w16,w85,w3],[w76,w16,w0,w88,w85],[w124,w123,w0,w2,w83],[w20,w126,w0,w2,w31],[w20,w127,w0,w6,w31],[w124,w0,w6,w2,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_10 : LevelN true s33_T 4 s33_d_4_10 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 5 [231522850]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_11 : List (List Nat) := [[w75,w103,w1,w2,w31],[w0,w85,w128,w2,w83],[w0,w85,w2,w121,w83],[w84,w0,w85,w2,w83],[w20,w93,w85,w2,w31],[w20,w76,w84,w0,w85],[w84,w129,w0,w2,w31],[w20,w98,w72,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_11 : LevelN true s33_T 4 s33_d_4_11 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 8 [10612085452123]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_12 : List (List Nat) := [[w93,w88,w1,w2,w31],[w75,w93,w1,w2,w31],[w93,w19,w85,w2,w31],[w76,w84,w0,w88,w1],[w76,w84,w0,w19,w85],[w75,w95,w0,w2,w31],[w76,w95,w0,w85,w3],[w95,w78,w0,w85,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_12 : LevelN true s33_T 4 s33_d_4_12 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 5 [214729276028]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_13 : List (List Nat) := [[w75,w95,w0,w31],[w75,w76,w92,w0,w2],[w130,w0,w85,w2,w31],[w94,w0,w85,w128,w2],[w131,w76,w0,w85,w2],[w75,w0,w97,w2,w31],[w76,w0,w85,w97,w3],[w84,w0,w2,w132,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_13 : LevelN true s33_T 4 s33_d_4_13 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 11 [2243598329659184561,147956]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_14 : List (List Nat) := [[w76,w0,w85,w2,w132],[w86,w0,w2,w133,w31],[w75,w130,w0,w2,w31],[w75,w86,w0,w2,w83],[w75,w76,w86,w0,w2],[w76,w0,w134,w85,w3],[w76,w85,w135,w2,w3],[w75,w98,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_14 : LevelN true s33_T 4 s33_d_4_14 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 11 [12775940234941837090,16601589]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_15 : List (List Nat) := [[w76,w98,w85,w2,w3],[w75,w76,w0,w136,w2],[w75,w137,w85,w2,w31],[w93,w88,w85,w2,w31],[w75,w93,w85,w2,w31],[w76,w93,w85,w3],[w99,w0,w85,w2,w31],[w94,w0,w85,w2,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_15 : LevelN true s33_T 4 s33_d_4_15 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 15 [9038140046065871869,8530276482540]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_16 : List (List Nat) := [[w76,w0,w88,w85,w121],[w0,w85,w2,w100,w31],[w75,w76,w0,w85,w121],[w0,w85,w101,w2,w133],[w76,w84,w0,w85,w133],[w76,w0,w85,w2,w133],[w76,w84,w0,w85,w138],[w75,w84,w0,w101,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_16 : LevelN true s33_T 4 s33_d_4_16 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 8 [948990668514794732]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_17 : List (List Nat) := [[w84,w94,w0,w85,w2],[w76,w84,w0,w88,w85],[w75,w76,w84,w0,w85],[w75,w99,w0,w2,w31],[w84,w99,w0,w2,w31],[w75,w84,w0,w2,w83],[w75,w76,w84,w0,w2],[w84,w139,w0,w85,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_17 : LevelN true s33_T 4 s33_d_4_17 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 14 [10452038150473630389,47901]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_18 : List (List Nat) := [[w0,w140,w85,w2,w83],[w0,w85,w2,w141,w83],[w75,w142,w85,w2,w31],[w75,w103,w85,w2,w31],[w75,w76,w0,w85,w141],[w0,w85,w143,w2,w83],[w75,w144,w0,w85,w2],[w75,w76,w0,w85,w143]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_18 : LevelN true s33_T 4 s33_d_4_18 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 11 [6402105213965616565,43]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_19 : List (List Nat) := [[w75,w0,w85,w2,w102],[w75,w76,w0,w101,w2],[w145,w76,w0,w85,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_19 : LevelN true s33_T 4 s33_d_4_19 := levelStep_fast (nl := 29) (nx := s33_x_3) (decHints s33_P 2 [469]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s33_d_4 : List (List Nat) := ((((s33_d_4_0 ++ s33_d_4_1) ++ (s33_d_4_2 ++ (s33_d_4_3 ++ s33_d_4_4))) ++ ((s33_d_4_5 ++ s33_d_4_6) ++ (s33_d_4_7 ++ (s33_d_4_8 ++ s33_d_4_9)))) ++ (((s33_d_4_10 ++ s33_d_4_11) ++ (s33_d_4_12 ++ (s33_d_4_13 ++ s33_d_4_14))) ++ ((s33_d_4_15 ++ s33_d_4_16) ++ (s33_d_4_17 ++ (s33_d_4_18 ++ s33_d_4_19)))))
set_option maxRecDepth 16384 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s33_l_4_0 s33_l_4_1) (LevelN_append s33_l_4_2 (LevelN_append s33_l_4_3 s33_l_4_4))) (LevelN_append (LevelN_append s33_l_4_5 s33_l_4_6) (LevelN_append s33_l_4_7 (LevelN_append s33_l_4_8 s33_l_4_9)))) (LevelN_append (LevelN_append (LevelN_append s33_l_4_10 s33_l_4_11) (LevelN_append s33_l_4_12 (LevelN_append s33_l_4_13 s33_l_4_14))) (LevelN_append (LevelN_append s33_l_4_15 s33_l_4_16) (LevelN_append s33_l_4_17 (LevelN_append s33_l_4_18 s33_l_4_19)))))
def s33_x_4 := toC16 s33_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_4 : 155 = s33_d_4.length := by decide +kernel
def s33_d_5_0 : List (List Nat) := [[w16,w1,w146,w3,w31],[w147,w0,w1,w2,w31],[w0,w35,w146,w3,w31],[w0,w85,w146,w3,w31],[w147,w0,w1,w146,w31],[w105,w0,w1,w146,w31],[w104,w0,w1,w2,w3,w31],[w78,w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_0 : LevelN true s33_T 5 s33_d_5_0 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 62 [16179324073325035554,1153220640758632998,16149362974703886608,3220638883101278757,1089847839]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_1 : List (List Nat) := [[w20,w80,w0,w2,w31],[w80,w0,w85,w2,w3,w31],[w80,w0,w1,w72,w3,w31],[w76,w80,w0,w1,w3,w31],[w105,w80,w0,w1,w2,w31],[w104,w80,w0,w1,w3,w31],[w80,w78,w0,w1,w3,w31],[w20,w80,w0,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_1 : LevelN true s33_T 5 s33_d_5_1 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 63 [2464380684787040665,5571224074272776139,6754392588294669500,1647698189718975533,13910629766179897612,4752176533051223760,7500492]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_2 : List (List Nat) := [[w80,w0,w85,w3,w31],[w105,w80,w0,w1,w31],[w107,w0,w1,w2,w3,w31],[w16,w82,w1,w2,w3,w31],[w82,w0,w6,w2,w3,w31],[w20,w82,w0,w2,w31],[w82,w0,w85,w2,w3],[w16,w14,w6,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_2 : LevelN true s33_T 5 s33_d_5_2 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 58 [12731995538029658127,2357300218105592864,6129448489227145715,18208959143712119771,8147015239999103569,2101740]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_3 : List (List Nat) := [[w20,w16,w14,w2,w31],[w16,w14,w85,w2,w3,w31],[w16,w14,w1,w72,w3,w31],[w76,w16,w14,w1,w3,w31],[w105,w16,w14,w1,w2,w31],[w148,w14,w0,w2,w3,w31],[w75,w14,w0,w2,w31],[w14,w0,w2,w83,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_3 : LevelN true s33_T 5 s33_d_5_3 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 68 [8584559062942485657,10168157003966373847,5773646114693582112,8947845567077782037,17094835547141844402,18184266301530954581,45702107]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_4 : List (List Nat) := [[w20,w14,w0,w72,w2,w31],[w20,w76,w14,w0,w2,w31],[w84,w14,w0,w2,w3,w31],[w76,w14,w0,w85,w2,w3],[w108,w0,w1,w2,w3,w31],[w14,w109,w1,w2,w3,w31],[w0,w1,w2,w149,w31],[w0,w134,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_4 : LevelN true s33_T 5 s33_d_5_4 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 31 [14010964818661919922,10186301268300968411,9295852944764191986]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_5 : List (List Nat) := [[w76,w5,w0,w85,w2,w3],[w110,w0,w85,w2,w3],[w110,w0,w1,w72,w2,w3],[w150,w1,w2,w3,w31],[w29,w35,w2,w3,w31],[w151,w29,w1,w2,w31],[w0,w85,w152,w2,w3,w31],[w153,w29,w85,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_5 : LevelN true s33_T 5 s33_d_5_5 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 35 [8589858985111466850,432532747670544864,670647343987774]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_6 : List (List Nat) := [[w75,w29,w0,w85,w2,w31],[w76,w29,w0,w85,w2,w3],[w154,w105,w29,w1,w2,w31],[w16,w35,w2,w3,w31],[w151,w16,w1,w2,w31],[w155,w0,w1,w2,w31],[w20,w0,w35,w2,w31],[w151,w0,w35,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_6 : LevelN true s33_T 5 s33_d_5_6 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 64 [29790590375109211,16185943660695521959,1881002802349113729,12048082219149499162,196675438195219]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_7 : List (List Nat) := [[w155,w0,w35,w2,w31],[w0,w156,w2,w3,w31],[w157,w0,w2,w3,w31],[w105,w0,w35,w2,w31],[w151,w27,w0,w2,w3,w31],[w151,w27,w0,w2,w31],[w75,w0,w1,w2,w15,w31],[w0,w1,w2,w15,w83,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_7 : LevelN true s33_T 5 s33_d_5_7 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 53 [11646609535907590881,1272830944245514257,16188751947977593312,17970195610986835843,3733888]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_8 : List (List Nat) := [[w20,w0,w85,w2,w15,w31],[w20,w0,w1,w72,w15,w31],[w20,w0,w1,w2,w158,w31],[w84,w0,w1,w15,w3,w31],[w87,w0,w1,w2,w3,w31],[w86,w85,w2,w15,w3,w31],[w84,w0,w85,w15,w3,w31],[w87,w0,w85,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_8 : LevelN true s33_T 5 s33_d_5_8 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 39 [9414826793887076241,17417745275072619289,17879037836762034066,795926510051986321,622624474869]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_9 : List (List Nat) := [[w87,w0,w2,w3,w31],[w75,w0,w85,w2,w15,w31],[w76,w0,w85,w15,w3],[w151,w0,w85,w2,w31],[w0,w159,w2,w3,w31],[w151,w160,w0,w2,w31],[w0,w161,w1,w2,w31],[w162,w0,w1,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_9 : LevelN true s33_T 5 s33_d_5_9 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 78 [18243822469163186543,724926646468484992,10443847987370410608,12731677314976285936,9042383812100096,193559728757410,3316928207826028714]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_10 : List (List Nat) := [[w151,w0,w1,w2,w163,w31],[w0,w1,w2,w163,w31],[w0,w164,w2,w3,w31],[w0,w1,w2,w165,w31],[w0,w122,w1,w2,w15,w31],[w16,w150,w1,w2,w3,w31],[w0,w85,w118,w2,w3,w31],[w12,w85,w128,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_10 : LevelN true s33_T 5 s33_d_5_10 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 33 [1157724207904264200,3105917316773711872,26290641439]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_11 : List (List Nat) := [[w75,w12,w0,w85,w2,w31],[w20,w16,w59,w0,w2,w31],[w119,w0,w1,w2,w3,w31],[w20,w59,w0,w2,w31],[w20,w166,w0,w1,w2,w31],[w20,w0,w120,w1,w2,w31],[w0,w120,w85,w1,w2,w3],[w0,w120,w85,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_11 : LevelN true s33_T 5 s33_d_5_11 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 44 [12800623734161022811,8579958990078808497,3729529264250529009,17506691577006914335,52876865599]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_12 : List (List Nat) := [[w0,w120,w1,w72,w2,w3],[w105,w0,w120,w1,w2],[w16,w123,w1,w2,w3,w31],[w20,w16,w124,w1,w2,w31],[w20,w16,w0,w6,w2,w31],[w167,w20,w16,w1,w2,w31],[w75,w16,w0,w1,w2,w31],[w16,w0,w1,w2,w83,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_12 : LevelN true s33_T 5 s33_d_5_12 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 31 [16498670395834085811,13184612417500303679,14857254347660923575,970420327423]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_13 : List (List Nat) := [[w20,w16,w0,w85,w2,w31],[w20,w16,w0,w1,w72,w31],[w20,w76,w16,w0,w1,w31],[w0,w1,w91,w2,w3,w31],[w16,w0,w1,w121,w3,w31],[w84,w16,w0,w1,w3,w31],[w76,w16,w0,w85,w1,w3],[w0,w85,w91,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_13 : LevelN true s33_T 5 s33_d_5_13 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 38 [17455807154669157919,17585165787798001072,15141734768274054086,4662902303810076520,61939]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_14 : List (List Nat) := [[w16,w92,w85,w2,w3,w31],[w16,w0,w85,w121,w3,w31],[w84,w16,w0,w85,w3,w31],[w75,w16,w0,w85,w2,w31],[w76,w16,w0,w85,w2,w3],[w76,w16,w0,w85,w3],[w76,w16,w0,w1,w72,w3],[w168,w105,w16,w1,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_14 : LevelN true s33_T 5 s33_d_5_14 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 43 [18234799996403451679,17599998006876252146,4895518094482427873,10977956541543743,17622540220804067103,7031635]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_15 : List (List Nat) := [[w16,w0,w122,w1,w2,w31],[w0,w169,w2,w3,w31],[w170,w0,w1,w2,w31],[w20,w124,w123,w0,w2,w31],[w126,w0,w1,w2,w3,w31],[w20,w123,w0,w2,w31],[w127,w0,w6,w1,w3,w31],[w58,w127,w0,w1,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_15 : LevelN true s33_T 5 s33_d_5_15 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 37 [1729664904966755573,1953264759551766024,17859910799615439121,2487268]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_16 : List (List Nat) := [[w20,w127,w0,w1,w2,w31],[w20,w124,w0,w6,w2,w31],[w171,w0,w1,w2,w3,w31],[w124,w0,w1,w2,w83],[w172,w0,w1,w2,w31],[w1,w135,w2,w3,w31],[w20,w0,w136,w2,w31],[w20,w148,w0,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_16 : LevelN true s33_T 5 s33_d_5_16 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 72 [6135585056987701041,4543669703823193521,1746083495733307633,6994478764292180840,2390198757226123441,13525816818221560177,805861274155]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_17 : List (List Nat) := [[w148,w0,w85,w2,w3],[w75,w0,w6,w2,w31],[w0,w6,w2,w83,w31],[w20,w0,w6,w72,w2,w31],[w0,w85,w2,w173,w3],[w20,w0,w1,w174,w2,w31],[w20,w0,w1,w2,w175,w31],[w20,w0,w176,w1,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_17 : LevelN true s33_T 5 s33_d_5_17 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 53 [12837951733550367795,10389728866422428338,3538194520619070809,1261343818260885779,3]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_18 : List (List Nat) := [[w20,w0,w1,w2,w177,w31],[w20,w0,w178,w1,w2,w31],[w20,w0,w1,w2,w179,w31],[w20,w0,w140,w1,w2,w31],[w20,w0,w1,w143,w2,w31],[w75,w0,w140,w1,w2,w31],[w75,w0,w1,w2,w141,w31],[w75,w0,w1,w143,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_18 : LevelN true s33_T 5 s33_d_5_18 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 34 [3409560841019797893,2500927360494548244,1285582820191]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_19 : List (List Nat) := [[w0,w85,w2,w83],[w20,w0,w85,w128,w2,w31],[w20,w0,w85,w2,w121,w31],[w20,w84,w0,w85,w2,w31],[w20,w84,w0,w2,w31],[w20,w76,w0,w85,w2],[w20,w0,w1,w2,w180,w31],[w20,w0,w136,w72,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_19 : LevelN true s33_T 5 s33_d_5_19 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 92 [2259541430787339249,4275468493541940894,5042151915875592507,9509831732654445303,1268254156683940149,17527745467790826395,6033022202829487972,16211457892360532794,12293482551413701002]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_20 : List (List Nat) := [[w20,w0,w109,w1,w2,w31],[w20,w0,w181,w2,w31],[w75,w0,w1,w128,w2,w31],[w0,w1,w182,w2,w3,w31],[w131,w0,w1,w2,w31],[w93,w85,w1,w2,w3,w31],[w75,w0,w1,w2,w121,w31],[w93,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_20 : LevelN true s33_T 5 s33_d_5_20 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 41 [3684713129812629263,3122422486373088177,18406128089468809769,12261994737214401042,992]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_21 : List (List Nat) := [[w183,w0,w1,w2,w31],[w75,w84,w0,w1,w2,w31],[w76,w84,w0,w85,w1,w3],[w84,w0,w1,w2,w133,w31],[w0,w1,w2,w133,w31],[w75,w76,w0,w85,w1,w2],[w0,w85,w184,w3,w31],[w95,w0,w85,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_21 : LevelN true s33_T 5 s33_d_5_21 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 51 [3121757118010043221,17415628732654575377,572156510009531143,1225260647360189113,1118570304650608930,8944]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_22 : List (List Nat) := [[w95,w0,w85,w3,w31],[w84,w92,w0,w2,w3,w31],[w75,w92,w0,w2,w31],[w76,w92,w0,w85,w2,w3],[w0,w88,w85,w128,w2,w31],[w75,w0,w85,w128,w2,w31],[w0,w85,w182,w2,w3,w31],[w131,w0,w85,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_22 : LevelN true s33_T 5 s33_d_5_22 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 55 [12763979737552384015,3292449454777442480,12708926919278092078,18234831830976823805,4556590549734519041,17734657648724951335,149]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_23 : List (List Nat) := [[w76,w0,w85,w128,w2,w3],[w0,w85,w97,w2,w3,w31],[w0,w85,w2,w132,w31],[w86,w0,w136,w2,w3,w31],[w86,w84,w0,w2,w3,w31],[w75,w86,w0,w85,w2,w31],[w75,w86,w0,w2,w31],[w76,w86,w0,w85,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_23 : LevelN true s33_T 5 s33_d_5_23 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 56 [16427524363095332358,11195804578116435723,11741664823812164395,17577868444268084543,2891076952262845019,18320364227109292530,13682996661]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_24 : List (List Nat) := [[w0,w134,w85,w2,w3,w31],[w76,w153,w0,w85,w2,w3],[w85,w135,w2,w3,w31],[w98,w85,w2,w3,w31],[w75,w0,w136,w2,w31],[w76,w0,w136,w85,w2,w3],[w137,w85,w2,w3,w31],[w93,w85,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_24 : LevelN true s33_T 5 s33_d_5_24 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 72 [16240367623734316916,17429224201069310306,1535923074213290709,12797855060265712401,774160716651363259,2470210926713176335,8011352160201564896,0]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_25 : List (List Nat) := [[w0,w88,w85,w2,w121,w31],[w75,w0,w85,w2,w121,w31],[w76,w0,w85,w121,w3],[w183,w0,w85,w2,w31],[w84,w0,w85,w2,w133,w31],[w0,w85,w2,w133,w31],[w84,w0,w85,w138,w2,w31],[w84,w0,w85,w101,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_25 : LevelN true s33_T 5 s33_d_5_25 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 70 [5939991168627466044,17993427833247962361,500005130008180022,195150134540431531,17987183397855861003,816776545100077894,10739725670639333503,12355618185851064219]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_26 : List (List Nat) := [[w84,w0,w88,w85,w2,w31],[w84,w0,w2,w3,w185,w31],[w75,w84,w0,w85,w2,w31],[w75,w84,w0,w2,w3,w31],[w75,w84,w0,w2,w31],[w76,w84,w0,w85,w2,w3],[w76,w84,w0,w85,w3],[w75,w0,w140,w85,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_26 : LevelN true s33_T 5 s33_d_5_26 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 60 [13354104765512503631,6156158093500552953,10309205712047901483,3132246611729721785,13510688498297548587,12247745340862167225,6265438526793252966,2431631]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_27 : List (List Nat) := [[w75,w186,w0,w85,w2,w31],[w75,w0,w85,w2,w141,w31],[w75,w0,w85,w143,w2,w31],[w75,w0,w85,w2,w83],[w75,w76,w0,w85,w2],[w76,w0,w109,w85,w2,w3],[w76,w187,w0,w85,w2,w3],[w76,w0,w85,w101,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_27 : LevelN true s33_T 5 s33_d_5_27 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 76 [5893518250812253531,17661347357211266971,17389905705789525992,11020857981005263288,6169526441856412501,1220724802541124751,1104501276821954389,452119971438212849,175211929923632]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_28 : List (List Nat) := [[w0,w188,w2,w3,w31],[w189,w0,w1,w2,w31],[w1,w135,w72,w2,w3,w31],[w98,w1,w72,w2,w3,w31],[w105,w0,w1,w190,w2,w31],[w105,w0,w1,w191,w2,w31],[w105,w0,w1,w143,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_28 : LevelN true s33_T 5 s33_d_5_28 := levelStep_fast (nl := 155) (nx := s33_x_4) (decHints s33_P 16 [3316927518180704273,178495]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s33_d_5 : List (List Nat) := ((((s33_d_5_0 ++ (s33_d_5_1 ++ s33_d_5_2)) ++ ((s33_d_5_3 ++ s33_d_5_4) ++ (s33_d_5_5 ++ s33_d_5_6))) ++ ((s33_d_5_7 ++ (s33_d_5_8 ++ s33_d_5_9)) ++ ((s33_d_5_10 ++ s33_d_5_11) ++ (s33_d_5_12 ++ s33_d_5_13)))) ++ (((s33_d_5_14 ++ (s33_d_5_15 ++ s33_d_5_16)) ++ ((s33_d_5_17 ++ s33_d_5_18) ++ (s33_d_5_19 ++ s33_d_5_20))) ++ (((s33_d_5_21 ++ s33_d_5_22) ++ (s33_d_5_23 ++ s33_d_5_24)) ++ ((s33_d_5_25 ++ s33_d_5_26) ++ (s33_d_5_27 ++ s33_d_5_28)))))
set_option maxRecDepth 16384 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s33_l_5_0 (LevelN_append s33_l_5_1 s33_l_5_2)) (LevelN_append (LevelN_append s33_l_5_3 s33_l_5_4) (LevelN_append s33_l_5_5 s33_l_5_6))) (LevelN_append (LevelN_append s33_l_5_7 (LevelN_append s33_l_5_8 s33_l_5_9)) (LevelN_append (LevelN_append s33_l_5_10 s33_l_5_11) (LevelN_append s33_l_5_12 s33_l_5_13)))) (LevelN_append (LevelN_append (LevelN_append s33_l_5_14 (LevelN_append s33_l_5_15 s33_l_5_16)) (LevelN_append (LevelN_append s33_l_5_17 s33_l_5_18) (LevelN_append s33_l_5_19 s33_l_5_20))) (LevelN_append (LevelN_append (LevelN_append s33_l_5_21 s33_l_5_22) (LevelN_append s33_l_5_23 s33_l_5_24)) (LevelN_append (LevelN_append s33_l_5_25 s33_l_5_26) (LevelN_append s33_l_5_27 s33_l_5_28)))))
def s33_x_5 := toC16 s33_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_5 : 231 = s33_d_5.length := by decide +kernel
def s33_d_6_0 : List (List Nat) := [[w0,w1,w2,w146,w3,w31],[w0,w1,w146,w3,w31],[w80,w0,w1,w2,w3,w31],[w80,w0,w1,w3,w31],[w82,w0,w1,w2,w3,w31],[w16,w14,w1,w2,w3,w31],[w14,w0,w6,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_0 : LevelN true s33_T 6 s33_d_6_0 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 289 [482732899884802050,221557022221537793,1958504034728018039,1196385185040411,149194024335471330,1328886345344860530,3245702933389583375,233354922696973825,13959049647096009579,8584179140172772422,15063145575242131447,3228658037192327413,18284908104260915831,17443016599606923008,2868370137909654016,797346587102752465,13921747062669718303,7359475012463620102,17071441841211199991,12820058954173767601,914360888228800431,3346774603609913079,15812010874796755823,15195427790803505976,4967770775184544111,177]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_1 : List (List Nat) := [[w20,w14,w0,w2,w31],[w14,w0,w85,w2,w3,w31],[w14,w0,w1,w72,w2,w3,w31],[w76,w14,w0,w1,w2,w3,w31],[w105,w14,w0,w1,w2,w31],[w192,w0,w1,w2,w3,w31],[w193,w0,w1,w2,w3,w31],[w153,w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_1 : LevelN true s33_T 6 s33_d_6_1 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 233 [10489474597410380690,2536464443990143377,8276334618424584055,2266114560771977964,1460311091308248502,5842837483582189598,968574532693607441,3457413699124421361,3539087165789178647,86273119868626463,13080009330092721679,3110748378320925360,2530965963030012594,3101727945780886340,1983865468991122187,1202849301703779393,9479937694174867734,1230080833739665841,9346745007078772752,798844772072694200]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_2 : List (List Nat) := [[w5,w16,w1,w2,w3,w31],[w5,w0,w85,w2,w3,w31],[w5,w0,w1,w72,w2,w3,w31],[w76,w5,w0,w1,w2,w3,w31],[w105,w5,w0,w1,w2,w31],[w110,w0,w1,w2,w3,w31],[w29,w1,w2,w15,w3,w31],[w124,w29,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_2 : LevelN true s33_T 6 s33_d_6_2 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 175 [3595686697488286563,4909261411927056995,2612673898047607076,9436786219038151286,17736884117033849009,3110748378319313026,3108121507413406386,1382926427188060686,2765810197492708422,8211386728058681202,506174794363518027,2450089041353275951,13837155788477612768,2182969580134212290]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_3 : List (List Nat) := [[w29,w0,w85,w2,w3,w31],[w29,w0,w1,w72,w2,w3,w31],[w76,w29,w0,w1,w2,w3,w31],[w105,w29,w0,w1,w2,w31],[w16,w1,w2,w15,w3,w31],[w0,w35,w1,w2,w3,w31],[w0,w35,w2,w15,w3,w31],[w0,w35,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_3 : LevelN true s33_T 6 s33_d_6_3 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 230 [5814346569024205056,8032503411511675723,5709521215035932776,7224419540182282791,10445539017239240518,2494322540520036440,2460289493658415794,218055568190546464,11310474534949417127,12040198864693497135,1737011850277557009,8219106309301838072,1157852750120284439,8578283093050657559,17343364428801813040,36581951783436692,99085860555834102,1271969004643643740,16145598291174820383,249523389730577]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_4 : List (List Nat) := [[w27,w0,w2,w15,w3,w31],[w20,w0,w1,w2,w15,w31],[w0,w85,w1,w2,w15,w3,w31],[w0,w85,w2,w15,w3,w31],[w160,w0,w2,w15,w3,w31],[w0,w1,w72,w15,w3,w31],[w76,w0,w1,w15,w3,w31],[w151,w0,w1,w2,w15,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_4 : LevelN true s33_T 6 s33_d_6_4 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 244 [6926571443246270242,13977799955901841952,1128341898469785097,8248328411523225754,1406523962253027234,14193856127741195123,13713197108432431701,288123934806692343,27022015439353255,4543128241337015839,5779231991820974578,2305917801588633605,2339478302683574322,14916015424375119904,2333462742444654843,19243701092806658,432416225602510850,289406867535997440,432352161750825632,17338868800295669039,516289]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_5 : List (List Nat) := [[w151,w0,w1,w2,w31],[w0,w1,w2,w158,w3,w31],[w194,w0,w1,w2,w3,w31],[w105,w0,w1,w2,w15,w31],[w0,w1,w2,w195,w3,w31],[w12,w16,w1,w2,w3,w31],[w12,w0,w85,w2,w3,w31],[w105,w12,w0,w1,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_5 : LevelN true s33_T 6 s33_d_6_5 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 245 [6848709194959796328,17599927503797584000,6920096576465931091,5695822078654049583,6945681189848981519,14194729406432943873,9259877678325171200,1167329600238370063,1947887068855143791,1584456857792143387,2314985793478528776,3099248602668736608,6917603794467422896,4613782869010293792,600026286915648,2305891389615044159,4545317908121458,6919502583434641589,2703709950952469440,4756402307344764594,537010692]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_6 : List (List Nat) := [[w16,w59,w0,w1,w2,w3,w31],[w59,w0,w1,w2,w3,w31],[w166,w0,w1,w2,w3,w31],[w0,w120,w1,w2,w3,w31],[w16,w71,w1,w2,w3,w31],[w16,w124,w1,w2,w3,w31],[w16,w0,w6,w1,w2,w3,w31],[w58,w16,w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_6 : LevelN true s33_T 6 s33_d_6_6 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 161 [3558815636977120787,1276913119237710353,4548098108778897220,13021616473763419928,2189083588671158401,1973775186895701092,7957826390926433160,17729253803795310911,8503361688976883891,13115683118343399094,13165711039274566756,7399948988351739494,177313964404974385,32]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_7 : List (List Nat) := [[w20,w16,w0,w1,w2,w31],[w16,w0,w85,w1,w2,w3,w31],[w16,w0,w85,w2,w3,w31],[w160,w16,w0,w2,w3,w31],[w16,w0,w1,w72,w2,w3,w31],[w16,w0,w1,w72,w3,w31],[w76,w16,w0,w1,w2,w3,w31],[w76,w16,w0,w1,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_7 : LevelN true s33_T 6 s33_d_6_7 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 219 [868186937728931992,4554044223247610415,9083572513290075927,8500086312121368519,17425535401245767458,965994581062653544,11490691417343235574,1596509579053089777,7369092290075907254,7034447110132332863,7385691294602872310,8530789001176953590,6268154307777361698,2613467078295970886,4919619720021320692,12637135902475568226,1294327629627926113,5409372011141314150,14141309504089883142,4599286479622698600,509628270]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_8 : List (List Nat) := [[w105,w16,w0,w1,w2,w31],[w0,w1,w2,w196,w3,w31],[w197,w0,w1,w2,w3,w31],[w124,w123,w0,w1,w2,w3,w31],[w123,w0,w1,w2,w3,w31],[w124,w0,w1,w2,w198,w3,w31],[w0,w1,w2,w198,w3,w31],[w124,w127,w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_8 : LevelN true s33_T 6 s33_d_6_8 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 187 [7774886617237379160,7359457021110452331,6926578616947336260,4629770953220317734,8287488702759968875,17872564923998019591,1471274101384420167,2757436316935397683,4917754189199079198,2429834615487205651,17429337338421902131,4951227329668952326,1373778224038938112,9344983730347707043,7226982177270137272]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_9 : List (List Nat) := [[w127,w0,w1,w2,w3,w31],[w124,w0,w6,w1,w2,w3,w31],[w58,w124,w0,w1,w2,w3,w31],[w20,w124,w0,w1,w2,w31],[w0,w1,w68,w2,w3,w31],[w58,w0,w6,w2,w3,w31],[w0,w136,w1,w2,w3,w31],[w148,w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_9 : LevelN true s33_T 6 s33_d_6_9 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 209 [1983865761079305282,3023743936425669698,16479408989050024559,17371775124422879761,6167847261867237686,8166511511792991035,18059767687608136499,5715721474983535142,7378885301029780337,3920227509008994145,1979605162244399904,3463570356494033990,1256830366029713427,10020993513198522797,800105313235578384,3765874847655143010,12249971645944137755,1765282511984004602,15252107]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_10 : List (List Nat) := [[w20,w0,w6,w2,w31],[w0,w6,w85,w2,w3,w31],[w0,w6,w1,w72,w2,w3,w31],[w105,w0,w6,w1,w2,w31],[w58,w0,w52,w1,w2,w3,w31],[w0,w52,w1,w2,w3,w31],[w199,w0,w1,w2,w3,w31],[w0,w1,w2,w173,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_10 : LevelN true s33_T 6 s33_d_6_10 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 216 [1842284032617976209,8822928772865257881,1512008496545507095,9185084961908003635,4904825814420011961,12773406001870352660,10030419017140897784,9907659301209574170,11036962818211493253,796621474645455458,1346772758292040516,3559544697357472289,4927422334575522323,76879373942616614,72357765025859611,15767950100510302722,1945612436994781210,1121160]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_11 : List (List Nat) := [[w58,w0,w85,w2,w3,w31],[w105,w58,w0,w1,w2,w31],[w167,w20,w0,w1,w2,w31],[w200,w20,w0,w1,w2,w31],[w201,w20,w0,w1,w2,w31],[w75,w20,w0,w1,w2,w31],[w75,w0,w1,w2,w31],[w0,w1,w2,w83,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_11 : LevelN true s33_T 6 s33_d_6_11 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 272 [1248395484822860129,1225279986606555413,11036962970235109427,3098551314224783458,12175474486715527182,10964163616510089464,17908723972442657176,10328312505702033577,1808504799579703690,10981739080472037513,10491303044404868440,9607630227984716177,9607630014364028810,3103738341222615433,10341765753253407547,13190809368473341838,4275361007273976290,12877290737308487467,6565849475765851058,4274956085992210223,1968611071896253365,14408063103660669781,12949348327158070101,11155]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_12 : List (List Nat) := [[w20,w0,w85,w2,w31],[w20,w0,w1,w72,w2,w31],[w20,w76,w0,w1,w2,w31],[w0,w85,w1,w128,w2,w3,w31],[w0,w1,w128,w2,w3,w31],[w0,w85,w1,w2,w121,w3,w31],[w0,w1,w2,w121,w3,w31],[w84,w0,w85,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_12 : LevelN true s33_T 6 s33_d_6_12 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 268 [1520902873858937233,4292974136226199833,8088308215319043199,716722236770466879,6031792367045917425,17560583372346203963,18108713458797292897,17558744614337966337,6031369201207979415,8859208543016360101,13426790634504823082,11473952136730661619,12619615380514780083,6329802332182981369,7352983418333173259,5696480027918742628,6849403734315460096,1256238177282442011,10318929896968392619,2981105054803167733,4616217040867696752,49558290451088192,1990324919260093184,3769711020319192131,4248406353518092049,14352143]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_13 : List (List Nat) := [[w84,w0,w1,w2,w3,w31],[w75,w0,w85,w1,w2,w31],[w76,w0,w85,w1,w2,w3],[w92,w0,w85,w2,w3,w31],[w0,w85,w128,w2,w3,w31],[w86,w0,w85,w2,w3,w31],[w153,w0,w85,w2,w3,w31],[w0,w136,w85,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_13 : LevelN true s33_T 6 s33_d_6_13 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 301 [1950415615714141794,13069320709334692063,17739454567219343793,17225988206306873328,12731881457634465264,13354670109225564842,6130158516396814995,1346905230648916721,12587344415566408491,8283327197605831475,15779104900428345258,12303089400470502362,17356593556689756093,1247780629049635103,17417098786689121045,1279016942844371450,795733015032894987,16097883724357527398,16072046027156227841,1253755474894084097,16072069025759233894,1612627605376252673,17635895991197200703,2484847654362430555,1231194222280570015,1258216310015385360,12798093662867713814,4692171863313290768,12777017442296971025,13308607437796902904,11622904]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_14 : List (List Nat) := [[w0,w85,w2,w121,w3,w31],[w199,w0,w85,w2,w3,w31],[w84,w0,w85,w2,w3,w31],[w75,w0,w85,w2,w31],[w76,w0,w85,w2,w3],[w202,w0,w1,w72,w2,w3,w31],[w0,w1,w2,w180,w3,w31],[w166,w0,w1,w72,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_14 : LevelN true s33_T 6 s33_d_6_14 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 257 [17320851940204594672,10456778527071109405,14695773396953770943,4626816526529332560,5769417981163679812,76843843985610001,2158650290078155008,17374307636599524305,17523543392905769813,17298347608702828538,2440911356054934045,13452446403071568884,16076367088413572090,2157599537795897377,13556361800846274978,13793385186105346035,4320064059894877975,18284363522184919893,14932621027321981931,3472801995130326785,2014529418919518000,3742650692679758783,6482295859463533296,1062093941344619504,2337920598405370319,3593592127277267446,25604605898404145,3593732322185192452,738391464727544242,0]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_15 : List (List Nat) := [[w0,w136,w1,w72,w2,w3,w31],[w203,w0,w1,w2,w3,w31],[w76,w0,w1,w72,w2,w3],[w76,w0,w109,w1,w2,w3,w31],[w0,w109,w1,w2,w3,w31],[w76,w187,w0,w1,w2,w3,w31],[w0,w181,w1,w2,w3,w31],[w168,w105,w0,w1,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_15 : LevelN true s33_T 6 s33_d_6_15 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 150 [1200969351494316511,1964471110642869935,300171022900104,5377475109667947521,7498212097705123844,12988965378180576768,12631741828425089462,1324688243568029287,3538571582651961761,799584144196700339,2159484966444488024,6149762427591088211,5625330]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_16 : List (List Nat) := [[w154,w105,w0,w1,w2,w31],[w75,w105,w0,w1,w2,w31],[w0,w122,w1,w2,w31],[w204,w105,w0,w1,w2,w31],[w205,w105,w0,w1,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_16 : LevelN true s33_T 6 s33_d_6_16 := levelStep_fast (nl := 231) (nx := s33_x_5) (decHints s33_P 128 [16105013772467852632,6149759128441292337,9606888861650479471,6149762690415976320,12875990713569203499,17444114943077929648,13066379779655329253,13269971031332872881,6162486513818972850,3110723481906636165,22052186877351179]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s33_d_6 : List (List Nat) := ((((s33_d_6_0 ++ s33_d_6_1) ++ (s33_d_6_2 ++ s33_d_6_3)) ++ ((s33_d_6_4 ++ s33_d_6_5) ++ (s33_d_6_6 ++ s33_d_6_7))) ++ (((s33_d_6_8 ++ s33_d_6_9) ++ (s33_d_6_10 ++ s33_d_6_11)) ++ ((s33_d_6_12 ++ s33_d_6_13) ++ (s33_d_6_14 ++ (s33_d_6_15 ++ s33_d_6_16)))))
set_option maxRecDepth 16384 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s33_l_6_0 s33_l_6_1) (LevelN_append s33_l_6_2 s33_l_6_3)) (LevelN_append (LevelN_append s33_l_6_4 s33_l_6_5) (LevelN_append s33_l_6_6 s33_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s33_l_6_8 s33_l_6_9) (LevelN_append s33_l_6_10 s33_l_6_11)) (LevelN_append (LevelN_append s33_l_6_12 s33_l_6_13) (LevelN_append s33_l_6_14 (LevelN_append s33_l_6_15 s33_l_6_16)))))
def s33_x_6 := toC16 s33_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_6 : 132 = s33_d_6.length := by decide +kernel
def s33_d_7_0 : List (List Nat) := [[w14,w0,w1,w2,w3,w31],[w5,w0,w1,w2,w3,w31],[w29,w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_0 : LevelN true s33_T 7 s33_d_7_0 := levelStep_fast (nl := 132) (nx := s33_x_6) (decHints s33_P 224 [8224132259463262691,8284355138442714231,4481881258992279993,18098032527472228135,3697736217114624882,13815857331165061965,3895344919014774239,13362985036454901534,1452077844402214689,2866020484711397156,2179417740813701643,17960907694522020025,8280838036107365212,3202536851528364594,18263262295349763442,8248187602494169714,2845556207939056172,2644207209170836775,15327086305393953239,513239275456976]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7_1 : List (List Nat) := [[w0,w1,w2,w15,w3,w31],[w12,w0,w1,w2,w3,w31],[w16,w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_1 : LevelN true s33_T 7 s33_d_7_1 := levelStep_fast (nl := 132) (nx := s33_x_6) (decHints s33_P 251 [5505868732766316391,507323488658684812,15853522875437341303,17849488388906110775,13252694228792127314,13262819459556473607,12938696022698342327,289365274043376887,8246644728107874607,1956733804397930279,2596080813329279979,9365084822863228676,16942585168796528306,13195592123237184235,18352184693742430990,8013653938005395122,7261141489734350072,17745948970118245196,8702774706134308758,17756370020267164151,9581260940636481218,8028674539754646391,5497887601382040058,15131003373991374699,267133119777899]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7_2 : List (List Nat) := [[w71,w0,w1,w2,w3,w31],[w124,w0,w1,w2,w3,w31],[w0,w6,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_2 : LevelN true s33_T 7 s33_d_7_2 := levelStep_fast (nl := 132) (nx := s33_x_6) (decHints s33_P 192 [4568663378857763908,3527179543331694368,2770525516459225330,2842866831460778742,6045052467571389735,7167151900980212495,4604078563733259507,11248686129890275169,7482562999174149406,3334710588031709031,3742748324727321151,12040343203086679621,12042122668205899599,17922276549189017847,7417740374664409891,4704216583696377585,7419086589447570938,795890164444642575,10427644696779772921,880395]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7_3 : List (List Nat) := [[w58,w0,w1,w2,w3,w31],[w20,w0,w1,w2,w31],[w0,w85,w1,w2,w3,w31],[w0,w85,w2,w3,w31],[w160,w0,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_3 : LevelN true s33_T 7 s33_d_7_3 := levelStep_fast (nl := 132) (nx := s33_x_6) (decHints s33_P 230 [2249404807145361265,10416562669794958911,16367752583791767835,34070616609849457,2175290976730299151,833175797107329801,5040402341530530655,10643059316358743033,17825800509220404847,16415888046222981012,4556301023339320306,15234858911647856411,13089421302717820468,6899779835609239728,14202086235290306039,1129493049304527290,212569974330563422,16398726378841461219,2246809177841328963,11959695189989080640,12442418962157154076,14266100870000090693,14611140869738261189,8421225411667747930,2181280021317908271,8677287225845]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7_4 : List (List Nat) := [[w0,w1,w72,w2,w3,w31],[w76,w0,w1,w2,w3,w31],[w105,w0,w1,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_4 : LevelN true s33_T 7 s33_d_7_4 := levelStep_fast (nl := 132) (nx := s33_x_6) (decHints s33_P 163 [5694576273623199164,535664236896057088,17430159665185029679,4556198472693059541,16454533521627336709,1221631433325419350,280367716498264148,529165461756004343,13061635667501753919,4688037986201033937,2236053711222712925,45568558743540220,17582603092968263002,16433903719744201971,6777678799668844280,1969321341204362539,2242038292322586382,17491258703745102583,132393781]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7 : List (List Nat) := ((s33_d_7_0 ++ s33_d_7_1) ++ (s33_d_7_2 ++ (s33_d_7_3 ++ s33_d_7_4)))
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := (LevelN_append (LevelN_append s33_l_7_0 s33_l_7_1) (LevelN_append s33_l_7_2 (LevelN_append s33_l_7_3 s33_l_7_4)))
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 17 = s33_d_7.length := rfl
def s33_d_8 : List (List Nat) := [[w0,w1,w2,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 17) (nx := s33_x_7) (decHints s33_P 39 [4408251034533573579,13561698639468568091,14727038362715271603,13241786671625519939,971489]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 9185231595533533048
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s34_B s12_B s12_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[3,5,6,9,10,11,13,14],[1,2,7,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,32,64,512,1024,2048,8192,16384]
def s34_QM : List Nat := [2,4,128,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 15 8 4 16 286331153 4294967295 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [1248]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 18266878819065462144
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s35_B s1_B s1_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[],[1]],[7,8,11,12,13,14,15],[0,3,5,6,9])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [128,256,2048,4096,8192,16384,32768]
def s35_QM : List Nat := [1,8,32,64,512]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 31 7 5 32 1108378657 34359738367 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,10,11,4,13,6,15,8,2,3,5,14,12,7]]
def s35_d_3 : List (List Nat) := [[w0,w6,w57,w3],[w32,w1,w2,w3],[w206,w1,w2,w3],[w0,w1,w40,w3],[w207,w0,w2,w3],[w208,w1,w2,w3],[w0,w209,w2,w3],[w210,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 8 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w0,w6,w1,w2,w3],[w0,w1,w2,w57,w3],[w58,w0,w1,w2,w3],[w0,w19,w1,w2,w3],[w0,w1,w2,w3,w211],[w20,w0,w1,w2,w3],[w21,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 8) (nx := s35_x_3) (decHints s35_P 12 [148461251993617]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 7 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 7) (nx := s35_x_4) (decHints s35_P 14 [3112468976968998368,949]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def stop_T : Nat := 3676048919013532162
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,5,13),(4,6,22),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (65535,4,[1,2,3,0],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (9838263505978427528,6,[5,4,2,3],false) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681743360,3,[3,2,1],true) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,8,[1,5,2,3,0],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (14699973487531969536,7,[5,4,0,2],false) := mkSlice (w := 10) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71776119077928960,6,[5,1,2,0],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294901760,5,[3,1,2,0],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (23925738098196565,6,[1,2,4,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18374686483949813760,5,[1,5,2,0],false) := mkSlice (w := 24) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (16711935,5,[1,2,4,0],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (2863311530,7,[3,4,2,1],true) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (5787213827046133840,5,[1,4,5,3],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14757395258967641292,8,[5,0,4,3,2],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361641481138401520,6,[5,1,4,0,3],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (93823560602965,4,[1,2,3,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (17361376567555522560,5,[5,0,1,3],false) := mkSlice (w := 20) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (6148914691236517205,8,[1,4,2,3,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (13889313184910721216,5,[5,0,4,3],false) := mkSlice (w := 6) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12297641735351828480,6,[3,2,5,1],true) := mkSlice (w := 17) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,3,5,0],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (47851476196393130,5,[4,5,1,2],true) := mkSlice (w := 1) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12297829379609722880,4,[3,4,2,1],true) := mkSlice (w := 33) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3435973836,5,[0,3,2,4],false) := mkSlice (w := 2) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1080880403494997760,4,[1,4,5,0],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (12297829382473034410,9,[3,4,2,5,1],true) := mkSlice (w := 1) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (17294086455919964160,5,[1,4,5,0],false) := mkSlice (w := 12) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4278255360,6,[1,2,4,0],false) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
def stop_Z : List SliceD := [(65535,4,[1,2,3,0],false),(9838263505978427528,6,[5,4,2,3],false),(281470681743360,3,[3,2,1],true),(18446462603027742720,8,[1,5,2,3,0],false),(14699973487531969536,7,[5,4,0,2],false),(71776119077928960,6,[5,1,2,0],false),(4294901760,5,[3,1,2,0],false),(23925738098196565,6,[1,2,4,5],false),(18374686483949813760,5,[1,5,2,0],false),(16711935,5,[1,2,4,0],false),(2863311530,7,[3,4,2,1],true),(5787213827046133840,5,[1,4,5,3],false),(14757395258967641292,8,[5,0,4,3,2],false),(17361641481138401520,6,[5,1,4,0,3],false),(93823560602965,4,[1,2,3,5],false),(17361376567555522560,5,[5,0,1,3],false),(6148914691236517205,8,[1,4,2,3,5],false),(13889313184910721216,5,[5,0,4,3],false),(12297641735351828480,6,[3,2,5,1],true),(1085086035472220160,4,[1,3,5,0],false),(47851476196393130,5,[4,5,1,2],true),(12297829379609722880,4,[3,4,2,1],true),(3435973836,5,[0,3,2,4],false),(1080880403494997760,4,[1,4,5,0],false),(12297829382473034410,9,[3,4,2,5,1],true),(17294086455919964160,5,[1,4,5,0],false),(4278255360,6,[1,2,4,0],false)]
set_option maxRecDepth 16384 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1),(0,1,2)]),(2,[]),(3,[]),(1,[(3,0,1),(3,1,2)]),(4,[(0,0,1),(1,0,2)]),(4,[(3,0,1),(1,0,2)]),(4,[(0,0,1),(3,4,3)]),(4,[]),(5,[(1,0,3),(0,0,1)]),(6,[]),(7,[(2,2,3),(3,4,0)]),(8,[(0,0,2)]),(9,[(0,0,2)]),(10,[(0,1,3)]),(7,[(0,0,2),(2,4,3)]),(11,[(0,0,1)]),(12,[(3,2,4),(1,0,1)]),(13,[(3,0,3),(0,1,2)]),(4,[(3,0,2)]),(14,[]),(12,[(3,0,1)]),(3,[(3,1,4)]),(11,[(2,0,1)]),(3,[(3,1,4),(1,0,1)]),(3,[(3,1,4),(2,0,1)]),(15,[(1,0,1)]),(10,[]),(10,[(0,1,2),(3,4,3)]),(7,[(2,2,3)]),(3,[(3,1,2),(3,5,0)]),(10,[(3,2,3),(0,1,3)]),(16,[(0,0,1),(2,0,2)]),(12,[(3,0,2),(3,5,4)]),(7,[(2,0,1),(0,0,2)]),(1,[(3,1,2)]),(12,[]),(3,[(1,1,4)]),(12,[(1,0,1)]),(4,[(0,1,3),(1,4,2)]),(4,[(1,0,2)]),(4,[(3,0,2),(3,1,3)]),(3,[(0,0,2),(3,5,3)]),(17,[(3,2,3)]),(4,[(3,0,2),(0,1,3)]),(4,[(0,1,3)]),(1,[(1,1,2)]),(4,[(1,1,3)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(12,[(1,0,2),(0,5,4)]),(12,[(0,2,4),(1,0,1)]),(12,[(1,0,2),(0,2,4)]),(12,[(3,0,2),(0,2,4)]),(12,[(3,2,4),(3,0,4)]),(4,[(0,1,3),(3,1,3)]),(3,[(2,0,1),(1,0,1)]),(4,[(3,0,1),(3,4,3)]),(12,[(3,0,2),(0,5,4)]),(3,[(2,0,1),(1,1,4)]),(3,[(3,1,2),(1,5,0)]),(10,[(0,1,3),(1,2,3)]),(17,[]),(10,[(0,1,3),(3,4,2)]),(5,[(3,0,1),(1,0,3)]),(5,[(0,0,1)]),(5,[(1,0,3)]),(16,[]),(17,[(1,0,1)]),(11,[]),(15,[]),(10,[(0,1,3),(1,4,2)]),(15,[(3,0,1)]),(3,[(3,0,2),(0,0,2)]),(18,[(2,1,3),(1,4,2)]),(1,[(3,1,2),(1,4,0)]),(7,[(0,0,2),(3,4,1)]),(3,[(3,0,2),(1,1,4)]),(16,[(0,0,1)]),(3,[(3,1,4),(1,0,2)]),(12,[(3,0,1),(3,0,4)]),(10,[(0,1,3),(3,1,3)]),(7,[(0,0,2)]),(4,[(0,1,3),(1,0,2)]),(1,[(0,1,2)]),(4,[(0,1,3),(1,0,1)]),(4,[(3,0,1),(0,1,3)]),(4,[(3,0,2),(3,0,3)]),(1,[(1,1,2),(0,4,3)]),(4,[(3,0,1),(0,4,3)]),(10,[(3,1,3)]),(16,[(0,1,2),(3,5,0)]),(19,[]),(8,[(1,1,3)]),(10,[(0,0,1),(3,4,2)]),(10,[(0,2,3)]),(16,[(0,0,2)]),(12,[(3,0,1),(3,2,4)]),(7,[(0,0,1)]),(3,[(3,1,4),(0,0,2)]),(12,[(3,0,1),(0,2,4)]),(7,[]),(12,[(3,0,1),(2,2,4)]),(17,[(3,0,1)]),(10,[(3,2,3)]),(3,[(3,1,4),(3,0,2)]),(12,[(1,2,4),(1,0,1)]),(12,[(3,0,1),(1,2,4)]),(12,[(2,2,4),(1,0,1)]),(12,[(3,2,4),(3,0,2)]),(16,[(0,0,1),(3,5,2)]),(4,[(0,1,3),(3,4,2)]),(20,[]),(12,[(0,2,4),(1,5,0)]),(4,[(0,1,3),(1,4,0)]),(4,[(1,0,3),(0,4,1)]),(10,[(0,2,3),(3,2,3)]),(4,[(3,0,3)]),(12,[(3,0,4),(3,5,2)]),(4,[(2,1,3),(1,4,0)]),(21,[]),(12,[(3,0,4),(3,0,2)]),(4,[(3,0,3),(3,0,1)]),(12,[(0,2,4)]),(12,[(3,2,4)]),(4,[(3,1,3)]),(22,[]),(3,[(0,0,2)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(4,[(3,0,1)]),(3,[(3,1,2)]),(5,[(1,0,1)]),(5,[(3,0,1)]),(4,[(0,1,3),(1,1,3)]),(5,[]),(3,[(3,0,2),(1,5,1)]),(3,[(1,0,1),(3,5,2)]),(3,[(3,0,2)]),(3,[(3,1,2),(3,0,2)]),(4,[(3,1,3),(1,4,0)]),(12,[(1,0,2),(3,5,4)]),(4,[(1,0,1),(3,4,3)]),(4,[(3,1,3),(1,0,3)]),(4,[(3,0,3),(3,1,3)]),(4,[(3,1,3),(3,0,1)]),(12,[(1,0,2),(3,0,2)]),(4,[(3,0,1),(1,0,1)]),(7,[(0,1,2)]),(10,[(0,1,2),(0,4,3)]),(4,[(1,0,1),(0,4,3)]),(3,[(2,0,1),(3,5,2)]),(4,[(3,0,2),(2,1,3)]),(4,[(2,1,3)]),(1,[(2,1,2)]),(4,[(1,0,3),(2,4,1)]),(12,[(3,0,4),(1,5,2)]),(17,[(1,1,2)]),(16,[(2,2,4),(0,0,1)]),(1,[(1,1,2),(2,4,0)]),(4,[(3,1,3),(1,0,2)]),(12,[(1,0,2),(3,2,4)]),(4,[(3,1,3),(1,0,1)]),(10,[(2,1,2),(3,4,3)]),(23,[]),(10,[(2,1,2)]),(10,[(0,1,2)]),(16,[(2,0,1)]),(16,[(0,1,2)]),(24,[(3,2,4),(0,2,4)]),(24,[(0,1,2),(0,5,4)]),(16,[(0,0,1),(0,5,2)]),(24,[(0,2,4),(3,5,1)]),(4,[(1,0,3)]),(24,[(0,2,4),(0,1,2)]),(24,[(2,1,3),(0,2,4)]),(24,[(2,1,2),(0,5,4)]),(24,[(3,2,4),(3,5,1)]),(24,[(3,2,4),(0,1,4)]),(24,[(2,1,3),(3,2,4)]),(24,[(0,1,4),(1,5,2)]),(24,[(0,1,4),(3,5,2)]),(24,[(2,1,3),(0,5,4)]),(24,[(0,1,4),(0,1,2)]),(24,[(2,1,2),(0,1,4)]),(24,[(2,1,3),(0,1,4)]),(16,[(2,0,4),(3,5,2)]),(10,[(2,2,3)]),(4,[(0,0,3)]),(10,[(2,1,3)]),(24,[(3,3,4),(3,5,1)]),(24,[(3,3,4),(0,1,2)]),(24,[(3,3,4),(2,1,2)]),(10,[(0,0,2)]),(25,[]),(10,[(2,0,2)]),(10,[(1,0,2)]),(24,[(0,1,2),(3,5,4)]),(24,[(2,1,2),(0,1,2)]),(5,[(3,0,2)]),(24,[(0,1,2),(0,0,1)]),(24,[(2,1,3),(0,1,2)]),(24,[(2,1,2),(3,5,4)]),(7,[(1,1,3)]),(8,[]),(10,[(0,0,1)]),(10,[(3,0,2)]),(4,[(3,0,3),(3,4,1)]),(24,[(0,0,1),(1,5,2)]),(24,[(0,0,1),(3,5,2)]),(9,[]),(24,[(2,1,3),(0,0,1)]),(24,[(2,1,3),(3,5,4)]),(16,[(2,1,4),(3,5,2)]),(10,[(3,1,2)]),(24,[(0,2,4)]),(24,[(3,2,4)]),(24,[(0,1,4)]),(24,[(3,1,4)]),(24,[(3,3,4)]),(24,[(0,0,2)]),(24,[(2,0,2)]),(24,[(0,1,2)]),(24,[(2,1,2)]),(24,[(0,0,1)]),(26,[]),(24,[(2,1,3)]),(24,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,9,13,15,17,22,23,27,29,30,31,32,33,40,44,46,47,48,56,57,60,61],[0,3,4,5,6,7,8,10,11,12,14,16,18,19,21,24,26,28,34,36,37,39,42,43,52,55,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,512,8192,32768,131072,4194304,8388608,134217728,536870912,1073741824,2147483648,4294967296,8589934592,1099511627776,17592186044416,70368744177664,140737488355328,281474976710656,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,8,16,32,64,128,256,1024,2048,4096,16384,65536,262144,524288,2097152,16777216,67108864,268435456,17179869184,68719476736,137438953472,549755813888,4398046511104,8796093022208,4503599627370496,36028797018963968,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 228 228 1073741823 22 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,16,14,27,69,8,36,101,62,3,10,2,70,31,20,67],[117,95,92,21,6,72,103,19,90,63,22,78,166,87,82,44],[18,126,80,104,45,130,35,123,4,100,48,32,47,165,17,125],[102,41,124,127,131,25,99,152,23,148,13,135,28,30,120,129],[96,106,58,173,68,33,105,5,1,65,24,143,29,153,38,46],[11,57,60,110,89,53,79,118,40,55,84,229,26,98,151,230],[54,168,228,231,234,235,97,138,167,37,253,296,128,194,199,12],[233,256,263,264,91,140,7,9,232,34,240,241,245,268,277,86],[109,39,237,42,243,248,274,306,112,145,238,239,242,244,251,266],[267,59,276,280,290,293,298,303,156,15,236,43,246,247,260,265],[61,275,278,85,279,282,286,287,292,297,300,302,305,307,309,94],[111,113,318,141,144,205,249,250,52,257,261,269,272,273,71,81],[285,288,289,294,304,308,310,119,321,338,422,193,204,51,252,254],[258,262,56,271,291,295,299,301,314,114,115,136,316,319,320,326],[333,154,346,350,353,382,398,421,164,195,50,255,259,270,73,281],[283,284,311,315,133,137,139,322,323,325,332,336,337,339,340,345],[352,357,386,394,161,411,414,418,430,64,75]]
def stop_d_4 : List (List Nat) := [[w212,w58,w213,w2,w214],[w212,w58,w215,w2,w3],[w58,w216,w85,w3,w214],[w58,w85,w217,w3,w214],[w212,w213,w2,w57,w214],[w216,w218,w2,w3,w214],[w212,w84,w219,w3,w214],[w212,w220,w2,w3,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 8 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w221,w84,w222,w85,w3,w223],[w224,w213,w6,w1,w2,w214],[w224,w215,w6,w1,w2,w3],[w224,w215,w1,w2,w3],[w212,w0,w218,w2,w3,w225],[w58,w84,w85,w3,w226,w214],[w224,w58,w84,w85,w3,w214],[w212,w58,w218,w2,w3,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 5 [38840029424]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w227,w58,w85,w2,w3,w214],[w58,w213,w85,w135,w2,w223],[w58,w213,w85,w2,w223,w214],[w58,w215,w85,w2,w3,w223],[w212,w58,w136,w2,w3,w214],[w58,w84,w213,w0,w85,w223],[w58,w213,w0,w2,w223,w228],[w212,w58,w213,w0,w2,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 6 [3387541654662739759,7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w58,w229,w85,w121,w3,w214],[w212,w58,w85,w121,w3,w214],[w0,w85,w230,w121,w3,w223],[w58,w216,w0,w85,w3,w223],[w58,w231,w0,w85,w121,w223],[w58,w0,w85,w217,w3,w223],[w58,w85,w2,w3,w232,w214],[w212,w58,w84,w2,w3,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 10 [17704769129594025007,14360273227586]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w58,w84,w0,w233,w3,w223],[w58,w84,w0,w234,w3,w223],[w58,w84,w235,w0,w85,w223],[w84,w235,w222,w0,w85,w223],[w84,w222,w85,w3,w223,w214],[w84,w236,w0,w85,w3,w223],[w58,w84,w85,w3,w232,w214],[w237,w84,w0,w85,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w58,w84,w85,w238,w3,w214],[w58,w239,w84,w0,w85,w223],[w58,w84,w229,w85,w3,w214],[w212,w58,w84,w85,w3,w214],[w84,w0,w85,w230,w3,w223],[w58,w84,w231,w0,w85,w223],[w212,w240,w85,w2,w3,w214],[w212,w58,w85,w241,w3,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 4 [669415307311]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w212,w58,w85,w242,w3,w214],[w0,w85,w242,w243,w3,w223],[w58,w85,w242,w3,w223,w214],[w221,w58,w85,w242,w3,w223],[w244,w245,w0,w1,w31,w223],[w246,w245,w0,w1,w31,w223],[w85,w247,w2,w121,w3,w214],[w84,w85,w247,w2,w3,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 4 [2915679295]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w84,w248,w1,w2,w3,w214],[w212,w213,w1,w2,w214],[w212,w215,w1,w2,w3],[w213,w0,w85,w249,w2,w223],[w0,w85,w249,w2,w3,w250],[w245,w0,w251,w85,w3,w223],[w244,w245,w0,w85,w1,w223],[w246,w245,w0,w85,w1,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 17 [13200002063556484874,3445519662485274800,71255024]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w98,w85,w249,w2,w3,w223],[w252,w85,w2,w121,w3,w214],[w216,w85,w1,w2,w3,w214],[w212,w85,w1,w2,w253,w214],[w245,w0,w85,w218,w3,w223],[w85,w218,w2,w3,w232,w214],[w0,w218,w2,w3,w232,w228],[w212,w84,w218,w2,w3,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 8 [18288061743582941181,83]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w216,w0,w218,w2,w3,w223],[w254,w1,w2,w3,w232,w214],[w212,w216,w1,w2,w3,w214],[w84,w216,w1,w2,w3,w214],[w212,w84,w247,w2,w3,w214],[w212,w84,w0,w219,w3,w223],[w84,w0,w234,w249,w3,w223],[w84,w0,w85,w243,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 11 [378273723957115967,154112762]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w84,w0,w249,w3,w223,w228],[w212,w84,w0,w249,w3,w223],[w85,w247,w2,w241,w3,w214],[w85,w247,w242,w2,w3,w214],[w0,w85,w242,w219,w3,w223],[w212,w85,w2,w219,w3,w214],[w212,w85,w1,w255,w2,w214],[w0,w85,w249,w2,w256,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 10 [18288495472169454347,802706]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w0,w257,w1,w2,w3,w223],[w258,w85,w249,w2,w3,w223],[w0,w85,w249,w242,w3,w223],[w212,w259,w1,w2,w3,w214],[w259,w247,w1,w2,w3,w214],[w224,w220,w1,w2,w3,w214],[w224,w259,w6,w1,w3,w214],[w224,w259,w58,w1,w3,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 2 [10680879]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ (stop_d_5_6 ++ stop_d_5_7)) ++ (stop_d_5_8 ++ (stop_d_5_9 ++ stop_d_5_10))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 (LevelN_append stop_l_5_6 stop_l_5_7)) (LevelN_append stop_l_5_8 (LevelN_append stop_l_5_9 stop_l_5_10))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 88 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w221,w58,w84,w85,w3,w31,w223],[w221,w58,w84,w85,w3,w223],[w221,w203,w85,w2,w3,w223],[w221,w181,w85,w2,w3,w223],[w221,w85,w1,w2,w3,w260],[w221,w84,w85,w218,w2,w3,w223],[w221,w84,w1,w2,w3,w223,w228],[w221,w212,w84,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 41 [13597992083023401937,10055131693058819004,13907429904057760763,12527900560182522085]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w213,w6,w1,w2,w31,w223,w214],[w215,w6,w1,w2,w3,w31,w223],[w224,w136,w6,w1,w2,w3,w214],[w224,w213,w0,w6,w1,w2,w223],[w224,w136,w1,w2,w3,w214],[w224,w6,w1,w72,w2,w3,w214],[w224,w1,w2,w173,w3,w214],[w0,w85,w218,w2,w3,w223,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 59 [215540768486649903,2093895857233654831,17662836322627285003,1368266916848730129,3733748055447453195,17296931833384992945,11677785391118725201,43]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w58,w84,w0,w85,w3,w223,w225],[w212,w58,w0,w85,w2,w3,w225],[w58,w0,w261,w85,w2,w3,w223],[w58,w0,w85,w2,w3,w223,w262],[w263,w58,w0,w85,w2,w3,w223],[w58,w264,w0,w85,w2,w3,w223],[w84,w222,w0,w85,w3,w31,w223],[w58,w84,w85,w3,w31,w223,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 23 [6638579817378801089,12241898283707054635,2585312368528683]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w58,w84,w0,w85,w3,w226,w223],[w224,w58,w84,w0,w85,w3,w223],[w224,w58,w0,w85,w2,w3,w228],[w58,w0,w85,w242,w3,w31,w223],[w212,w58,w85,w2,w3,w31,w214],[w224,w58,w85,w2,w3,w214],[w58,w85,w218,w2,w3,w223,w214],[w58,w0,w218,w2,w3,w223,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 41 [1148689016019688385,17379123837256015532,17488248994440089314,13382922585594998546,3115701467811484130,1553321823]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w212,w58,w0,w218,w2,w3,w223],[w227,w58,w0,w85,w2,w3,w223],[w58,w136,w85,w135,w2,w3,w223],[w58,w136,w85,w2,w3,w223,w214],[w58,w84,w0,w136,w85,w3,w223],[w58,w213,w0,w136,w85,w2,w223],[w58,w213,w0,w85,w2,w223],[w58,w0,w85,w2,w3,w223,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 48 [1106946730173075036,8428011421773395450,428615264099357649,17316179058312541169,17325071781550421380,4608582925574229892,15184254574300956414,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w58,w0,w136,w2,w3,w223,w228],[w212,w58,w0,w136,w2,w3,w223],[w58,w85,w121,w3,w223,w214],[w58,w0,w229,w85,w121,w3,w223],[w58,w0,w85,w121,w3,w223,w228],[w212,w58,w0,w85,w121,w3,w223],[w58,w265,w0,w85,w121,w3,w223],[w84,w222,w0,w85,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 48 [18392610015397936911,2734033733532193172,2238801374857990479,6635756479522807572,18036667085754405919,1450048119457709248,74564317407]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w58,w0,w85,w2,w3,w223,w232],[w266,w58,w0,w85,w2,w3,w223],[w58,w84,w85,w2,w3,w223,w214],[w58,w84,w0,w2,w3,w223,w228],[w212,w58,w84,w0,w2,w3,w223],[w58,w84,w0,w85,w267,w3,w223],[w268,w58,w84,w0,w85,w3,w223],[w58,w84,w222,w0,w85,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 23 [13582621179312667775,18023225787589811986,3114786409759977269,469392281391]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w84,w222,w0,w85,w3,w223],[w58,w84,w0,w85,w269,w3,w223],[w58,w270,w84,w0,w85,w3,w223],[w58,w84,w0,w85,w3,w223,w232],[w266,w58,w84,w0,w85,w3,w223],[w58,w84,w0,w85,w238,w3,w223],[w58,w84,w85,w3,w223,w214],[w58,w84,w0,w229,w85,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 47 [18311367795996226017,17419052481501409123,8006220563820683065,2238680383496910547,11510281691887292925,9158139187671364598,78025976650699]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w58,w84,w0,w85,w3,w223,w228],[w212,w58,w84,w0,w85,w3,w223],[w58,w84,w265,w0,w85,w3,w223],[w58,w0,w85,w2,w271,w3,w223],[w212,w58,w0,w85,w2,w3,w228],[w58,w0,w85,w272,w2,w3,w223],[w212,w240,w0,w85,w2,w3,w223],[w58,w240,w0,w85,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 16 [11484410710607524463,1109116606418332583,10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w240,w0,w85,w2,w3,w223],[w212,w58,w0,w85,w241,w3,w223],[w212,w58,w0,w85,w242,w3,w223],[w58,w0,w85,w242,w2,w3,w223],[w58,w0,w85,w242,w3,w223],[w212,w58,w85,w2,w3,w214],[w58,w0,w85,w234,w2,w3,w223],[w245,w0,w1,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 62 [18018728343853754009,17802572038034725717,5041024815804366600,17352600602444739258,15914863439998508962,3888646162671938347,2174002335882910619,17406233283445323551,8388648]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w212,w1,w2,w121,w3,w31,w214],[w0,w85,w249,w121,w3,w31,w223],[w0,w85,w247,w2,w121,w3,w223],[w224,w85,w1,w2,w121,w3,w214],[w273,w1,w2,w3,w31,w214],[w84,w245,w0,w1,w3,w31,w223],[w224,w84,w0,w1,w2,w3,w228],[w212,w84,w1,w2,w3,w31,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 41 [7335044224577884139,1368472011719565561,723842744278986716,12732814763624805552,3881520843391408]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w203,w84,w0,w85,w3,w223],[w84,w139,w0,w85,w1,w3,w223],[w84,w0,w181,w85,w3,w223],[w84,w0,w85,w249,w3,w31,w223],[w84,w0,w85,w247,w2,w3,w223],[w224,w84,w85,w1,w2,w3,w214],[w84,w1,w2,w3,w31,w232,w214],[w1,w2,w3,w31,w232,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 45 [13768558561253334559,15855510106955317523,1006887672548804207,16193533521070066596,795729806600965617,19275]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w84,w248,w0,w1,w2,w3,w223],[w224,w84,w1,w2,w3,w214],[w0,w85,w247,w2,w3,w228],[w212,w1,w2,w241,w3,w31,w214],[w212,w1,w242,w2,w3,w31,w214],[w212,w1,w72,w2,w3,w214],[w203,w85,w2,w3,w223,w214],[w0,w85,w274,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 70 [17133768479825202682,18288344988592640001,3399897013274214626,702226319734336961,17296938450302124252,796678696752319440,2161922094909033518,459374171440291339]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w0,w234,w1,w72,w2,w3,w223],[w0,w85,w249,w72,w2,w3,w223],[w181,w85,w2,w3,w223,w214],[w275,w0,w234,w1,w2,w3,w223],[w275,w0,w85,w249,w2,w3,w223],[w0,w85,w249,w2,w3,w276,w223],[w0,w261,w85,w249,w2,w3,w223],[w277,w0,w85,w249,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 23 [795748665351387935,12042380148371141088,141511137660]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w268,w0,w85,w274,w2,w3,w223],[w278,w0,w85,w2,w3,w223],[w85,w247,w2,w3,w214],[w203,w85,w135,w2,w3,w223],[w213,w85,w1,w135,w2,w223],[w203,w98,w85,w1,w2,w3,w223],[w203,w98,w85,w2,w3,w223],[w98,w84,w85,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 72 [698300032529883830,795360989081963343,795916807589241008,17343560691790596346,3006628499236559688,265823372321685776,15060263447286473968,17899008]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w213,w85,w1,w2,w223,w214],[w215,w85,w1,w2,w3,w223],[w212,w136,w1,w2,w3,w214],[w203,w213,w0,w85,w2,w223],[w84,w213,w0,w85,w1,w2,w223],[w84,w0,w136,w85,w218,w3,w223],[w213,w0,w1,w2,w223,w228],[w212,w213,w0,w1,w2,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 86 [3815076877831244604,4251645098866200799,17429196571220385291,1081462800909279094,3871178310225933,1114342596529159775,16184894724787401725,7998412249717077187,17293968737693603320,17604289695783256145,148]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w268,w213,w0,w85,w1,w2,w223],[w268,w0,w85,w1,w2,w3,w250],[w245,w0,w85,w1,w3,w223],[w0,w136,w234,w1,w2,w3,w223],[w0,w136,w85,w249,w2,w3,w223],[w229,w85,w1,w2,w121,w3,w214],[w212,w85,w1,w2,w121,w3,w214],[w85,w1,w2,w253,w223,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 54 [12030450608071339852,17490129318083298751,17694409315377425490,18163014737638846646,13578262447325506484,1280992416761844473,17893047133289790524,1203947650192]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w273,w85,w1,w2,w3,w214],[w252,w0,w85,w2,w121,w3,w223],[w279,w0,w85,w1,w121,w3,w223],[w216,w0,w85,w1,w2,w3,w223],[w231,w0,w85,w1,w2,w121,w223],[w0,w85,w1,w2,w253,w223,w228],[w273,w0,w85,w1,w2,w3,w228],[w212,w0,w85,w1,w2,w253,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 45 [1083973383844924194,10834567836434755769,15759204983381153167,8001611568492491775,7686535865102824386,13041167]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w0,w280,w85,w1,w121,w3,w223],[w273,w265,w0,w85,w1,w2,w3],[w268,w0,w85,w249,w121,w3,w223],[w0,w85,w249,w121,w3,w223],[w273,w0,w85,w281,w2,w3,w223],[w84,w245,w0,w85,w1,w3,w223],[w199,w84,w0,w85,w218,w3,w223],[w0,w85,w218,w2,w3,w223,w232]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 20 [822056821805071019,17709208617237833969,46536417144]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w266,w0,w85,w218,w2,w3,w223],[w84,w85,w218,w2,w3,w223,w214],[w84,w0,w218,w2,w3,w223,w228],[w212,w84,w0,w218,w2,w3,w223],[w84,w0,w85,w218,w3,w223,w282],[w268,w84,w0,w85,w218,w3,w223],[w266,w0,w85,w1,w2,w3,w232],[w84,w85,w1,w2,w3,w232,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 24 [11504321217806399263,11096147196294591449,14013231506722650716,23037]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w84,w0,w1,w2,w3,w232,w228],[w268,w84,w0,w85,w1,w3,w232],[w85,w1,w2,w3,w232,w214],[w0,w85,w1,w2,w3,w232,w228],[w268,w0,w85,w1,w2,w3,w232],[w84,w0,w234,w1,w2,w3,w223],[w266,w0,w234,w1,w2,w3,w223],[w266,w0,w85,w283,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 26 [12838178192865933663,877651812893388976,513251132109645324,26399]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w212,w84,w85,w1,w2,w3,w214],[w212,w84,w1,w2,w3,w214],[w212,w84,w0,w1,w2,w3,w228],[w212,w216,w0,w1,w2,w3,w223],[w84,w216,w0,w1,w2,w3,w223],[w212,w84,w0,w247,w2,w3,w223],[w84,w0,w261,w1,w2,w3,w223],[w84,w0,w85,w249,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 46 [8354184317561666415,15857189407324502159,18329369446470754062,8787065771347860709,1004539079958065824,17442413801363906500,1583984]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w268,w84,w0,w234,w1,w3,w223],[w268,w84,w0,w261,w1,w3,w223],[w268,w84,w0,w85,w249,w3,w223],[w84,w0,w85,w249,w3,w223],[w29,w0,w85,w1,w272,w3,w223],[w12,w0,w85,w1,w272,w3,w223],[w0,w85,w1,w2,w284,w223,w228],[w0,w234,w1,w2,w3,w223,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 15 [9510370447639886687,1727100829502219]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w0,w85,w247,w2,w241,w3,w223],[w0,w85,w247,w242,w2,w3,w223],[w212,w85,w247,w2,w3,w214],[w212,w0,w85,w2,w219,w3,w223],[w212,w85,w1,w2,w241,w3,w214],[w212,w0,w85,w1,w255,w2,w223],[w212,w85,w1,w242,w2,w3,w214],[w240,w0,w85,w242,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 68 [17995838050537570431,17355782289411054533,49710061823848455,12725765442810945547,13157536524410689520,6907431147185051641,18180997583928798661,17736569925042815685,160]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w268,w0,w85,w1,w2,w256,w223],[w263,w0,w234,w1,w2,w3,w223],[w263,w0,w85,w249,w2,w3,w223],[w0,w85,w234,w249,w2,w3,w223],[w212,w0,w234,w1,w2,w3,w223],[w266,w0,w261,w1,w2,w3,w223],[w266,w0,w85,w249,w2,w3,w223],[w0,w85,w249,w283,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 20 [17958088922242742559,13111983500272020664,10524755039135266966]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w285,w1,w242,w2,w3,w31,w214],[w224,w203,w1,w2,w3,w214],[w0,w274,w1,w2,w3,w276,w223],[w0,w261,w274,w1,w2,w3,w223],[w247,w1,w72,w2,w3,w214],[w286,w1,w2,w3,w31,w214],[w224,w259,w1,w2,w3,w214],[w224,w1,w242,w2,w3,w31,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 76 [10663922552683739659,1221917310918319104,13122945043269873935,1067628933865831271,810314734184299978,4940713450141649167,3593727344032920587,17296410681315029000,13824349358696312802,9156364159164568056,901124]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w224,w274,w1,w2,w3,w31,w214],[w224,w287,w1,w2,w3,w31,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 10 [3870339999989980]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)))) ++ (((stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15)) ++ ((stop_d_6_16 ++ stop_d_6_17) ++ (stop_d_6_18 ++ stop_d_6_19))) ++ ((stop_d_6_20 ++ (stop_d_6_21 ++ stop_d_6_22)) ++ ((stop_d_6_23 ++ stop_d_6_24) ++ (stop_d_6_25 ++ stop_d_6_26)))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15)) (LevelN_append (LevelN_append stop_l_6_16 stop_l_6_17) (LevelN_append stop_l_6_18 stop_l_6_19))) (LevelN_append (LevelN_append stop_l_6_20 (LevelN_append stop_l_6_21 stop_l_6_22)) (LevelN_append (LevelN_append stop_l_6_23 stop_l_6_24) (LevelN_append stop_l_6_25 stop_l_6_26)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 210 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w221,w136,w6,w1,w2,w3,w31,w223],[w221,w136,w1,w2,w3,w31,w223],[w221,w148,w1,w2,w3,w31,w223],[w221,w6,w1,w72,w2,w3,w31,w223],[w221,w1,w2,w173,w3,w31,w223],[w221,w1,w2,w3,w31,w225],[w221,w58,w85,w2,w3,w31,w223],[w221,w58,w85,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 252 [3444043130082758507,3796617156287839506,14629858662357678865,17005894559454425102,266639492608475153,8700883805148854449,843812502961114059,12752940682315550813,12683175672029690552,10086809704539406024,13848572227806344977,12766348226528481284,4839983300257852178,13240789302540485649,4805535109958060731,797331932622926145,805030576003984299,12758410853933255966,16283885254456232120,6637387452395909874,13393936063377749441,14965844406292238828,1250908653973348277,14628519917457051996,6635422101440178974,7883]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w221,w85,w1,w2,w121,w3,w31,w223],[w221,w84,w85,w1,w2,w3,w31,w223],[w221,w84,w1,w2,w3,w31,w223],[w221,w85,w1,w72,w2,w3,w223],[w221,w76,w85,w1,w2,w3,w223],[w221,w136,w85,w1,w2,w3,w223],[w221,w85,w1,w2,w121,w3,w223],[w221,w199,w85,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 276 [13910247039294975760,18125608337117068467,12751712549317901195,18103832859183893248,13186816767365265585,10066389315909024956,1958814252423754635,7857386074081000239,2360462425803782927,12761143655465463867,10018450886407229704,12753062822599127276,1300450410001386684,1781368335186309392,4380818399768883037,6655212018774778114,266013695753191948,14627888334685257745,1219351798733914126,1300450405972754433,12894105947612509711,10086679710654664177,12759133131030367068,1305125463835556880,6705877514853597707,17298955964666419247,14249671889174794707,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w221,w84,w85,w1,w2,w3,w223],[w221,w203,w1,w2,w3,w31,w223],[w221,w181,w1,w2,w3,w31,w223],[w71,w0,w136,w6,w1,w2,w3,w223],[w136,w6,w1,w2,w3,w31,w223,w214],[w213,w0,w6,w1,w2,w31,w223],[w0,w6,w1,w2,w3,w31,w223,w250],[w224,w0,w136,w6,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 189 [18091309056074498572,4323732699139336369,18090714171447233483,11743469650372989106,12731869862942415663,189032427930471220,15549745887847169968,795783135067147037,15928884638446963379,5419150932490079453,13816965252620803907,10042335626550561656,3388344174386032779,13609193884486993368,13616067359035028433,5512211369250977615,3418847234593923831,5497940798759499250,13869687105418921200,17892692039670626756,12942131996591635461,429336319539219387,27]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w98,w136,w1,w2,w3,w31,w223],[w84,w0,w136,w1,w3,w31,w223],[w213,w0,w136,w1,w2,w31,w223],[w0,w1,w2,w3,w31,w223,w250],[w263,w0,w1,w2,w3,w31,w223],[w224,w0,w136,w1,w2,w3,w223],[w0,w1,w2,w3,w31,w223,w288],[w0,w1,w2,w3,w289,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 245 [9363146284305821755,1432275524863229703,274725620306771713,16640044341010251,63596723026584048,564339991564537932,4469735339250135047,3797344297557195676,7489600461690915632,11458260470415666016,337773283472930174,9128815068921398067,2235772567819408720,17298785696679473433,1080880673888264260,13826710638226177,9238205870349459955,393354118372026464,12703300176778035968,3494910640756338740,70351527114158909,12291]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w6,w249,w2,w3,w31,w223],[w290,w0,w249,w2,w3,w31,w223],[w0,w1,w2,w3,w291,w31,w223],[w224,w0,w6,w1,w72,w2,w3,w223],[w0,w1,w2,w3,w31,w223,w260],[w292,w0,w1,w2,w3,w31,w223],[w224,w0,w1,w2,w173,w3,w223],[w58,w0,w85,w2,w3,w223,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 200 [13020669888974581983,13500537932435192933,5416540814310073980,3797461421613653627,4580374059386101760,216225582117531803,72369374386981808,470072041614816436,393357496106955028,7351197530665976576,1102827022459470095,1369958098865822471,385944419323651,1823729164004987151,1346905122919242769,5704695070294347025,3178274308458747633,6791247004973489244,1549557311]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w224,w0,w1,w2,w3,w31,w225],[w0,w1,w2,w3,w293,w31,w223,w225],[w0,w1,w2,w3,w293,w31,w223],[w58,w84,w0,w85,w3,w31,w223],[w58,w0,w85,w2,w3,w31,w223,w228],[w212,w58,w0,w85,w2,w3,w31,w223],[w224,w58,w0,w85,w2,w3,w223],[w58,w0,w85,w218,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 214 [17514236816338915089,17526120312732362509,17418358612125521677,12902691071495739696,7791051434374679297,24584096469561776,1276731460824346883,9042405433738899837,4412809599501736897,17505970723880791373,3126799052377624347,18075996177732575926,12741066670349114467,14249867192386507442,12878815263652573621,1020940095665707409,2013937728897597055,1250907892340667551,15090736724681005404,17369557828109946644,15552549489440309593,1717667043984798932,17866464903503891837,446763]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w58,w0,w136,w85,w2,w3,w223],[w58,w0,w85,w121,w3,w223],[w58,w84,w0,w85,w2,w3,w223],[w58,w84,w0,w85,w3,w223],[w58,w0,w85,w2,w3,w223,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 248 [1211768863945693393,8354477531563472543,6469922042370442689,17680898241622994773,14539941061700168612,1567635627066729721,14251179621358506332,4473694406108601445,1716400511913122908,13038641208604171805,13933035284390566929,14399640536226062805,4565625333437239573,3816623848805453080,1567679218407694635,1502055577685382593,14725629105933119853,1644240412177471167,2002907047043395917,18117784861278031134,13960063462713757638,13547656255560072219,6905981541213367629,17419762063006075130,14974400934630735635,12741442810391832309,8058894180328583378,1020914081445433289,18184467625750297852,1059807173]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w212,w58,w0,w85,w2,w3,w223],[w268,w58,w0,w85,w2,w3,w223],[w0,w136,w1,w121,w3,w31,w223],[w0,w1,w2,w121,w3,w31,w223,w228],[w212,w0,w1,w2,w121,w3,w31,w223],[w0,w85,w1,w72,w121,w3,w223],[w268,w0,w85,w1,w121,w3,w31,w223],[w273,w0,w85,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 170 [14602076747168702300,5704700688553676053,18185262572437817850,17487547601386356632,13380352467199594294,17488235462289724665,13459790749481733896,1544624287957844978,18180931574924629359,16426138840893321012,12029416631397342300,770924870350582465,121738513772193784,17505756717920416000,10370400575545872944,801359305144769530,584912152172167440,251920688279982363,10423087343817834160,29931409967881]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w224,w0,w85,w1,w2,w121,w3,w223],[w268,w0,w1,w121,w3,w31,w223],[w273,w0,w1,w2,w3,w31,w223],[w199,w84,w0,w1,w3,w31,w223],[w0,w85,w1,w2,w3,w31,w223,w232],[w266,w0,w85,w1,w2,w3,w31,w223],[w84,w0,w1,w2,w3,w31,w223,w228],[w212,w84,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 122 [13240484017422792207,2164131010220503486,3797433768408189713,8455280785877554355,829539676016675216,3593592214346512516,2162039059709437945,18352753332347514888,17769349696399118346,12768321704942309291,4105892243602268206,601038368000]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w84,w0,w85,w1,w72,w2,w3,w223],[w84,w0,w85,w1,w72,w3,w223],[w76,w84,w0,w85,w1,w3,w223],[w84,w0,w85,w1,w3,w31,w223,w282],[w268,w84,w0,w85,w1,w3,w31,w223],[w224,w84,w0,w85,w1,w2,w3,w223],[w84,w0,w1,w2,w3,w31,w223,w232],[w0,w1,w2,w3,w31,w223,w232]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 134 [17416493437465225489,7583431744259890145,2246745423157112841,16068845321825754638,17370665753011686705,121598292419150018,750904044531154976,10347495148731886397,4542723755442040845,17370022834104417978,3800669464547814228,13742361983930250059,4605787113834692279,2180026766554490]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w266,w0,w1,w2,w3,w31,w223],[w84,w0,w1,w3,w31,w223,w282],[w268,w84,w0,w1,w3,w31,w223],[w224,w84,w0,w1,w2,w3,w223],[w212,w0,w1,w2,w3,w31,w228],[w224,w0,w85,w1,w2,w3,w228],[w0,w1,w72,w2,w3,w223,w228],[w0,w1,w272,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 227 [11150743936581710667,9798032611184308233,17906289076125530982,14497177225127949,1946109780943375121,282381983878802411,13542415303353258739,5978735167079678075,16936643931548858291,16118029829988152623,1176845439254983745,13380470538602696464,3698006282550756081,1969478001473088476,12835269996451050831,2855009068385247780,2995539107827875918,10439077438071702054,76566275300389411,8002631596832132479,3796550772676493864,401066087093914416,6160555932111255040,10439062474156159751,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w0,w85,w1,w242,w2,w3,w31,w223],[w212,w85,w1,w2,w3,w31,w214],[w212,w0,w1,w2,w241,w3,w31,w223],[w212,w0,w1,w242,w2,w3,w31,w223],[w0,w1,w242,w2,w3,w31,w223],[w212,w0,w1,w72,w2,w3,w223],[w203,w0,w85,w2,w3,w223],[w0,w85,w1,w2,w3,w223,w294]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 242 [229415275999777299,1081050484789215385,10083745317028675788,7203984663186704816,7345408403000897756,12755287101041280607,1932215334198320638,5419150508847914752,13407111596924124851,12901001441224728830,7058864564070268606,14988332503457112081,2233795593694851086,13771791203893816586,7983387261849568186,1948304663308318379,17562547266374009003,16136943493645614065,12689924392658123329,14538148032827890417,11262376886980490436,17294010594384461824,440051679023399145,5756601051419]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w275,w0,w85,w1,w2,w3,w223],[w268,w0,w85,w1,w72,w2,w3,w223],[w0,w181,w85,w2,w3,w223],[w0,w85,w1,w2,w3,w223,w295],[w0,w296,w1,w2,w3,w31,w223],[w297,w0,w85,w1,w2,w3,w31,w223],[w297,w0,w1,w2,w3,w31,w223],[w0,w85,w1,w2,w3,w298,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 279 [7358325876327195148,14218040719065943814,1977354147955617283,8953887258871336895,1158464699911772955,4746630116160949550,13481170779559702302,13478073961713340817,2237392328578306056,14772230097487797762,45072014070776351,2963674794585874560,338618017931052297,230528740365505355,3459609449941239613,7608286219923980305,3692272648491059995,13741439629073536368,17372894021013934398,13982570648037996813,18009896288718422048,578150770496594016,10378918921868842523]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w268,w0,w234,w1,w2,w3,w31,w223],[w0,w85,w234,w1,w2,w3,w31,w223],[w0,w234,w1,w2,w3,w31,w223],[w268,w0,w261,w1,w2,w3,w31,w223],[w0,w261,w1,w2,w3,w31,w223],[w268,w0,w85,w249,w2,w3,w31,w223],[w0,w85,w249,w2,w3,w31,w223],[w275,w268,w0,w85,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 139 [7978059975156309488,807467369822067049,6878499874171939083,15416737652138808941,17550371579093579551,14833834367447153,528455181566984688,12682716002144948272,2085746211579455415,10932805825280583610,3133516309186445179,11034093007162795563,14247173645198357199,17854460379144134898,14947712094507743804,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w268,w0,w85,w1,w2,w3,w276,w223],[w0,w85,w1,w2,w3,w276,w223],[w0,w85,w247,w2,w3,w223],[w0,w85,w1,w299,w2,w3,w223],[w136,w85,w1,w135,w2,w3,w223],[w98,w136,w85,w1,w2,w3,w223],[w136,w85,w1,w2,w3,w223,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 275 [8898122829963327408,553943441363485196,17320873969651287558,14197924544875720897,13419323584976849235,11185614311048297379,13137527485893749819,832891742124548259,21093077248312239,12252776829090929322,11169114039189617344,2742447987547573258,12254130116241006397,14218919562187861871,2158999932967754019,17748405463957090421,2306552322900033636,3818462211237104,265719659677877839,17328431686174638354,4323552354185032989,6336565845416927292,739117185078661376,16085732870955401277,17343399685871643729,17293981930272904477,3022109460775580941,4055758473023]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w203,w0,w136,w85,w2,w3,w223],[w84,w0,w136,w85,w1,w2,w3,w223],[w84,w0,w136,w85,w1,w3,w223],[w213,w0,w136,w85,w1,w2,w223],[w213,w0,w85,w1,w2,w223],[w0,w85,w1,w2,w3,w223,w250],[w263,w0,w85,w1,w2,w3,w223],[w0,w136,w85,w1,w121,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 267 [17310430763828666604,16157508616138224925,11241156520149971378,702562277081960927,15110057365187645712,6934844128686005494,3315687267321650952,16280761086202543647,2157289134577699840,11253936573357505413,17337783267953168863,4340409316902297606,4344931561150660667,12683196206017170492,4340128891281277875,4340279398335790139,6696860276387805632,11241936705292459776,11262382009610968140,2359886505892146944,17293936850141973536,17318018968000135401,3364759357829636199,865291465025469520,16936703251585171468,8138814025921549568,1288210874453061632,9430649898614765569,38299290276065408]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w0,w136,w1,w2,w3,w223,w228],[w212,w0,w136,w1,w2,w3,w223],[w268,w0,w136,w85,w1,w2,w3,w223],[w85,w1,w2,w121,w3,w223,w214],[w0,w229,w85,w1,w2,w121,w3,w223],[w0,w85,w1,w2,w121,w3,w223,w228],[w212,w0,w85,w1,w2,w121,w3,w223],[w265,w0,w85,w1,w2,w121,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 193 [17294081012300583392,5753330940946538374,37981605856116482,108378994328601105,2444230217712880,7052431339083729439,3364752488496496675,16080210083891864031,14935658142907874960,10444006897965149990,18041947418063867709,3600081633536962912,1094935662614753777,795730175573582070,10447541577616443663,17343970260378844447,17448105131821173648,17969889265698541121,16096392722636723741,18279002072701935089,17370119863216815119,16938644158077998877,18355090845651220722,4754028183331642152,5696313699643547409,17443301174262566395,22301]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w268,w0,w85,w1,w121,w3,w223],[w0,w85,w1,w2,w253,w223],[w273,w0,w85,w1,w2,w3,w223],[w0,w85,w1,w2,w3,w223,w260],[w199,w85,w1,w2,w3,w223,w214],[w199,w84,w0,w85,w1,w3,w223],[w300,w84,w0,w85,w1,w2,w3,w223],[w84,w301,w0,w85,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 233 [536455599162886144,9302443972581437712,1423485012769772072,1973103560887450670,9804767522352610364,3971595917802151484,12813835828801420285,13943568016345903579,3367952690643517923,1345036001481229327,13803778123010227233,9349350639094078960,13479650945829822344,873923998193357243,77126342776195074,904943291925431816,16124590840291087301,161018113575292481,3484210626175008,17298693452876220687,8644659512149514013,36029514780840192,14685869945904792050,68288918982928]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w84,w0,w85,w218,w2,w3,w223],[w84,w0,w85,w1,w2,w3,w223,w232],[w0,w85,w1,w2,w3,w223,w232],[w266,w84,w0,w85,w1,w2,w3,w223],[w266,w0,w85,w1,w2,w3,w223],[w84,w92,w0,w85,w1,w2,w3,w223],[w84,w85,w1,w2,w3,w223,w214],[w84,w0,w85,w1,w2,w3,w223,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 207 [5588293095031294913,8205478385473645933,12614956379243745708,18063741623957839641,2159424881579521821,13506822652685311752,1477707584867826942,13740741226800115691,2360463358343781872,9358378845894013103,7671312692730212023,2318993726089421839,9006835575495999467,17906044040484756978,2453451340224907037,17755028088061218572,14932904180650194973,1006694893171556023,4752229477315043304,6987632858702028561,4456063276746227005,2579753148151238191,16936745301458518495,278450081645116450,11591995021004310799,9358457795428400816,15663368806004935629,18143807388956476371,2483768116492680370,236376461160113]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w84,w0,w1,w2,w3,w223,w228],[w212,w84,w0,w85,w1,w2,w3,w223],[w212,w84,w0,w1,w2,w3,w223],[w84,w0,w85,w1,w3,w223,w282],[w268,w84,w0,w85,w1,w2,w3,w223],[w268,w84,w0,w85,w1,w3,w223],[w212,w0,w85,w1,w2,w3,w228],[w0,w85,w1,w272,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 227 [89812484979752719,1310183011499630544,17359633914555736811,16999875826525662102,16945371883667128592,17991884565628451759,6911823593294913344,2157523915201060346,18325117132549213977,1150421169257442234,15862493718230614260,1032729278959181803,2342398545832622175,17302690889259356162,13324893525090495233,4407086667821686830,9811234585639621087,16069409629433951535,17667431055438509201,10284102918675065117,13078980127866442488,5979582984430021422,1004341113568885119,17328145071750819625,17478715491903991994,2157800368858336259,1301451232028778377,18083647979022909442,6129030649076474288,2097724]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w0,w85,w1,w2,w3,w223,w228,w302],[w266,w0,w85,w1,w2,w3,w223,w228],[w212,w0,w85,w247,w2,w3,w223],[w212,w0,w85,w1,w2,w241,w3,w223],[w212,w0,w85,w1,w242,w2,w3,w223],[w0,w85,w1,w242,w2,w3,w223],[w212,w85,w1,w2,w3,w214],[w0,w296,w85,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 218 [2818690187299590379,1693880211856871403,17323573155717165056,12396633895870712093,144128171824164608,2157752725852512010,11664300017239063289,1881935766326522368,16946147097291382683,12829665449620142512,17206438106693310,18018737248574502431,14263157371897330205,16999720548860692879,17995205001289318066,12739821372166923549,6889113395711351561,2157406869166950838,13380365583166595016,13943034065085742633,2205424808907098557,1234197456210675682,4396113570123747584,9232381693837792512,299134254848016]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w297,w0,w85,w1,w2,w3,w223],[w263,w268,w0,w85,w1,w2,w3,w223],[w268,w0,w85,w234,w1,w2,w3,w223],[w0,w85,w234,w1,w2,w3,w223],[w266,w268,w0,w85,w1,w2,w3,w223],[w268,w0,w261,w85,w1,w2,w3,w223],[w0,w261,w85,w1,w2,w3,w223],[w268,w0,w85,w249,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 173 [2467293548870640140,12759520089444012992,1007558229393256624,16793345676966357945,17784514945997517775,634949271454544074,12088947688781774175,14982080727800220712,9358328421771342328,7380660473485569273,2577558454716176159,17338150532767150721,17906200096967460893,13977380897895197213,13982648928236453519,1163426100218617888,1081444606342603265,8052981502543069186,2159372529673822897,6569392206183829418,16116642413696199724,12878090488243943025,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w0,w85,w249,w2,w3,w223],[w285,w0,w1,w2,w3,w291,w31,w223],[w290,w285,w1,w2,w3,w31,w214],[w0,w1,w303,w2,w3,w223],[w285,w0,w1,w2,w3,w304,w31,w223],[w305,w285,w1,w2,w3,w31,w214],[w306,w0,w1,w2,w3,w31,w223],[w285,w0,w1,w242,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 202 [17994728240270605867,8205427000036429816,3196281530096934791,3126261735815338796,3196181532111547483,13236088725285067564,15127792087187636704,12731873177676730123,3317864358067892406,1158464422989925228,13483781780172706862,844631106031508395,16189045037635471547,30518050126119233,13165906139427113657,859326323981258992,1084816840276521774,16192990475292029113,13371428525411873971,3386710219123283326,10002934590714621699,868085862267]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w212,w285,w1,w2,w3,w31,w214],[w212,w285,w0,w1,w72,w2,w3,w223],[w307,w0,w1,w2,w3,w31,w223],[w308,w0,w1,w2,w3,w31,w223],[w0,w1,w2,w3,w31,w223,w309],[w224,w203,w0,w1,w2,w3,w223],[w0,w1,w72,w2,w3,w223,w295],[w0,w310,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 233 [17345911983401799179,12734403747682961949,13168726249169892128,16315417614756133296,16328657406419675570,3796728467399674513,195825661036115123,14086339551908287856,5434854091311544006,528461131606412083,801219280270766233,1112660752641248011,2263738724884902129,1082400448525169081,13465107213564469347,15717459336267414205,10379313574815530461,16073612117673111993,45583214014692769,11029765188768268305,3796617156287864528,3677945561492066527,13114587887185525519,1855427644090]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w0,w1,w2,w311,w3,w223,w294],[w0,w274,w1,w72,w2,w3,w31,w223],[w0,w1,w72,w2,w3,w276,w223],[w275,w0,w274,w1,w2,w3,w31,w223],[w0,w274,w1,w2,w3,w31,w223],[w275,w0,w1,w2,w3,w276,w223],[w275,w0,w1,w2,w311,w3,w223],[w0,w249,w1,w72,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 143 [122072186225291264,14280920259726711067,12689736379609944078,10378859840334240263,5407149485327453904,11991397030591149235,7359152338124109143,8139991874240843616,1220773475521928688,5404496423626537247,5809803981350220512,8863244543291883605,8903619466017507615,372604]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w0,w1,w72,w2,w3,w223,w312],[w0,w247,w1,w72,w2,w3,w223],[w0,w313,w1,w2,w3,w31,w223],[w259,w0,w1,w3,w31,w223,w282],[w0,w1,w2,w311,w3,w298,w223],[w275,w0,w249,w1,w2,w3,w31,w223],[w0,w249,w1,w2,w3,w276,w31,w223],[w268,w277,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 153 [45184363887857920,1225148341849452525,13668436554364726543,17987058951492648379,15803682081427038113,3536310870788492251,2373503682075456855,1948663359253573632,13218540028952706383,300963374057457,10498366837133873055,360375952947391241,8935369948893245936,7600952261736139369,527]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w0,w261,w249,w1,w2,w3,w31,w223],[w277,w0,w249,w1,w2,w3,w31,w223],[w277,w0,w1,w2,w3,w31,w223],[w268,w0,w274,w1,w2,w3,w31,w223],[w278,w0,w1,w2,w3,w31,w223],[w268,w0,w1,w2,w314,w3,w31,w223],[w268,w0,w1,w3,w315,w31,w223],[w268,w259,w0,w1,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 135 [8907714351992637369,338672339566784636,6919593336663773030,12002672458411804160,18283997802684971819,3429890240225168188,3487688223880598899,2250126303852181691,17359037635813826316,4810763868009085453,9802941182048172164,17851511596534411748,8877071710121721751,17850438888614572923,71]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w286,w0,w1,w2,w3,w31,w223],[w0,w1,w2,w3,w31,w223,w316],[w224,w259,w0,w1,w2,w3,w223],[w0,w1,w299,w2,w311,w3,w223],[w224,w0,w1,w242,w2,w3,w31,w223],[w317,w0,w1,w2,w3,w31,w223],[w224,w0,w274,w1,w2,w3,w31,w223],[w275,w224,w1,w2,w3,w31,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 206 [6284618826131387211,1953982469519282293,797451919642100747,4566907579341687563,10400877759101107050,16500713677435191184,11025063668702976768,17488004328133304115,2256864507386208017,64774062408157173,7059314993306980816,10392933481884770794,8836360874717557936,7686343272153352021,12290878772309594026,5412746268753635615,721897411852755088,50436990675710107,11574263137137854986,193561486166795]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w224,w0,w287,w1,w2,w3,w31,w223],[w318,w224,w1,w2,w3,w31,w214],[w240,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 210) (nx := stop_x_6) (decHints stop_P 84 [16181533645281800288,17337462210068155841,2815519373394115,11532324055320039434,766934875443825419,17362231513081965414,11598492666550723501,46759062786779663]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ ((stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)) ++ ((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ stop_d_7_13)))) ++ (((stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16)) ++ ((stop_d_7_17 ++ stop_d_7_18) ++ (stop_d_7_19 ++ stop_d_7_20))) ++ (((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ stop_d_7_24)) ++ ((stop_d_7_25 ++ stop_d_7_26) ++ (stop_d_7_27 ++ stop_d_7_28)))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)) (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 stop_l_7_13)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16)) (LevelN_append (LevelN_append stop_l_7_17 stop_l_7_18) (LevelN_append stop_l_7_19 stop_l_7_20))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 stop_l_7_24)) (LevelN_append (LevelN_append stop_l_7_25 stop_l_7_26) (LevelN_append stop_l_7_27 stop_l_7_28)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 223 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w221,w6,w1,w2,w3,w31,w223],[w221,w58,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 132 [1102063539787707663,17432503855003634485,14636288983359766096,18139931663335370590,13478829186587307963,3404382525018204339,13109050988209421640,12741550520596347862,17055427629721105172,12907108392305340625,2284522786374191944,1531096622850897147,10590470385888871092,12772564702159485487,3138071243132703762]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w221,w85,w1,w2,w3,w31,w223],[w221,w85,w1,w2,w3,w223],[w221,w319,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 129 [10029732633619745548,18090109912915774494,630425552314829870,13785365575808446511,16767796566041343468,4506972909692752625,17578375836384042699,12830468570826453474,12817457744657305535,10086808837035180524,2218908994114023503,14658807369097064930,16767446435136397854,15203359726375981809,17055676840598352671,17127731141083787185,126129]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w221,w1,w72,w2,w3,w31,w223],[w221,w76,w1,w2,w3,w31,w223],[w58,w0,w6,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 250 [12914998846349372475,13025452713917482163,7129393853219169011,1511723754343829039,14899260812425361584,13745020126221024964,13596590804189510400,126131589040372602,793828683235512019,814027761858359307,12768069018070413232,18104825512237798164,12793421704037927710,12811411703051939656,293525838820783948,18112859079115084099,4701770152879832895,17271598210078166961,7358338562318338817,1446803447388464310,1446801056042587156,9359999981342821876,6609238649104743195,12805392989896840254,700858]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w136,w6,w1,w2,w3,w31,w223],[w0,w136,w1,w2,w3,w31,w223],[w148,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 296 [1115574353279042831,2809999034825292741,13959397141387038605,6168844037464240572,17779010367941441461,14902061233576049607,13535810416823026889,14900384681269135371,15625744389190765772,4224621863641298424,13746027320439687995,14105026900270496963,15254742662445122484,212718807531253768,8105902050174418112,537229749275434060,14052988959693408472,14899260798739992268,17005817309044674244,10213330270665949388,13640448897284341949,9153794943671337101,4632861719892635662,10420157496385996381,14735910267306575547,4277640300569686064,2250618094298575800,14559564401842273026,6740683979999162171,10213422335857089997,15567744188807666944,13672084643720518619,197604134144]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w1,w2,w3,w31,w223,w320],[w290,w0,w6,w1,w2,w3,w31,w223],[w290,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 208 [7763004452746541931,13490168452102179806,13513256877861615646,13167324336303598443,13311386747820882795,13526679933512563595,2270082198486104939,6608893805986808048,11218958711398959035,14683159231377017019,3960273428571443451,15542537306714327163,6594367973383191515,13293318970395032700,14318838466026892167,7722596231922091447,9177011589548829515,14207860352326547663,10932905239706557266,8937110248338399099,6582991810835807323,3196181807546194812,6565803537412610860,405524994860]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w6,w1,w72,w2,w3,w31,w223],[w268,w0,w6,w1,w2,w3,w31,w223],[w224,w0,w6,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 230 [5835474410877426747,14719033512285914300,14899603674579430592,13373926240827002590,14729786518687713291,15910318926123637675,13165220381770054619,14176695305088972721,18143812193953044697,7725476312563739472,12929653640761030323,15841326130660570806,14143192560847570875,9991154077721278407,4934876171747113907,7729420697941531516,7203419990870705423,7398472707512249274,2519009930468686764,7724714855038282603,13313122869499191147,17309016487179766201,11184327604697618919,4583428078568151980,485223100143290583]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w199,w0,w1,w2,w3,w31,w223],[w0,w1,w2,w173,w3,w31,w223],[w58,w0,w1,w2,w3,w31,w223,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 279 [4723506673414771889,224269616964519700,4819204944269940799,4686855179102040385,9249775012449947968,90424410989177693,48320242891441172,14716615946282344397,5420983427614880827,4268076111617604400,15272746134573019140,12353035956894223552,14754052194391843020,7246305882563988158,12988456937325988267,13043915939697132554,3478731760995680378,703898590064724416,4912067373628922624,1964049216565429339,1783760677660345009,13005344775634357572,10113831712192852405,10116319175644571062,12329478694404184923,1157915]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w0,w1,w2,w3,w31,w223,w225],[w305,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 208 [4806514267801731764,13313401545962992683,4840044974420495426,14394287004826413899,13242190080253474754,6584518578185234626,1964049014751374187,14286310008517051060,10100215359406302264,14365166452609866510,644773749283629906,5267882198892131007,7729385405771198788,1820605734841685057,16225082636304128841,14029041673517601458,10068003142886405144,3138088836874812344,12804086868867290132,12876557457005066938,178378]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w58,w0,w85,w2,w3,w31,w223],[w58,w0,w85,w2,w3,w223],[w268,w58,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 213 [13337851963800097037,10500900171588985265,948871598862735633,15124513413648813355,15182391704753975504,12878376343046058672,16508940530208149937,16513337476638271073,1346877257092807347,1953343065298981147,8003126408021982031,6850508736190976406,15063743664181029653,948867482491413776,8570689777533368879,3119860254513191279,5098608154855519205,10116873725051342188,12370010880591211307,3189752176120697115,5243114394003064244,6583038837397945412,11560727236]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w224,w58,w0,w1,w2,w3,w31,w223],[w0,w136,w85,w1,w2,w3,w31,w223],[w0,w85,w1,w2,w121,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 249 [4730027670570247184,1994081624159628045,12334000023655947025,11212673461970484139,1988780898456935340,10127510312869643760,13315107462753061939,12444837454899952049,3147079472052411308,864904442505046955,4818916725879421698,4324956477744856256,17873608382049419279,702645169974607963,39701994450701374,2239098862226673037,1449897448335220500,2283887270799733791,15553319319287625739,17779992483353129441,1626275678868705112,12822270541917753750,108569010089889563,6133146293919051656,2765660462311152956,10311898383321819384,439]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w0,w1,w2,w121,w3,w31,w223],[w199,w0,w85,w1,w2,w3,w31,w223],[w84,w0,w85,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 273 [5409690335917990129,16087211576456724785,5048325252137096368,2116957727916365337,17427557684274648591,4918318859859991904,1459530351057846593,6144125364325670724,5051151056028189809,2283872375023813651,14636447765055594971,15027822617505612320,12763204419168523521,4683931757823332371,1432181999619895168,14772230090205431249,10672828263199596571,6141784652227438205,7483179216673324348,2286845589477547814,1007618980279614408,3421340503939436379,15336681790793285775,16707985455072588755,12751901728426291632,9788773836361292847,5579201043351190000,258419528297325]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w84,w0,w1,w2,w3,w31,w223],[w0,w85,w1,w2,w3,w31,w223,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 206 [5440897814622418975,3422001064746785551,6257555749899581852,1123842678668449133,10359954710198058395,14110863691991218105,14329263087654044155,14420439127304405499,14938417265320382139,15263175121873393627,12750772291988018134,7876018931459898749,12752136942068125037,2879977536609857416,7876145915680869867,14049840966337916395,13982689666489973807,13882891672740753440,2465705411982982159,1436925425733336114,89812440852331552,4345991025366962048,10562671944570773029,43161094]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w0,w1,w2,w3,w31,w223,w228],[w212,w0,w85,w1,w2,w3,w31,w223],[w212,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 215 [18172670060704849890,2171013132394111582,17277543135352267516,2311471477703556865,17514291209770496030,1139146758505381911,3325072680403010018,2532715302825894207,11543324813049429794,16981996582406154,17342520135047323756,144304345683587160,17337496247956813810,18282743775424576,2531907766227046299,4632162652714150475,14196924309235954095,4603303282737594490,13459494303263559152,2170806466549785321,12514790815104211884,1129750035817432079,516612]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w0,w85,w1,w72,w2,w3,w223],[w76,w0,w85,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 232 [14716615945581443904,2250427675705585856,17337797864078832575,11065350828766322673,17871977120893635776,5543099222887498934,33759937327716800,12617903959378947276,14898396630147188226,11065569598681435844,17302896410417742784,11262461001596465210,1207256915752304512,9250787811702608402,13801487085114065356,1425478741194283421,88684443572756226,17375434700916004305,691600781449682794,2445680035025655832,14798209750430101984,1733917542667636829,2227408]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w0,w85,w1,w2,w3,w31,w223,w282],[w268,w0,w85,w1,w2,w3,w31,w223],[w224,w0,w85,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 268 [13452828371773960754,9294391208448366733,2466771620115640351,9560932019784644611,1993839798776185311,2461254683242031291,6036296854607607823,9297990960912269794,4541793097046567305,12978804861982481910,13091699955204657019,2158840786524202421,10304463805458686708,16784947669563447773,8033255857266504232,6568490971041455948,6571353823856241708,15906569425428053019,3196197130482125273,7363985776413033186,14602366167703237216,4393965720286801146,16328244421149176768,17337048642989453359,13456941437459861479,3612653201476332553,2515747817736936364,1656605856476190]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w0,w136,w85,w1,w2,w3,w223],[w0,w85,w1,w2,w121,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 222 [881339185647300800,13520051281062154719,14104926246774109107,13025464688156210108,5709285724316961219,12667646215727906816,11262442772527795442,2158292198944952405,2344951354120741061,17872804630296825292,705306251927990092,14757958156544924912,13901570727572436476,16105044118993636558,17384441060884742753,2381328957034262849,17590798259366006977,15110091454781928989,15599658226085388161,7358308736288289249,17374061705863586271,10489272078974717748,2116957726543013391,2094693351892833807,4359996288229998977,4329456578451825119,2169927592813560104]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w199,w0,w85,w1,w2,w3,w223],[w84,w0,w85,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 211 [13532331769672634561,1570977892360109960,2342353520908385413,2076970323899585457,10732577218995622431,10187669607700503424,15123574761245838544,1731736336485178581,16069441385765339597,17734597797656710753,15449549977778227212,12631745453648477539,14183362821160754375,16079853917384421043,6277440547948721009,15837972552228784159,14185152163293676499,16962559488856671963,17640456541769024095,15336121045240809594,16102371972479243990,16049265427215153265,15667872405698893783,15552018802225174227,8205433953441993939,16050474418778349051,447702]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w0,w85,w1,w2,w3,w223,w228],[w212,w0,w85,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 142 [18168097187483901922,2157344024507171135,14970243320783167351,6854192958119288367,14278982559787577288,8205279116786426527,8205303563086732799,4394492630753224708,2360697696579166800,10011551427250334754,2158492918351102431,17455015716883513432,17429607985671299754,16070639933323218496,12396644785914247537,14536144201444369068,13457285851361573578,1579862457]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w0,w85,w1,w2,w3,w223,w282],[w268,w0,w85,w1,w2,w3,w223],[w319,w0,w1,w2,w3,w223,w282]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 236 [13268180792904802274,9294147460773547441,2159509178723463199,16265744141483344248,1782051250686888881,16321575117684193302,14015806238144674950,14955039848825368096,5124529585751858680,6592244404100891103,16094730500898716774,5964221919260713105,13390802992924605531,2159623484599574013,2716447679800532935,14396441597010795294,3183019221718321090,15978135775011283547,13455275597277305741,15626816371033225905,15986615238658861981,15986613048204712750,18292440661369936859,13311477068030860754,15955647353031736203,15573126306107780024,6763860749660839357,608773179613]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w268,w319,w0,w1,w2,w3,w223],[w290,w285,w0,w1,w2,w3,w31,w223],[w0,w1,w2,w321,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 240 [14825058168603581850,8960856845341937083,6582871615625455558,17129682368124339500,14036204541488780722,12700130856753018290,13241365493811886021,9290281385711743469,1111038268952563419,17705151753584429251,13288857589009722672,13170696607198790630,7816977028442407621,12732399483685137276,1447545230675260854,1446522656584838676,1262208660140200980,13514097847319999556,13311328762758675336,4905567970582086683,5122092806926778732,4726884674421256628,1993875393322705204,13453781881137317231,2737]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w305,w285,w0,w1,w2,w3,w31,w223],[w0,w1,w322,w2,w3,w31,w223],[w212,w285,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 220 [7740430756618876600,2160279594688927880,12876120273676978249,141880347054053506,13171545338420457503,10091257375181294523,7820619688017865608,8878763887439924091,16121494661463243656,3673442921036511920,9474234877819613999,7820158284188890822,14441974147622667976,7815916574475840646,17956686001915844533,7404897903731783986,3672821318966524008,14631623909207476152,17502902061852980015,2536259804799659058,14380520861201186234,18168382093435520346,13458659007450379234,14615323927518038457,2488553194898811910,1123962507924488434,574683844]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w0,w1,w2,w3,w323,w31,w223],[w285,w0,w1,w72,w2,w3,w31,w223],[w285,w76,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 252 [15784540235296935739,13779819637962235707,4252247643020544777,1006217726310219835,7836534685116939243,6932182677911170063,18162736101295052480,702492255719256128,15006179904557706348,6633643950546619098,14703972054320088940,13616765123084294,266206899214222351,1088652216961609968,8882360068981504691,9154008108552178925,14059372635260981143,13889014247843568689,17072034361102855361,14064048692055956176,11285047438748889537,9443886269690551324,1729402953573436111,689298119629606785,12503795958782188893,3255312841291684013,17882961841759498963,12484253972788793408]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w0,w1,w2,w3,w31,w223,w324],[w268,w0,w1,w9,w2,w3,w31,w223],[w0,w1,w2,w3,w31,w223,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 236 [8319470017522438119,141879889393301323,18307098366300975591,16129658566688644992,18266872833535607039,71512102859120246,18240690163693953021,16663271350651123197,18244361435104114490,14992255534318489597,13066551636366845855,15236615612684268981,13238181250383708127,717272196846170545,12881077536238710943,4015706410410230245,14137779286621491067,6582991608046502594,5412903092246966431,2194031772125411127,3196197131432778587,14246493297883950171,18249065195113670498,6067955376568163140,12902562231810996967,12686412521784016849,489361]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w268,w21,w0,w1,w2,w3,w31,w223],[w0,w136,w1,w72,w2,w3,w31,w223],[w203,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 244 [13205817106459050207,12329577422718874965,6577441573713288107,17529614054401094724,15187339002562495722,7129263201634500895,770115789687307008,43993662521192544,14703903003375570925,13622474816429863116,16180622055930856640,4229743118321191121,17049146879646153023,6108372559582685878,7407483979349800860,12378457974743223467,1224643512435281691,14179934243911285055,4587949297437184244,17708398998814920953,12388307238260920211,14757429894112398572,18216722713916124955,12343324915587148816,12806743170691545102,1221823271377947082,17415906503647075404,11262237]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w76,w0,w1,w72,w2,w3,w223],[w0,w1,w2,w3,w31,w223,w294],[w275,w0,w1,w72,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 249 [13373865790982394177,13614415569762752916,4819134429514698817,13510803377883136321,12734925994802284715,4746982069649379467,13835324407700062529,12369983970295329505,13453284850498673664,9217163896688849668,13455264401032473078,12391968766345461761,770602283682609846,7631345605979051,12727699226065844921,12353375709538925242,13835533051826830005,265742185138488065,11542727639694229563,12682361882088066058,123584007512261555,1958504743832259024,10797021207552]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w275,w0,w1,w2,w3,w31,w223],[w268,w0,w1,w72,w2,w3,w31,w223],[w0,w1,w72,w2,w311,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 280 [7201338521749271728,5340692609694197519,519027786350267050,4259344339483942063,4259344340022475548,14101264938713722908,17951190823182760705,11361131537194622832,1986634681883040768,12319860671008213664,13962199945392685213,2051985560448775089,17077702810947629504,17328612877152373836,8866192678970475724,14392002324786322300,2025243979074876098,15973991077483131819,4255571471242478025,12948991131199451195,16135569342371967043,14538967323778463936,15334422808701475849,11027561492014434766,11262381187757883401,17296670235748652293,16056459597257179384,986036594014471374,13839227996582447513,3796]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w224,w0,w1,w72,w2,w3,w223],[w0,w181,w1,w2,w3,w31,w223],[w76,w0,w1,w2,w3,w31,w223,w295]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 282 [18017345133060569920,11542796427419752989,11091698129968971850,12698808453065458617,127140668555637187,2018109310610902556,17354935563095894000,11670040091387633523,691585949450237007,1946400697062895903,122810067244489728,13495951197818854428,15196418196089883459,17775506332800130892,13493988101327203341,6689458947307948358,7555868498195961787,13523457059982990262,14798209751070399411,10213422729300315485,15333991872781127005,13658652720181793928,10217860499314298301,4647855828898778557,1441641094842468592,707066520184815680,15029796259198142557,19312620396796]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w0,w1,w2,w3,w31,w223,w295],[w318,w0,w1,w2,w3,w31,w223],[w268,w76,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 258 [15000719407379727060,15325752642256044098,17926851289887847474,14990753233694034120,14950658467842491090,11870626929453807114,3284303080455405725,17798275398676121859,707068235223643592,5410019627751375568,1749109986940760369,4619638186100158788,1418987113101213997,10067868521210237968,205951759262908603,12687783729389638676,1894377182924376762,14835121091275227460,4914343157934460877,3586126729984640124,739797431042651181,17]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w0,w326,w1,w2,w3,w31,w223],[w268,w0,w1,w2,w3,w31,w282],[w0,w1,w2,w311,w3,w31,w223,w282]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 243 [13493970533254673588,5094815029856070468,12989625333735404651,6366884287512589419,13311400918311208891,2183039358908218214,13513256877861615803,5208492937292004203,17415903609768667976,4088067253308648193,12329487951611263795,1441994333010205611,13306935719932704833,3688801318316806475,4689444666618915611,18252932845734146353,1088605553553292160,1004782220234529624,121647883901591484,17514272108382497536,4571562716193059632,8079365007908401588,12729408631936079643,1971329485823942129]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w0,w1,w2,w3,w298,w31,w223],[w290,w268,w0,w1,w2,w3,w31,w223],[w268,w0,w249,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 228 [4270455037647068219,5420983427612293916,12808729939624542256,10349148384002572739,16070534221758458864,126593378203383873,218894299151053851,6536693505488628548,13455274240140183467,2018461730946007041,14393535202918072768,7816977421525267559,13293406171901471835,8898087553440050054,12881075272773762907,6582867424008333237,14466321459745044587,14247084092112463815,17704427239509243319,10127978877433141789,3765971891795014708,2160232207680810075,2158831396985553914,13315109682713583588,2854018]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w0,w249,w1,w2,w3,w31,w223],[w327,w268,w0,w1,w2,w3,w31,w223],[w268,w0,w1,w2,w328,w3,w31,w223],[w275,w268,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 282 [10102335619786820492,10100320707971615787,1021063859192695851,13168383865003977612,3203664125578607666,17703380883548623557,12816992880067410208,8024115686568387250,14035400918171174851,13876118166472865207,2201181989805695223,17843788781294738219,6569499015103254304,12878263873014206252,4842586495774148802,13897962744834718811,3528490845373577150,3183019606479434303,8875569211720465755,1115621414385187703,15544103563489751219,12881075277576097663,3204165255283335125,18176462070598020187,13740258386676694835,13242192339288451829,2594026895367746997,4587536300873077311,3790521322735688499,12295866981075942211,13957455360033565819,8140172427536871857,17951201883311699727,12612254467796189073,12726342349915013564,42373939649]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w268,w0,w1,w2,w3,w276,w31,w223],[w0,w1,w2,w3,w276,w31,w223],[w268,w0,w1,w2,w311,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 249 [13978081957585431867,4574526983445155279,11360852100171668131,14969695829151198491,8882017232179677111,14389778434799808669,4264114124309514162,4264129487642114861,5420983427613408045,15254486678714429488,2248417849516980994,13976269485225283068,12315357477412403126,13236562747118649501,12307476383815803649,8887773601024770205,12610128627945309447,3242644783897969100,6150647497933390544,4897015743175655515,8589474580668068255,11069178895905289559,14245079905346892208,17527807120512632247,13005021279541750557,12250267833545192887,12262232025761786924,176135468]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w0,w1,w2,w3,w315,w31,w223],[w259,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 183 [17575076868035755239,16664463338628386061,13482965175847951681,16697972732901137835,1459522597074167618,10905351697877557060,1820739944769811543,12804605317778510661,15327780567407833530,2194612935859819732,10725634047389037945,17992407288870335821,16069686190721310531,5570228492906754512,15336118840695318381,1088532415038018774,16076578538814493104,17719161474510207905,13452778757052898048,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w0,w1,w2,w3,w31,w223,w312],[w224,w0,w1,w2,w311,w3,w223],[w212,w224,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 247 [8319470020173238247,2232661607437842251,14971932170518330368,12151238495009928719,16068897290944774394,8359137497586070224,17293839076699634062,12715758538266574848,10307272840327478019,5779578523586896047,4294633753229766704,1293572265688710043,17342301802993005488,17560609031061577489,13878876461279080465,14533149648774416826,12396916495862591498,18050157697608298783,2233805138480959655,158512193510944817,13878700634762490075,11169457126148325386,2495164660983701514,11574851835486413314,2228896]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w0,w247,w1,w2,w3,w31,w223],[w275,w224,w0,w1,w2,w3,w31,w223],[w0,w1,w2,w329,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 255 [15797981794744880091,3071997781697561342,11203507944837237418,15810365723722275253,11365356398861575899,12439762109208381147,17130175501241625850,12223296788282063555,13383195862404881182,17337455258636388333,14991936743855418141,723394745585479682,266240833486454954,2164553608971923935,3551953710733148481,1460321046744875329,13514097847588455489,1998115730937854858,1459522633846756420,8166508615990254148,5265626165129851716,12369897147010360089]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w318,w224,w0,w1,w2,w3,w31,w223],[w0,w1,w299,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 223) (nx := stop_x_7) (decHints stop_P 130 [2157394661703949312,126116247316242444,1155749105188411856,16069883473713736196,16077298757992972737,13433408631171249616,8870714107109286820,7858207539479302367,1115602070418385642,17735070836561342906,11936687217369217696,12223793762704533413,12583539079753741225,2662052319]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)))) ++ (((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ stop_d_8_12)) ++ ((stop_d_8_13 ++ stop_d_8_14) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17))))) ++ ((((stop_d_8_18 ++ stop_d_8_19) ++ (stop_d_8_20 ++ stop_d_8_21)) ++ ((stop_d_8_22 ++ stop_d_8_23) ++ (stop_d_8_24 ++ (stop_d_8_25 ++ stop_d_8_26)))) ++ (((stop_d_8_27 ++ stop_d_8_28) ++ (stop_d_8_29 ++ stop_d_8_30)) ++ ((stop_d_8_31 ++ stop_d_8_32) ++ (stop_d_8_33 ++ (stop_d_8_34 ++ stop_d_8_35))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 stop_l_8_12)) (LevelN_append (LevelN_append stop_l_8_13 stop_l_8_14) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_18 stop_l_8_19) (LevelN_append stop_l_8_20 stop_l_8_21)) (LevelN_append (LevelN_append stop_l_8_22 stop_l_8_23) (LevelN_append stop_l_8_24 (LevelN_append stop_l_8_25 stop_l_8_26)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_27 stop_l_8_28) (LevelN_append stop_l_8_29 stop_l_8_30)) (LevelN_append (LevelN_append stop_l_8_31 stop_l_8_32) (LevelN_append stop_l_8_33 (LevelN_append stop_l_8_34 stop_l_8_35))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 100 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w221,w1,w2,w3,w31,w223],[w0,w6,w1,w2,w3,w31,w223],[w58,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 174 [12695519200400178763,13271900262969687224,14684956232089075640,13195046836495930359,3941974651466203068,7732946531257726223,5834049443843192079,17658470162870112107,6872020132432341874,7779115791744333055,16588640134907322243,15623373303792968433,15471524345124776840,5423252338647967224,1951453224496440054,11885684636098083145,2184778113421719540,17621756279071197380,6901758623428807682,5243345835171081827,10156445885570302879]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w0,w85,w1,w2,w3,w31,w223],[w0,w85,w1,w2,w3,w223],[w319,w0,w1,w2,w3,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 160 [13971910191872101132,13992280285758229536,7593705523645570848,18338486093331362975,3631702184211881748,16587447880641934191,10512877528407263217,6193679997630060607,907797454326963794,2184822104059683010,10819949835978666508,2184685116897298678,16588430773360470258,10512852195868810838,16581851291271468574,3395254236217070321,15840282695600831933,15814094665862240742,485]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w285,w0,w1,w2,w3,w31,w223],[w0,w1,w9,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 121 [5735041888552891571,8028994497507882688,1122539197840711258,1008211817471634580,17430388939006534589,16509698633003962200,8410251626310622769,15050817138597371507,8062962125323466620,8318165526156637552,1081135757629291631,7562176036223312126,16208471926825767071,14741519]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w21,w0,w1,w2,w3,w31,w223],[w0,w1,w72,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 164 [7306339753026352311,8074806219500778469,5901719180527767411,18327248999913088798,5669822697688684289,12686388366265370975,5432169934058447601,2045464483629036316,10504134979853862447,17081574795182511663,14732674742806115887,2003000084015804854,16826567289985604812,70255616232047041,14530294039554316743,3584935302639065905,14582442914057142287,13972899400430055857,700857200532322753]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w76,w0,w1,w2,w3,w31,w223],[w0,w1,w2,w3,w31,w223,w282],[w268,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 234 [7499887883566924980,4981534558336252004,18203326056488173813,4815523668119909383,1005098894634528046,9376358394745779453,8035215485030728223,11123772478176948955,2246485412697877806,5406006418047041778,17906585091567825715,9461811606335125632,17765433094816367075,2176394488941966371,9291402886438075471,3855353157947486691,10501373199509297950,4032044255693000499,4017132760872628303,16092968247941521203,11086064598214736177,17320813126921943231,6869663874998557588,7562075231309387191,10348601134119082843,13632922958175351609,1580579285]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w0,w1,w2,w311,w3,w31,w223],[w330,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 129 [6013632850558874085,6302521656677099806,8644509669136881230,11195827613370624759,12104886207959957278,6014403024769901973,5420602160028997918,8607881191587361507,3688976820179427551,6909457516935485303,17298078054138232400,3683471580651720672,320339]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w224,w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 68 [7670752488872359091,11547022865203177132,17816767532280512191,16398137832881104640,12404586706694434879,16365678966375894831,11213839994171687153,10728452399394054942,819]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ ((stop_d_9_3 ++ stop_d_9_4) ++ (stop_d_9_5 ++ stop_d_9_6)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append (LevelN_append stop_l_9_3 stop_l_9_4) (LevelN_append stop_l_9_5 stop_l_9_6)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 16 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w3,w31,w223]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 16) (nx := stop_x_9) (decHints stop_P 64 [12919477900707935819,4471497509381032756,7306016585657298763,7162200699436543845,10903203657016109359,5786913586109740281,16131567279625049]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14770695154696019453
def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [11, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [10, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 3) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127474__k13

theorem PEqualNP.Outside.V_meta_127474__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770695154696019453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770695154696019453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127474__k13.upper, PEqualNP.Outside.V_meta_127474__k13.lower⟩
