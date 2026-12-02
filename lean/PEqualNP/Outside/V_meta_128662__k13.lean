import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128662__k13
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

def w0 : Nat := 0xa0a0a0a0a0a0a0a
def w1 : Nat := 0x8888888888888888
def w2 : Nat := 0x2222222222222222
def w3 : Nat := 0xa0a0a0a0a0a0a0a0
def w4 : Nat := 0xaaaaaaaaaaaaaaaa
def w5 : Nat := 0xf0f0f0f0f0f0f0f0
def w6 : Nat := 0xcccccccccccccccc
def w7 : Nat := 0xc0c0c0c0c0c0c0c
def w8 : Nat := 0xfafafafafafafafa
def w9 : Nat := 0xfcfcfcfcfcfcfcfc
def w10 : Nat := 0xf8f8f8f8f8f8f8f8
def w11 : Nat := 0xa2a2a2a2a2a2a2a2
def w12 : Nat := 0xb0b0b0b0b0b0b0b0
def w13 : Nat := 0x3232323232323232
def w14 : Nat := 0x3030303030303030
def w15 : Nat := 0x4444444444444444
def w16 : Nat := 0xf4f4f4f4f4f4f4f4
def w17 : Nat := 0xc8c8c8c8c8c8c8c8
def w18 : Nat := 0xaeaeaeaeaeaeaeae
def w19 : Nat := 0xeeeeeeeeeeeeeeee
def w20 : Nat := 0x5050505050505050
def w21 : Nat := 0xc0c0c0c0c0c0c0c0
def w22 : Nat := 0x5454545454545454
def w23 : Nat := 0xeaeaeaeaeaeaeaea
def w24 : Nat := 0x7070707070707070
def w25 : Nat := 0x2a2a2a2a2a2a2a2a
def w26 : Nat := 0xe0e0e0e0e0e0e0e
def w27 : Nat := 0x8c8c8c8c8c8c8c8c
def w28 : Nat := 0xaa88aa88aa88aa88
def w29 : Nat := 0xff0aff0aff0aff0a
def w30 : Nat := 0xf000f000f000f00
def w31 : Nat := 0xaaa0aaa0aaa0aaa0
def w32 : Nat := 0xff00ff00ff00ff00
def w33 : Nat := 0xffccffccffccffcc
def w34 : Nat := 0xfff0fff0fff0fff0
def w35 : Nat := 0xff22ff22ff22ff22
def w36 : Nat := 0xa000a000a000a
def w37 : Nat := 0x22002200220022
def w38 : Nat := 0xaa00aa00aa00aa
def w39 : Nat := 0xf0faf0faf0faf0fa
def w40 : Nat := 0x2f222f222f222f22
def w41 : Nat := 0xaa00aa00aa00aa00
def w42 : Nat := 0x3300330033003300
def w43 : Nat := 0xf200f200f200f200
def w44 : Nat := 0xd000d000d000d00
def w45 : Nat := 0xf2f0f2f0f2f0f2f0
def w46 : Nat := 0x2200220022002200
def w47 : Nat := 0xeecceecceecceecc
def w48 : Nat := 0xa0aaa0aaa0aaa0aa
def w49 : Nat := 0x88aa88aa88aa88aa
def w50 : Nat := 0xcfcccfcccfcccfcc
def w51 : Nat := 0xf2f2f2f2f2f2f2f2
def w52 : Nat := 0xdd00dd00dd00dd00
def w53 : Nat := 0xa000a000a000a00
def w54 : Nat := 0x300030003000300
def w55 : Nat := 0xbb00bb00bb00bb00
def w56 : Nat := 0xcc00cc00cc00cc
def w57 : Nat := 0xffaaffaaffaaffaa
def w58 : Nat := 0xcc00cc00cc00cc00
def w59 : Nat := 0xeeaaeeaaeeaaeeaa
def w60 : Nat := 0xfa32fa32fa32fa32
def w61 : Nat := 0xf0c0f0c0f0c0f0c
def w62 : Nat := 0x3032303230323032
def w63 : Nat := 0xfc00fc00fc00fc
def w64 : Nat := 0xaa02aa02aa02aa02
def w65 : Nat := 0x202020202020202
def w66 : Nat := 0xcececececececece
def w67 : Nat := 0xcceecceecceeccee
def w68 : Nat := 0xa8a8a8a8a8a8a8a8
def w69 : Nat := 0xfffcfffcfffcfffc
def w70 : Nat := 0x3330333033303330
def w71 : Nat := 0xe0e0e0e0e0e0e0e0
def w72 : Nat := 0xbabababababababa
def w73 : Nat := 0x8a8a8a8a8a8a8a8a
def w74 : Nat := 0xf000f000f000f000
def w75 : Nat := 0x6622662266226622
def w76 : Nat := 0x2266226622662266
def w77 : Nat := 0xf0b0f0b0f0b0f0b0
def w78 : Nat := 0x444044404440444
def w79 : Nat := 0xf030f030f030f030
def w80 : Nat := 0xf0a0f0a0f0a0f0a0
def w81 : Nat := 0xc4c0c4c0c4c0c4c
def w82 : Nat := 0xfabafabafabafaba
def w83 : Nat := 0xaaeeaaeeaaeeaaee
def w84 : Nat := 0xcc88cc88cc88cc88
def w85 : Nat := 0x6666666666666666
def w86 : Nat := 0x88f888f888f888f8
def w87 : Nat := 0xee0eee0eee0eee0e
def w88 : Nat := 0x5500550055005500
def w89 : Nat := 0x4040404040404040
def w90 : Nat := 0x4400440044004400
def w91 : Nat := 0x44004400440044
def w92 : Nat := 0xf000f000f000f0
def w93 : Nat := 0x4c4c4c4c4c4c4c4c
def w94 : Nat := 0xdd88dd88dd88dd88
def w95 : Nat := 0x22ee22ee22ee22ee
def w96 : Nat := 0x22f222f222f222f2
def w97 : Nat := 0x4404440444044404
def w98 : Nat := 0xa0eca0eca0eca0ec
def w99 : Nat := 0xdcdcdcdcdcdcdcdc
def w100 : Nat := 0x5010501050105010
def w101 : Nat := 0xc080c080c080c080
def w102 : Nat := 0xcf8acf8acf8acf8a
def w103 : Nat := 0x3070307030703070
def w104 : Nat := 0xa0e0a0e0a0e0a0e0
def w105 : Nat := 0x88c888c888c888c8
def w106 : Nat := 0xaafaaafaaafaaafa
def w107 : Nat := 0x2232223222322232
def w108 : Nat := 0xeeaeeeaeeeaeeeae
def w109 : Nat := 0xcc0ccc0ccc0ccc0c
def w110 : Nat := 0x22a222a222a222a2
def w111 : Nat := 0x8080808080808080
def w112 : Nat := 0xff88ff88ff88ff88
def w113 : Nat := 0x1010101010101010
def w114 : Nat := 0xee00ee00ee00ee
def w115 : Nat := 0x2020202020202020
def w116 : Nat := 0xd0d0d0d0d0d0d0d0
def w117 : Nat := 0xecececececececec
def w118 : Nat := 0xffa0ffa0ffa0ffa0
def w119 : Nat := 0x50005000500050
def w120 : Nat := 0xc000c000c000c0
def w121 : Nat := 0xff30ff30ff30ff30
def w122 : Nat := 0xaaaa8888aaaa8888
def w123 : Nat := 0xf500f500f500f500
def w124 : Nat := 0xffff0a0affff0a0a
def w125 : Nat := 0xff0a0a0aff0a0a0a
def w126 : Nat := 0xffff0000ffff0000
def w127 : Nat := 0xaff0a0a0aff0a0a
def w128 : Nat := 0x5a5a78785a5a7878
def w129 : Nat := 0xffffccccffffcccc
def w130 : Nat := 0xff0a0000ff0a0000
def w131 : Nat := 0xaff00000aff0000
def w132 : Nat := 0xf5f50000f5f50000
def w133 : Nat := 0xfafaf8f8fafaf8f8
def w134 : Nat := 0x5050707050507070
def w135 : Nat := 0xff000000ff000000
def w136 : Nat := 0xff000000ff0000
def w137 : Nat := 0xcccc0000cccc
def w138 : Nat := 0xa0a08080a0a08080
def w139 : Nat := 0xa0a08080a0a0808
def w140 : Nat := 0x202222202022222
def w141 : Nat := 0xa0aaaaa0a0aaaaa
def w142 : Nat := 0xffff2222ffff2222
def w143 : Nat := 0xf0f00000f0f00000
def w144 : Nat := 0xf0f00000f0f0000
def w145 : Nat := 0xfafaf0f0fafaf0f0
def w146 : Nat := 0xaaaa0000aaaa0000
def w147 : Nat := 0xfffff0f0fffff0f0
def w148 : Nat := 0xf0f0fafaf0f0fafa
def w149 : Nat := 0xff00ffaaff00ffaa
def w150 : Nat := 0xaaaa0000aaaa
def w151 : Nat := 0xaaaaa0a0aaaaa0a0
def w152 : Nat := 0xff00f000ff00f0
def w153 : Nat := 0xaaaa0a0aaaaa0a0a
def w154 : Nat := 0xff00fff0ff00fff0
def w155 : Nat := 0xa0a0aaaaa0a0aaaa
def w156 : Nat := 0xccffccccccffcccc
def w157 : Nat := 0xf0fff0f0f0fff0f0
def w158 : Nat := 0xf000f0f0f000f0f0
def w159 : Nat := 0xf0f00000f0f0
def w160 : Nat := 0xfac8fac8fac8fac8
def w161 : Nat := 0xf0f0a0a0f0f0a0a0
def w162 : Nat := 0xa0a0f0f0a0a0f0f0
def w163 : Nat := 0xfafaaaaafafaaaaa
def w164 : Nat := 0xf0c0f0c0f0c0f0c0
def w165 : Nat := 0xfaf8faf8faf8faf8
def w166 : Nat := 0xaa88faf8aa88faf8
def w167 : Nat := 0xaaaafafaaaaafafa
def w168 : Nat := 0xffcc0f0cffcc0f0c
def w169 : Nat := 0x30f0f00030f0f0
def w170 : Nat := 0xf0f3a0a2f0f3a0a2
def w171 : Nat := 0xffccaa88ffccaa88
def w172 : Nat := 0xffffaaaaffffaaaa
def w173 : Nat := 0xaf8caf8caf8caf8c
def w174 : Nat := 0xf0a0f0a0f0a0f0a
def w175 : Nat := 0x5555000055550000
def w176 : Nat := 0xf0fa0000f0fa0000
def w177 : Nat := 0xf0fa0000f0fa
def w178 : Nat := 0xffcc0000ffcc0000
def w179 : Nat := 0xffff0f0cffff0f0c
def w180 : Nat := 0x5544554455445544
def w181 : Nat := 0xaa0aaa0aaa0aaa0a
def w182 : Nat := 0xfafac8c8aaaa8888
def w183 : Nat := 0xf0f03232f0f03232
def w184 : Nat := 0xf0f0f0f0a0a0a0a0
def w185 : Nat := 0xff00ccccff00cccc
def w186 : Nat := 0xffffccccaaaa8888
def w187 : Nat := 0xfff0f000fff0f0
def w188 : Nat := 0xfafac8c8fafac8c8
def w189 : Nat := 0xffffffff00000000
def w190 : Nat := 0xfafa3232fafa3232
def w191 : Nat := 0xfafafafaaaaaaaaa
def w192 : Nat := 0xa0a0a0a5a5a5a5a
def w193 : Nat := 0xcccccccc88888888
def w194 : Nat := 0xffff0000aaaa0000
def w195 : Nat := 0xffffffffaaaaaaaa
def w196 : Nat := 0xf0f0fafa
def w197 : Nat := 0xf0f0f0f0
def w198 : Nat := 0xffcccc00ffcccc
def w199 : Nat := 0xf0f0f3f3a0a0a2a2
def w200 : Nat := 0xf0f0c0c0f0f0c0c
def w201 : Nat := 0xf0f0c0c5f5f4c4c
def w202 : Nat := 0xaaaa8888fafaf8f8
def w203 : Nat := 0xaaaaaaaafafafafa
def w204 : Nat := 0xaaaa8888fafac8c8
def w205 : Nat := 0x5a5a5a5a5a5a5a5a
def w206 : Nat := 0xfffff0f0aaaaa0a0
def w207 : Nat := 0xff00cc00ff00cc
def w208 : Nat := 0xfffffcfcfafaf8f8
def w209 : Nat := 0xf0f0c0c0a0a0808
def w210 : Nat := 0x202323202023232
def w211 : Nat := 0xff0afffaff0afffa
def w212 : Nat := 0xcacac8c8cacac8c8
def w213 : Nat := 0xf0f0f0f000000000
def w214 : Nat := 0xf5000000f50000
def w215 : Nat := 0xff000a00ff000a
def w216 : Nat := 0xffffffff0a0a0a0a
def w217 : Nat := 0x50505050
def w218 : Nat := 0xcc00cccccc00cccc
def w219 : Nat := 0xf5f5f5f5a0a0a0a0
def w220 : Nat := 0xffff0000aaaa
def w221 : Nat := 0xccffcccc88aa8888
def w222 : Nat := 0xf0fff0f0a0aaa0a0
def w223 : Nat := 0xf5f5f5f500000000
def w224 : Nat := 0xa0a0a0a0f0f0f0f0
def w225 : Nat := 0xafaf8c8cafaf8c8c
def w226 : Nat := 0xffffccccafaf8c8c
def w227 : Nat := 0xaaaaf0f0fafa
def w228 : Nat := 0xf0f0c0c0a0a08080
def w229 : Nat := 0xf0f0c0c0f0f0c0c0
def w230 : Nat := 0xf0f0f0f0a0a0a0a
def w231 : Nat := 0x303050507070
def w232 : Nat := 0xff00cc00ff00cc00
def w233 : Nat := 0xffff3030ffff7070
def w234 : Nat := 0xc0f0c0c4c5f4c4c
def w235 : Nat := 0xc0f0c0c0c0f0c0c
def w236 : Nat := 0xc0f0c0c080a08080
def w237 : Nat := 0xc0f0c0c0c0f0c0c0
def w238 : Nat := 0xf3f0f3f3a2a0a2a2
def w239 : Nat := 0x3000303070507070
def w240 : Nat := 0xfcfffcfcf8faf8f8
def w241 : Nat := 0xc0f0c0c080a0808
def w242 : Nat := 0xffff3030ffff3030
def w243 : Nat := 0xf0f0c0c0
def w244 : Nat := 0xfafaf8f8
def w245 : Nat := 0xaaaaaaaafafaeaea
def w246 : Nat := 0xffffcccc0f0f0c0c
def w247 : Nat := 0xffffffff0f0f0c0c
def w248 : Nat := 0xccffcccc0c0f0c0c
def w249 : Nat := 0xf8faf8f8f8faf8f8
def w250 : Nat := 0x22222222f2f2f2f2
def w251 : Nat := 0xffffa0a0ffffa0a0
def w252 : Nat := 0xffffffffa0a0a0a0
def w253 : Nat := 0xcfcfcccccfcfcccc
def w254 : Nat := 0xf0f0ffffa0a0aaaa
def w255 : Nat := 0xfafafafa
def w256 : Nat := 0xa0afafa0a0afafa
def w257 : Nat := 0xff000a00ff000a00
def w258 : Nat := 0xffff0a0aaaaa0a0a
def w259 : Nat := 0x5555555500000000
def w260 : Nat := 0xeeeecccceeeecccc
def w261 : Nat := 0xf0f0a0a0f0f0a0a
def w262 : Nat := 0x3030323230303232
def w263 : Nat := 0xf0f0c8c8f0f0c8c8
def w264 : Nat := 0xfcfcfcfca8a8a8a8
def w265 : Nat := 0xffffffffafafaeae
def w266 : Nat := 0xfffff0f0ffffa0a0
def w267 : Nat := 0xf3f3f0f0a2a2a0a0
def w268 : Nat := 0xfcfccccca8a88888
def w269 : Nat := 0xff00f000ff00a0
def w270 : Nat := 0xcfcfccccdfdfcccc
def w271 : Nat := 0xf0fff0f0a0ffa0a0
def w272 : Nat := 0xaaa0a0a0aaa0a0a
def w273 : Nat := 0xfafaeaeafafaeaea
def w274 : Nat := 0x5555444455554444
def w275 : Nat := 0xffffffff05050404
def w276 : Nat := 0x5555555505050404
def w277 : Nat := 0x8888aaaaf8f8fafa
def w278 : Nat := 0xfcfcccccfcfccccc
def w279 : Nat := 0xffffffff0c0f0c0c
def w280 : Nat := 0x7050707070507070
def w281 : Nat := 0x88aa888888aa8888
def w282 : Nat := 0xc0f0c0c0
def w283 : Nat := 0x30003030f0f0f0f0
def w284 : Nat := 0xa0aaa0a0f0fff0f0
def w285 : Nat := 0xf1f10000f1f10000
def w286 : Nat := 0xf0f0fefef0f0fefe
def w287 : Nat := 0xeeee0000eeee
def w288 : Nat := 0xe0eeeee0e0eeeee
def w289 : Nat := 0xe0e0eeeee0e0eeee
def w290 : Nat := 0xf0f02020f0f0202
def w291 : Nat := 0xff00a000ff00a0
def w292 : Nat := 0x5f5f50505f5f5050
def w293 : Nat := 0xafafa0a0afafa0a0
def w294 : Nat := 0xa0ffa0a0a0ffa0a0
def w295 : Nat := 0x3333000033330000
def w296 : Nat := 0xffff3232ffff3232
def w297 : Nat := 0xfafa0a0afafa0a0a
def w298 : Nat := 0xfafa0000fafa
def w299 : Nat := 0xa0a00000a0a
def w300 : Nat := 0xfafaf0f0
def w301 : Nat := 0xaaaa0000fafaf0f0
def w302 : Nat := 0xffffffff0000aaaa
def w303 : Nat := 0xc0c0c8c8c0c0c8c8
def w304 : Nat := 0xf0f05050f0f05050
def w305 : Nat := 0xf5f5f0f0f5f5f0f0
def w306 : Nat := 0x3131303031313030
def w307 : Nat := 0x7575303075753030
def w308 : Nat := 0xf3f3f0f0f3f3f0f0
def w309 : Nat := 0xf0f00005f5f0000
def w310 : Nat := 0xafafaeaeafafaeae
def w311 : Nat := 0x505040405050404
def w312 : Nat := 0xffffcccc
def w313 : Nat := 0xf8f8fafaf8f8fafa
def w314 : Nat := 0x8888aaaa8888aaaa
def w315 : Nat := 0xf0ff0f00f0ff0f0
def w316 : Nat := 0xfffff0f0
def w317 : Nat := 0xfffff0f00f0f0000
def w318 : Nat := 0xa0f0a0a0a0f0a0a0
def w319 : Nat := 0xa0f0a0a0a0f0a0a
def w320 : Nat := 0xccffcccc00000000
def w321 : Nat := 0xccffcccc
def w322 : Nat := 0xa0aaa0a0a0aaa0a0
def w323 : Nat := 0xa0a00000a0a0
def w324 : Nat := 0x5f5f00005f5f0000
def w325 : Nat := 0xffff5050ffff5050
def w326 : Nat := 0x5050f0f05050f0f0
def w327 : Nat := 0xff00aa00ff00aa
def w328 : Nat := 0xddddccccddddcccc
def w329 : Nat := 0xfcfc0000fcfc
def w330 : Nat := 0xc0c0f0f0c0c0f0f0
def w331 : Nat := 0x5555505055555050
def w332 : Nat := 0xaaffaaaaaaffaaaa
def w333 : Nat := 0xaa00aaaaaa00aaaa

def s0_T : Nat := 0x8282828282828282
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x2,0x80]
def s0_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w4,w5],[w2,w4,w5],[w3,w4,w6],[w0,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [0x110]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x3210]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0xf6f6f6f6f6f6f6f6
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,4,5,6,7],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x4,0x10,0x20,0x40,0x80]
def s1_QM : List Nat := [0x1,0x8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w7,w8],[w0,w9]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w6,w5,w8],[w0,w6,w5],[w4,w5,w9],[w7,w4,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 4 [0x110]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x5252525252525252
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,4,6],[0,2,3,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x10,0x40]
def s2_QM : List Nat := [0x1,0x4,0x8,0x20,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w4,w10],[w11,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w4,w5],[w2,w4,w5],[w4,w5,w9],[w7,w4,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x9292929292929292
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,4,7],[0,2,3,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x2,0x10,0x80]
def s3_QM : List Nat := [0x1,0x4,0x8,0x20,0x40]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,8,4,5,6,7,9,10,11]]
def s3_d_1 : List (List Nat) := [[w2,w12],[w13,w3],[w14,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 3 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w2,w15,w5],[w4,w6,w16],[w4,w12,w6],[w3,w6,w8],[w4,w17,w5],[w13,w4,w5],[w18,w6,w5],[w11,w6,w5],[w7,w14,w4]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 3) (nx := s3_x_1) (decHints s3_P 6 [0x221100]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 9 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w1,w4,w6,w5],[w4,w6,w19,w5],[w2,w4,w6,w5],[w15,w4,w6,w5],[w3,w4,w6,w5],[w4,w6,w5,w8],[w0,w4,w6,w5],[w20,w4,w6,w5],[w4,w21,w6,w5],[w4,w6,w5,w9],[w7,w4,w6,w5],[w14,w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 9) (nx := s3_x_2) (decHints s3_P 12 [0x448765330210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 12 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 12) (nx := s3_x_3) (decHints s3_P 12 [0xba9487653210]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 0x9898989898989898
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x8,0x10,0x80]
def s4_QM : List Nat := [0x1,0x2,0x4,0x20,0x40]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w13,w4],[w22,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w4,w6,w8],[w20,w4,w6],[w4,w6,w9],[w14,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [0x10]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x3636363636363636
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x4,0x10,0x20]
def s5_QM : List Nat := [0x1,0x8,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_1 : List (List Nat) := [[w6,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w4,w6,w8],[w6,w5,w8],[w6,w8],[w0,w6,w5],[w20,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0x0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 5 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 5) (nx := s5_x_2) (decHints s5_P 5 [0x43210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x1a1a1a1a1a1a1a1a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x8,0x10]
def s6_QM : List Nat := [0x1,0x4,0x20,0x40,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w4,w12],[w23,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w4,w19,w5],[w15,w4,w5],[w4,w21,w5],[w14,w4,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [0x10]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x3a3a3a3a3a3a3a3a
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x8,0x10,0x20]
def s7_QM : List Nat := [0x1,0x4,0x40,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 0xdadadadadadadada
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,6,7],[0,2,5])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x8,0x10,0x40,0x80]
def s8_QM : List Nat := [0x1,0x4,0x20]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w24,w4],[w25,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w1,w4,w5],[w2,w4,w5],[w4,w21,w5],[w14,w4,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [0x10]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0xc2c2c2c2c2c2c2c2
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x40,0x80]
def s9_QM : List Nat := [0x1,0x4,0x8,0x10,0x20]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w26,w6],[w13,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w6,w19,w5],[w2,w6,w5],[w6,w5,w8],[w0,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [0x10]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0xd2d2d2d2d2d2d2d2
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,4,6,7],[0,2,3,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x10,0x40,0x80]
def s10_QM : List Nat := [0x1,0x4,0x8,0x20]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4]]
def s10_d_1 : List (List Nat) := [[w2,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w1,w4,w5],[w6,w19,w5],[w2,w4,w5],[w2,w6,w5],[w2,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 2 [0x0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 5 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 5) (nx := s10_x_2) (decHints s10_P 5 [0x43210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x2626262626262626
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x4,0x20]
def s11_QM : List Nat := [0x1,0x8,0x10,0x40,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w27,w4],[w6,w23]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w4,w6,w8],[w20,w4,w6],[w4,w21,w6],[w7,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [0x10]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x3210]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0xe4e4e4e4e4e4e4e4
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x4,0x20,0x40,0x80]
def s12_QM : List Nat := [0x1,0x2,0x8,0x10]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 0xa582a582a582a582
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0x3333333333333333,5,[0,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],true) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(0x3333333333333333,5,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(2,0,1)]),(4,[(2,0,2)]),(3,[(1,1,2)]),(1,[(2,0,1)]),(4,[(1,0,2)]),(2,[(2,0,2)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(2,[(0,0,1)]),(1,[(1,1,2)]),(0,[(1,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,7,8,10,13,15],[0,2,3,4,5,6,9,11,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x2,0x80,0x100,0x400,0x2000,0x8000]
def s13_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x200,0x800,0x1000,0x4000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 16 16 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,4,1,9,16,17,7,19,18,5,13,20,6,10],[23,25,8,11,12,21,22,14,24,15,26]]
def s13_d_2 : List (List Nat) := [[w28,w5,w29],[w0,w30,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0xe5]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w2,w31,w5,w32],[w4,w5,w29,w33],[w0,w28,w5,w32],[w28,w4,w5,w34]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 5 [0x57656]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 4 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w4,w5,w32,w35],[w2,w4,w5,w32,w34],[w4,w6,w5,w32,w29],[w36,w4,w6,w5,w32],[w0,w4,w5,w32,w33],[w37,w38,w4,w5,w32],[w4,w6,w5,w39,w32],[w38,w4,w6,w5,w34],[w28,w4,w5,w32],[w4,w5,w33,w34],[w31,w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 4) (nx := s13_x_3) (decHints s13_P 49 [0xa173736822003b0b,0x5223482053b1b04b,0x91b951b0e5a550e0,0x6001188558]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 11 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w2,w4,w5,w32],[w0,w4,w6,w5,w32],[w38,w4,w6,w5,w32],[w4,w5,w32,w33],[w4,w6,w5,w32,w34]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 11) (nx := s13_x_4) (decHints s13_P 105 [0x70b5e30e263e20e0,0x19a1430220440b7b,0xb114b48b2b443433,0x1349bb4022ab2009,0x52b5cb15b1e13133,0x6b111e2db20e1511,0xb5b17eb0e01e20e1,0xe42020116b18393f,0x441410]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 5 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 5) (nx := s13_x_5) (decHints s13_P 21 [0x3e01a314734061e0,0x142b40e09]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 0x82008200820082
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,7],[0,2,3,4,5,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x2,0x80]
def s14_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 16383 2 14 16384 16385 268435455 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0xae0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 0x522052205220522
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,8,10],[0,2,3,4,6,7,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x2,0x20,0x100,0x400]
def s15_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x5e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 0xa880a880a880a88
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,7,9,11],[0,1,2,4,5,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x8,0x80,0x200,0x800]
def s16_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 0x922092209220922
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,5,[0,1,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (0xff00ff00ff00ff00,4,[0,1,2],true) := mkSlice (w := 8) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],true) := mkSlice (w := 1) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],true),(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(0,[(2,0,1)]),(2,[(3,1,2)]),(0,[(0,0,2)]),(3,[(3,1,2)]),(0,[(3,1,2)]),(0,[(3,0,2)]),(1,[(2,0,2)]),(0,[(0,1,2)]),(1,[(1,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,5,8,11],[0,2,3,4,6,7,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x20,0x100,0x800]
def s17_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 14 14 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,0,2,3,15,6,17,5,14,16,18,19,20,8,22,23],[25,24,7,9,21,4,10,11,12,13,26,27,28,29]]
def s17_d_2 : List (List Nat) := [[w40,w41,w6],[w40,w42,w4]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w4,w6,w43,w32],[w44,w4,w6,w32],[w4,w6,w45,w32],[w30,w46,w4,w6],[w2,w42,w41,w5],[w30,w2,w41,w6],[w30,w2,w42,w4],[w40,w4,w6,w32],[w30,w4,w6,w47],[w30,w48,w41,w6],[w30,w49,w4,w6],[w30,w42,w4,w50]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 7 [0x4814821]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 12 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w2,w4,w6,w51,w32],[w4,w6,w51,w32],[w46,w4,w6,w5,w32],[w4,w6,w52,w5,w32],[w2,w41,w6,w5,w32],[w2,w42,w4,w5,w32],[w30,w2,w4,w6,w32],[w4,w6,w47,w5,w32],[w42,w41,w4,w6,w5],[w30,w41,w4,w6],[w49,w4,w6,w5,w32],[w30,w42,w4,w6],[w53,w30,w4,w6,w32],[w30,w48,w4,w6,w32],[w30,w4,w6,w50,w32],[w54,w30,w4,w6,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 12) (nx := s17_x_3) (decHints s17_P 58 [0xba204161948ab1,0x3b1b0b50649b1ba3,0xb2b63b004b2b11a2,0x1b5006b655b116b0,0xebdb105b4b01cbbb]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 16 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w2,w4,w6,w5,w32],[w41,w4,w6,w5,w32],[w42,w4,w6,w5,w32],[w30,w4,w6,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 16) (nx := s17_x_4) (decHints s17_P 95 [0x6009117747812322,0xb70b2273a730e232,0x317b7b1299b2001,0x4b07b003b030e0a3,0x20218b8b1006b339,0xfb5b08b2e0203b0b,0x50e152c1c50c2b2b,0x5b6e04b051b2b]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 4 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 4) (nx := s17_x_5) (decHints s17_P 19 [0x21e130041e12832,0x62e190]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 0x988098809880988
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,4,[0,1,2],true) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,7,8,11],[0,1,2,4,5,6,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x8,0x80,0x100,0x800]
def s18_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s18_d_3 : List (List Nat) := [[w1,w19,w5,w32],[w4,w6,w51,w32],[w4,w6,w52,w5],[w4,w6,w16,w32],[w4,w55,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 5 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w1,w4,w6,w5,w32],[w4,w6,w19,w5,w32],[w2,w4,w6,w5,w32],[w15,w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 5) (nx := s18_x_3) (decHints s18_P 10 [0x6015401322]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 4 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 4) (nx := s18_x_4) (decHints s18_P 12 [0x7e01e11e01e15432]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 0xf366f366f366f366
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (0xcccccccccccccccc,3,[0,2,3],true) := mkSlice (w := 2) s19_B s7_B s7_L (by decide +kernel)
def s19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,3,[0,2,3],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,2)]),(1,[(1,0,2)]),(1,[(2,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,5,6,8,9,12,13,14,15],[0,3,4,7,10,11])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x2,0x4,0x20,0x40,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def s19_QM : List Nat := [0x1,0x8,0x10,0x80,0x400,0x800]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 7 7 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,2,4,7,1,5,8,9,3,6]]
def s19_d_2 : List (List Nat) := [[w56,w7,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0x2]) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 1 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w58,w6,w5,w57],[w56,w6,w5,w57],[w6,w59,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 1) (nx := s19_x_2) (decHints s19_P 3 [0x322]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 3 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w6,w5,w32,w57],[w4,w58,w6,w5,w32],[w56,w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 3) (nx := s19_x_3) (decHints s19_P 20 [0x317115251e26352,0x96044]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 3 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 3) (nx := s19_x_4) (decHints s19_P 20 [0x41e00e13111e01e1,0x42e087860]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 0xf5c2f5c2f5c2f5c2
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],true) := mkSlice (w := 1) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(2,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(2,[(1,0,1)]),(0,[(2,0,2)]),(3,[(1,0,2)]),(1,[(1,1,2)]),(3,[(2,0,2)]),(2,[(2,0,1)]),(1,[(2,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,6,7,8,10,12,13,14,15],[0,2,3,4,5,9,11])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x2,0x40,0x80,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s20_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x200,0x800]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 14 14 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,3,8,12,9,10,6,15,7,11,17,18,19,22],[14,20,21,25,27,23,24,29,4,5,16,26,28,42,34,35],[36,37,41,45,49,30,31,32,33,38,39,40,43,44,46,47],[48,50,51,13,52,53]]
def s20_d_3 : List (List Nat) := [[w0,w6,w51,w32],[w4,w5,w35,w33],[w5,w60,w32],[w4,w5,w29,w33],[w0,w6,w39,w32],[w0,w4,w33,w34],[w0,w5,w29,w33],[w0,w6,w29,w34],[w0,w6,w33,w34],[w0,w61,w6,w32],[w0,w33,w34],[w0,w61,w32,w33],[w62,w4,w5,w32],[w63,w4,w5,w33],[w64,w6,w5,w32],[w61,w4,w33,w34]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 12 [0x655746156605]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 16 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w4,w6,w5,w51,w32],[w65,w4,w6,w5,w32],[w4,w6,w5,w32,w35],[w37,w4,w6,w5,w32],[w0,w2,w6,w5,w32],[w2,w4,w5,w32,w33],[w6,w5,w8,w32,w33],[w5,w8,w32,w33],[w56,w5,w8,w32],[w4,w6,w66,w5,w32],[w4,w6,w5,w32,w29],[w36,w4,w6,w5,w32],[w38,w0,w6,w5,w32],[w0,w4,w5,w32,w33],[w56,w0,w4,w5,w32],[w0,w4,w6,w32,w34],[w0,w6,w66,w5,w32],[w65,w0,w6,w5,w32],[w0,w6,w5,w32,w29],[w36,w0,w6,w5,w32],[w0,w6,w5,w32,w33],[w0,w5,w32,w33],[w56,w0,w5,w32],[w0,w6,w32,w34],[w4,w6,w67,w5,w32],[w4,w6,w5,w39,w32],[w68,w4,w6,w5,w32],[w4,w5,w9,w32,w33],[w4,w6,w5,w32,w69],[w63,w4,w6,w5,w32],[w28,w4,w6,w5,w32],[w4,w6,w5,w33,w34],[w61,w4,w6,w5,w32],[w28,w4,w5,w32,w33],[w37,w4,w5,w32,w33],[w4,w5,w33,w34],[w4,w5,w32,w33,w69],[w61,w4,w5,w32,w33],[w31,w4,w6,w5,w32],[w70,w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 16) (nx := s20_x_3) (decHints s20_P 140 [0x9db15b1092315b,0xb1ea866868764aeb,0x2b01b1310b48afb0,0x53b300b3b46601b0,0x742b137b6bdb5b31,0xbb4746b86ab14b55,0xb4480b43e548b744,0xb115544bb44b3347,0x9b01c309b10c212,0x77eb9602ab0124b2,0xb72200cb766bb73b,0xcb8b209]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 40 = s20_d_4.length := by decide +kernel
def s20_d_5 : List (List Nat) := [[w2,w4,w6,w5,w32],[w6,w5,w8,w32],[w0,w4,w6,w5,w32],[w0,w6,w5,w32],[w38,w4,w6,w5,w32],[w4,w6,w5,w9,w32],[w4,w6,w5,w32,w33],[w4,w5,w32,w33],[w56,w4,w5,w32],[w4,w6,w5,w32,w34]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 40) (nx := s20_x_4) (decHints s20_P 230 [0x201bfb0195b12322,0x123bdb23eb2b3223,0x1184ba7b6b83e31e,0x1329ab2111e31e13,0x1313132b3508bbb0,0x51cb1c9b5130c341,0xe14dccc41315bcac,0x6c1145c54c3c4151,0x8bfc121bec2000e1,0x30d111e0300c3031,0x2c02127c0e121139,0x2d063c6b23b6201d,0xe020200727c231b3,0x7b67203d12c108c0,0x5d64d0e060064c9b,0x7d76d70e09c006,0x5c1c4b0b8d0208e2,0xb39d6c1cb115e00b,0xad22c2009c08c38,0x11e010]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 10 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 10) (nx := s20_x_5) (decHints s20_P 28 [0xb3011bfb93125b32,0x4b27b6b0123b102,0x1ab0]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 0xc200c200c200c2
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s21_B s9_B s9_L (by decide +kernel)
def s21_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,6,7],[0,2,3,4,5,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x2,0x40,0x80]
def s21_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8191 3 13 8192 67117057 549755813887 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x7e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 0xd220d220d220d22
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s22_B s10_B s10_L (by decide +kernel)
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,5,8,10,11],[0,2,3,4,6,7,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x2,0x20,0x100,0x400,0x800]
def s22_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x200,0x1000,0x2000,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x4e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 0xdcc0dcc0dcc0dcc
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,6,7,8,10,11],[0,1,4,5,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x4,0x8,0x40,0x80,0x100,0x400,0x800]
def s23_QM : List Nat := [0x1,0x2,0x10,0x20,0x200,0x1000,0x2000,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 0xf880f880f880f88
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,7,8,9,10,11],[0,1,2,4,5,6,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x8,0x80,0x100,0x200,0x400,0x800]
def s24_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x1000,0x2000,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0x0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 0xc282c282c282c282
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s25_B s9_B s9_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[(2,0,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,7,9,14,15],[0,2,3,4,5,6,8,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x2,0x80,0x200,0x4000,0x8000]
def s25_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x100,0x400,0x800,0x1000,0x2000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,10,11,14,12,13,15,16,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s25_d_2 : List (List Nat) := [[w26,w6,w57],[w13,w5,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 2 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w4,w6,w71,w32],[w26,w4,w6,w32],[w4,w17,w5,w32],[w13,w4,w5,w32],[w4,w21,w9,w32],[w18,w6,w5,w32],[w11,w6,w5,w32],[w72,w6,w5,w32],[w73,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 2) (nx := s25_x_2) (decHints s25_P 2 [0x32]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 9 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w1,w4,w6,w5,w32],[w4,w6,w19,w5,w32],[w2,w4,w6,w5,w32],[w15,w4,w6,w5,w32],[w3,w4,w6,w5,w32],[w4,w6,w5,w8,w32],[w0,w4,w6,w5,w32],[w20,w4,w6,w5,w32],[w4,w21,w6,w5,w32],[w4,w6,w5,w9,w32],[w7,w4,w6,w5,w32],[w14,w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 9) (nx := s25_x_3) (decHints s25_P 42 [0x3b2b0110321b0b01,0x6b0110655b4b0110,0xa90187104410107b,0x1]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 12 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 12) (nx := s25_x_4) (decHints s25_P 24 [0xba0e010098746532,0x12e011e0ab9b8]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 0xf2f6f2f6f2f6f2f6
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,4,5,6,7,9,12,13,14,15],[0,3,8,10,11])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x2,0x4,0x10,0x20,0x40,0x80,0x200,0x1000,0x2000,0x4000,0x8000]
def s26_QM : List Nat := [0x1,0x8,0x100,0x400,0x800]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x7e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 0xd292d292d292d292
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff,5,[0,1,2],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],true) := mkSlice (w := 4) s27_B s11_B s11_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],true)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(2,[(3,0,2)]),(2,[(1,0,2)]),(0,[(0,1,2)]),(2,[(0,1,2)]),(0,[(3,1,2)]),(2,[(2,1,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,4,7,9,12,14,15],[0,2,3,5,6,8,10,11,13])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x2,0x10,0x80,0x200,0x1000,0x4000,0x8000]
def s27_QM : List Nat := [0x1,0x4,0x8,0x20,0x40,0x100,0x400,0x800,0x2000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 19 19 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,3,2,5,8,19,20,27,7,9,24,25,4,21,28],[29,33,40,81,22,26,32,66,14,18,6,23,36,43,47,48],[50,51,52,56,61,63,69,74,30,45,46,53,54,57,58,60],[68,70,73,75,16,31,34,35,37,38,41,42,49,55,62,65],[67,13,71,72,76,77,78,83,87,10,12,15,17,39,44,59],[64,79,80,82,84,85,86,88,89,90,91,11]]
def s27_d_2 : List (List Nat) := [[w2,w12,w74],[w15,w75,w5],[w76,w15,w5],[w2,w15,w77],[w78,w2,w5],[w2,w3,w79],[w2,w14,w80],[w81,w2,w5],[w2,w5,w82],[w27,w83,w5],[w84,w23,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x5e2]) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 11 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w2,w15,w5,w32],[w56,w2,w1,w5],[w85,w4,w5,w32],[w85,w6,w5,w32],[w1,w83,w6,w5],[w1,w4,w83,w5],[w1,w4,w79,w5],[w86,w4,w6,w5],[w2,w19,w5,w57],[w4,w84,w19,w5],[w84,w6,w19,w5],[w6,w19,w80,w5],[w4,w6,w87,w5],[w2,w15,w5,w35],[w2,w15,w5,w57],[w2,w15,w88,w5],[w2,w15,w58,w5],[w56,w2,w15,w5],[w2,w85,w5,w32],[w15,w85,w5,w32],[w2,w15,w52,w5],[w2,w89,w5,w32],[w2,w12,w5,w32],[w2,w90,w15,w5],[w91,w2,w15,w5],[w2,w15,w74,w5],[w92,w2,w15,w5],[w2,w93,w5,w32],[w56,w2,w3,w5],[w56,w2,w20,w5],[w2,w6,w94,w5],[w2,w21,w5,w57],[w2,w14,w5,w57],[w2,w84,w6,w5],[w2,w6,w80,w5],[w2,w72,w5,w32],[w2,w95,w4,w5],[w2,w4,w83,w5],[w2,w4,w79,w5],[w96,w4,w6,w5],[w4,w12,w6,w74],[w15,w83,w6,w5],[w15,w4,w84,w5],[w15,w4,w6,w77],[w97,w4,w6,w5],[w98,w4,w6,w5],[w3,w83,w6,w5],[w3,w4,w6,w79],[w56,w4,w99,w5],[w56,w27,w4,w5],[w20,w4,w6,w80],[w100,w4,w6,w5],[w20,w83,w6,w5],[w6,w23,w5,w57],[w25,w6,w5,w57],[w4,w101,w6,w5],[w4,w21,w84,w5],[w4,w6,w102,w5],[w14,w4,w84,w5],[w14,w4,w6,w80],[w103,w4,w6,w5],[w81,w4,w6,w5],[w4,w21,w6,w79],[w104,w4,w6,w5],[w4,w6,w5,w82],[w105,w4,w106,w5],[w105,w4,w6,w5],[w105,w4,w5],[w107,w4,w106,w5],[w4,w6,w108,w5],[w109,w6,w108,w5],[w6,w108,w5],[w110,w109,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 11) (nx := s27_x_2) (decHints s27_P 58 [0x3b2766e250e241e2,0x1b1e20b0e260c9b,0x45160b820221bab2,0x5b4b04b00b1459b,0x252418ab11b15b0]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 73 = s27_d_3.length := by decide +kernel
def s27_d_4 : List (List Nat) := [[w2,w1,w6,w5,w32],[w15,w1,w4,w5,w32],[w111,w4,w6,w5,w32],[w24,w4,w6,w5,w32],[w1,w4,w6,w5,w112],[w1,w4,w19,w5,w32],[w1,w6,w19,w5,w32],[w1,w4,w6,w5,w57],[w1,w4,w21,w5,w32],[w14,w1,w4,w5,w32],[w56,w1,w4,w6,w5],[w56,w1,w4,w5],[w92,w1,w4,w6,w5],[w2,w4,w19,w5,w32],[w15,w6,w19,w5,w32],[w3,w6,w19,w5,w32],[w20,w6,w19,w5,w32],[w4,w6,w19,w5,w57],[w6,w19,w5,w57],[w56,w4,w6,w19,w5],[w4,w6,w71,w5,w32],[w113,w4,w6,w5,w32],[w114,w4,w6,w19,w5],[w92,w4,w6,w19,w5],[w115,w4,w6,w5,w32],[w4,w6,w116,w5,w32],[w2,w4,w6,w5,w35],[w2,w15,w4,w5,w32],[w2,w15,w6,w5,w32],[w2,w15,w5,w32],[w2,w3,w6,w5,w32],[w2,w20,w6,w5,w32],[w2,w4,w6,w5,w57],[w2,w6,w5,w57],[w2,w4,w21,w5,w32],[w2,w14,w4,w5,w32],[w56,w2,w4,w6,w5],[w56,w2,w4,w5],[w92,w2,w4,w6,w5],[w89,w4,w6,w5,w32],[w4,w12,w6,w5,w32],[w91,w15,w4,w6,w5],[w15,w4,w6,w5,w57],[w56,w15,w4,w6,w5],[w92,w15,w4,w6,w5],[w4,w6,w117,w5,w32],[w93,w4,w6,w5,w32],[w20,w3,w4,w6,w32],[w3,w4,w6,w5,w118],[w3,w4,w6,w5,w57],[w56,w3,w4,w6,w5],[w4,w6,w99,w5,w32],[w27,w4,w6,w5,w32],[w119,w20,w4,w6,w5],[w20,w4,w6,w5,w57],[w56,w20,w4,w6,w5],[w4,w21,w6,w5,w57],[w14,w4,w6,w5,w57],[w4,w84,w6,w5],[w4,w6,w80,w5],[w4,w6,w23,w5,w32],[w25,w4,w6,w5,w32],[w14,w4,w21,w6,w32],[w120,w4,w21,w6,w5],[w56,w4,w21,w6,w5],[w4,w72,w6,w5,w32],[w73,w4,w6,w5,w32],[w14,w4,w6,w5,w121],[w56,w14,w4,w6,w5],[w4,w83,w6,w5],[w4,w6,w79,w5],[w4,w106,w6,w5],[w4,w109,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 73) (nx := s27_x_3) (decHints s27_P 331 [0x3b40210016407260,0xc10443342b259b4,0x271b0e40b4040907,0x83535650286041ab,0x500a0e55b82104b,0x15205011022b55dc,0x6b23b22bb01001ad,0xfbbeddd1ccd29bbd,0x1f222c200ffd7b21,0x94c27b3c2fc33ec3,0x7c6c5c210f5826b8,0x21d3325c7b20d1e2,0xe28c220f21c72a6c,0xec2213d4c3c472d1,0x9c4d041f01fd7b10,0x19c6b1052c4530f,0xc10310ecac11c44d,0xccb40f151f02f00f,0xc60f05d0131050f3,0x5d50f70f6d1bc10b,0xf18d1cc5c7d80f4c,0x7c090b0fa0f6c90,0xd61fcc119c7c5b4b,0xccbcdb000ddca0f8,0x10380f11b0fdb71f,0x1d8b018b9d007d01,0x8c0c0b119d001013,0x1f08c00a70f40f4d,0xebcb6dc0f2d1b6d8,0xf60f60f1e1eb8b00,0xf00acd0fb1fa1f91,0x11acf1fe1fd1fc1,0x9d9d0]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 73 = s27_d_4.length := by decide +kernel
def s27_d_5 : List (List Nat) := [[w1,w4,w6,w5,w32],[w4,w6,w19,w5,w32],[w2,w4,w6,w5,w32],[w15,w4,w6,w5,w32],[w3,w4,w6,w5,w32],[w20,w4,w6,w5,w32],[w4,w6,w5,w57],[w4,w21,w6,w5,w32],[w14,w4,w6,w5,w32],[w56,w4,w6,w5],[w92,w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 73) (nx := s27_x_4) (decHints s27_P 289 [0x10c09b333bfb72b6,0xb89ab761b0b0090e,0xb1b0bad9dc45b494,0xdd51ccdbd6bfb6bb,0x7b3321fedabb2ba5,0xb9600fa011fd100a,0xb0e1ec031f332cab,0xc10f4c3cfcbb6002,0x22b1d0d2b27c26c5,0xd97a6b2d2b8c220f,0x114d100fb41f333,0xffbfb9c4c3cfc6b7,0xf2c51f3b33acfb30,0xe0f0e150f03cb40,0xe0f5dcb0e310fbd0,0xf7b6d3d1e3bce0f,0x1180f100f0f3cb7,0xff0f7d0e3cb5ccd,0xc7c6cdd1cab33ccf,0xdb8d0e07ddbdb5d9,0x1b0f2e1a0f190fdb,0xd0d83d71f61f3b1e,0xf10001f38b3301f8,0xc0f01f8b0e301181,0x8b33a1f7b91f2c33,0xd4b0011f0e1b1f03,0xf11f0e38b11f90f1,0x10e00e1c1f1133d0,0x8c20feddc5bd1f2e,0xebc0fccebebbc30f,0xf1f5e1e1f11d0feb,0x5e3ac2d00fad0e0]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 11 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 11) (nx := s27_x_5) (decHints s27_P 24 [0x1b000b330c9b3b76,0x2e04b1e0833ab0e0,0x5b]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 0xdc98dc98dc98dc98
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,7,10,11,12,14,15],[0,1,2,5,6,8,9,13])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x8,0x10,0x80,0x400,0x800,0x1000,0x4000,0x8000]
def s28_QM : List Nat := [0x1,0x2,0x4,0x20,0x40,0x100,0x200,0x2000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x5e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 0xf830f830f830f830
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,11,12,13,14,15],[0,1,2,3,6,7,8,9,10])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x10,0x20,0x800,0x1000,0x2000,0x4000,0x8000]
def s29_QM : List Nat := [0x1,0x2,0x4,0x8,0x40,0x80,0x100,0x200,0x400]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 0x3a003a003a003a00
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[9,11,12,13],[0,1,2,3,4,5,6,7,8,10,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x200,0x800,0x1000,0x2000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 4095 4 12 4096 68736258049 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 0x3a103a103a103a10
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s31_B s12_B s12_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false),(0x3333333333333333,3,[0,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[4,9,11,12,13],[0,1,2,3,5,6,7,8,10,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x10,0x200,0x800,0x1000,0x2000]
def s31_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x40,0x80,0x100,0x400,0x4000,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[2,0,1,3]]
def s31_d_3 : List (List Nat) := [[w41,w4,w6,w5],[w14,w4,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 2 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 2) (nx := s31_x_3) (decHints s31_P 4 [0x3210]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 0xa5828200a58282
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) s32_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (0x3333333333333333,7,[0,2,3,4],false) := mkSlice (w := 0) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],true) := mkSlice (w := 1) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (0x33003300330033,5,[0,2,4],false) := mkSlice (w := 0) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (0xaa00aa00aa00aa00,4,[1,2,4],true) := mkSlice (w := 9) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (0x3333000033330000,4,[0,2,3],true) := mkSlice (w := 16) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (0x303030303030303,4,[0,3,4],false) := mkSlice (w := 0) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (0xcccc0000cccc0000,4,[0,2,3],true) := mkSlice (w := 18) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (0xf000f000f000f,4,[0,1,4],false) := mkSlice (w := 0) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_14 : SliceProp true s32_R s32_T (0x2222222222222222,4,[2,3,4],true) := mkSlice (w := 1) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_15 : SliceProp true s32_R s32_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_16 : SliceProp true s32_R s32_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_17 : SliceProp true s32_R s32_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false) := mkSlice (w := 5) s32_B s7_B s7_L (by decide +kernel)
def s32_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4],false),(0x3333333333333333,7,[0,2,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],true),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0x33003300330033,5,[0,2,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xff000000ff00,4,[0,1,2],false),(0xaa00aa00aa00aa00,4,[1,2,4],true),(0x3333000033330000,4,[0,2,3],true),(0x303030303030303,4,[0,3,4],false),(0xcccc0000cccc0000,4,[0,2,3],true),(0xf000f000f000f,4,[0,1,4],false),(0x2222222222222222,4,[2,3,4],true),(0xff000000ff,4,[0,1,2],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_17
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(8,[(2,0,1)]),(3,[(0,1,3)]),(0,[(2,0,1)]),(0,[(1,1,3),(2,0,2)]),(2,[(0,0,1)]),(3,[(1,0,3)]),(0,[(0,0,2),(1,1,3)]),(8,[(0,0,2)]),(0,[(0,0,2),(2,1,3)]),(1,[(3,2,3),(0,0,1)]),(1,[(2,0,1)]),(6,[(2,0,1)]),(8,[(2,0,2)]),(0,[(2,0,2)]),(2,[(2,0,1)]),(8,[(2,0,2),(0,0,1)]),(3,[(2,1,3)]),(1,[(3,2,3),(2,0,1)]),(8,[(0,0,1)]),(3,[(1,0,3),(0,2,3)]),(3,[(3,2,3),(1,0,3)]),(0,[(1,1,3)]),(1,[(3,1,3)]),(1,[(3,2,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,7,9,15,16,18,21,23],[0,2,3,4,5,6,8,10,11,12,13,14,17,19,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x2,0x80,0x200,0x8000,0x10000,0x40000,0x200000,0x800000]
def s32_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x20000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 42 42 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[8,10,4,9,3,5,7,2,0,6,1,11,12,13,14,17],[16,36,30,23,42,44,45,33,32,43,52,25,47,48,50,51],[53,22,21,46,49,54,56,15,55,57,19,28,38,18,58,59],[60,41,29,24,61,31,62,63,65,26,37,27,34,35,20,64],[39,66,67,68,69,70,71,40,72,73,74]]
def s32_d_3 : List (List Nat) := [[w122,w5,w123,w124],[w122,w5,w125,w126],[w127,w122,w5,w126],[w128,w4,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0xcb]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 4 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w4,w5,w29,w124,w129],[w4,w6,w5,w130,w124],[w0,w122,w5,w29,w126],[w4,w5,w123,w124,w129],[w131,w4,w6,w5,w124],[w0,w122,w5,w32,w124],[w0,w122,w5,w132,w32],[w0,w122,w5,w123,w126],[w0,w122,w133,w32,w126],[w0,w134,w122,w32,w126],[w0,w122,w5,w135,w126],[w136,w0,w122,w5,w126],[w127,w4,w5,w126,w129],[w137,w127,w4,w5,w126],[w138,w4,w133,w32,w126],[w139,w134,w4,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 4) (nx := s32_x_3) (decHints s32_P 15 [0xbabcb1eb3bcb0e9b,0xbbbb7b97babc]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 16 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w136,w3,w4,w5,w126,w129],[w4,w6,w66,w5,w29,w126],[w4,w6,w5,w29,w126,w124],[w0,w4,w5,w29,w126,w129],[w137,w0,w4,w5,w29,w126],[w0,w4,w6,w5,w130,w126],[w4,w6,w5,w123,w126,w124],[w0,w4,w5,w32,w124,w129],[w0,w4,w5,w132,w32,w129],[w0,w122,w5,w32,w126],[w136,w0,w4,w5,w126,w129],[w0,w127,w4,w6,w5,w126],[w127,w4,w6,w5,w126],[w138,w122,w4,w5,w32,w126],[w122,w4,w5,w133,w32,w126],[w139,w122,w4,w5,w32,w126],[w134,w122,w4,w5,w32,w126],[w122,w4,w5,w135,w126],[w136,w122,w4,w5,w126],[w140,w141,w4,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 16) (nx := s32_x_4) (decHints s32_P 128 [0xb952beb69b0c10ed,0x8c6bb0eb82b9ab09,0x72ccc011c0bb9b38,0xc2c111c9cab3b3b7,0x7d0ac5cfb1ecb4c3,0xac1e3883357b5c01,0x3b3cbcbcdb7b7bdc,0xb73bec6b15b6b6c7,0x5b5b114cec3b15b6,0xe15b5bfbfd6b0e91,0xb9915b6b15b5b6b1,0xc1d9196b0e15b6b6,0x5b2d0ba16b1e16b5]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 20 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w4,w5,w32,w126,w142],[w2,w4,w143,w5,w32,w126],[w144,w2,w4,w5,w32,w126],[w136,w2,w4,w5,w126],[w3,w4,w5,w32,w126,w129],[w144,w3,w4,w6,w32,w126],[w136,w3,w4,w6,w5,w126],[w0,w4,w6,w5,w29,w126],[w4,w6,w5,w29,w126],[w0,w4,w6,w5,w32,w126,w124],[w0,w4,w6,w5,w132,w32,w126],[w0,w4,w5,w32,w126,w129],[w0,w4,w6,w143,w32,w126],[w0,w144,w4,w6,w32,w126],[w136,w0,w4,w6,w5,w126],[w4,w6,w5,w145,w32,w126],[w146,w4,w6,w5,w32,w147],[w136,w146,w4,w6,w5],[w4,w6,w5,w148,w32,w126],[w4,w6,w5,w149,w126],[w150,w144,w4,w6,w5,w32],[w150,w136,w4,w6,w5],[w122,w4,w5,w32,w126],[w136,w4,w5,w126,w129],[w141,w4,w6,w5,w32,w126],[w151,w4,w6,w5,w32,w126],[w152,w4,w6,w5,w126],[w153,w4,w6,w5,w32,w126],[w4,w6,w5,w154,w126],[w155,w4,w6,w5,w32,w126],[w136,w4,w156,w5,w126],[w136,w4,w6,w5,w157,w126],[w136,w4,w6,w158,w5,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 20) (nx := s32_x_5) (decHints s32_P 849 [0xb1a11a2e13b15e3b,0x10e702fe15b2d2d5,0x110b70b73b0b1b71,0x933911fc0b4fc40b,0xb71b1b0b110b1b0b,0xb444b771b1b3b1b4,0x4b1e10b0b9339114,0xe31b1b10b10b1b0e,0x7e31b1e12e1b3e9b,0x90b0b7c0b1b111b,0xb3b6c770b011090,0xb0c0b0b8d6c8b0e,0x4b0b0b6c6c9b8d6c,0x21260e2330b4b442,0x50c2b0b0c0e4b0b2,0x91b1b932b2b3e353,0x9b0e32b1e3011033,0x67d6eb6360c2b00f,0xb63663306ab6830e,0x3665e31c67b368cb,0x1e52b662b1e01e5,0xab1e50560601e53e,0xc0132b4269c0662c,0xb32b6423c0bdb66c,0x97c0e0bb93b3b0b0,0xb77db003c0e19c09,0xb4cdb8b0b3b3b0bd,0xcdbdb7b7b7c7c8b8,0x10f220b0bdb7cfb7,0xb2244fc0b112b7b2,0x464647b2b62230b7,0x30e60e40e610e622,0xc5c351e7b1e4b226,0xb1b932b2b3e3535a,0xb2e32b3301103391,0x64160e4b7b7b20ff,0x5586000e6007a7a4,0x110220010e042248,0x80083e011e0441b,0xb11b17e37e0300fe,0xa7a6a464064b1b11,0x442855810e611767,0x51e11e01e57e3112,0xe5851e01e53e03e,0x44102120e10e018,0x13004b4b1b10010e,0x3303003007e10e03,0xc0e71e18e3030330,0xb5b6b6b5b3decbcd,0xc8b8b3b8b3ba1a18,0x1e18b3b8b3b5b3b4,0x6b116b5b6b6b5b3b,0x4e95e05d6b114d5b,0x5d1011e01dfb1d9b,0x220e91e1011e01e1,0x82442a779d7aa0b,0x2fc0b0446882b0e5,0x64a77a6600223e02,0xb11b114224855846,0xae51e10c4b1e1661,0x31e03664e380e58,0xa77a226064e01661,0xb0e1461485582442,0x30e11e22b1e12211,0xe51e21e01e51e23e,0xb6680e5855e23e01,0x5584664a774b7aa4,0xe55e0664b4b24428,0x1b031e07e393e593,0x2e5351e00e90e01e,0x91b9303e3052b52b,0x1e5380080055001b,0xb9303e300e52b52b,0x800855001b91]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 33 = s32_d_6.length := by decide +kernel
def s32_d_7 : List (List Nat) := [[w2,w4,w5,w32,w126],[w3,w4,w6,w5,w32,w126],[w0,w4,w6,w5,w32,w126],[w146,w4,w6,w5,w32,w126],[w150,w4,w6,w5,w32,w126],[w4,w5,w32,w126,w129],[w4,w6,w143,w5,w32,w126],[w4,w6,w5,w32,w126,w147],[w159,w4,w6,w5,w32,w126],[w144,w4,w6,w5,w32,w126],[w136,w4,w6,w5,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 33) (nx := s32_x_6) (decHints s32_P 601 [0x399e40e79b7e70ea,0x9330f9ab1b1beb93,0xe4a27272a2424bb3,0xe210e280e252820,0xb330b1e27e427e40,0xc5e23220e0b8c0e0,0xa64242c32b32b2b1,0x9c3860e4a0b7670d,0x14c0688ad2b563c5,0x2662ae424e40fb16,0xd0b5c0d0b2b330b,0xdc626ac26323620d,0xa0404bc32b3ad2b,0xe0ec020aa0070770,0x3fe48050508020,0x8e03dde01b11b144,0x1771171aa114044d,0xd5108120e15d121a,0xe40440ee48811509,0xcc01e101002e12,0x3003010bd00e10cc,0x90098b5c8b8ccd1,0x1090091e740f7011,0xe7dd09050f91e701,0x40e21eb0e0b10ea3,0x25e02ac1e24260f2,0xe01e272a2a27272a,0xe202280e25281e27,0x6211b1e13e01e203,0x100e13d02b002b26,0x1266241164670f,0x6271a676a101e101,0x10e0606220226020,0xf1508656818110e0,0x72a290f24243e280,0xe2a0f52281e2a272,0x2b1e211b2e122881,0x10011e201102b00,0xe01006e202201e1,0x700a6b0f04640061,0x565086106aa00767,0x1ab1b1bc0f10e280,0x620bd5e02dc661c2,0x22062262627e026,0x6d95d0f1b535354e,0xb36d90e8f0f5e0f5,0xd134d03bc32c9bb1,0x6d9dd191b91b90c,0x110]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 11 = s32_d_7.length := rfl
def s32_d_8 : List (List Nat) := [[w4,w6,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 11) (nx := s32_x_7) (decHints s32_P 32 [0xb1e84ab4eba9b1ea,0xa1caa1e81ea48c4b,0x2e84c3c9c2c1e80e,0xfb]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 0xf5c2c200f5c2c2
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) s33_B s20_B s20_L (by decide +kernel)
def s33_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,6,7,9,14,15,16,18,20,21,22,23],[0,2,3,4,5,8,10,11,12,13,17,19,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x2,0x40,0x80,0x200,0x4000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000]
def s33_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x20000,0x80000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7 : List (List Nat) := [[w4,w6,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x1cfe0]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 0xf5c2a582f5c2a582
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xffff0000ffff,7,[0,1,2,3],false) := mkSlice (w := 0) s34_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (0xffff0000ffff0000,7,[0,1,2,3],false) := mkSlice (w := 16) s34_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (0x3333333333333333,7,[0,2,3,4],false) := mkSlice (w := 0) s34_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s34_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (0x333300003333,5,[0,2,3],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s34_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (0x3333000033330000,4,[0,2,3],false) := mkSlice (w := 16) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (0xaaaa0000aaaa0000,4,[1,2,3],true) := mkSlice (w := 17) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (0xcccc0000cccc,4,[0,2,3],false) := mkSlice (w := 2) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (0x3300330033003300,4,[0,2,4],true) := mkSlice (w := 8) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_13 : SliceProp true s34_R s34_T (0xcc00cc00cc00cc00,4,[0,2,4],true) := mkSlice (w := 10) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_14 : SliceProp true s34_R s34_T (0xaaaa0000aaaa,4,[1,2,3],true) := mkSlice (w := 1) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_15 : SliceProp true s34_R s34_T (0xf0f00000f0f,4,[0,1,3],false) := mkSlice (w := 0) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_16 : SliceProp true s34_R s34_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_17 : SliceProp true s34_R s34_T (0x4444444444444444,3,[2,3,4],false) := mkSlice (w := 2) s34_B s12_B s12_L (by decide +kernel)
def s34_Z : List SliceD := [(0xffff0000ffff,7,[0,1,2,3],false),(0xffff0000ffff0000,7,[0,1,2,3],false),(0x3333333333333333,7,[0,2,3,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x333300003333,5,[0,2,3],false),(0x5555555555555555,4,[1,2,3,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x3333000033330000,4,[0,2,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],true),(0xff000000ff,4,[0,1,2],false),(0xcccc0000cccc,4,[0,2,3],false),(0x3300330033003300,4,[0,2,4],true),(0xcc00cc00cc00cc00,4,[0,2,4],true),(0xaaaa0000aaaa,4,[1,2,3],true),(0xf0f00000f0f,4,[0,1,3],false),(0xff000000ff0000,4,[0,1,2],false),(0x4444444444444444,3,[2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_17
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(2,0,2)]),(2,[(0,0,1)]),(0,[(1,1,3),(3,0,2)]),(7,[(1,1,2)]),(1,[(1,0,2)]),(2,[(1,0,1)]),(9,[(1,0,2)]),(14,[(1,0,2)]),(1,[(1,0,2),(1,1,3)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(1,[(2,0,2)]),(2,[(2,0,1)]),(1,[(2,0,2),(1,1,3)]),(3,[(2,0,2),(0,2,3)]),(0,[(2,0,2),(1,1,3)]),(1,[(2,0,2),(1,2,3)]),(2,[(3,0,1)]),(12,[(2,1,2)]),(12,[(0,1,2)]),(13,[(2,1,2)]),(1,[(2,0,3)]),(0,[(2,0,3)]),(3,[(0,0,1)]),(3,[(0,0,1),(0,1,3)]),(3,[(3,0,1)]),(1,[(1,1,3)]),(0,[(1,1,3)]),(1,[(1,1,3),(1,2,3)]),(0,[(1,1,3),(1,2,3)]),(3,[(0,1,2)]),(2,[(3,1,2)]),(3,[(2,1,2)]),(12,[(1,0,2)]),(1,[(1,2,3)]),(0,[(1,2,3)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,7,8,10,13,15,17,22,23,24,26,28,29,30,31],[0,2,3,4,5,6,9,11,12,14,16,18,19,20,21,25,27])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x2,0x80,0x100,0x400,0x2000,0x8000,0x20000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s34_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x200,0x800,0x1000,0x4000,0x10000,0x40000,0x80000,0x100000,0x200000,0x2000000,0x8000000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 54 54 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[7,3,12,9,17,4,6,2,0,24,5,21,1,10,11,16],[8,25,14,23,54,13,62,35,55,59,60,20,56,57,58,61],[28,18,64,67,19,29,36,63,65,66,68,69,30,44,45,51],[27,31,70,71,72,46,47,49,15,39,40,52,53,32,37,38],[42,26,33,34,41,73,74,43,48,75,50,76,77,78,79,22]]
def s34_d_4 : List (List Nat) := [[w4,w5,w160,w34,w126],[w30,w4,w5,w160,w126],[w159,w0,w4,w33,w34],[w4,w6,w161,w39,w32],[w162,w4,w6,w39,w32],[w6,w5,w39,w163,w32],[w4,w164,w165,w32,w126],[w166,w4,w5,w32,w33],[w28,w167,w5,w32,w33],[w28,w4,w5,w32,w168],[w169,w28,w4,w5,w32],[w4,w5,w170,w32,w33],[w61,w4,w161,w32,w33],[w61,w4,w5,w32,w171],[w31,w6,w5,w163,w32],[w31,w167,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 19 [0xb5b3baa2b20f0b79,0x4d45b4b4b6ba995]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 16 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w28,w5,w8,w32,w33,w126],[w4,w5,w8,w33,w34,w126],[w4,w5,w160,w32,w33,w126],[w4,w5,w160,w32,w126],[w31,w6,w5,w8,w32,w126],[w4,w6,w5,w32,w29,w124],[w4,w6,w5,w132,w32,w29],[w0,w6,w5,w32,w29,w172],[w0,w4,w5,w33,w34,w126],[w4,w173,w5,w32,w33,w126],[w174,w4,w5,w33,w126],[w4,w6,w5,w39,w32,w172],[w175,w4,w6,w5,w39,w32],[w4,w6,w143,w5,w39,w32],[w159,w4,w6,w5,w39,w32],[w4,w6,w5,w176,w39,w32],[w177,w4,w6,w5,w39,w32],[w4,w5,w165,w32,w33,w126],[w28,w4,w164,w5,w32,w126],[w159,w28,w4,w5,w32,w33],[w28,w4,w5,w32,w178],[w61,w4,w5,w32,w33,w179],[w61,w4,w5,w32,w33,w172],[w159,w61,w4,w5,w32,w33],[w31,w4,w6,w143,w5,w32],[w159,w31,w4,w6,w5,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 16) (nx := s34_x_4) (decHints s34_P 161 [0x2b1229b0b96b520b,0xb1e94496b5ba174b,0xb096b90e7996bdb9,0xc0b90b2b4b120e4a,0x6b91e2116ba5b711,0x2996b96b22992299,0xb83c1b2b2c3ba062,0xba30fbc3baeb3ba4,0xfb40f5b81b3baeb3,0xc3b2242fb95ba912,0xea25592baccbb5b4,0xe246b3b5b4b3b440,0xb7c3b50f20e3b441,0x4d4dc5ba2bbca5b4,0xfc84bbca2b3b8cec,0xd1b2b]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 26 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w3,w4,w5,w32,w33,w126],[w13,w4,w5,w32,w126],[w4,w5,w8,w32,w33,w126],[w4,w6,w5,w8,w32,w34,w126],[w0,w4,w6,w5,w32,w29,w126],[w0,w4,w5,w32,w33,w126],[w0,w4,w6,w5,w32,w34,w126],[w20,w4,w5,w32,w33,w126],[w4,w5,w57,w33,w126],[w174,w4,w6,w5,w32,w126],[w4,w6,w5,w39,w32,w126],[w28,w4,w5,w32,w33,w126],[w180,w4,w5,w32,w33,w126],[w4,w5,w33,w34,w126],[w4,w164,w5,w32,w33,w126],[w61,w4,w5,w32,w33,w126],[w31,w4,w6,w5,w32,w126],[w181,w4,w6,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 26) (nx := s34_x_5) (decHints s34_P 593 [0x5541140e2410c0e4,0x40b4aa45b4b5b4a4,0xe49c0b0b440b0b3e,0x31eabbe34e527e50,0x90b0c0b40b45e33b,0xb4490b60f0b999b9,0xc91190e29196b5dd,0x5b95baa9955952c1,0xb2033c96b8b8ba4b,0x607b02b163121dba,0x2418b1e44cfbeb16,0xb4b5b4a45541140e,0x6d0b2e40b0e4aa45,0x45c6d70f445cbb44,0xb03602b01631120e,0xb1448b0b07b80fb,0xa0ccc550b110b0e2,0xb40b4a4b5b0b5ba,0xcb0b0c0b0b0c0b99,0x3e20e194940b0ccb,0x27c2e292b4b94b2b,0x2722b94b4b6b2b1e,0x2b1e22b2b222b70e,0x3816213375576116,0x7c1e21e3887b0e1b,0x10166337b37b1e2,0x6225ab575727ecdc,0xb880d1331fc8c226,0xb48d45581b1b7d1,0x4b5b4a541140e721,0xe541e249baa3b5b,0xa0f3b59d90f23b44,0x4940b1e5b0f3b552,0x5baa3b5417727114,0xe5441e249a4b5b4,0xb0e5293bc0f23b4,0xad4b2b96e20bbbdb,0xbd2b0e13e2bd2b4b,0x2b2722722bad4b4b,0xb4942b1e22b2b1e2,0x553b0b59dd0f2440,0xaa3b50b110b0e721,0xe50b1e2a4b5b0b5b,0x549940e520b3b0b1,0xfa50b1772711cd5,0xf244aa3b5b4b5be,0xe50bcd1e23b01ff,0x67557660e5211f3b,0x8860e1b681601011,0x1f21f220e6263c62,0x8162116017557663,0x66206268860e1b6,0x22660]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 18 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w3,w4,w6,w5,w32,w126],[w4,w6,w5,w8,w32,w126],[w0,w4,w6,w5,w32,w126],[w20,w4,w6,w5,w32,w126],[w4,w6,w5,w32,w57,w126],[w38,w4,w6,w5,w32,w126],[w4,w5,w32,w33,w126],[w4,w6,w5,w32,w34,w126],[w92,w4,w6,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 18) (nx := s34_x_6) (decHints s34_P 569 [0x60e0705650766c06,0x61b1b00861006201,0xe06030363688001b,0xc1e0dd0600636360,0xe300fe049c9c9b49,0xf0302e32e0330301,0x737308b8b0330041,0xb1c8b8bdb3537353,0xd02c036c330030e8,0x1320e31303007b05,0x3831b1b301b08833,0xe374565476006300,0xac08615c2623c160,0x636886c7b1b61b1b,0xac06363603033063,0x45c01d406c306ac0,0xfb07b007b41d1deb,0xb007b0ac006c05c0,0x11e0705050703007,0xb001b0880010e020,0x1e3032e01e3801b1,0xecb4ccbcb1e032e0,0x2e131e15e300fe00,0x31e1bb12111e23e3,0x3031e11e35373537,0x13111e37b3cc300e,0x60e1831b31b3831e,0x2267c2067256527,0x2b1b61b1b2386131,0x130e136363636882,0x3e11e2fd36ed360e,0xd33fd2b1e12b332b,0x114ceb1c9b1e12be,0x2d4baec55dc0e1bb,0x55fc0e18c113da4b,0x10e7a2d4b4b3da0d,0xc01e252d3b53da1e,0x30e2327d21e10fb2,0x22010f2b000f02b,0x27252721e18c1211,0xf02e101e12b002b5,0x2b1e1011000f0010,0x82b1b1b201b0882,0x705050708d0e030e,0x2801b01b080101e1,0x1e0dd2e01e11e01e,0x3e00e100e11e03e1,0x1e1]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 9 = s34_d_7.length := rfl
def s34_d_8 : List (List Nat) := [[w4,w6,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 9) (nx := s34_x_7) (decHints s34_P 31 [0xeb3c12c1cdb9b1e7,0xe7fb3e70e81b881,0xe81b1e81bb4c11e8,0x2]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 9 := lowSearch s34_B s34_l_8 (by decide +kernel)

def s35_T : Nat := 0xc2008200c20082
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s35_B s25_B s25_L (by decide +kernel)
def s35_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,7,17,22,23],[0,2,3,4,5,6,8,9,10,11,12,13,14,15,16,18,19,20,21,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x2,0x80,0x20000,0x400000,0x800000]
def s35_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_6 : List (List Nat) := [[w4,w6,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x24fe0]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 0xfcc0a880fcc0a88
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s36_B s16_B s16_L (by decide +kernel)
def s36_Z : List SliceD := [(0xffff0000ffff,4,[0,1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,7,9,11,18,19,22,23,24,25,26,27],[0,1,2,4,5,6,8,10,12,13,14,15,16,17,20,21,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x8,0x80,0x200,0x800,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def s36_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x10000000,0x20000000,0x40000000,0x80000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w4,w6,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [0x0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 0xd2209220d220922
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xffff0000ffff,7,[0,1,2,3],false) := mkSlice (w := 0) s37_B s17_B s17_L (by decide +kernel)
def s37_Z : List SliceD := [(0xffff0000ffff,7,[0,1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,5,8,11,17,21,24,26,27],[0,2,3,4,6,7,9,10,12,13,14,15,16,18,19,20,22,23,25,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x2,0x20,0x100,0x800,0x20000,0x200000,0x1000000,0x4000000,0x8000000]
def s37_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x400000,0x800000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_7 : List (List Nat) := [[w4,w6,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0x20fe0]) s37_cfg (LevelN_nil true s37_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 8 := lowSearch s37_B s37_l_7 (by decide +kernel)

def s38_T : Nat := 0xdcc09880dcc0988
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s38_B s18_B s18_L (by decide +kernel)
def s38_Z : List SliceD := [(0xffff0000ffff,6,[0,1,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[3,7,8,11,18,19,22,23,24,26,27],[0,1,2,4,5,6,9,10,12,13,14,15,16,17,20,21,25,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x8,0x80,0x100,0x800,0x40000,0x80000,0x400000,0x800000,0x1000000,0x4000000,0x8000000]
def s38_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_6 : List (List Nat) := [[w4,w6,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x1cfe0]) s38_cfg (LevelN_nil true s38_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 7 := lowSearch s38_B s38_l_6 (by decide +kernel)

def s39_T : Nat := 0xf8803000f880300
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s39_B s31_B s31_L (by decide +kernel)
def s39_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[8,9,19,23,24,25,26,27],[0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,20,21,22,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x100,0x200,0x80000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def s39_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x10000000,0x20000000,0x40000000,0x80000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_5 : List (List Nat) := [[w4,w6,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [0x7e0]) s39_cfg (LevelN_nil true s39_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def stop_T : Nat := 0xf5c2c200a58282
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,16,24),(4,0,16),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xffffffff,9,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,9,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xffffffff00000000,8,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0x3333333333333333,8,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xff00ff00000000,7,[0,1,2,4],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0x33333333,7,[0,2,3,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0x33003300330033,7,[0,2,4,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0x5555555555555555,6,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[1,2,3,4],true) := mkSlice (w := 33) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xcccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xff000000ff,6,[0,1,2,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xff000000ff00,6,[0,1,2,5],false) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xaaaaaaaa,6,[1,2,3,4],true) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0x3333333300000000,5,[0,2,3,4],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[0,2,4,5],false) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xf0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xff00ff0000000000,5,[0,1,2,4],false) := mkSlice (w := 40) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x4444444444444444,5,[2,3,4,5],false) := mkSlice (w := 2) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0x3333000033330000,5,[0,2,3,5],true) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,5,[0,2,3,5],true) := mkSlice (w := 18) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0x330033,5,[0,2,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xcccccccc00000000,4,[0,2,3,4],false) := mkSlice (w := 34) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0x55005500550055,4,[1,2,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x5555555500000000,4,[1,2,3,4],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xf0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0x5050505050505050,4,[1,3,4,5],false) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0x22222222,4,[2,3,4],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xff,4,[0,1,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xcc00cc,4,[0,2,4],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xaa00aa,4,[1,2,4],true) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xff00,4,[0,1,2],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x33000000330000,4,[0,2,5],true) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0xcc000000cc0000,4,[0,2,5],true) := mkSlice (w := 18) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xff00000000,4,[0,1,2],false) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xff0000000000,4,[0,1,2],false) := mkSlice (w := 40) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0xf000f00000000,4,[0,1,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0x33003300000000,4,[0,2,4],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0xaa00aa00000000,4,[1,2,4],true) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0xaa00aa00,4,[1,2,4],true) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0xaa00aa0000000000,4,[1,2,4],true) := mkSlice (w := 41) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0x33330000,4,[0,2,3],true) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0x303030300000000,4,[0,3,4],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0x3030303,4,[0,3,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0x2222222200000000,4,[2,3,4],true) := mkSlice (w := 33) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0xcccc0000,4,[0,2,3],true) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0xf000f,4,[0,1,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0x4444444400000000,3,[2,3,4],false) := mkSlice (w := 34) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[1,3,4],false) := mkSlice (w := 37) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (0x5050505000000000,3,[1,3,4],false) := mkSlice (w := 36) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffffffff,9,[0,1,2,3,4],false),(0xff00ff00ff00ff,9,[0,1,2,4,5],false),(0xffffffff00000000,8,[0,1,2,3,4],false),(0x3333333333333333,8,[0,2,3,4,5],false),(0xff00ff00ff00ff00,7,[0,1,2,4,5],false),(0xcccccccccccccccc,7,[0,2,3,4,5],false),(0xff00ff,7,[0,1,2,4],false),(0xff00ff00000000,7,[0,1,2,4],false),(0x33333333,7,[0,2,3,4],false),(0x33003300330033,7,[0,2,4,5],false),(0x5555555555555555,6,[1,2,3,4,5],false),(0xaaaaaaaa00000000,6,[1,2,3,4],true),(0xcccccccc,6,[0,2,3,4],false),(0xff000000ff,6,[0,1,2,5],false),(0xff000000ff00,6,[0,1,2,5],false),(0xaaaaaaaa,6,[1,2,3,4],true),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5],false),(0x3333333300000000,5,[0,2,3,4],false),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xff00ff0000000000,5,[0,1,2,4],false),(0xf0f0f0f00000000,5,[0,1,3,4],false),(0x4444444444444444,5,[2,3,4,5],false),(0x3333000033330000,5,[0,2,3,5],true),(0xcccc0000cccc0000,5,[0,2,3,5],true),(0x330033,5,[0,2,4],false),(0xcccccccc00000000,4,[0,2,3,4],false),(0x55005500550055,4,[1,2,4,5],false),(0x5555555500000000,4,[1,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0x5050505050505050,4,[1,3,4,5],false),(0x22222222,4,[2,3,4],true),(0xff,4,[0,1,2],false),(0xcc00cc,4,[0,2,4],false),(0xaa00aa,4,[1,2,4],true),(0xff00,4,[0,1,2],false),(0x33000000330000,4,[0,2,5],true),(0xcc000000cc0000,4,[0,2,5],true),(0xff00000000,4,[0,1,2],false),(0xff0000000000,4,[0,1,2],false),(0xf000f00000000,4,[0,1,4],false),(0x33003300000000,4,[0,2,4],false),(0xaa00aa00000000,4,[1,2,4],true),(0xaa00aa00,4,[1,2,4],true),(0xaa00aa0000000000,4,[1,2,4],true),(0x33330000,4,[0,2,3],true),(0x303030300000000,4,[0,3,4],false),(0x3030303,4,[0,3,4],false),(0x2222222200000000,4,[2,3,4],true),(0xcccc0000,4,[0,2,3],true),(0xf000f,4,[0,1,4],false),(0x4444444400000000,3,[2,3,4],false),(0xa0a0a0a000000000,3,[1,3,4],false),(0x5050505000000000,3,[1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(11,[(0,1,3)]),(3,[(2,0,1)]),(1,[(1,0,1),(2,5,2)]),(1,[(2,0,1),(1,5,2)]),(10,[(3,2,3)]),(32,[(3,1,2)]),(49,[(3,1,2)]),(5,[(1,0,4),(0,5,1)]),(1,[(1,0,4),(0,5,2),(2,0,1)]),(1,[(2,0,1),(1,0,4)]),(7,[(2,0,1)]),(2,[(2,0,2)]),(23,[(3,1,2)]),(47,[(3,1,2)]),(2,[(3,3,4),(2,0,2)]),(0,[(2,0,2)]),(13,[(0,0,2)]),(0,[(0,0,2)]),(41,[(1,1,2)]),(41,[(2,1,2)]),(11,[(1,0,3)]),(2,[(3,3,4),(1,0,2),(1,1,4)]),(0,[(3,3,4),(2,0,2)]),(2,[(1,1,4)]),(13,[(3,0,2)]),(2,[(1,1,4),(1,2,4),(2,0,2)]),(0,[(0,0,2),(1,1,4),(3,2,4)]),(14,[(0,0,2)]),(0,[(0,0,2),(1,1,4)]),(2,[(1,1,4),(2,0,2)]),(2,[(3,3,4),(1,1,4),(2,0,2)]),(1,[(0,0,2),(1,1,3)]),(1,[(0,0,2),(2,1,3)]),(0,[(3,3,4),(0,0,2),(1,1,4)]),(2,[(2,1,4)]),(0,[(2,1,4),(3,3,4),(2,0,2)]),(0,[(2,1,4),(3,3,4),(0,0,2)]),(2,[(1,2,4)]),(2,[(1,2,4),(2,0,2)]),(2,[(3,3,4),(1,2,4),(2,0,2)]),(0,[(0,0,2),(3,2,4)]),(0,[(3,3,4),(0,0,2),(3,2,4)]),(1,[(0,0,2)]),(0,[(3,3,4),(0,0,2)]),(1,[(1,0,2),(1,1,3),(1,0,4)]),(1,[(1,0,2),(1,0,4),(2,1,3)]),(7,[(1,0,2),(1,1,3)]),(14,[(1,0,2),(1,0,3)]),(40,[(1,0,2)]),(5,[(1,0,4),(0,5,1),(1,0,1)]),(9,[(1,0,1),(1,0,3)]),(11,[(3,2,3),(1,0,3)]),(44,[(1,0,2)]),(1,[(1,0,2),(1,0,4)]),(1,[(1,1,2),(1,0,2)]),(13,[(1,1,2)]),(13,[(3,1,2)]),(13,[(1,0,2)]),(3,[(3,2,3),(2,0,1)]),(1,[(1,0,2),(2,5,1)]),(9,[(0,0,2),(1,0,1)]),(1,[(1,0,2),(1,1,3)]),(12,[(1,0,1)]),(15,[(1,0,3),(0,2,3)]),(15,[(1,0,3)]),(35,[(1,0,2)]),(1,[(1,0,2),(1,1,3),(1,2,3)]),(13,[(2,0,2)]),(11,[(1,0,3),(0,2,3)]),(43,[(1,0,2)]),(45,[(1,0,2)]),(3,[(2,0,1),(0,5,3)]),(3,[(2,0,1),(0,5,3),(3,2,3)]),(9,[(1,0,1)]),(44,[(2,0,2)]),(22,[(2,0,1),(1,0,2)]),(14,[(1,0,2)]),(1,[(1,0,2),(1,2,3)]),(11,[(2,1,3)]),(0,[(2,0,4),(1,5,2)]),(3,[(3,1,3)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(40,[(2,0,2)]),(23,[(0,0,3)]),(23,[(0,1,2)]),(14,[(2,0,2)]),(0,[(2,0,2),(1,5,3)]),(47,[(1,0,1)]),(7,[(2,0,2)]),(9,[(2,0,1)]),(11,[(2,0,3),(2,1,2)]),(15,[(2,1,3),(2,1,2)]),(1,[(2,0,2),(1,5,3),(0,2,4)]),(15,[(2,1,3)]),(1,[(2,0,2),(1,5,3),(2,2,4)]),(15,[(0,1,3)]),(7,[(2,1,3),(2,0,2)]),(37,[(1,0,2)]),(48,[(3,1,2)]),(1,[(2,0,2),(1,1,3),(1,0,4)]),(7,[(2,0,2),(1,1,3)]),(0,[(2,0,2),(1,1,4),(3,2,4)]),(7,[(2,0,2),(1,1,3),(1,2,3)]),(1,[(2,0,2),(1,1,3),(1,2,3)]),(0,[(2,0,2),(1,1,4)]),(37,[(2,1,2)]),(1,[(2,0,2),(1,1,3)]),(0,[(3,3,4),(2,0,2),(1,1,4)]),(0,[(2,1,4),(2,0,2)]),(0,[(2,1,4),(2,0,2),(3,2,4)]),(8,[(3,2,3),(2,0,1),(3,1,3)]),(0,[(2,0,2),(0,2,4)]),(0,[(2,0,2),(3,2,4)]),(1,[(2,2,4),(2,0,2),(1,2,3)]),(0,[(3,3,4),(2,0,2),(3,2,4)]),(1,[(2,0,2),(1,2,3)]),(3,[(2,0,1),(3,1,3)]),(37,[(3,0,2)]),(33,[(2,0,2)]),(33,[(2,0,2),(0,0,1)]),(37,[(0,1,2)]),(1,[(3,0,2),(1,1,3)]),(1,[(3,0,2),(2,1,3)]),(9,[(3,0,1)]),(1,[(3,0,2)]),(0,[(2,0,4)]),(0,[(1,2,4),(0,5,0)]),(0,[(0,0,4),(1,5,2)]),(3,[(0,0,3),(1,5,1)]),(0,[(0,0,4)]),(3,[(0,0,3)]),(1,[(1,0,3),(1,1,3)]),(1,[(1,0,3),(2,5,2)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(2,0,3),(1,5,2)]),(0,[(3,2,4),(3,5,0)]),(1,[(2,0,3),(1,5,2),(2,2,4)]),(0,[(2,0,4),(1,5,3)]),(1,[(1,0,4),(0,5,2),(2,0,3)]),(1,[(2,0,3),(1,0,4)]),(7,[(2,0,3)]),(4,[(3,1,2)]),(14,[(3,1,2)]),(7,[(1,1,2)]),(9,[(3,1,2),(1,0,3)]),(7,[(1,1,3)]),(3,[(3,2,3),(1,0,4)]),(3,[(1,0,4),(0,5,3),(3,2,3)]),(3,[(1,0,4),(0,5,3)]),(1,[(1,1,3),(1,2,3),(1,0,4)]),(7,[(1,1,3),(1,2,3)]),(12,[(0,0,1)]),(7,[(2,1,3)]),(9,[(1,0,3)]),(1,[(1,2,3),(1,0,4)]),(7,[(1,2,3)]),(1,[(1,1,2),(0,5,0)]),(3,[(0,0,3),(1,5,1),(3,2,3)]),(1,[(1,1,3),(0,5,0)]),(13,[(0,0,1)]),(1,[(1,1,3),(0,5,0),(2,2,4)]),(3,[(3,2,3),(0,0,3)]),(13,[(0,1,2)]),(1,[(1,1,3),(2,5,2)]),(1,[(1,1,3),(2,5,2),(2,2,4)]),(3,[(3,2,3),(3,1,3)]),(3,[(2,1,4),(3,5,3)]),(3,[(2,1,4),(3,5,3),(3,2,3)]),(3,[(2,1,4),(3,2,3)]),(9,[(2,1,3),(0,0,2)]),(9,[(0,0,2)]),(0,[(1,1,4),(0,5,0),(3,3,4)]),(0,[(1,1,4),(0,5,0)]),(13,[(3,0,1)]),(9,[(3,0,2)]),(0,[(1,1,4)]),(1,[(1,1,3),(1,2,3)]),(14,[(0,1,2)]),(9,[(0,1,2)]),(13,[(2,1,2)]),(9,[(2,1,3),(3,1,2)]),(9,[(3,1,2)]),(9,[(2,1,3)]),(1,[(1,1,3)]),(0,[(3,3,4),(1,1,4)]),(0,[(2,1,4),(3,3,4)]),(0,[(0,2,4),(3,5,0)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(1,[(1,2,3),(0,5,0)]),(1,[(1,2,3),(0,5,0),(2,2,4)]),(0,[(1,2,4)]),(0,[(3,2,4)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(0,[(1,2,4),(2,5,3)]),(1,[(2,2,3),(3,5,0)]),(0,[(2,2,4),(3,5,0)]),(0,[(2,2,4),(1,5,3)]),(8,[(3,2,3)]),(0,[(3,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,7,9,15,16,18,21,23,33,38,39,41,46,47,48,50,52,53,54,55],[0,2,3,4,5,6,8,10,11,12,13,14,17,19,20,22,24,25,26,27,28,29,30,31,32,34,35,36,37,40,42,43,44,45,49,51,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x2,0x80,0x200,0x8000,0x10000,0x40000,0x200000,0x800000,0x200000000,0x4000000000,0x8000000000,0x20000000000,0x400000000000,0x800000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000]
def stop_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x20000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x10000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x2000000000000,0x8000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 258 258 17592186044415 20 44 17592186044416 (ofL [17592186044417,268435456,72057594037932032,1099511627776,16777216,4503599627370752,68719476736,1048576,281474976710672,4294967296,65536,17592186044417,268435456,72057594037932032]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[13,11,23,19,10,24,39,12,5,32,16,44,8,21,47,41],[33,9,31,46,20,22,4,25,3,37,18,26,7,30,6,35],[14,2,40,17,67,0,68,29,28,1,27,36,50,34,60,15],[52,75,45,59,73,138,49,122,106,38,107,43,53,62,139,78],[112,74,71,133,92,118,140,202,42,79,56,141,137,69,119,76],[61,48,99,272,66,275,259,105,269,270,101,203,258,261,262,263],[120,329,144,260,268,271,285,102,55,265,276,280,284,100,134,225],[85,264,267,273,274,277,278,281,282,287,296,297,313,320,321,360],[368,389,390,392,393,417,113,266,153,84,117,286,290,295,51,301],[308,314,318,336,346,348,357,365,366,376,377,381,387,388,394,397],[407,419,427,135,279,283,288,291,294,298,304,309,311,312,316,319],[326,328,338,339,344,347,349,356,358,364,369,370,372,373,209,374],[378,379,380,385,391,395,403,410,420,424,437,145,236,89,207,293],[143,310,152,315,323,161,330,331,332,341,342,353,359,361,367,384],[386,409,413,414,418,426,432,436,440,90,128,220,289,292,299,303],[305,306,317,322,327,335,337,340,345,351,355,205,362,363,375,382],[383,396,398,399,402,411,415,425,428,433,435]]
def stop_d_3 : List (List Nat) := [[w127,w5,w182,w126],[w136,w4,w183,w184]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [0xfa0df]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w5,w8,w185,w126,w186],[w187,w4,w5,w188,w189],[w136,w151,w5,w190,w189],[w136,w155,w5,w190,w189],[w6,w5,w191,w130,w124],[w131,w6,w5,w191,w124],[w192,w127,w6,w5,w126],[w0,w127,w193,w5,w194],[w127,w5,w191,w126,w129],[w137,w127,w5,w191,w126],[w4,w183,w184,w32,w126],[w136,w4,w183,w5,w195],[w137,w136,w4,w184,w148],[w196,w136,w4,w183,w5],[w197,w136,w4,w183,w5],[w198,w4,w5,w199,w126],[w4,w5,w199,w185,w126],[w198,w200,w4,w184,w126],[w200,w4,w184,w185,w126],[w198,w201,w4,w5,w126],[w201,w4,w5,w185,w126],[w198,w202,w4,w5,w126],[w202,w4,w5,w185,w126],[w198,w122,w203,w5,w126],[w122,w203,w5,w185,w126],[w198,w204,w4,w5,w126],[w204,w4,w5,w185,w126],[w137,w136,w151,w203,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 7 [0xfea0df0c12fea0df,0x60eb1]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 28 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w136,w205,w5,w126,w129,w189],[w3,w203,w32,w126,w129,w147],[w136,w3,w203,w5,w126,w129],[w136,w3,w203,w6,w126,w147],[w136,w6,w5,w8,w126,w186],[w184,w8,w32,w126,w129,w147],[w5,w8,w32,w126,w186,w147],[w5,w8,w32,w126,w129,w206],[w5,w199,w8,w32,w126,w129],[w200,w5,w8,w32,w126,w186],[w201,w5,w8,w32,w126,w129],[w136,w184,w5,w8,w126,w129],[w207,w184,w5,w8,w126,w129],[w136,w5,w8,w126,w186,w129],[w136,w5,w8,w126,w186],[w207,w5,w8,w126,w186],[w5,w8,w32,w126,w186,w208],[w209,w5,w8,w32,w126,w186],[w136,w5,w190,w126,w195],[w136,w6,w184,w8,w126,w147],[w136,w6,w5,w8,w126,w206],[w198,w122,w5,w8,w126,w189],[w4,w5,w188,w135,w147,w189],[w159,w136,w4,w5,w188,w189],[w198,w4,w5,w188,w126,w189],[w4,w5,w188,w185,w126,w189],[w136,w4,w143,w5,w188,w189],[w144,w4,w5,w188,w135,w189],[w151,w5,w190,w32,w126,w189],[w136,w4,w5,w190,w147,w189],[w155,w5,w190,w32,w126,w189],[w136,w144,w4,w5,w190,w189],[w137,w136,w151,w5,w8,w189],[w210,w4,w5,w211,w126,w189],[w4,w212,w5,w135,w126,w189],[w136,w4,w212,w5,w126,w189],[w6,w184,w5,w29,w126,w124],[w6,w5,w125,w126,w124,w195],[w6,w5,w191,w29,w126,w124],[w4,w6,w213,w5,w130,w124],[w197,w4,w6,w5,w130,w124],[w205,w6,w5,w130,w126,w189],[w0,w6,w184,w5,w130,w126],[w214,w0,w6,w184,w5,w126],[w137,w0,w5,w191,w29,w126],[w0,w6,w5,w191,w130,w126],[w192,w6,w5,w32,w126,w124],[w0,w193,w5,w32,w194,w124],[w215,w0,w6,w184,w5,w126],[w6,w5,w123,w191,w126,w124],[w137,w127,w4,w5,w126,w216],[w127,w205,w6,w5,w126,w189],[w217,w0,w127,w6,w5,w126],[w127,w4,w6,w184,w5,w126],[w0,w5,w32,w126,w186,w147],[w0,w5,w32,w126,w129,w206],[w136,w0,w184,w5,w126,w129],[w136,w0,w5,w126,w186],[w0,w209,w5,w32,w126,w186],[w137,w0,w127,w5,w126,w195],[w136,w0,w6,w5,w126,w206],[w0,w127,w6,w184,w5,w126],[w136,w0,w156,w184,w5,w126],[w0,w127,w218,w5,w126,w195],[w127,w6,w5,w219,w126,w195],[w0,w127,w193,w5,w126,w195],[w0,w127,w6,w5,w194,w195],[w220,w0,w127,w6,w5,w195],[w136,w0,w221,w5,w126],[w136,w0,w6,w5,w222,w126],[w197,w159,w136,w0,w4,w129],[w197,w137,w136,w0,w4,w147],[w137,w127,w4,w5,w223,w126],[w0,w127,w6,w5,w191,w126],[w127,w224,w4,w6,w5,w126],[w127,w6,w5,w191,w126],[w198,w4,w225,w5,w126,w189],[w4,w225,w5,w185,w126,w189],[w200,w4,w5,w32,w126,w226],[w4,w183,w5,w32,w126,w195]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 28) (nx := stop_x_4) (decHints stop_P 179 [0x53f60f9d050df60f,0xdf3dbce50df4bbc,0xb293b760df0e9d05,0x2f5dbc53f60f3b93,0xfbcbc9c9c9d9d3d1,0x41f3d41f0edd760d,0xfc1f3b3bfdfd229d,0x3d0c0c2e3d0ebcc1,0x51fbce50dfbc4b3d,0xdf60c60c6bb1fb1f,0xc82f82f3b6bfdf70,0xb82fbc522f22f3bb,0xf4b2c30f6b280df6,0x2f9b4c32f2c30fb0,0x32f3c4c0c9b4b9b3,0x9b0b20b4c32c5d5b,0x63f60b3c42f2c30f,0xc0c60fad9d9d0b0b,0x9c41f9c9d9d9c9cb,0xc9c9cbc53fbcbc9c,0xb9ce2fe2f9b0b0bb,0xe90dfbc0b0b9d0b0,0x5be90df6a0dfbc5b,0xb0b3c3c0b0b9b0c,0xea0dfea0df73fc4f,0x92f5d0c60c600b0b,0xd1f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w137,w4,w184,w148,w32,w126],[w137,w136,w4,w5,w148,w195],[w4,w6,w184,w148,w135,w126],[w136,w4,w6,w184,w148,w126],[w196,w4,w183,w5,w32,w126],[w136,w4,w183,w5,w148,w189],[w197,w4,w183,w5,w32,w126],[w136,w4,w183,w5,w189],[w197,w137,w136,w4,w5,w148],[w196,w137,w136,w4,w5,w148],[w150,w137,w136,w4,w184,w5],[w227,w137,w136,w4,w5],[w4,w6,w5,w199,w135,w126],[w136,w4,w6,w5,w199,w126],[w200,w4,w6,w184,w135,w126],[w136,w200,w4,w6,w184,w126],[w201,w4,w6,w5,w135,w126],[w136,w201,w4,w6,w5,w126],[w159,w136,w4,w5,w186],[w136,w4,w228,w5,w126,w129],[w136,w4,w229,w184,w126,w129],[w136,w4,w229,w5,w126,w186],[w209,w4,w5,w32,w126,w186],[w4,w5,w199,w32,w126,w186],[w4,w5,w199,w135,w126,w129],[w136,w4,w5,w199,w126,w129],[w200,w4,w184,w32,w126,w186],[w200,w4,w184,w135,w126,w129],[w136,w200,w4,w184,w126,w129],[w200,w230,w4,w32,w126,w186],[w198,w200,w4,w5,w126,w195],[w200,w4,w5,w135,w126,w186],[w136,w200,w4,w5,w126,w186],[w201,w4,w5,w135,w126,w129],[w136,w201,w4,w5,w126,w129],[w4,w184,w5,w185,w126,w129],[w4,w5,w185,w126,w186],[w231,w136,w4,w5,w126,w129],[w136,w4,w228,w5,w126,w186],[w136,w4,w5,w126,w186,w208],[w231,w136,w4,w5,w126,w186],[w136,w209,w4,w5,w126,w186],[w207,w4,w228,w5,w126,w186],[w207,w209,w4,w5,w126,w186],[w201,w4,w5,w32,w126,w186],[w209,w4,w5,w232,w126,w186],[w4,w5,w135,w126,w186,w208],[w4,w5,w32,w233,w186],[w209,w4,w5,w135,w126,w186],[w137,w136,w4,w5,w206],[w136,w234,w4,w6,w5,w126],[w136,w235,w4,w6,w184,w126],[w136,w4,w236,w156,w5,w126],[w136,w234,w4,w156,w5,w126],[w136,w4,w237,w156,w184,w126],[w136,w235,w4,w156,w184,w126],[w136,w4,w6,w5,w238,w126],[w136,w4,w237,w221,w5,w126],[w136,w4,w156,w5,w238,w126],[w136,w235,w4,w221,w5,w126],[w136,w239,w4,w156,w5,w126],[w136,w4,w236,w221,w5,w126],[w136,w4,w221,w5,w240,w126],[w136,w241,w4,w221,w5,w126],[w136,w239,w4,w221,w5,w126],[w136,w4,w203,w6,w5,w242],[w202,w4,w6,w5,w135,w126],[w136,w202,w4,w6,w5,w126],[w122,w203,w6,w5,w135,w126],[w136,w122,w203,w6,w5,w126],[w204,w4,w6,w5,w135,w126],[w136,w204,w4,w6,w5,w126],[w197,w4,w229,w133,w32,w126],[w243,w4,w229,w133,w32,w126],[w244,w4,w229,w133,w32,w126],[w4,w229,w133,w135,w126,w189],[w136,w4,w229,w133,w126,w189],[w198,w4,w5,w133,w126,w189],[w4,w5,w133,w185,w126,w189],[w204,w4,w229,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 28) (nx := stop_x_4) (decHints stop_P 160 [0x5be1f9cd1fe1f92f,0xfb81fa2f8ba2fe1f,0x81f8b8bd1febebfb,0xd5be1f5ba2f81f8b,0x8b39f68b0ebc68b3,0xbc66cc0dfd0f668b,0xcdd6dd60f0c60fbc,0xc93f83f8bd0f69c9,0x27bc6f2fa1f628cb,0x66a1f8bb0f83f65b,0xa3f8b9c668b8bb0f,0xf6b3f60f0cbcb3f,0xcd0fd0f9c12ff2f6,0x60f662d60f60f0c0,0xd6d4f8b6d0f69c8b,0xb3b3b2768b68b8bd,0xb6bcbc661e8b60e8,0xc61d2b9c9c0b60b9,0xb2bd4f61d9c0b2b9,0x30f3d3d51f61d1d0,0x60c60c5]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w122,w245,w229,w5,w32,w126],[w202,w4,w229,w5,w32,w126],[w122,w203,w229,w5,w32,w126],[w202,w4,w5,w135,w126,w129],[w136,w202,w4,w5,w126,w129],[w122,w203,w5,w135,w126,w129],[w136,w122,w203,w5,w126,w129],[w122,w4,w5,w135,w126,w246],[w136,w122,w4,w5,w126,w246],[w159,w136,w4,w203,w5,w129],[w136,w4,w229,w5,w126,w246],[w198,w200,w4,w5,w126,w247],[w200,w4,w5,w185,w126,w247],[w204,w4,w5,w135,w126,w129],[w136,w204,w4,w5,w126,w129],[w4,w203,w5,w185,w126,w129],[w4,w5,w185,w126,w246],[w137,w151,w203,w5,w32,w126],[w197,w137,w136,w151,w4,w5],[w137,w136,w4,w203,w5,w147],[w151,w203,w6,w5,w135,w126],[w136,w151,w203,w6,w5,w126],[w136,w4,w237,w248,w5,w126],[w136,w4,w237,w249,w126,w189]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 28) (nx := stop_x_4) (decHints stop_P 41 [0xdd3fc3f51f03f96f,0xf5bbc39f68b6d0f3,0x6f0cd0f8b0c68bd0,0xfd13ffdd3f3d13fa,0x2f5bb2f0c0c8b60e,0xb2f5b5bb2fbc39fb]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ stop_d_5_2)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 184 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w136,w2,w4,w6,w184,w5,w126],[w136,w250,w4,w6,w5,w126],[w136,w4,w6,w5,w126,w251,w252],[w205,w5,w32,w126,w129,w189],[w136,w205,w6,w5,w126,w189],[w136,w3,w5,w8,w126,w129,w189],[w197,w3,w4,w32,w126,w129,w147],[w3,w203,w5,w32,w126,w129],[w197,w136,w3,w4,w5,w126,w129],[w3,w203,w6,w32,w126,w147],[w197,w136,w3,w4,w6,w126,w147],[w136,w3,w203,w6,w5,w126],[w136,w6,w5,w8,w126,w129,w195],[w6,w5,w8,w32,w126,w186],[w5,w8,w32,w126,w129,w147,w195],[w200,w5,w8,w32,w126,w129,w195],[w184,w5,w8,w32,w126,w129],[w136,w5,w8,w126,w129,w195],[w207,w5,w8,w126,w129,w195],[w5,w8,w32,w126,w186,w129],[w5,w8,w32,w126,w186],[w5,w190,w32,w126,w195],[w137,w136,w5,w8,w126,w195],[w6,w184,w8,w32,w126,w147],[w136,w6,w5,w8,w126,w147,w195],[w6,w5,w8,w32,w126,w206],[w253,w5,w8,w32,w126,w195],[w6,w5,w254,w8,w32,w126],[w136,w6,w184,w5,w8,w126],[w136,w4,w6,w5,w8,w242,w189],[w136,w122,w6,w5,w8,w126,w189],[w4,w6,w5,w188,w135,w126,w189],[w136,w4,w6,w5,w188,w126,w189],[w122,w229,w5,w8,w32,w126,w189],[w122,w5,w8,w135,w126,w129,w189],[w136,w122,w5,w8,w126,w129,w189],[w4,w5,w188,w32,w126,w147,w189],[w159,w4,w5,w188,w32,w126,w189],[w159,w136,w4,w5,w8,w129,w189],[w4,w229,w5,w188,w32,w126,w189],[w200,w4,w5,w188,w32,w126,w189],[w255,w200,w4,w5,w32,w126,w129],[w4,w5,w188,w135,w126,w129,w189],[w136,w4,w5,w188,w126,w129,w189],[w4,w5,w188,w232,w126,w189],[w207,w4,w5,w188,w126,w189],[w4,w5,w188,w133,w32,w126,w189],[w4,w143,w5,w188,w32,w126,w189],[w144,w4,w5,w188,w32,w126,w189],[w4,w5,w188,w135,w126,w189],[w136,w4,w5,w188,w126,w189],[w4,w5,w190,w32,w126,w147,w189],[w144,w4,w5,w190,w32,w126,w189],[w136,w4,w5,w190,w126,w189],[w137,w151,w5,w8,w32,w126,w189],[w137,w136,w4,w5,w8,w147,w189],[w210,w256,w4,w5,w32,w126,w189],[w151,w6,w5,w8,w135,w126,w189],[w136,w151,w6,w5,w8,w126,w189],[w4,w212,w5,w32,w126,w189],[w20,w6,w5,w29,w126,w124,w189],[w6,w5,w29,w126,w124,w195],[w4,w6,w213,w5,w29,w126,w124],[w197,w4,w6,w5,w29,w126,w124],[w4,w6,w5,w130,w124,w189],[w4,w6,w5,w125,w126,w124,w189],[w205,w6,w5,w29,w126,w189],[w0,w20,w6,w5,w130,w126,w189],[w137,w0,w5,w29,w126,w195],[w0,w6,w184,w5,w29,w126],[w0,w6,w5,w130,w126,w195],[w214,w0,w6,w5,w126,w195],[w137,w0,w4,w213,w5,w29,w126],[w197,w137,w0,w4,w5,w29,w126],[w197,w159,w0,w4,w6,w29,w126],[w197,w0,w4,w6,w5,w130,w126],[w0,w4,w6,w213,w5,w130,w126],[w4,w6,w184,w5,w29,w126],[w137,w4,w5,w32,w126,w124,w216],[w4,w6,w5,w135,w126,w124,w216]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 184) (nx := stop_x_5) (decHints stop_P 832 [0x7d7d0b0c4b3d0c0c,0x1d3d3c3c1c1c2d2d,0xf9d0e3b61fbcdc0e,0x4c4c0b0b0e292212,0x60f4b4bbc12f4b0b,0x150dfb1f5b41f12f,0xf5d3b99e4f5d3b9d,0xb995d5d82f9d3bb1,0xdf2c3bc60f82f65,0xc22f4b3bb1f2c3d5,0xb060df22f5b332c2,0xb4b4c4c4b0e0bbc4,0x22fbc82f4c4c21f0,0x294c32f0c3d23f4b,0x2929292929292929,0x2f32ff1f99330e29,0xe2f63fc2f9d9d5b4,0xd3b9973f722c4f99,0x42f6d3b92f3be4f6,0xf9d6d6d3b860df3b,0x23f9d9d99e1f9dd1,0x1fbcbc9c9c23fc1f,0xb5b1eddc2f0e41fd,0x41f41f3d3d0c41f5,0x9d0e41f81f41fa2f,0x2fd0ef1fe1f0e29d,0xff1f223d7f1f77fd,0x6d73f220e3b1e283,0x1f29da2ff1f9220e,0x1e292983f2f1f22f,0xf3b63f3b9d3b9d3b,0x9da1f3b93f3b760d,0xd96d6d96d96d96d9,0x1f9df1ff1f9d96d6,0x6df1f9df1f9d81ff,0xbce93b95e3b3e96d,0xe9f2f2ec1f1b0e91,0xf2f1e3d71f71f3d5,0xc60f60f3d3d41f3d,0xd0c0c3e3d0ebc3db,0x3b42f2c2c3d3d0c3,0xc0e3d50df2c33b2c,0x4b332c2ca3f4b2e2,0x2c2c4cb3f5ba3fbc,0xb2c2c112cab3be2f,0x2c0e23b9222cb3f4,0xc2f9d72c770e2c3b,0xb13bc2f2c2c10f3b,0x2c2cab2c2cab2c1a,0xc4c4c4b0e0bc2f4b,0x4c4cbcd1f0b0b4bb,0x4ba3f0b4b21f0b4b,0xd5f60dffb54b0b0b,0xc6b06b53dfb4b4b2,0x2921c3c03d06b1c3,0x370dfa0f96ffb59d,0x52f03ffd3dfb541f,0xdfc3f552ffdbd9fd,0xd965b5c3fbccd970,0x60c06b779bddb22b,0xb0a6fb70dfa0fd3f,0xf4f1e2ddfd3d60c6,0xf4f6b6b5c5cc70df,0xdd6b6bdda0fc70df,0xb6bd70dffd1e2a0f,0x70dfbd92d70dffd6,0xb2f9bd2db2913f5e,0xfa0ffdfd52f0ea0f,0xfb2f03f52f52fa0,0xba0f52fa0fb70dfa,0xdfdb70dfa0ffd0e6,0xa0ffd6b6ba0f52fd,0xfdc3f13fdddd9c9c,0x5fddfd6b3d6bdddd,0x9180dfc1fe3f3b90,0x1bf3b93b58b6f93b,0x2e3dbcc1fc1ffbeb,0xf3d1bfe3f3d3df2f,0x5f3b05ffb3d53d51,0xbc15fe3f5970df1,0xb4b3bfbc6fdb65b5,0xadbdb22515fcb4bc,0xe24ca2ad49f2bfa,0xdd6f1e2c2ad0e2ad,0x4b25fdcaddcaddca,0xf3f35f0ead44addc,0xa5dad9b4c04fa30f,0x4f5edc9b4be6f0d,0xf25fdcdc8ddce6f,0x4ba59f27b2cbbdcb,0x9fad4c3bf0b3bfaa,0x2f2adad2259fad25,0xad59fad22ad60f2c,0xe2c9b4b2c2c30f0e,0xcc59f30f2cd6f4b0,0xfc21df2c4b4b2ccc,0xbdcdc0bdcdcb0f45,0xcdcad0edcad0edc4,0xadc21dfdcdc1eadd,0xb0b8d0bdcdc0bdc,0x8dad0b0b8d9cdcdc,0xb45f0b0bad9c0b8d,0xfe21df0c290df0e0,0xb4b390df0cad180d,0x4c7d5be6f3c4bad0,0x9b7b0b4bf5b04f3c,0x7b2c2c7b9b2c9b4b,0x1e2b7c7c7b7c2b2b,0x8db0f7c622b67b7c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w136,w4,w6,w5,w126,w124,w216],[w4,w6,w5,w257,w126,w124,w216],[w215,w4,w6,w5,w126,w124,w216],[w205,w6,w5,w32,w126,w124,w189],[w217,w0,w6,w5,w32,w126,w124],[w6,w5,w219,w32,w126,w124,w195],[w137,w0,w5,w32,w126,w124,w195],[w0,w193,w5,w32,w126,w124,w195],[w0,w6,w184,w5,w32,w126,w124],[w0,w6,w5,w135,w126,w124,w195],[w136,w0,w6,w5,w126,w124,w195],[w0,w6,w5,w257,w126,w124,w195],[w215,w0,w6,w5,w126,w124,w195],[w215,w0,w6,w5,w126,w195],[w0,w6,w5,w32,w194,w124,w195],[w220,w0,w6,w5,w32,w124,w195],[w0,w6,w5,w32,w126,w258,w195],[w0,w6,w5,w191,w32,w126,w124],[w4,w6,w184,w5,w32,w126,w124],[w197,w4,w5,w32,w124,w129],[w205,w6,w5,w132,w32,w126,w189],[w0,w6,w184,w5,w132,w32,w126],[w0,w6,w5,w132,w191,w32,w126],[w137,w136,w0,w4,w5,w126,w216],[w127,w4,w6,w5,w126,w216],[w136,w0,w205,w6,w5,w126,w189],[w0,w20,w32,w126,w129,w147,w189],[w136,w0,w20,w5,w126,w129,w189],[w136,w0,w20,w6,w126,w147,w189],[w0,w127,w20,w6,w5,w126,w189],[w137,w136,w0,w4,w5,w126,w195],[w136,w0,w4,w6,w184,w5,w126],[w127,w4,w6,w5,w126,w195],[w136,w0,w6,w5,w219,w126],[w0,w5,w32,w126,w129,w147,w195],[w0,w184,w5,w32,w126,w129],[w136,w0,w5,w126,w129,w195],[w0,w5,w32,w126,w186],[w137,w136,w0,w5,w126,w195],[w136,w0,w6,w5,w126,w147,w195],[w152,w0,w6,w5,w126,w195],[w0,w6,w5,w32,w126,w206],[w0,w6,w5,w254,w32,w126],[w0,w144,w6,w184,w32,w126],[w136,w0,w6,w184,w5,w126],[w136,w0,w127,w6,w5,w126,w195],[w0,w127,w6,w5,w126,w195],[w136,w0,w156,w5,w126,w195],[w136,w0,w218,w5,w126,w195],[w136,w0,w6,w5,w157,w126,w195],[w197,w0,w4,w32,w126,w129,w147],[w197,w159,w0,w4,w32,w126,w129],[w159,w136,w0,w4,w5,w129,w189],[w197,w136,w0,w4,w5,w126,w129],[w197,w137,w0,w4,w32,w126,w147],[w137,w136,w0,w4,w5,w147,w189],[w197,w137,w136,w0,w4,w5,w126],[w137,w0,w127,w4,w5,w126,w189],[w197,w136,w0,w4,w6,w126,w147],[w197,w159,w136,w0,w4,w6,w126],[w197,w0,w127,w4,w6,w5,w126],[w197,w127,w4,w6,w5,w126],[w0,w127,w4,w218,w5,w126,w189],[w127,w4,w6,w5,w223,w126],[w0,w127,w6,w5,w126,w189,w195],[w0,w127,w4,w6,w213,w5,w126],[w127,w259,w4,w6,w5,w126],[w127,w4,w6,w213,w5,w126],[w4,w225,w6,w5,w135,w126,w189],[w136,w4,w225,w6,w5,w126,w189],[w4,w225,w5,w135,w126,w129,w189],[w136,w4,w225,w5,w126,w129,w189],[w217,w200,w4,w5,w32,w126,w129],[w4,w260,w184,w5,w32,w126],[w4,w6,w184,w145,w32,w126],[w261,w4,w5,w135,w129,w189],[w137,w4,w5,w148,w32,w126,w195],[w4,w6,w184,w148,w32,w126],[w4,w6,w5,w148,w135,w126,w195],[w136,w4,w6,w5,w148,w126,w195]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 184) (nx := stop_x_5) (decHints stop_P 719 [0x4c29c1c2bb0f9cdc,0xb4c312c5dadf6f0b,0xad60fad230b4c120,0xb161f5bf0b4c5dad,0x4b132c30fd6f80f8,0xcdcad8db0f25f6bf,0xd9cdcad0bb0f25f9,0xc0b8d0b0bdc4b0b8,0xad0e0b6bf0b0bad9,0xad0bad420b2c5bf2,0x2c331dff3f3161f3,0xb0b4c132c30f5b2c,0x2b1c137b30f380f8,0x12921b1b9e8b5d5d,0x30f3b30f2c5b0b4c,0xc5b0d8b45f4b2c13,0x4c2c1330f930f2c2,0xbc0c9c6655fb0f0b,0xd0b55f9c0b0b1c1c,0x50df4b0b4b0b07f7,0x4bbc53f12f60f9d0,0xb0f69f07fbce50df,0x3db50df8b5b5bd4f,0xb0b4c3c2b17f9c9c,0xd8d0b3c3c0b8d4b0,0x7f0b0bd4f9c0e0b8,0xa90df9c8d8d0e0b1,0xdf9c4b4b0b0bdcdc,0x9d9d050df4b4ba90,0x1b3b6d3b14f27fad,0xb30f30f9d30f3b6d,0x3bad3b3b9d30f0e3,0xb3b30f9d65f9d30f,0x79f9cad9d9d9c9c3,0xbcbc53f0e9c41f9c,0x3f9cbc53f65f9c9c,0x9c9c89f53f9c53f5,0xb9d3b9d3bde26d22,0x7f3b5d3bad3b27f3,0x9fad9dadc90df9d3,0x3b5de4fad5d5d9d8,0xcbcbcb90dfadbc3b,0xf60fad7bfbcbc9c9,0xca90df9c9c3d3d60,0xb75fe50dfbc4b4eb,0xd4b0e2cdc4b2c2c4,0xc4b4b2c2c4b4bbca,0x2c3b14f111e2cab2,0x5f4bab12c12cabab,0x10f3b1e2c11ab2c7,0xc32c11ad4b113bad,0xd332c4bd50df34e2,0xf45f47fad4b333ba,0x4b0b4b4b0b4bbc24,0xd0e4bbc65f4b0b3c,0xad8d1e0b34f9c0ba,0x9f7bf9cdc4b8bf8d,0xdf441df69f47f9c9,0xb9d0b9c0b0b9c541,0xb9cbc0e9c0b9c0b0,0xf0e0b24f0b0b57f0,0xcbc60f0b9c0b0b34,0xbc9c0ba90df0b0bb,0xf4b9bf1e0bbc0b0b,0xdf5b0dd90df050d,0xf90df67f5b0d3be9,0x67fbcbc5b60eb50f,0xb8b79f5ba9f53ffd,0x95b0d5a0df3b67f5,0x5b6500ebf90df62f,0xdfbc3d62fbc9cbc,0xc062f8b5b5ba9fc9,0xdf7bf9cb9f55feb9,0x2f5b4b5baa0dfe50,0xf0b67f5b9a0df4b6,0xfa9f3c3c1e0b9b69,0xb3c3c34f0b7dbba9,0x9b0b7d0bb9f9c1e0,0xd9f0e0b3c3cc9f7d,0xb3c3c0b0bda0df9c,0xb0df0b0bd41df0b0,0xfea0df7d0b0b0df0,0x3d3c1c03c1c0ea0d,0xbfa0fe41df0c66b0,0x5f20f20ffd3d0c6a,0xe7b77b7630df75d8,0x667b667bfcfc8c61,0x12c2c12c10f7b10f,0x6112b2bcccc667b6,0xb70df55ebeb55006,0xba0f55ebebfdfd8b,0xb70df0e8b55ebeb8,0xbbf1b55ebeb5eb8b,0xc10f87f8c5b77f92,0xccc77f30f7b7b112,0xcdce9fcbf332b2bc,0x4c8d1c5bcbf2d0c4,0x1c5b4ce9f87f1d0c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w196,w262,w4,w5,w32,w126],[w197,w4,w5,w148,w32,w126,w129],[w4,w263,w5,w148,w32,w126,w189],[w196,w4,w5,w148,w32,w126,w129],[w4,w183,w5,w148,w32,w126,w189],[w4,w183,w5,w32,w126,w189],[w197,w137,w4,w5,w148,w32,w126],[w196,w137,w4,w5,w148,w32,w126],[w137,w136,w4,w5,w148,w189],[w197,w136,w4,w6,w5,w148,w126],[w196,w4,w6,w5,w148,w135,w126],[w196,w136,w4,w6,w5,w148,w126],[w227,w4,w6,w5,w149,w126],[w4,w6,w184,w5,w149,w126],[w150,w137,w4,w184,w5,w32,w126],[w150,w137,w136,w4,w5,w195],[w150,w136,w4,w6,w184,w5,w126],[w227,w4,w5,w32,w126,w129],[w227,w137,w4,w5,w32,w126],[w197,w150,w137,w136,w4,w5],[w227,w136,w4,w6,w5,w126],[w136,w4,w6,w5,w264,w126],[w136,w73,w6,w5,w126,w195],[w136,w4,w6,w5,w242,w195],[w4,w6,w5,w199,w32,w126],[w200,w4,w6,w184,w32,w126],[w136,w200,w4,w6,w5,w126,w195],[w201,w4,w6,w5,w32,w126],[w136,w4,w6,w184,w5,w126,w129],[w207,w4,w6,w184,w5,w126],[w136,w4,w6,w5,w126,w186],[w209,w4,w6,w5,w32,w126,w186],[w4,w184,w5,w32,w126,w129,w147],[w4,w5,w32,w126,w186,w147],[w4,w5,w32,w126,w129,w206],[w159,w136,w4,w5,w129,w195],[w159,w4,w5,w32,w126,w186],[w4,w228,w5,w32,w126,w129],[w4,w229,w184,w32,w126,w129],[w136,w4,w229,w5,w126,w129,w195],[w4,w229,w5,w32,w126,w186],[w209,w4,w5,w32,w126,w129,w195],[w200,w4,w5,w32,w126,w129,w265],[w200,w4,w5,w199,w32,w126,w129],[w4,w5,w199,w32,w126,w129,w195],[w4,w5,w199,w32,w126,w129],[w200,w4,w184,w5,w32,w126,w129],[w200,w4,w184,w32,w126,w129,w195],[w200,w4,w184,w32,w126,w129],[w200,w230,w4,w32,w126,w129,w195],[w200,w4,w5,w135,w126,w129,w195],[w136,w200,w4,w5,w126,w129,w195],[w200,w4,w5,w32,w126,w186,w195],[w200,w4,w5,w32,w126,w186],[w4,w184,w5,w32,w126,w129,w266],[w201,w4,w184,w5,w32,w126,w129],[w201,w4,w5,w32,w126,w129],[w136,w4,w184,w5,w126,w129],[w207,w4,w184,w5,w126,w129],[w136,w4,w5,w126,w186,w129],[w136,w4,w5,w126,w186],[w207,w4,w5,w126,w186],[w4,w228,w5,w32,w126,w186,w129],[w231,w4,w5,w32,w126,w129],[w209,w4,w5,w32,w126,w186,w129],[w4,w228,w5,w32,w126,w186],[w4,w5,w32,w126,w186,w208],[w231,w4,w5,w32,w126,w186],[w209,w4,w5,w32,w126,w186],[w137,w136,w4,w5,w147,w195],[w137,w4,w5,w32,w126,w206],[w137,w136,w4,w184,w5,w126],[w4,w6,w5,w267,w32,w126],[w4,w5,w268,w32,w126],[w136,w4,w6,w184,w5,w126,w147],[w152,w4,w6,w184,w5,w126],[w136,w4,w6,w5,w126,w206],[w152,w4,w6,w5,w126,w206],[w136,w153,w6,w5,w126,w195],[w4,w253,w184,w5,w32,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 184) (nx := stop_x_5) (decHints stop_P 1183 [0x8b1d1dfc8b77fc2c,0xbfc3b1b3b8b2873b,0x8bbbf751dff9f8bd,0xbf5eb5597f8b5588,0xf8c1b95f97f1b8bd,0x751df0e5eb5a7ff9,0x87f009c9c1eebdbf,0x8ba7f8b95f8b558b,0xdd0f3c00f95f1d0c,0x2b00fa7f1dd0f3c1,0xb9b667c7c9b9b2b,0x2b7c7c1e7b9b7b9b,0x77f5b5b1c1c7b61e,0xb60e8ba5f9967c3b,0xb68b0e5b8b87f5b5,0xb5b9c3d5b5b668b8,0x4be9f5b5b4c6a5f5,0xc1b1b8c96a5f0b5b,0xc8c8b67c0e60e8b8,0xb7f2e68b67c1b1b8,0xb5b5b63d66b7f8b6,0x68b8b95f5b5b60e8,0x3c3c1c1c5b5b8b8b,0xbc1d8b6b7f68b3e6,0x4b4b3c3c9cbc2d2d,0xbc1d1c1c1d1d4bbc,0x1d1d2d2d4b4cdcdc,0x1d8b2d2d8b1d3e4b,0x8b8b4b4b2d2d4b4b,0x7b7bacac2c2c3e4b,0xdf6c6c3b20f10f3b,0xfcfc7b7b11ebfe51,0xf3b3b2c3b332b2b,0xc0c5b0af061df3b2,0x10f110afbc9cebf1,0xf3b20f1e3b6c6c3b,0x4bbc0cd0ffbf261d,0xc1c1e2b0af4b6fbf,0xbbc0b0b7bc70b71,0xb2d2d3e62b2b7c7c,0x3c3c9c32f8b1d1d8,0xf6d0f0e61d8b1d8b,0xf64b4b8b3e6cc0d,0xd6642f5b38c778cd,0xe6929227f63f7c69,0xe62d6639f2e68b1,0xcf8b68b67c7c62d,0x1b1b14fe2ffc8cfc,0x67c0e68c68b8b1e6,0x8bec0df68b8c8b8b,0x5b5b668b0c5b5b8b,0xc8b8b5b5bbcbc8b6,0x6d98b266c7f68b6b,0x667c67c2d66228b9,0xb0cffcfc8c68b62d,0xc7f3e68b1e68b3b3,0xf3b3b1b3b1b3b1b,0xb3b20f3bfcfc20f3,0x3b3b20f20fb5f9d3,0xf30f3b3b93b6d3b9,0x20f3b667c7c8c620,0xb20f20fd7f9d3b3b,0xc5b9c9cdd60f3b3,0x221afd7f8b8b6b5f,0x2d770e23b2e26d3b,0xfc3b68c8b62d7c7c,0xf9dfcfc8b8b44f8c,0x20f5d20f44f20f1a,0x73b20f30f3b8c85f,0x1b1b30fc4f20f2af,0x1cf20f20f1e3b8c6,0x7fc3b3b20f20f2cf,0x20fe7f28c0e3b30f,0x3b3b667c7cfcfc99,0xfc5f3b3b30f0d0df,0xf273b3b20f20fd5,0xbb0f1cf60c5b3af2,0xb9c0dff7f54fc5f8,0xbcd5f8b9c2cf65b8,0x22af8c8c44f8c08f,0xc7c2d771e23afe7f,0xc85f44f68c8b62d7,0xb0e273f23b3b8c6f,0x8ff7ffc3bfc3b8b8,0x20f8c7c69d0e68b0,0x8c773b3b30f0d0df,0xf3b3b30f92f3b3b6,0xb3b20f20f18f371d,0x50df5b38f28f2e63,0x65fd1fdd0c65f5b8,0xe618fb5fbc0e6dd,0x7c7cbc6d5fd7f6bc,0xfd730f70d0df71e6,0xf20ffcfcfd30fe1f,0xd20f7c20f20f6620,0x5b9ca2f48f8b62d2,0xb5f8b69c8b8b9c0c,0x8b608f8b8b1af3cf,0xfdd9cee6cc0df8b6,0xdd9c1e6dd89f9c81,0x5fe5f6c7f1e68b8b,0x2cc0df2e668f58ff,0x7c2d662d7c2d7c1e,0x83f222dfcfc7c62d,0xc78f67c7c61e74e2,0xf277cfcfc606ffcf,0xefc9fc78f9dfc4c,0xb3b60efc8c1efc3b,0x3cf9dfc3b0efc5d3,0xf5cf3b3bfc3bfcfc,0x3b3b723b273b7206,0x7c7c2dfcfc20f30f,0xc3b44f3b68c8b62d,0x3f3b3be5f9d3bfcf,0x4f0efc3b97fc75d9,0xcfcfc2df5f4affc4,0x9fc7fcfc8b8cfc67,0xfcfc3bfc77fcfc6d,0xbfc8c62dfcfc7c7c,0x3bfcfc66fcfc88f8,0x8f9dfc3b0efc5d3b,0xc2dfcfc27723bfc5,0xf3b3b68c8b62d7c7,0x5affc3bfc3b37fa1,0x63e8bec0df68b68f,0x8b9cbcbc8b65b5b6,0xb6616f68b6bc1e5b,0xb1b3b3b68b67c1e8,0xbc16f1e68c8c1e61,0xcbc0c2e62ebcc0f6,0x5f63dbcbc3d0cbc0,0x2c2c0e6bc66bc66a,0x7b667b6c6c66acac,0x9eab5e21e73eab66,0x62dfc6fc6fc6fc2d,0xe6bca3f5b4b662d6,0xc9b4b9b1c1c2b2b0,0xb7c7c7b2c2c7b9b2,0xc75fb3f3e67b62b2,0x64b6616f68b663c3,0xc2c667b7c4b61c1c,0x7b7b67b7c7c9b9b2,0xdcdc8b1d4b7c2b2b,0x3e4b8b8b4b8b4b4c,0xb7b2c2c7b72c73b7,0x7b667bfcfc8c67b3,0x66]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w136,w4,w6,w184,w5,w126,w266],[w269,w4,w6,w184,w5,w126],[w4,w270,w184,w5,w32,w126],[w136,w4,w6,w156,w184,w5,w126],[w136,w4,w156,w184,w5,w126],[w136,w4,w218,w184,w5,w126],[w136,w4,w6,w184,w5,w271,w126],[w136,w4,w6,w184,w5,w157,w126],[w136,w235,w4,w6,w5,w126,w195],[w136,w4,w6,w221,w5,w126],[w136,w4,w237,w156,w5,w126,w195],[w136,w235,w4,w156,w5,w126,w195],[w136,w4,w221,w156,w5,w126],[w136,w4,w221,w5,w126],[w136,w4,w6,w5,w222,w126],[w136,w272,w6,w5,w126,w195],[w136,w4,w203,w6,w5,w9,w126],[w197,w136,w73,w4,w6,w5,w126],[w4,w203,w6,w5,w32,w126,w242],[w197,w136,w4,w6,w5,w242],[w136,w14,w4,w203,w6,w5,w126],[w4,w6,w5,w133,w135,w126,w189],[w136,w4,w6,w5,w133,w126,w189],[w202,w4,w6,w5,w32,w126],[w122,w203,w6,w5,w32,w126],[w197,w136,w122,w4,w6,w5,w126],[w200,w4,w6,w5,w135,w126,w247],[w136,w200,w4,w6,w5,w126,w247],[w197,w136,w200,w4,w6,w5,w126],[w204,w4,w6,w5,w32,w126],[w136,w4,w203,w6,w5,w126,w129],[w136,w4,w6,w5,w126,w246],[w4,w229,w5,w133,w32,w126,w189],[w4,w229,w133,w32,w126,w189],[w197,w4,w5,w133,w32,w126,w129],[w244,w4,w5,w133,w32,w126,w129],[w4,w5,w133,w135,w126,w129,w189],[w136,w4,w5,w133,w126,w129,w189],[w136,w134,w4,w5,w126,w129,w189],[w122,w229,w5,w273,w32,w126,w189],[w243,w122,w4,w229,w5,w32,w126],[w197,w122,w4,w229,w5,w32,w126],[w122,w4,w229,w5,w135,w126,w189],[w136,w122,w4,w229,w5,w126,w189],[w202,w4,w5,w32,w126,w129],[w122,w203,w5,w32,w126,w129],[w122,w4,w5,w32,w126,w246],[w197,w136,w122,w4,w5,w126,w129],[w198,w274,w4,w5,w126,w189],[w4,w203,w5,w32,w126,w129,w147],[w159,w4,w203,w5,w32,w126,w129],[w197,w159,w136,w4,w5,w129],[w136,w200,w4,w229,w5,w126,w189],[w4,w245,w229,w5,w32,w126,w129],[w4,w229,w5,w32,w126,w246],[w243,w136,w4,w229,w5,w126,w129],[w4,w203,w229,w5,w32,w126,w129],[w197,w136,w4,w229,w5,w126,w129],[w198,w4,w229,w5,w126,w189],[w200,w4,w5,w32,w126,w129,w275],[w200,w276,w4,w5,w32,w126,w129],[w200,w4,w5,w135,w126,w129,w247],[w136,w200,w4,w5,w126,w129,w247],[w200,w4,w203,w5,w32,w126,w129],[w197,w136,w200,w4,w5,w126,w129],[w204,w4,w5,w32,w126,w129],[w136,w4,w203,w5,w126,w129],[w207,w4,w203,w5,w126,w129],[w136,w4,w5,w126,w246,w129],[w197,w137,w151,w4,w5,w32,w126],[w137,w136,w151,w4,w5,w189],[w137,w4,w203,w5,w32,w126,w147],[w197,w137,w136,w4,w5,w147],[w137,w136,w4,w203,w5,w126],[w277,w4,w6,w5,w32,w126],[w4,w203,w5,w278,w32,w126],[w151,w203,w6,w5,w32,w126],[w197,w136,w151,w4,w6,w5,w126],[w136,w4,w203,w6,w5,w126,w147],[w197,w136,w153,w4,w6,w5,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 184) (nx := stop_x_5) (decHints stop_P 802 [0x1c2b2b61c6bc8b4b,0x4b0b9b4b9b4b9b1c,0x73b7662b2b7c7c0e,0xf3b10f1e3b10f73b,0x9bbc3e6fcfc8c610,0x2bbc2b64f4b26f4b,0xb9b24f9b0b9b60e,0x84f98f74f0b24f0b,0xbbc2b662b2b6694f,0xbc9b0b9bbc0b60e2,0x66bcbc0bbc0b0b9b,0x2b1c0b2b2b662b2b,0x1c5b0c9b2b2b0b9b,0xb2d2e2b64f9c36f,0x4f1e2b9c0b3c3c1e,0xb4b4b1e61dd4f1dd,0xfa8f1d2b74f9c9c0,0x46f9c6cf2b5b1d84,0xb9b9b2d2b1d2b94f,0xf7cf74f2b2b9c2e0,0xbe2b1e61d46f1da8,0x8cf1e60b57f5e0b6,0x5e69cf191df091df,0x663c3c9bf0b62e2b,0xdcdc0e0b8d661c1c,0xe4bbc9c4b35f4b4c,0xd4b1c4c0c0c4cbc3,0xe4bb8f2b1cb8f8c5,0xd8b2d2d8b1d2d2d0,0xc6b6b8f8b8b4b4b1,0xc1c3c06d0df6b1c3,0xfbd5d2c2cacac6c6,0xcccfcfc591df491d,0xdf95d7b7bcccc33c,0x56f1c591df56f691,0xc3cd0f63c2d51f5b,0xccc6c6cbc0c5b2db,0x1df95d5d9cccc77c,0x6af4c56fd0f6af89,0x4c1d8b2d2d663d4c,0xe0df6d0f661d8b4c,0x8ff4f23c3c8b0e60,0x4f55acff4f1e288c,0xf30f8af7afc91dff,0x7afbdc91df1bbdc8,0xa1dfbcf60ca0f05,0xf6d0df60cdd508af,0x79afa4f2960cfb60,0xd7d8f66f5dacfbd7,0xb0f57afa0f5dc8fb,0x958b59c8afdd2d55,0xdf5d66f95d1b1b8c,0xbdbd5d5d6a1df5a1,0x5dd8f1e93b3bfcfc,0x77995d5de8f7a1df,0x98c6fc5d8c8b3b3b,0x779fcfc98b8b5d6d,0xfe8f66a1dfaafccf,0xfb6bfb51f2e0dfaa,0xbc3db0f3d3efb6b,0xd3d2d0c0c2d06b6b,0x52d3d55b0f3d0c62,0x95db1f51f2d6e0df,0x3b67c7c639f95b5b,0x8b65b5b676f76f5b,0x5b8b0c5b5b39f68b,0x6b8b8b67fbc8b65b,0x1b79af3b93b0e5fb,0x775d3b5d3b5da4f7,0xcf9d778b8b778c8b,0xbd0f660fdcf2d0cd,0xa4f71b7d8f93b8b8,0xb0c5b60fdcf0c65d,0xc1efb6bfb6bfb8b8,0xdbcb0fbc3db0f3db,0xd00bc0e6b50fbfb2,0xe50c62dbc2d0c0c2,0x5d91b71b7bc2dbc1,0xdfda1df8b0cd0f67,0x75d9bc8b0c68bea1,0xc8b5b8bde0df2d0e,0xdf5da4f1e9778c9b,0xf0e6995d5dbaffa1,0xde8fdd82f6638fec,0xd676f6ddbaf0c5bd,0x5d5dfd5dfcfc1e63,0xb62d2d5d7c5d5d77,0x68baafdddd2b1df8,0xdf8b68bdcf5b0c8b,0x5caffcf8c5b660e0,0xb9c00551eeb1e5eb,0xbcaf8b8b9c9c15f8,0x7c6f8f95b5b9fcf3,0x8b39f68b2e5b6f8f,0xaf62fbc8b65b5b1e,0x63dc0f63d5b5b8bc,0x3d60c0c3d63dbc2e,0x31e6acac6c6c6f8f,0x68c98b3b773b3b1e,0xb1dffcf5d11cccc6,0xf7b1df1c5b7b1df6,0x5b4c7b1df22f4bca,0x4b1c4cf8f0e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w159,w136,w4,w203,w6,w5,w126],[w155,w203,w6,w5,w32,w126],[w4,w203,w253,w5,w32,w126],[w136,w4,w6,w248,w5,w126],[w197,w136,w235,w4,w6,w5,w126],[w136,w4,w248,w156,w5,w126],[w197,w136,w4,w237,w156,w5,w126],[w197,w136,w235,w4,w156,w5,w126],[w136,w4,w6,w5,w249,w126,w189],[w136,w235,w4,w6,w5,w126,w279],[w136,w4,w156,w5,w249,w126,w189],[w136,w280,w4,w156,w5,w126,w189],[w136,w281,w4,w237,w5,w126,w189],[w136,w224,w4,w156,w5,w126],[w136,w235,w4,w237,w5,w126,w189],[w282,w136,w4,w237,w156,w5,w126],[w136,w235,w4,w156,w5,w126,w279],[w136,w283,w4,w156,w5,w126],[w136,w156,w5,w191,w126],[w136,w224,w4,w6,w5,w157,w126],[w136,w224,w4,w6,w157,w126],[w136,w284,w4,w6,w5,w126],[w136,w6,w5,w157,w191,w126],[w136,w224,w4,w6,w158,w126],[w136,w6,w158,w5,w191,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 184) (nx := stop_x_5) (decHints stop_P 256 [0xcccc76f5b4b4d0df,0xc2cfcfc0e62c6611,0x7d2d0e2b668c9772,0x61da9f2b2b4c4c7d,0xd2b5b0c9b2d3c3c6,0xb2b7d7d0b0b2d2b1,0x9b2b661ddaf9b9b2,0xc3c6b5b1d2d1ddaf,0xb9b1df3c6d0f2b1,0xb1df0b2b9bfb2b9b,0xb0c0e9b0c9b0b9c9,0xd0b0b9b9b1d1d2b2,0xbfbbb5b5b0c5b1d1,0xb9b61d1d2ddaf9bc,0xb2b2b0b0b0c9b0c9,0xb0c5b1d1d0b0b9b9,0xd2d1d0c7e9b0c9b9,0xb0b2d0b2d0b0b2d1,0xb5e5b1e0b0e0c0e5,0xb5b9b4b1e9b4b5b0,0xb1e5b0c0c4c4c9b9,0xb5b3c3c1c1c5b0e9,0xb0b9b4b9b4b2e9b5,0xb0b0b2d0c2d0c5b9,0xc4c0b5b5b9b9b5b5,0xb0b5b3c5b5b3c0b4,0xc5b9b4b1e9b0b9b4,0xb1e5b0c0c4c4c3c3,0xb0b9b9b4b9b4b0e9,0xb0b2d0c2d0c5b9b9,0xb4c4c4b9b9b5b5b0,0xb0e5b3c5b5b3c0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 345 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w144,w4,w6,w71,w32,w126,w189],[w136,w4,w6,w71,w5,w126,w189],[w26,w4,w6,w5,w285,w32,w126,w189],[w26,w4,w6,w143,w32,w126,w189],[w26,w144,w4,w6,w32,w126,w189],[w136,w26,w4,w6,w5,w126,w189],[w4,w6,w5,w286,w32,w126,w189],[w287,w136,w4,w6,w5,w189],[w288,w4,w6,w5,w32,w126,w189],[w4,w6,w289,w5,w32,w126,w189],[w136,w4,w6,w5,w51,w126,w189],[w136,w4,w6,w116,w5,w126,w189],[w290,w4,w6,w5,w32,w126,w189],[w2,w4,w6,w184,w5,w32,w126],[w136,w2,w4,w6,w5,w126,w195],[w250,w4,w6,w5,w32,w126],[w197,w136,w2,w4,w6,w5,w126],[w136,w0,w3,w6,w5,w126,w189],[w4,w6,w5,w32,w126,w251,w252],[w136,w3,w4,w6,w5,w126,w251,w189],[w291,w3,w4,w6,w5,w126,w189],[w4,w6,w5,w32,w126,w251,w195],[w197,w4,w6,w5,w32,w126,w251],[w136,w3,w4,w6,w5,w126,w252],[w205,w6,w5,w32,w126,w189],[w3,w5,w8,w32,w126,w129,w189],[w136,w3,w6,w5,w8,w126,w189],[w136,w3,w4,w6,w5,w126,w195],[w3,w4,w5,w32,w126,w129,w147,w189],[w197,w3,w4,w5,w32,w126,w129],[w136,w3,w4,w5,w126,w129,w189],[w137,w136,w3,w4,w5,w126,w189],[w292,w4,w6,w5,w32,w126,w189],[w197,w3,w4,w6,w32,w126,w147],[w136,w3,w4,w6,w5,w126,w147,w189],[w152,w3,w4,w6,w5,w126,w189],[w4,w293,w6,w5,w32,w126,w189],[w3,w203,w6,w5,w32,w126],[w197,w136,w3,w4,w6,w5,w126],[w136,w3,w294,w4,w6,w5,w126,w189],[w136,w3,w4,w156,w5,w126,w189],[w136,w3,w4,w218,w5,w126,w189],[w136,w3,w4,w6,w5,w157,w126,w189],[w6,w5,w8,w32,w126,w129,w195],[w5,w8,w32,w126,w129,w195],[w137,w5,w8,w32,w126,w195],[w295,w6,w5,w8,w32,w126,w195],[w6,w5,w8,w32,w126,w147,w195],[w144,w6,w5,w8,w32,w126,w195],[w6,w184,w5,w8,w32,w126],[w136,w6,w5,w8,w126,w195],[w136,w4,w6,w5,w8,w9,w126,w189],[w4,w6,w5,w8,w32,w126,w242,w189],[w136,w14,w4,w6,w5,w8,w126,w189],[w4,w5,w32,w126,w296,w189],[w13,w4,w143,w5,w32,w126,w189],[w144,w13,w4,w5,w32,w126,w189],[w136,w13,w4,w5,w126,w189],[w122,w6,w5,w8,w32,w126,w189],[w4,w6,w5,w188,w32,w126,w189],[w136,w4,w6,w5,w8,w126,w129,w189],[w122,w5,w8,w32,w126,w129,w189],[w4,w5,w8,w32,w126,w129,w147,w189],[w159,w4,w5,w8,w32,w126,w129,w189],[w4,w229,w5,w8,w32,w126,w129,w189],[w200,w4,w5,w8,w32,w126,w129,w189],[w4,w5,w188,w32,w126,w129,w189],[w4,w5,w188,w32,w126,w189],[w136,w4,w5,w8,w126,w129,w189],[w207,w4,w5,w8,w126,w129,w189],[w4,w5,w190,w32,w126,w189],[w137,w4,w5,w8,w32,w126,w147,w189],[w137,w136,w4,w5,w8,w126,w189],[w4,w5,w8,w278,w32,w126,w189],[w256,w4,w6,w5,w32,w126,w189],[w151,w6,w5,w8,w32,w126,w189],[w136,w4,w6,w5,w8,w126,w147,w189],[w4,w6,w5,w297,w32,w126,w189],[w159,w136,w4,w6,w5,w8,w126,w189],[w155,w6,w5,w8,w32,w126,w189]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 345) (nx := stop_x_6) (decHints stop_P 2794 [0xeded3cb3b0e8cb11,0xb3abcb7b30e1ab33,0xbebbbed0ecb35cbc,0xbcb0bfbfbededebb,0xb0b4b4c4c6b0b6b4,0xbfbcbcb0efb6bfb6,0xbcb3c1c1c3c0550f,0xb985b6a057d1e4bc,0x1f3b55cbcbd2fa8c,0xb83b8cb861f3b116,0x8cbcb11aaededcbc,0xda88a111ea5a8a8a,0xcb2c7ba0e1acbaae,0xeedcbebbbebbb1e,0xfb6b4b6b6b0bfbfb,0x7d3c0550fbfb6bfb,0xb4c4c3c3c0b0e1c,0xd00f0b1ecbfbfb0b,0xdb2c7b14147d00f7,0xa50ea558a8db8dba,0xaca0880ecbbbbeca,0xefb55ac6c6ca6cac,0xc4ceb7e5fbfb3e50,0x1eeb55fbcbfb5eb4,0xcbfbfb552debeb2d,0xc0b4c2d4c0b4c0b5,0xb5fb5fb5fb50b2d4,0x42d7d00f00f0b2df,0xb8cb8dbdb3b4dbdb,0x880ecbbbbec3883d,0xf3bcb3bac6c6cac0,0x7bcbcb3b3bcbcb61,0xfdb1d10fdb4db4cb,0x8aa80ecb8db8db10,0x6cac0880ecbbbbec,0xbed0ecb10f1dac6c,0xb8d8dfbfbebbbebb,0xbfb3d1d3d4c6b4c6,0xecbfb6bfb3d6bcbf,0xb5003d51f1dfbfb1,0x1c3d1c3c3c1d055c,0xebbbebbbedcb3c1c,0x8d4b4c6b4c6bfbfb,0xcb0efb6bfb6b1d4b,0x3c3c4b0550fbfbcb,0x144b4b3c1c1c4b1c,0xecaadbdba88adb41,0xe6caac0880ecbbbb,0x5aa5a52c7bacaca0,0x91b30e18c55aa5a5,0xb97b7b31b31b7b1b,0x97b1c2b2b1c337b7,0xb7b1b11b0e18c97b,0x3b917b7b117b0e11,0x3b0b7b11920f7b7b,0x9b0b9b12ff30df7b,0x3d4b4c4c1e0c2e0b,0x1e0c5b8b8b5b4b1d,0xc0b1d8d0b0c4c4c,0xb12f0b0b0e1d3d0c,0xac72e16c16c110e0,0xcfc2cfc2cfcac0e7,0xd799e797de12cfc2,0xd2c3b2c3b2c7d2c2,0xcb1f7d2d7d140df2,0x7d1c7d1cb1f1d7d1,0x7d9b0c0c7d7d0b0b,0xf00f1e0c0e7d9b,0xb8b8b5b4b1d51f4b,0x1d51f0c00f00f0c5,0xbdcdcbc9c8d8d0e,0xe4b35f4b4b0bec4b,0x4b4bbc9c4b4b21f1,0x13328c28c3b26e43,0x1c4b1c82f4b0e313,0xd33442b10f2b1c2b,0x82f054bdc4d6c6c4,0xdc4bebbbebbbbc8b,0x5c4b4b5cbcb50b4b,0x9b4b0e2b4b9b5c55,0x4bbc9c0b1e4b0b9b,0x1b71b8b235e4ab4b,0xb33ab1ab133abab7,0xb9b3c9b3c4b3c8b4,0xfab6c6c0eab442b8,0x10ecc36c36c0e310,0xa13371b71b8b8b1a,0x3c9b3c4b3c8b4ba1,0x4b2b7d2b332b8b9b,0xb21f7d4bdcdc7d7d,0x82f64b4bd0f4b9c4,0x1e4b00f3c4b4b64b,0x17b2294b4bbc9c0b,0x7b10f7b4b7b4c441,0x93aa31e14d17b10f,0x31e123b922f29292,0xb4c1e14d1a3a3a3a,0x2925e132f4b4c4b4,0xb1e26d3b0e222f6d,0x42f9d3b61f26d3b3,0x4b1e4c0b0b0e2922,0xb4b4b7d4b4b32f0b,0x4b4b0b4bbc42f0b0,0xb4b9b0b9b4b0e0b,0xd0c21f0b4bdcdc0b,0xb4b8b5b4c4c0c4b1,0x4b4b4cd40df4b4b5,0xf3e4bbc9c4b0b4c,0x50df70f9d63f5b6e,0x8c1b3b1b8c3b61f2,0x2e3be2f5d3b1b63b,0xd0d0c3b3b5d3b5d,0x5d773b5b8b8b5b0c,0xd5d3b3b63f0e3bbd,0xeb03b3b5d5dc4f9,0x9c750df9c0e70feb,0xcfbfb9c0550e0f0e,0x9c5b0c9c0e69c0c9,0xf9c9cbcbc1e9c42f,0xfbc0e9cbcc4f850d,0xebc6bbc6b650df70,0xf70feb0eb09c9c0,0xe5bc03d3deafbc7,0xc0cbc0e6bc0c00bc,0xfbc9c9c3dbcbc3d0,0x88db41141ebcb50d,0x14ecbbbbec4004db,0xc6c6cab6cacac341,0x4b1e33be0f3abaaa,0x373f7b0e38b33e0f,0xb330daaf50df7b0e,0x4b7b93b63f117b35,0xb6e0f4b337b7b92f,0xbb0bb4b0b92fbc5,0x7b7b5cbcb5aadc4b,0x9b7b0e2b7b9b0550,0xc250df0e7baa7b9b,0xdb3abaa14147b7bb,0xecbbbbec4004db88,0xcac30e6cabac1441,0x3170f4b1e33b70fa,0xde15e30e11e391f1,0x9e2f3b94c94b91e3,0xb4c0e373f3e33b3b,0x4b3c1cd1f4b4c4b4,0x1f0b4b3c1c4b1c3c,0xe7d4b9b7d9b1e4bd,0xb0c4b1d0c7d1e4b0,0x4b00f5b4b8b5b4b4,0xb4b92fbcc4f51f1e,0xbbbebbb0b7dbbeb4,0x9c0b9c70f0b9c0be,0x9b05500b0b9cfbfb,0xb0b9b9b0b0e2b7d,0x7d0bbc0e9c0e0b9c,0x9c0bebbbebbb7d0b,0xbbcbc6b0bbc70f0b,0xe2b7d9b05500b0b6,0xc0b0bbc0b9b9b0b0,0xb0b7d0bbc9c0e0bb,0x92929294b0b7d9b2,0x9290e29929229292,0x1211e93b2c3230e2,0x4ce1f71f1b91b1b9,0x2f92290b20b224c2,0x9d3b9d3b1e21121a,0x3f223bc2f3b81f3b,0x6d3b6d996d93f3b8,0x6d6d96d96d96d99d,0x6d991b1b6d996d22,0x71f9d71f71f9d1b9,0xf2f71f2271f9da1f,0xd6d996d0e99d999d,0x6d26d92b3f6da3f6,0x3b4e96d5e996f9e9,0x91b1bde93b95e3b9,0x60f23f23f60f1b1e,0x2c36d225e903f23f,0x12924c20b2911232,0x1e93b0e2991e2991,0xc2cc2fc2f1b91b1b,0xc0eab22c293b81f2,0x32cab2c3ab3ab2c2,0xc1410e2cab3c3fab,0x2c4cd3f4b338bab2,0xab330b2c4b2c2c4c,0xab11ab1a6fab2cab,0xb2c992c213f22c2c,0x334c2c4b2c2c114a,0x2cb2fab2c0e1abab,0x2c32c0eab3bc2f2c,0xbab0e2cab3ab3ab3,0xb3e3ababc2f4b335,0x3b94c94b93e10e33,0x91f131e13b3b993f,0x10e3c3f3e31315e3,0xb05f4b4c4b4b4c5e,0xc4c0b4b0b0b4b3e0,0xb0b4c4c0b0e4c0b4,0xb4c4c0b0b4b3dbc4,0x3f3da1fe1f3d0b0,0xf0e0b4c4c0b0bc2f,0x4bc2f4bd3f4b0b21,0xe0b4b0b4c4c0b05f,0xc3c0b4c4c0b0b4c0,0xc0b0b3c4c0b4c4c3,0xb6bbc4cbc0b0b4c4,0xc5e60df6bfbfb6bf,0xdf9285ab00f4cbc0,0xfab7151f60df5f60,0xb50fe3fb4f0b4ce3,0x24b0c5f60dffb6b4,0x2525252fb29fb929,0x5fbebebfb0e79775,0x55fb55fb7bd1e75e,0xe70e81e755fb55fb,0x255cb8cb893bcb85,0xedfbcbcb61f3b121,0xacbcba7117aafbed,0x8aa5cba8cbcb3b3b,0xcbafbaed0ea211a8,0xea2c7b5577a0e1a7,0xbebcbfbcbcbaacb0,0xb2eed4c4cedcbfbc,0xbcbfb2deded2d0ef,0x5cbfbcbfbcbfbcbf,0xc0bcbfbcbfbcb5fb,0xc0b4c2d1ecb4c0b4,0xf0b2d1ecb0b2d4,0x430e41ecb2d7d00f,0x82887b27b441147b,0x7b7b557b7b442992,0x218183e2b6f370df,0x9db828db9db29292,0x4829292929292928,0xdb1ecbbbbecbd948,0x6c6cbd6cacac91db,0x4cb6fc1f15f1bfac,0xf503dfb6bfb6be1f,0xf4c60c4cfbfb15,0x1e26d3b0e26d23b2,0x8286d556df4f2c6f,0x2292249f2bf6d6d8,0xd6f5081f90e231f9,0x71f970df65b02505,0x53b71ffdcdbd9fd,0xbc6f92f3f65b525f,0x293b7804f22bd923,0x8e6f2283f9bd8282,0x28284e2828223bf7,0xc6b6df4fe6f2204f,0xf4f290dbdb06b5c5,0x1df1b68c6d8c1b1b,0x22e21df252f45fc2,0xd2231f92294bf2fd,0x92929292290e26db,0x4f6d926d92929292,0x52ffdfd52f22f6f0,0x31f96bf25fd6f5bf,0x2ffdfd52f96dbdbd,0xd31f99db9db6d6d5,0xfd331df52f96dbdb,0xd99bdbd955ffd52f,0x71f71feb0eb09bdb,0xd9c42f9cfaffaffd,0x41fdddd49fdde0fd,0xf50f9c9cdd41fa1f,0x55dd500ddddfdf3,0xd5fbddfb55f45fdd,0x3d0c66dd65b0cddd,0xddfb5cfb5cddfd3d,0xe2fd2fd1e271f71f,0x70dffd1e2f2ff1f0,0x288284bf2fd0550d,0x23d77cfcfdfc77fd,0x5e996f02fe93b90e,0xb07f3bc1f3bfaf3b,0x98984e9bd1e969f3,0xafc1ffaffafc1f2e,0xb927f07f55e917ff,0xf14f65b0250503b3,0xf50f3d3b9180df23,0x3d6b3d6b3d6b470d,0xfeb0eb0dd3d17f3d,0x3f5e3dbc3d23f23,0xd50f14f3deaf3d3d,0x3d0553d5003d51f3,0xe32330c663d60c0c,0x3b3320e3ab3ab220,0x5005c5c0288283b2,0xb3927ab3ab377305,0xdbdb3b411450f4ba,0xdfec0440db8865f8,0x114ecec4b0ebb380,0xab3ab33ac6c6cac4,0x50f4b33aa3b50f33,0xf22a2aa44114a414,0x37f89faa50ea4427,0x14fcb5d3f4c37f4b,0x3300f4c65b055050,0xdb8db33ab3ab1414,0xbec33aa40403bcd8,0xc6c6cac1441ecbbb,0xb54bcd480dfcd4ba,0x114a41465b50f3fc,0x5c5caa4450f2aa44,0x50f50faa00]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w4,w253,w5,w8,w32,w126,w189],[w298,w144,w4,w6,w5,w32,w189],[w298,w136,w4,w6,w5,w189],[w4,w6,w5,w29,w126,w124,w189],[w4,w6,w5,w29,w126,w216],[w0,w20,w6,w5,w29,w126,w189],[w0,w6,w5,w29,w126,w195],[w137,w0,w4,w5,w29,w126,w189],[w159,w0,w4,w6,w5,w29,w126,w189],[w197,w0,w4,w6,w5,w29,w126],[w0,w4,w6,w5,w130,w126,w189],[w214,w0,w4,w6,w5,w126,w189],[w4,w6,w5,w29,w126,w195],[w197,w4,w6,w5,w29,w126],[w4,w6,w5,w32,w126,w124,w216],[w0,w20,w6,w5,w32,w126,w124,w189],[w0,w6,w5,w32,w126,w124,w189,w195],[w0,w6,w5,w32,w126,w124,w195],[w137,w0,w4,w5,w32,w126,w124,w189],[w0,w4,w6,w213,w5,w32,w126,w124],[w197,w0,w4,w6,w5,w32,w126,w124],[w0,w4,w6,w5,w135,w126,w124,w189],[w136,w0,w4,w6,w5,w126,w124,w189],[w0,w4,w6,w5,w257,w126,w124,w189],[w215,w0,w4,w6,w5,w126,w124,w189],[w215,w0,w4,w6,w5,w126,w189],[w4,w6,w5,w32,w126,w124,w195],[w4,w5,w32,w124,w129,w189],[w144,w4,w6,w5,w32,w124,w189],[w197,w4,w6,w5,w32,w126,w124],[w197,w299,w4,w6,w5,w32,w126],[w0,w20,w6,w5,w132,w32,w126,w189],[w0,w6,w5,w132,w32,w126,w195],[w0,w4,w6,w213,w5,w132,w32,w126],[w197,w0,w4,w6,w5,w132,w32,w126],[w137,w0,w4,w5,w32,w126,w216],[w136,w0,w4,w6,w5,w126,w216],[w0,w205,w6,w5,w32,w126,w189],[w0,w20,w5,w32,w126,w129,w189],[w0,w20,w6,w32,w126,w147,w189],[w136,w0,w20,w6,w5,w126,w189],[w137,w0,w4,w5,w32,w126,w195],[w0,w4,w6,w184,w5,w32,w126],[w136,w0,w4,w6,w5,w126,w195],[w0,w6,w5,w219,w32,w126],[w0,w5,w32,w126,w129,w195],[w137,w0,w5,w32,w126,w195],[w0,w6,w5,w32,w126,w147,w195],[w0,w144,w6,w5,w32,w126,w195],[w0,w6,w184,w5,w32,w126],[w136,w0,w6,w5,w126,w195],[w0,w4,w5,w32,w126,w129,w147,w189],[w159,w0,w4,w5,w32,w126,w129,w189],[w197,w0,w4,w5,w32,w126,w129],[w136,w0,w4,w5,w126,w129,w189],[w137,w0,w4,w5,w32,w126,w147,w189],[w197,w137,w0,w4,w5,w32,w126],[w137,w136,w0,w4,w5,w126,w189],[w0,w4,w6,w5,w297,w32,w126,w189],[w197,w0,w4,w6,w32,w126,w147],[w136,w0,w4,w6,w5,w126,w147,w189],[w152,w0,w4,w6,w5,w126,w189],[w0,w256,w4,w6,w5,w32,w126,w189],[w0,w4,w6,w5,w154,w126,w189],[w197,w159,w0,w4,w6,w32,w126],[w159,w136,w0,w4,w6,w5,w126,w189],[w197,w136,w0,w4,w6,w5,w126],[w136,w0,w127,w4,w6,w5,w126,w189],[w0,w127,w4,w6,w5,w126,w189],[w127,w4,w6,w5,w126,w189],[w136,w0,w4,w156,w5,w126,w189],[w136,w0,w4,w218,w5,w126,w189],[w136,w0,w4,w6,w5,w157,w126,w189],[w136,w0,w4,w6,w158,w5,w126,w189],[w4,w225,w6,w5,w32,w126,w189],[w136,w20,w4,w6,w5,w126,w129,w189],[w4,w225,w5,w32,w126,w129,w189],[w20,w4,w5,w32,w126,w129,w147,w189],[w200,w20,w4,w5,w32,w126,w129,w189],[w136,w20,w4,w5,w126,w129,w189]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 345) (nx := stop_x_6) (decHints stop_P 2496 [0xa0e213f2c2a20ea2,0x5c01ea928a8a87bf,0x76fcaa77a05a005c,0x11550055a550f50f,0x55aa2c7b0eaeb1ea,0x5eb4c4ceb00fe54c,0xebeb4c1eeb0e5cb5,0xb0e4c0b4c0b1e54c,0xf0b4c5e50b4c4c0,0xe475f0e44c7d00f0,0xe201f0e24447fad4,0xc34f24fa5ca5caa2,0xf99fdccddc8bfcdd,0x9b44bbcdbbdcbb11,0xb2aa204fe49b2b2b,0x2ba2e2b27c1e21e2,0x2b2ba9b2ba7ca7ca,0x441df7b49e2b62ba,0xc2c2e475f4c4a442,0xba59f2a272fcc7bc,0x2e42440b541dfaa4,0x2f2e447f444b440b,0xc1e272f2257f9e27,0xb2c4b2c4bdc4b2cd,0xfdc2c72fcccc9bf4,0xcccdc62f0bdc0b67,0xf09f2adccccad0bd,0x80df2e209f01f259,0x225c201f5c6bcd21,0x59f0e20d0d227c7c,0xcdc9fb9f2257fad2,0x380dfdc0b380dfcd,0xbaccd9f4b4b0d7c0,0xdaccaacc72f1ecc0,0xa34fa3c4b0ea5da5,0xac9f5da5daccaa0d,0xf0edc7dd41dfd9f,0xfdcdc00bdcb0fdcb,0xbfcddc0ec0dcdc11,0x2b62bdc9b00dcdc8,0xc541df0edc5b9bdc,0xcdcd1edc67fad0ed,0xdcd41dfe41dfdcdc,0xb0beb8d0bdcdc0b,0x9c8d9c8d0b8ddcdc,0x2b7d9b08dcd00b0b,0x2f2e0b8d9b9b0b0e,0x2447d0bcd9c0b0b6,0xe47c442b5e40b2e4,0xe22b9b9b2b1e29b2,0xd2b9b9b4e2b27c1,0x62e2babf2b7b7c7b,0x9b2b9b2b2b9b2b9b,0x2b0e9b4e2b0b3e2b,0xfcc00fcc2e2b9b9b,0x2b9b9b2b7baacc00,0x2b4baa4b0dcc7ccc,0x2b0d1e7c0d2b9b9b,0xb62ba0e7ca0da9ba,0x85f0e25e42b9b2b9,0xb8b1313aa28c28c2,0x2b1c87f1c77fbbf8,0xd2c2c442bcbf2b1c,0xf9f75fe9f4d6c6c4,0xb4c28bad0b4c31a2,0x7fad480f44d114d0,0x2751df4ad4ad2e44,0x2c2c2dbf2e297f0e,0xa5fa7ff9f95f1313,0x1df0bdc0b4bb7fdc,0xf0af061df44ebfe5,0x22eb01f2311261d,0x80f01fcd97f8b85f,0xffbf5baa490df24f,0x9f590df0b4c13a30,0xa5d5baa690df34ff,0xf05dceb99f7d4b31,0xcdeb8db0fa7f8bbb,0x9ca5f8b77f058ddc,0x7f8b87f05dceb99f,0xc58ddccdeb0bb0fb,0xbbb9ce51df8bcbf5,0xc0bebbb0bbbeb8de,0xc0b0b5cbcb50b8dd,0xb0b0e2b7d9b5c555,0xb0bebf2e0b8d9b9,0x80f480f7d0b01f9c,0xe28b48b3e48b1e4,0x7b7b28b71b71b28b,0x3c8b8b80fc7f1313,0x442b8b9b3c9b3c8b,0xfe236c6c80f8b80f,0x1e8b3e21e51eeb06,0x21eeb3e23e58bb5f,0xa443e21e5db0e2db,0xaa002c7baa52ea22,0x2c2c8b8b80f80f55,0x1313cccc4d6c4d6c,0x1b71b8b8bb5f8b8b,0xc8b3c8b8b1313aa7,0xaccaa2b8b9b3c9b3,0xb771bccaa0ecc33f,0x3c3caa2b9ba3caa1,0x31292ad4d7f2e8ba,0xe4ad4d2f4420b4ca,0x23bad2e2ad1e4ad0,0x2c2c13132ad2ad1e,0xbad0b4bdcadad1af,0xf2ead11344dc62f0,0x30f44faa5b0d8bd2,0x790df0b4ca1330f9,0x5d3b5daa5b0d8bad,0x3b28c3b8c7d4ba31,0x66227c7c2292e23b,0x23b0e21b926285f2,0xb2af79f3b9223b3b,0x7d2b7d2b1cf8d7d2,0xd9cd0f4b4bdcdc0e,0x8d77f600f00fd0f8,0xb00f00f4b3c0b0b6,0xaf9c0b4b21f4b0b4,0xb44142424147d0b2,0xe9f44b4c44441df4,0x1e44d1441144d7f4,0xb14d3a3b2a31e14d,0xb7e29222f3b22cf4,0xb3b223be7fe4f1e3,0xea3a0e2922c5f9d3,0xfd50df1e3a3aa111,0xea3aad5f4ba93be7,0xcf4c4c4b1e0b3af0,0x4b0b4b4c4c32f4b2,0x5fbcc5f3d4b21f3e,0x9299221b91b0e4bd,0x27c0d2290e299229,0x61f925b28b20c0c2,0x9292929292929922,0xb3b8c1354f79f93b,0x2b7b1c0e1ac118c7,0xc7f7b1c1c7b2babf,0xe132e1317b17b67b,0x30f17b17b17b17b3,0xbf7f4b7b337b113b,0xb2b0b9b08f8d0b9,0x1d1d0c4b4bdcdc4e,0x8d5b8b8b5b4c4c0c,0xb0b8d0b8d260df0b,0xd0b8d4b4c0b0b4c4,0x7f0b0b54f9c0e0b8,0x37e414413e40e0bf,0x30e10e3261f5e25e,0xf35fdc35f35fdcde,0xdf00fe26d22371d,0xb18f3b9d3b9d3b35,0xf3b3b28f3b3e2ad3,0xd9dadb90df9d3be4,0x29d3b3b9d3e248fa,0xf22e4f3b3be4f23b,0x3b293b3b3e23cfe4,0x3b3b93b3b93b93b9,0xd20e93b0e93b90e2,0x297f279f60f257fa,0xb3b998e3b61f3bad,0x5fad60fad79f60f3,0xb2c3b993b3b993be,0x3b18f3314141e2ca,0xab3ab2cabab22c29,0xdfab3ab32cab2c3,0xc2c4b2cdcf5f4bd5,0x2cabab3358f2c4bd,0x1414ab11ab168fab,0xe22c2c331e2cab2c,0x2c4bdcab2c3b92c0,0xfab2c0e1abab33dc,0xc3abab3bad2cab78,0xd4bab306fab3ab32,0xe13b2c3b2cababa,0x4b2c9bf4b2c0e1ac,0xb5e31af2c95f2c4b,0xe10e3b28f3b3b1e4,0x2e4b06f5e34b7e30,0x62f0b4af5cf0b4cf,0x5afbc0b88f9c0b8d,0xb4b0b1e4b0b16f4b,0xd0e0b9c8d9c8d0b4,0x371df21fad8da5f8,0xf9cbc4bbc9c4b21f,0x4b21fbc9ce5fbc48,0xad4bf5f4b21f9c4b,0x1f4b21f4b4b4cf4b,0x5c21f21f4b4b21f2,0x6d2e7f5b60250050,0x1fcdf90df26f18f,0x5ccd01f50f5d31f,0xd74f64f3b3b5b605,0x4f5d3b5d3b31f5d5,0xbd3b3b5d5d31f5de,0xc5d0d7c0d5d0cbd,0x5b5d8bb5f8b5d5b6,0xd3bbdbd3b5d775d6,0xdf5d5d64f26f5d5,0xeb03b3b5d5d98fc9,0x9c0ecdeb09c0eb9c,0xc0e59c0dd0e9c09f,0x69c0c9cfbfb9c009,0xcc5f0e9c5b0c9c0e,0xfcd9c9c48f53f0e9,0xaf98f3a0df9c9c74,0xb602500505c0e9ce,0xfcd94f84f3b923b5,0x3b93b93b0e93b901,0xe3b993b1b3b1b99,0xc0dc9f0c993b3b5d,0x8b8b5b0c0c79f0d7,0x79f3b84f3b993b5b,0xf6b2a0dfcdb4f36f,0x8feb09c9cb4f6bb4,0xcbccdcdeb0cd0eba,0xc0559c5009c3d3db,0xbc0c0ceaf0e62af0,0xfbc54f9c9cbc3d3d,0xfeafcd94feafbce5,0xf4ab3ab4b01f0336,0xdf7b32c3a2c590d,0xc0da3a8a0dfa2cd5,0xfa11a1a11a5b2ea7,0xa6cf9a0dfa984f26,0xb60550054b0eba3a,0xcf94ff5f0b8dd5f5,0xbabb4caebbb7d0b6,0xaa5acba7badc0bab,0x9b9baa2b2baa0a50,0x2c2c58f2c7ba7baa,0xb380df30aa01f01f,0x2fab3dc0b4293ab4,0xb0b030b5cbcb533d,0xb3ab30550e04b0eb,0xf33ab3ab330b2e32,0xf34d4d0bdc333b01,0x11d2f3e380f3590d,0xd7c0dd9f33aa3393,0x6f4b3b64f5b5b4b0,0xb6500eb50fba0df4,0xe0b46fcd74f4b4b5,0xb0b21f0b4b0b4b0,0x2b7d9b8cf7cf7d9b,0xc1d1d0c1e4b2e7d,0x4b5b8b8b5b00f00f,0x8f51f51f4b00f00f,0xeb0b0b46f6cf36f9,0x5cf0b7dbb091df9c,0xededeb8d8dbb0b0b,0xbcdebeb8d0b0beb,0x1df0b8d7d1cf7d8d,0xd3af0b0b8ddc8d19,0xa8f9c8d8d4af9cf8,0xeebecaeeb7cfb8f,0xeb0b8d0b8d5eebec,0x1df0b0b08f0b0b1e,0xd591df0b00feeb49,0xebbb1eeb0b8cf7d7,0x9c0bebbb0bbbeb9c,0x9cfbfb9c0b9ccd0b,0xe2b7d9b05500b0b,0x2e0b9c0b9c9b9b0b,0xbeaf0e9c0b0b88f,0xb091dfebbb7d0b7d,0xd0b9c0bebbb0bbbe,0xb6bb4fb4f6b0bbcc,0xb0e2b7d9b05500b0,0xb5af2e0bbc9b9b0,0xbbbeb7d0beaf9c0b,0xb8d0b9b2bbbeb4cb,0xbbbeb7d0b7d16f0,0xe218187d4b4b9b2b,0xdb7b0e82db1e27b0,0xbdb1ecbbbbec4884,0xacac7b0e6c7bac1d,0x691df7b7b299227b,0x6bfbfb6b2b0df56f,0x4c3d60c56ffbfb4c,0xb2884e26d228284b,0xb290dbdb06b5c5c6,0xb1b1b31f8c68c6d1,0x26af891df6d31f23,0x65b70f2231f92292,0x93b23b9fd9d9de7f,0xd9deb0eb022c8f72,0xdd2b0df3b0dfe0f9,0xfbfbdd05509c9cdd,0xc66dd65b0cdd6af,0xcbcddddc5f9cdd9c,0xddfd3d3dddfdb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w207,w20,w4,w5,w126,w129,w189],[w137,w136,w20,w4,w5,w126,w189],[w136,w20,w4,w6,w5,w126,w147,w189],[w20,w4,w253,w5,w32,w126,w189],[w4,w260,w5,w32,w126,w195],[w197,w4,w260,w5,w32,w126],[w4,w6,w5,w145,w32,w126,w195],[w197,w4,w6,w5,w145,w32,w126],[w300,w4,w6,w5,w145,w32,w126],[w146,w4,w6,w184,w5,w32,w126],[w301,w4,w6,w5,w32,w126],[w4,w161,w5,w32,w126,w129,w189],[w261,w4,w5,w32,w126,w129,w189],[w137,w261,w4,w5,w32,w126,w189],[w136,w4,w6,w161,w5,w126,w189],[w136,w261,w4,w6,w5,w126,w189],[w4,w6,w5,w148,w149,w126,w189],[w4,w6,w5,w148,w32,w126,w302],[w4,w6,w5,w148,w32,w126,w195],[w4,w303,w5,w148,w32,w126,w189],[w262,w4,w5,w148,w32,w126,w189],[w4,w5,w148,w32,w126,w129,w189],[w137,w4,w5,w148,w32,w126,w189],[w197,w4,w6,w5,w148,w32,w126],[w196,w4,w6,w5,w148,w32,w126],[w136,w4,w6,w5,w148,w126,w189],[w4,w6,w304,w5,w149,w126,w189],[w4,w304,w5,w32,w126,w129,w189],[w136,w4,w6,w304,w5,w126,w189],[w4,w6,w5,w149,w126,w302],[w197,w150,w4,w6,w5,w149,w126],[w4,w6,w5,w149,w126,w195],[w197,w4,w6,w5,w149,w126],[w150,w137,w4,w5,w32,w126,w195],[w150,w4,w6,w184,w5,w32,w126],[w150,w136,w4,w6,w5,w126,w195],[w197,w150,w4,w5,w32,w126,w129],[w197,w150,w137,w4,w5,w32,w126],[w150,w137,w136,w4,w5,w189],[w150,w227,w4,w6,w5,w32,w126],[w227,w4,w6,w5,w32,w126],[w197,w150,w136,w4,w6,w5,w126],[w14,w4,w6,w5,w305,w32,w126,w189],[w306,w4,w6,w5,w305,w32,w126,w189],[w307,w4,w6,w5,w32,w126,w189],[w175,w73,w6,w5,w32,w126,w189],[w4,w6,w5,w264,w32,w126],[w136,w4,w6,w5,w9,w126,w195],[w73,w6,w5,w32,w126,w195],[w4,w6,w5,w32,w126,w242,w195],[w136,w14,w4,w6,w5,w126,w195],[w200,w4,w6,w5,w32,w126,w195],[w4,w6,w184,w5,w32,w126,w129],[w136,w4,w6,w5,w126,w129,w195],[w207,w4,w6,w5,w126,w195],[w4,w6,w5,w32,w126,w186],[w4,w5,w32,w126,w129,w147,w195],[w159,w4,w5,w32,w126,w129,w195],[w4,w229,w5,w32,w126,w129,w195],[w200,w4,w5,w32,w126,w129,w195],[w4,w184,w5,w32,w126,w129],[w136,w4,w5,w126,w129,w195],[w207,w4,w5,w126,w129,w195],[w4,w5,w32,w126,w186,w129],[w4,w5,w32,w126,w186],[w137,w4,w5,w32,w126,w147,w195],[w137,w4,w184,w5,w32,w126],[w137,w136,w4,w5,w126,w195],[w4,w6,w5,w308,w32,w126,w195],[w295,w4,w6,w184,w5,w32,w126],[w141,w6,w5,w32,w126,w195],[w4,w5,w278,w32,w126,w195],[w4,w6,w143,w184,w32,w126],[w4,w6,w184,w5,w32,w126,w147],[w136,w4,w6,w5,w126,w147,w195],[w152,w4,w6,w5,w126,w147,w195],[w152,w4,w6,w5,w126,w195],[w4,w6,w5,w32,w126,w206,w147],[w4,w6,w5,w32,w126,w206],[w153,w6,w5,w32,w126,w195]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 345) (nx := stop_x_6) (decHints stop_P 3453 [0x29d9de0ffb5cfb5c,0x7fd288205500e2fd,0x1e2fd277cfcfdfc7,0xf3d0e23dd70dffd,0x1e3d6b3d6b1b0dfe,0xd60f60feb0eb0e0f,0xd003d0e53d0bc0e3,0xe3d0c663d60c0c3,0xb51f3dbcbc1e3dbc,0x4b4cbcd5f65b70f4,0x5005c5c00e2882aa,0xa276fc7bfc777b05,0x4e0f9d7b7b90e2a2,0x71b71b8e7ae46d3e,0xb5bdc0d7bdc1e767,0xc7b6fcfcacf67b67,0xdfcfcdc65bdc5b6d,0xfc6dccfc6fcfc5b0,0xfc5bfc0dfc4e7cc6,0x7bcc7bcc1e75bfc6,0x75bcc6cc5bcc0dcc,0x7b0d7b5b71b71b7e,0x260e5b65b7b67b5b,0x4460e412c2e42c44,0x7b44266271b71b2c,0x7bc91df67b7b5b0d,0xb13ab13c9b9b3c7b,0xb6c6c7b6c6b0df67,0xc5ba2ca2c7b2c667,0xa6671b71b1a1ccac,0xa13c9ba3ca5b0d0e,0xcaca2caa7b2c6613,0xa66fcaa8c1a1ccac,0xa11c2ba1ca5b0d0e,0xf20f7b8c17b661ab,0x10f7b33b8c7b7bac,0x7b7b0e37b7b6b0df,0xb2b1c337b7bc91df,0xe17b0e17b0e11c2,0x667b116617b0e17b,0x2ccc16c16c11667b,0xac2ccc2caccc2ccc,0xcbd02fe12ccc2ccc,0x65b5b0d0d5b5d2c2,0x2c5b2c0d2c5b5b1e,0x9020260e5b65b2c6,0x6b5c5c6b558b3b9,0x51b8c8c1b5885022,0x25e593b8b98b1e,0xe2506b5c5c6b552,0x8c68c6d1b58850cd,0xcd8b6d55991b1b8b,0xaf5eb96d8b98b2e5,0x20024e5db5db5e57,0x1b02506b5c5c6b55,0x551e91b1b90e8cbd,0xbebbb5cb559bd0e9,0x4c00b04b54c0eebb,0xb6bfb6b0b4b50b4c,0x3c1c1c3c05503e5f,0xebbb4c4b0b4c4b55,0xb54cebeb5cbebbb,0x50556bfbfb6b4b00,0x3c3c0b0e1c7d3c05,0xb4c0b3e50b0b4c4c,0x453e25525e44c7d0,0xbbbb07b7b55dcdc4,0xb7b2b9b9b7b05500,0x4544eb3e4559b2b2,0x42551e28c28c58c4,0xb1c7b7b8b8b7b554,0xd4d7bab11ab1c2b2,0x2c4554d6c6c7b6c4,0xf4410f0e412c2e4,0x7271b71b7b1b2c41,0x7b8b7b44210f8af2,0x9b9b3c7b7bbcf10f,0xc0df10f7bab1133c,0xa1df7b6c6c7b6c0,0xa22c7b7baa2a2a4f,0x6beba6baa50ea558,0xb8c8caa1b1baa5a5,0xe2aa2a225dba2551,0xacbaedafbaa50ea0,0xbcb79affcaa77aa5,0x66f8b554e202022c,0x2d8f05506b5c5c6b,0xf8c1b1b8b288283b,0xe2522551b68c5a1d,0xf6a1df5db5db5db0,0x8af90901e2557a1d,0xc5c6be8f8b55228b,0xf8c1b1b8b05506b5,0xaaf5eb551b8c8ccc,0xcacc8ba2ca2c7b2c,0xf7a71b71ba1b1a1c,0xc9ba3c8b0eae8f66,0xb2c76f1c0dfa1133,0x1a1ccaccaca2caa7,0x1df9afafcaa8ca8c,0xc2ba1c8b0eaccf5a,0xcbda1dfdcfa11ab1,0x5ebebbb4cbbebeb5,0xb8ba4f4c04c08d8d,0xe5cbcbfb6bfb6b56,0x6f8b0e550f55aaf1,0xc3c3c8b01e5050f7,0x25e43c1c1cda1df1,0xb05500bbbb04452e,0xc9b2b2b7b2b9b9b7,0xe2020557b7b55dcd,0x88205506b5c5c6b6,0x1b68c3b8c1b1b8b2,0xcb0e2522553b8b55,0xc050eeb4cbbebbb5,0xfb6b8b4b8d4b4c04,0xc3c4b05501e5fb6b,0xb4b553c1c1c4b1c3,0x1e21e2b1e204fe44,0xe2b8b2b1e57e2b25,0xccc6e2b1c0e2b1c2,0x1ecc2bcc2bea1dfc,0x7bcc8bcc8b2ecc7b,0xc0d7ccc3c6cc7bcc,0xb3e4667c7c0d1ec,0x2b9b9b2b1e29bae4,0x2b9b9b4e2b27c1e2,0xbfa1df2b7b7c7b0d,0xb2b3c9b2b9b3c2e2,0xb4e2b0b3e2b9b2b9,0xfcc2e2b9b9b2b0e9,0xb7bcc7bcc00fcc00,0xb0dcc7ccc2b9b9b2,0xd2b9b9b2b1d7b7b8,0xd2b9b9b2b0d1e7c0,0xb2b9b3c2b7b7c7b0,0x28af0e21b791b3c9,0x920c0c227c0d223b,0x2920e92299295b92,0xbecf1e69baf9291e,0xf7b38c7b20f8c17,0xb7b0e37b7b0c0df1,0x2b7b1c337b7bbcf7,0x2e11c1c7b2bfa1df,0xe17b7b117b1e17b,0xf7b67c7b11baf30f,0xb5b0e4c2b1df3c0d,0x8ba4f4b0c8b8b0c5,0xdcdc662e5b4c4c4b,0x660e5b4c4c5b8d0b,0x2b1df8b0e6ecf68b,0xe68cfcf8b68c0e6,0x5b5b8b0e65b5b65d,0xc0d7c0c3b8b66f8b,0x1b771b68b60c60d7,0x68b8b5b68b5b0d0d,0xccaf8b68c8b67c0e,0xb78b1b661e968c68,0xc3b8be8f8b5b5b1,0xb990c0c60d7c0d7c,0x95b0d0d68b67c8b8,0xe0503e5f8f1e65b9,0xbe50506e5aaf551,0xecf65b3d9c3d9cbe,0x5bf8f668b5b8b5b6,0xc8bcc8bcc1cc6c11,0x1df7ccccc7bcc2cc,0xd1e15c0df6ccccea,0xe8b0e1cccc0e14d4,0xccc2ccc16c16c111,0xcccac2ccc2caccc2,0x2c2c8b02fe12ccc2,0x8bfcf8b667c7c61d,0x8b2c62c7c2c66caf,0x6b1df0e65c0df62c,0x61c61c6b1df8b61c,0xf600f665b5b60b,0x6f4b0c8b8b0c5b5b,0x1e65b5b600f4b8b7,0xf8f68b665b600f5b,0x6c0df6bbddb898b6,0xc0dffbbda8db8c1b,0xdb9882db8118fc77,0x84ecbbbbecdb110e,0xb292e2ac6c6cac48,0x3390e8240ecbbd9c,0xcb20e45abab449ed,0x23b2ab1e7cbcbbd9,0xb75e2ac77ac77ab2,0x6cab73b9e73b2e7a,0x7bab7bab8c6c8cfc,0xfc3bfc2d7bab7bab,0xd8c0df2dfc3bfc3b,0xc1d7b1df8c0df2d1,0xcbc0c0cbc9b1d9bb,0xc4b0e0c4c1d4c8d9,0xc0c1dbc1d1d0e4b0,0xc1d5b8b8b5bbcbc0,0x1d1c1c1d1c7b1dfb,0x3bae7ae413e41dbc,0xab3ab3ab31e7ab77,0xb4bdcab33ab33ab3,0xab725eabdaf4bdc4,0x8b0e7ab0e71414ab,0x37ab71b8b1b771b7,0xb0e4b33ab1bab1b3,0x3c9b3c4b3c9b1df8,0x6c6c0eab772b8b9b,0xcbc1d4b9bd4f9bab,0xd4b4c0b4c4b4b0c0,0x4b5b0c0c1d4bdaf8,0x4b65b4b4b9b1df8b,0xc4b4b1d9c4b1c1c,0x3e4b1d1d4b0c4b0e,0xc771b7b1e71b4114,0x7b31b1bab3c9b9b3,0x2ab1df3b7b0e6c7b,0x3b3b1e77b770e22c,0x7bbb1df3b7b8b7b7,0xf3bcb1df9c0df7b,0x1b3b1b3b1b3b20f2,0x5e3b17b17b93b3b9,0x63b3b8c68c67c7c6,0xf3b33b33b38c8c0e,0x3b3667c7cdb1df20,0xfbb1df20f7b37b3,0xc2b1c20f1ceb1dfc,0xb8c8cfb1df20f2b1,0xb1d1d8b2e0c65b65,0xc4c8b4c8d9ce1f8,0xc5b0c1d8b1d8b0c,0xb4b8b2e60e5b02f6,0xc6eb1dfcb1df4b8,0xc61c0c1df68b660c,0xb2e72b9b2b9b61c1,0xb2b3c9b2b9b2b9b2,0x1e72b9b2b9b3c2b9,0x2b777c8e74e20b22,0x1df2b0d7c7c0d1e7,0x2f0e22e7275e2bfb,0xcf7ac77ac778e2a,0x77c0e760e70cf0e7,0x740f0e70cf0e760e,0x8b62d7c7c2d7760e,0x1c1df3fcfc33b68b,0x2d0c1df62d6c0f2d,0x81f8c8cfc67cfcfc,0x60d0d5b5b929218f,0xdf5b5b8b8b5b8b5b,0x7c0e6ec0df0e62c1,0xb67c7c0d0c0d660c,0xf68b71b71b668b68,0x8c4c1df68b663c1d,0x228b96d98b2668c6,0xc60d7c0d7c0c5b5b,0x8c8c61b771b68b60,0xd0d5b5b68b3b3b6,0x2e63b8b8b5b68b5b,0xdf68b8b67c65c1df,0x3b2e26d3b22666c1,0x5b0c0d0d0c2e71e2,0x1df3b3b73b5b1b1b,0x78b8b3b68c3b8c7c,0xd3b3b8c1df0e3b1e,0xdf3b773b779c1df9,0xd0d0c771e277ac1,0x1df73b5b1b1b5b0c,0xc1df8c68ccc1dfbc,0x283f2fc1dfec1dfd,0x1df0e73b8b8b770e,0xfc8f2d1df1d1df0d,0x775d1df4d1df3d1d,0x777d1df6d1df773b,0x30f1b350df1b6d3b,0x93f6d6d3b1b3b28f,0x67c7c66d3b28f30f,0x20f20f30f630f6d6,0x8d1df667c7c1e66d,0xf3b20f7c1df3b63b,0xe61e7c6ad1df9d1d,0xc1df3b663b2c1df0,0x2d1df0d1df3b20f8,0xc0f6bd1df0e6c0f6,0x5b0e3bcd1df7c67c,0xf1e65b65b65b65b6,0xd9c65b65b38f2d0d,0xb665bdd48f9ca1fd,0xe61e5b9c8b8b9c5,0x8b8b9c1df5b5c1df,0x2f3e6bd1df65d1df,0x6dd1df0e65b665b0,0xd2d0d1e22e6ed1df,0x76762d0d2d60d2d0,0x4e2f2f222dfcfc0d,0x7c1e70d7c7c0d4e7,0x7c77c7cfcfccd1df,0xd1df7c776fcfc0d7,0x1b778e2a3f222e7f,0x7c7c2d22e7271b77,0x1df0e1df68b8b62d,0x2e1df1e1dffcfc7c,0x2d7d1df2e7ac1df7,0xfc2ddd1df62d6c0f,0x77c2e7c0f7677cfc,0xcf78bfcfc6fd1df,0x6d3cf2b3f6d27677,0x6776d2626d2627c2,0x6c1df3c1df667c7c,0x5e1df4e1df3e1df6,0xd1df0e6c0f66e1df,0xb0cf640f67c67c6e,0x8b1b71b68b67c1e8,0xd5b5b92923b3b66,0x2e63b0e5b8b5b60d,0xd0c0d0c60c7e1df,0xe1df68b668b67c7c,0x8c3b98c68c8c68c8,0xb3b8c3b8c3b8c3b9,0x68c3b7c8c3b3b8c3,0x1b3b1b93b40f0e3b,0x90e3b993b1b93b3b,0xe8c9baf9697c969,0xe7c663b3b667c7c6,0xe638f0e63b3b0e61,0xcc0f602f69e1df0,0xbc0c02f3d0c02f3d,0x60c660c602f6bc0c,0xe0c65b65b65b65b6,0x4f03f3dbc65b65b0,0x5becf0e65b3de5f5,0x65b67e1df65b0e0c,0x65b665b1e69e1df6,0x1b71b1e7141422c6,0xe7b5b0d7b0e76677,0x1b3ab1b3c9b9b3c0,0x6c6c7b6cae1df67b,0x40f3b67b117b667b,0xb2b1c37b7b3363b3,0xb3b1b3b1b8c8c1c2,0xc8c68c68c93b3b91,0xbab33ce413e43e68,0xb3ab33eab265e23a,0xcab33ab33ab3ab3a,0xab35eab65bdc5b6d,0x3ab34e75e21e731e,0xab33ab33ab3ab3ab,0x1dfab0e71b71b3e7,0xeab60e5b65b2e7be,0xe310e3131331e3b5,0xc36c337e67e35e63,0x3e67e362e32b0e36,0xb33c3f37b338b37b,0x7b8c3b2c1df17b17,0xb1e37b67b2e33b8c,0x7b1cce1df4b67b37,0x3de1df7b2b1c2b1c,0x3f4b4b0e65b5b663,0x5b5b4c8b4c8df5fd,0xc8b0c7e1df68b66,0x1df0e5b4b5b0e68b,0xee1df68b664b66ce,0xb0e67b0d61c1c61c,0xc2c2c1e7b2c2c3c7,0xb7c7c8b7b7b8b7c7,0xb7c7c7b7c3e7b0d7,0x2b2b7b2bfe1df7c7,0x9b2b9b2b9b2b9b7b,0x2b3c9b2b9b2b9b2b,0x7b2b9b2b9b3c2b9b,0x8f7b0b7b7b0b7b0b,0xb0e9b0d7b7c7b7b5,0xb0d1e7c0d4b7b7b4,0x1df2b7b7c7b0d3e2,0xe7b37b2c2c7e2bde,0xb7c7b8b7b7b0e8b1,0xb8b67b7b337bab6a,0xb7c7b7b4d0df7b68,0xb6c2eab10ffe1df7,0x7ba6f7bab8b7b1d7,0x8b7b67b7c7bab68f,0xac8b7bac10f7b67b,0xb667c7c6ab7b7bab,0x8b68e1df8b4c1df8,0x7cab7c7bab1d8b1d,0x6cab67bab7b6ab7b,0xe64d0df67b6cab7b,0xb8b67c67c6ee1df0,0xabab33ae413e4aba,0xb3ab33eab23b5e23,0xcab33ab33ab3ab3a,0xab0f1df4bdc4b4bd,0x5e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w4,w6,w5,w154,w126,w195],[w159,w136,w4,w6,w5,w126,w195],[w4,w253,w5,w32,w126,w195],[w4,w6,w5,w254,w32,w126],[w144,w4,w6,w184,w5,w32,w126],[w144,w4,w6,w184,w32,w126],[w4,w6,w184,w5,w32,w126,w266],[w309,w4,w6,w184,w5,w32,w126],[w136,w4,w6,w184,w5,w126],[w136,w4,w6,w156,w5,w126,w195],[w136,w4,w156,w5,w126,w195],[w136,w4,w218,w5,w126,w195],[w136,w4,w6,w5,w157,w126,w195],[w136,w4,w6,w158,w5,w126,w195],[w136,w68,w4,w6,w5,w126,w189],[w4,w203,w6,w5,w9,w32,w126],[w197,w136,w4,w6,w5,w9,w126],[w197,w73,w4,w6,w5,w32,w126],[w136,w73,w4,w6,w5,w126,w189],[w197,w4,w6,w5,w32,w126,w242],[w136,w4,w6,w5,w242,w189],[w14,w4,w203,w6,w5,w32,w126],[w197,w136,w14,w4,w6,w5,w126],[w4,w6,w5,w133,w32,w126,w189],[w197,w122,w4,w6,w5,w32,w126],[w136,w122,w4,w6,w5,w126,w189],[w136,w4,w6,w229,w5,w126,w189],[w200,w4,w6,w5,w32,w126,w247],[w197,w200,w4,w6,w5,w32,w126],[w136,w200,w4,w6,w5,w126,w189],[w4,w203,w6,w5,w32,w126,w129],[w4,w6,w5,w32,w126,w246],[w197,w136,w4,w6,w5,w126,w129],[w197,w207,w4,w6,w5,w126],[w4,w5,w133,w32,w126,w129,w189],[w134,w4,w5,w32,w126,w129,w189],[w122,w4,w229,w5,w32,w126,w189],[w197,w122,w4,w5,w32,w126,w129],[w136,w122,w4,w5,w126,w129,w189],[w274,w4,w5,w135,w126,w129,w189],[w136,w274,w4,w5,w126,w129,w189],[w197,w4,w5,w32,w126,w129,w147],[w197,w159,w4,w5,w32,w126,w129],[w159,w136,w4,w5,w129,w189],[w4,w229,w5,w273,w32,w126,w129,w189],[w200,w4,w229,w5,w32,w126,w189],[w243,w4,w229,w5,w32,w126,w129],[w197,w4,w229,w5,w32,w126,w129],[w4,w229,w5,w135,w126,w129,w189],[w136,w4,w229,w5,w126,w129,w189],[w200,w4,w310,w5,w32,w126,w129,w189],[w311,w200,w4,w5,w32,w126,w129,w189],[w200,w4,w5,w32,w126,w129,w247],[w197,w200,w4,w5,w32,w126,w129],[w136,w200,w4,w5,w126,w129,w189],[w4,w203,w5,w32,w126,w129],[w4,w5,w32,w126,w246,w129],[w197,w136,w4,w5,w126,w129],[w197,w207,w4,w5,w126,w129],[w312,w136,w4,w5,w126,w129],[w137,w151,w4,w5,w32,w126,w189],[w197,w137,w4,w5,w32,w126,w147],[w137,w136,w4,w5,w147,w189],[w137,w153,w4,w5,w32,w126,w189],[w137,w4,w203,w5,w32,w126],[w197,w137,w136,w4,w5,w126],[w4,w6,w5,w313,w32,w126,w189],[w197,w314,w4,w6,w5,w32,w126],[w197,w4,w6,w5,w308,w32,w126],[w295,w4,w203,w6,w5,w32,w126],[w197,w141,w4,w6,w5,w32,w126],[w197,w4,w5,w278,w32,w126],[w315,w4,w6,w5,w32,w147,w189],[w315,w4,w6,w5,w32,w189],[w4,w203,w6,w143,w5,w32,w126],[w152,w151,w4,w6,w5,w126,w189],[w316,w151,w4,w6,w5,w32,w126],[w197,w151,w4,w6,w5,w32,w126],[w136,w151,w4,w6,w5,w126,w189],[w4,w203,w6,w5,w32,w126,w147]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 345) (nx := stop_x_6) (decHints stop_P 3561 [0x9b9b2b31eab31e0b,0xbab1e30d7c7c0d2b,0x1e7c0d2b9b9b2b3a,0x3ab32b39b33e2b0d,0x9b3c2b2b332b33ab,0x2b9b2b9b2b3c9b2b,0x4c4b4b3d0df64b1e,0xb0c0f1df8d4b4c0b,0xc1c664b5b5b0c4b8,0xb64b4b665b5b0e61,0x1e65c1df68b5b5b8,0x21e70e64b5b64b5b,0x71b71bae78e213f2,0xb5b7b0d7b5b1e767,0xb6fcfc1f1df67b67,0xdfcfc5b60e5b65b7,0xb7b10f7b6fcfc5b0,0xbab78f7bb2f7bab3,0x7b0d7bac5b7bac67,0xb7b7bab5b7b67b5b,0xe65b5b0d0d5b3e6a,0xb7b6cab7b6cab5b1,0xb7bab7bab7bab7ba,0x5b5b6abab5b0d0d5,0x7b8c7b117b60e5b6,0xb3b8c7b7b1f1df3b,0x1c2b2b1c37b90f37,0x37b37b0e35b37b33,0xb2e36637b7b3306f,0x7b660e37b0e37b37,0xe67b667b7b17b17b,0xe362b7b2b67b90f1,0xdf10f33b7b10f7b0,0xb67b67b306f7bf50,0x637e633b3b367b67,0x38b38b4e63363363,0x1df17b17b0e310f3,0x7c333b8c3b8c3b8d,0xc36c62e37c6361e3,0x1c2f1df4b6636c36,0x1df10f2b1c2b1c4b,0xf3b68c7b117b333f,0xc6c3363b8c664f1d,0x31c2b2b1c6c63636,0x3b1e310f335b35b3,0xb0e62e363360e366,0xdf5f1df2b0b2b0b2,0xdf2b7f1dfbc2b6f1,0x9f1df2b2b4b2b8f1,0x2f0bbc0e1c4b2b2b,0x3c260df3c0b4b0b1,0xb0b4b3c4b4cff7f,0xb60b4b4cff7f05f,0x4b4bbcbc4b62b1df,0xd1dfeb1df64bbcbc,0xdf60e1c69e1dfbcb,0x64bce1df0e64b2f1,0x2b02f0c2b9b2b9b6,0x4c0b4c2e0b0c2b0c,0xd4f1dd4f1e9b9c0b,0x1d4b1e2b5b665b1d,0x1d3c0c63c4baf1df,0xb1c1c2b1cbf1df2b,0x9b2b9b0e2b5f1df2,0xe2b9b2b9b02f0e2b,0x8f5e0b2b9b2b9b60,0x1df0e9b5b665b0b8,0x1e65b1ddf1df1dcf,0xff1df2bef1df2b5b,0xf1df2b5b665b2e2b,0xf0e2b9b2b9b7e2b6,0x9b0c0e2b9b2b9b02,0xc02f0e0b0c2b9b2b,0x5b665b0b5af1e0b0,0x660cbc0cbc0c0e9b,0xb5b665b3e2b5b60c,0x9b2b9b9e2b7f1df2,0xf0b2b2b62b4b2b4b,0xc9b9b4c0b4c0b16,0x9b9b2b2b661d0c1d,0xc663c2b9f1df5b5b,0xc2b1c002df2bd4f3,0xb4b1e2b0b0e2b1c1,0x4b4c4b62b2b9b4b9,0xb4b4c102df4b0b0b,0xb664b0c1d0c9b9b4,0xc2b3c663c9b9b2b2,0xb0e2b4b5b5b2b1c1,0xb1efbedcbebbbebb,0x4c6b6b4b6bfbfb6,0xc3c1d0e1c8d3c055,0xbbc1d8d8dbcfbfb3,0xccc338c8cbc1d0ec,0xcc1b1b12c1cc13b2,0xc38c1b1b1cc11b1b,0xb2b1c8c8c95d0e38,0xf8c0df2c3b2c61c2,0xd2e0cbc202df202d,0xc0c0cbc9b1d9bbc1,0xb0c4b0c00f1d00fb,0xb8b5b0c0c1d1d0e4,0x6c36c4dcc4d6c5b8,0x71b1e7370e3cc34d,0xc9b9b3c1b111b1b7,0xc4b33775bcc8bcc3,0x2df4b3b0e7bdccc,0xdcbededebbbebbb3,0xc6b6bfbfb6b1efbe,0xe1c8d3c05506b0b4,0xb4b4bfbfb3c3c1d0,0xcb1d4bdaf4b8dcbc,0x73402df302df1dcb,0xc1cc78b36c36c773,0x1b771b78b0e7371c,0xe4ba1ba1b3371b8b,0x9b3c4b3c502df8b0,0xb51eeb772b8b9b3c,0xd0efb1eeb55fbcbf,0x5cbfbfb552debeb2,0x4b2d1e54b9ce3f4b,0xcbfb58b2d4b9b1df,0x5fb5fb0e5fb5fb55,0x2df4b4b8b2d1e5fb,0xc113cc1131e52d50,0x31c32b1c8c8c2c3c,0x37b7b8c8c63402df,0x95d38c38c1b1b993,0xf3c1c3c1c602df4b,0x9f9b0c0c0e4b602d,0xf4b0c0cbc1d4b9ba,0xc0c1d4b302df4b00,0x4b4b502df8b4b5b0,0xd4b0c4b0c1dbc65b,0xadbaa0e4848441d1,0xa448b0df2a8db8db,0xaca15a1ecbbbbeca,0x702dfac6c6ca6cac,0x902dfcccc6c802df,0xca02df0ecc6ccc6c,0xcc1e71b1e7cc7ccc,0xb13c9b9b3c3aa31b,0xc8bcc7bcc0e711b1,0x2df9d0dfbd777bc,0x5cbebeb6bbb6bbbb,0x4b6b50e0cb6b1efb,0xc06b6b04b8d802df,0xbcb3c3c8b0e1c8d3,0x58b8d558db6f5fbf,0xdfcb5ad0df1e5cb,0xbbb5cbb02df8b58d,0xcb5fbfbebeb6bbb6,0x8b4b9c4b4c8d4c4b,0xcbcbfb056b0cb06b,0xb06b6b0fbfb55fb5,0x53c1c1c4b1c3c3c4,0xe7a2e7cc11a4b4b5,0x77aba8ca1ca2b1c0,0xa3b1e7a2c7ba7bac,0xe7d02dfc02df778b,0xe71bcc11a777b2c0,0x1ba3ca9b3c771ba1,0xf8ba3b1e7aa7b31b,0xbbb6bbbe02dfdd0d,0x4c8dfbfbebeb5cb6,0xfb6b50e0cb6b8d4c,0x2df3c0bc0e6b50fb,0x9c9c3c3c8b0e1cd0,0xe5cbfbfb58bcb1df,0x2df8b0e5bced0df1,0x5dcc93b1e98c8ce0,0x1b1e9191cc1a02df,0x91cc1f02df5dcc1b,0xc98c697c95d95d91,0xfc0f2c32c3696998,0x2b1c2b1c5d1c012d,0xe7fd0df78c8c0b5d,0xd7c7c2d3b2c2c3b1,0x2cfc1fc2c68b8b62,0x7fd0df9e7fd0df71,0xb2c62c7c2c2d762e,0xc0f2d7ac77ac72c8,0xcfcfc2c112df62d6,0xe6012df8c8cfc2c2,0x8b61c61c61c0c0c2,0xb2e0c65b65b112df,0xb00fb02df8b1d1d8,0x5b0c1d8b1d8b00f8,0xb4b8b60e5b43f60c,0x2b9b0c0ce02df4b8,0xe70e2b0b2b2b9b2b,0x2e72b9b2b9b1e2b4,0x2b3c9b2b9b2b9b2b,0xb7d0b7d1e73c2b9b,0xd77c5e70d7c7c0d0,0xf2e2828220d7c7c0,0xff4f22312df2212d,0x5506b5c5c6b412d,0xb1bf4f28286d2f6f,0x2df1b68c512df8c1,0xe28b0df22712df61,0xc5c6b22880e23b80,0xb1b3b288205506b5,0x3e23b21b68c3b8c1,0x23b22812df9d3b3b,0x2df0e26d04f2880e,0xdf2722522312df21,0x72250e2c6f0e2912,0x7557a12df0e75588,0xcd12dfc12dfb12df,0xd65d8ce12df5d5d8,0xd1e75d5df12df0e5,0x412df3b77022df75,0x1b5b0c0d0d0c3b5d,0x78b8b5d6d7bd5b1b,0xf9d0df7b12dfbd0e,0xb6b06b07bd77122d,0xb3e0df5ebfbfbebe,0x12df9c712df9cfbf,0xe69c0c59c06b6b08,0xb0e59c49f5b0c8b0,0xf58d0df8b9c9cfbf,0xdf55122df8b5d12d,0xbfb554e0df8b5ad0,0xbfb6b9da0fb0f9df,0xf06b6b56b00fd6bf,0xda0f2d0c0c2dfba0,0xe5fbfbb0fa0f0c62,0xb2da0f0efba0ffd1,0xb70df2d6e0df5fbf,0xfbfb222dffbfb5fb,0xbebeb6b06b00efb5,0xdfbfb7e0df5ebfbf,0x59c06b6b09cdd9cd,0xcdd0c669c65b0c8b,0xdf8b9cfb5fb9c559,0x322df1e5dd8b56e0,0xf63f0e5b8b65b5b6,0xb60d0dbd8b8b5d26,0xf665b5b8b8b5b8b5,0xd0c0d660c7c0e639,0x1b71b8b68b67c7c0,0xb6422df1b8c1b8c7,0x5d8bbd8b8b0e65b5,0xc60d7c0d7c0c5b5b,0x64f3b1b771b68b60,0x8b5b68b5b0d0d68b,0x8b67c6522df1e68b,0xb50e01e59e0df050,0x1e059e01e56b0e56,0x65b1e5bc74ff3fbc,0xb5b3e58b5b65c1df,0x2923e55b522df668,0x4f228bd923b912df,0x550e8db88223b780,0x53b7558873b2273b,0x722df622df9d3b75,0x22df73b0e71b773b,0x2df5d3b3b5dbd3b8,0x8b62d7c7c2d0e7a1,0xd3b1e78b8b73b68c,0xa22df73b77922df9,0x1e71b71b71b0e73b,0x3b5dbd3b822df73b,0xd0c0e7b12df5d3b,0xb73b5b1b1b5b0c0d,0x7b22df9d3b1e78b8,0x9d9db0fa0f9d73b7,0x2dfbd0df5fbfbb0f,0xfb6bfbfb2d9dfbc1,0x9d009d0e6b506bfb,0xc62d9d2d0c0c2dfb,0x9d1efb9d1e5fbfb0,0xc22dffbfb5fb9d2d,0xb6b06b00efb5fbfb,0xcbe0df5ebfbfbebe,0xd12df9c9cdd9cdd9,0xbcfbfb8b9c1df5,0x8b5622df06b6b56b,0xbc0c66922df65b0c,0xf8b622dffb5fb2e5,0x8229bd2921e5b22d,0xd22dfe6f227cc1df,0x775dbdbd5d9bd297,0x3b68c8b62d7c7c2d,0xdfcc1df5d5d1b0e7,0x22df2e73b8b8be22,0x2df3e73b77032dff,0x5dbdbd5d1e7c8f13,0x1b1b5b0c0d0d0c77,0x73b8b8b5d5d73b5b,0x3b77232dfdd0df0e,0xbfbfbebeb6b06b07,0xb9cdddd9cee0df5e,0xdf0019f0e6b50fbf,0x8b0e6032df0c5622,0xf8b5d1df9c9c5b0c,0xbfb5fb622df1e519,0x955ed0df55232df8,0xc966d95d9e2f5d66,0xd9f12df5d95d9697,0x961b95d91b5d6d95,0x9332df5d95d9697c,0x22df667c7c66d95d,0x5d5da22df6422df3,0x32df0e6c0f6132df,0x9532df7c67cc0f64,0x7c7c2d6d5d6d5d0e,0xfc6dfc5d68b8b62d,0xc2d1e7022df76d5d,0x771b768b8b62d7c7,0xf2d1e7822df771b,0xfcfc2d632df62d6c,0xdf78bfcfc63e77c,0xdf665b665b7677fd,0xe65b661e5b0e6432,0xb65b65b65b632df2,0xf38ffe0df1e65b65,0xf5b665bdd98fddc4,0xf0e65bdd8b8b122d,0xf8b8bb22df5b522d,0xdfc2dfc43f66232d,0x7c7cfc532df7cfc0,0xd0d3e70dfc6fc0e7,0x60d2d0d2d0d2d0d2,0x70df5d76762d0d2d,0xd7c7c0dd70df5dd,0x7c2e70d7c7c0d1e7,0x668b2d65beb2d5b7,0x5b2e58b2d62d662d,0xb5beb5beb5beb5b5,0xdd9c38f5eb50efbe,0xe5655fbfb2e5dd9c,0x252db5db1e5fbfb2,0x6b5c5c6b9002e255,0x1b1b20e8c21b0250,0x5732df8b0e25227f,0xb6932df832df5eb5,0x71b68b67c8b8b2e5,0xb9732df84f3b8b1b,0x60e5b8b5b60d0d98,0xc0d0c60ca32df1e,0xe0df0508b67c7c0d,0xfbc1e059e002fe59,0x1e5832df5bc94f14,0xe08b5b67e1df65b,0x3e55ba32df668b5b,0x2901e20e522db5db,0x21b02506b5c5c6b0,0xb2253b21b1b20e8c,0x8c98c553b8b223b8,0x98c98c98c98c98c9,0x93b90e8c6d1e98c9,0xc7c65e91b0e91bae,0x638f663b932df667,0x65b0c660cb32df0e,0xe0c0e6b32df665b6,0xf643f665b0e65b0,0xcbc0c51f0c51f0cc,0x5b65b65b643f6bc0,0x36f51fbc0e0c65b6,0x65b5bf8f0e65b51f,0xe48484465b6a32df,0x44528a8db8dbadb0,0xca0110ecbbbbecaa,0x6c55ac6c6ca6caca,0xc6ccc6cc32dfcccc,0x3aa31b771b1e70ec,0x771b111b3c9b9b3c,0x7b2c0e675bcccc0d,0x71b771a1cca7b2e7,0xa3ca5b0da776771b,0x11cc661b3a1b3c9b,0xc2c36d96cc11cccc,0x3b1e8c1c2b2b1c32,0xd6c6698c68c1b1b9,0x3cc34d6c36c4dcc4,0xcc3c31131b771b6e,0xb11a3c3ccc9b2b9b,0x37b665bcccc0d335,0x36e70e3d32df3366,0x65b5b0d0d5b1e79e,0xb71b3e75e31e75b6,0xa7b3e060e5b65b71,0xe0aa005aa53ab7ba,0x7baab3aa33a5c5c3,0xe05cbcb57b10f10f,0xe03aa35cbcb51e35,0xe31e03aa1e3ab331,0xe31e0a33a331e01,0xb8c331cc10e31cc1,0x33663938cd32df33,0x6633632c31c32b1c,0xe5aa557beb0bb0bb,0xb7b9b05507b007b1,0xb55aa559b9b7b0e2,0xcc6c7b7b57b557b7,0xbcccc36ccc6c8bcc,0x18c558caa7b0ecc8,0x13ab11c2b2b1c1aa,0xdfcccc6c3e5aa55,0x32df0ecc6ccc6c7b,0x11b771baa7b0ecce,0xd13313c9b9b3c1aa,0x732df5dcc8baacc1,0xbbebbbf32df7f0df,0xfb6b0e5dc5cb0eeb,0x3c05504c004b6bfb,0x7f553c3c8b0e1c8d,0x32df1e58b8d558d3,0x7b33f32df8b570f8,0xe32df2ccc32c73f3,0xc32c8b32c12c1cc1,0xf12c1cc17b0df2cc,0xd8c2c8c932df322d,0xd0df0e2c3637c2c5,0x1c2b1c2c1c042df4,0x330b2c2b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w4,w6,w5,w32,w126,w317,w147],[w197,w136,w4,w6,w5,w126,w147],[w197,w152,w4,w6,w5,w126,w147],[w197,w152,w4,w6,w5,w126],[w316,w152,w4,w6,w5,w126],[w153,w4,w6,w5,w154,w126,w189],[w197,w153,w4,w6,w5,w32,w126],[w136,w153,w4,w6,w5,w126,w189],[w197,w4,w6,w5,w154,w126],[w159,w4,w203,w6,w5,w32,w126],[w197,w159,w136,w4,w6,w5,w126],[w197,w155,w4,w6,w5,w32,w126],[w197,w4,w253,w5,w32,w126],[w144,w4,w203,w6,w5,w32,w126],[w136,w4,w203,w6,w5,w126],[w197,w136,w4,w6,w156,w5,w126],[w197,w136,w4,w156,w5,w126],[w197,w136,w4,w218,w5,w126],[w197,w136,w4,w6,w5,w157,w126],[w197,w136,w4,w6,w158,w5,w126],[w136,w318,w4,w6,w5,w126,w189],[w136,w319,w4,w6,w5,w126,w189],[w136,w281,w4,w6,w5,w126,w189],[w136,w4,w237,w6,w5,w126,w189],[w136,w235,w4,w6,w5,w126,w189],[w136,w281,w4,w156,w5,w126,w189],[w136,w259,w4,w156,w5,w126],[w136,w4,w237,w156,w5,w126,w189],[w136,w235,w4,w156,w5,w126,w189],[w136,w4,w320,w156,w5,w126],[w321,w136,w4,w156,w5,w126],[w136,w4,w156,w213,w5,w126],[w136,w322,w4,w6,w5,w126,w189],[w136,w259,w4,w6,w5,w157,w126],[w136,w4,w6,w213,w5,w157,w126],[w136,w272,w4,w6,w5,w126,w189],[w136,w259,w4,w6,w158,w5,w126],[w136,w4,w6,w158,w213,w5,w126]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 345) (nx := stop_x_6) (decHints stop_P 1601 [0xb5b7baa7b2c7ba7b,0xea5ba5ba8baa8b5,0x5baa5ba0e5b1ea2c,0x6042dfaca33a30da,0xb4b0e65b5b662e5b,0xb00ff32df6cf92f4,0xca32df68b6600f8,0x60e5b4b5b68b0c8b,0xd0da2ca2c7b2c4b,0x7baa7ba7b3ca0e6a,0x1ea0da8baa8b7c7c,0xb2b2b9b2b2b9ba7c,0xb9b1e2b0e9b4e2b0,0xa9b2b9b2b9b2b9b2,0xb3c2b9b2b3c9b2ba,0xc7b7baa7b0b7b0b7,0xe7c0d4baa4b0d7b7,0xb0b3e2ba7ca0d0d1,0xbaaae2b9b2baa6e2,0x7b1e51c0e2b1c2b2,0x3a5a5e5aa2e57baa,0x500bbbb003301e53,0xb33551e32b3ab305,0x335533ab3ab55ebe,0xd6c36c4dcc4d6c55,0x1131b771b6e3cc34,0xcc1a8b13c9b9b3c3,0xdf4b3b5dcc8b338b,0x5cb0eebbbebbb142,0x4c06bfbfb6b0e5dc,0xb0e1c8d3c055000b,0xb8d554b4b553c3c8,0xdf8b558b4b0f1df4,0xb7d00fe30b33142,0xd2b9b9b2b1e30b7d,0x9b9b2b1e30d7c7c0,0xc2b5e30d1e7c0d2b,0x13cc1133c9b2b9b3,0xb31c338c33b8ccc1,0xf2e32c31c1c330b2,0x3b422df380f1e380,0xc1c242df4b61e37c,0x65b5b6242df3c1c3,0x4b00f4b4d0df64b6,0xb5b0c4b8b0c142df,0x6f4b665b5b0e64b5,0x5b66522df68b8b64,0x6c33fcccc6c5b64b,0xecc342df0ecc6ccc,0xc1aa11b771baa7b0,0xc0daa31133c9b9b3,0x2cfc0e67b665bccc,0xcfc4e72c6fc442df,0x1e72cfc2cfc2cfc2,0x7b5b7b0d7b7baa7b,0x5b71b71b7e75b7b6,0xe5b65ba6a5ba0da,0x42dfcc2c0e12ccc6,0xc33fcc2c0e12ccc3,0x8c2c2c442df5d2c8,0x5e31c2b2b1c2c2c9,0xb2b4c2b0e632c366,0xb0b0b2b0b2b4c2b0,0xe1c0b2b0b2b0b0b2,0x4cd1f0b4c0b4c0b3,0xc0b4c0b4c60b4c0b,0xc4c0b4c3c0b4c0b4,0xd202df3d4c0b4c63,0x32df012df6602df3,0xf042df66b32df3d4,0xc2b1c2e2b0b6242d,0x9b542df1d2b1c2b1,0xc2b43f0c2b9b2b0e,0xf7d0b7d0b7d0c2b0,0x1da9f9b9b00f7d00,0xf1d4b5b665b1da9f,0xb9b3c0c63c4b642d,0xf5e2b0b2b2b9b2b2,0x2b9b1e2b0e9b742d,0xb9b2b9b43f0e2b9b,0xb7d0b7d0b7d60e2,0xd842df5b665b0b7d,0xb5b1e65b1d942df1,0xb2b9b2b2b9b5b665,0xb1e2b0e9b4e2b0b2,0x2b9b43f0e2b9b2b9,0xc7d0b0c0c0e2b9b,0xc5b665b0b7d0b7d,0xb5b60c660cbc0cbc,0xb2b2e9b2b0b5b665,0x62b4b2b4b9b2b9b2,0x1d0c00f7d00f0e7d,0x3c5b5b9b9b661d0c,0x3c1c2b0b2b2b3c66,0x4b1e2b7d9b9b3c1c,0xf4b62b2b9b4b9b,0x4b0c1d0c7d4b4b7d,0x5b5b3c663c9b9b66,0x4b4c4c2eebbbebbb,0x4c6bfbfb6b0bbbbb,0x4c3c1c1c3c05504c,0xb4c4b3eeb0b4b4c,0xeb0bbb0eebbb4c4b,0xbb0b4c4c0eeb0b0e,0x4c4c6bfbfb6b4bbb,0x3c0b0e1c7d3c0550,0xb3eeb0b0b4c4c3c,0x6bbb6bbb4c7d0b4c,0xcb6b1efbebcbebeb,0xda42df4b6beb0ebb,0xe1c7d3c06b6b04b8,0xbebfbfbcb3c3c0b0,0xecbeb0b0bcbcb8d0,0xbbb6bbb7d0bcbeb0,0xd4c4bfbfb0eebcb6,0xb1d4b9c4bcbeb4c8,0xfbfb6beb0ebbcb6,0xc4b1c3c3c4b06b6b,0xbfbebcbcbfb3c1c1,0xb6bbb6bbb4b4b1ec,0xd4c4c8dfbfb0eebc,0xbfb6beb0ebbcb6b8,0xf3c0019f0e6bcb0f,0x9c3c3c1d0e1cb42d,0xbfbfbeb1daf1df9c,0xbb6bbb642df1d2ec,0xcb0b1efbcb0eeb6b,0xb0d42df9cc42df9c,0x9b0b0e2b7d9b06b6,0xcb9c0b0bfbfbcb9b,0xb1ecbe42df0b0bcb,0xc7e9b7d0bcbcb0b0,0xe9b2b9b9b0c3e9b0,0x1e9bf42df2e9b1d2,0x1d1e5b2e0b2d2d0b,0x5b0e0c0e5b2d1d2d,0xebcbeb6bbb6bbb1e,0xdf0b9c0b9cfbfbeb,0x1dcf1df9c9ccbe42,0x6b6b0fbfbcb052df,0x2b152df2b9b9b1d0,0xb052dfcbcbfb9b2b,0x6bbb842df1d3ecbf,0xfbfbebebcbeb6bbb,0xbcb052df9c0b0b9c,0xb0019f0e6bcb0fbf,0x9b9b1d0e2b252df9,0x52df1ddf1df9c9c,0xb942df1d4ecbfbfb,0xb9b0efb1e9bcb7e9,0xbfbfb0bcb0e9b0b9,0xb9b9b1ecb1e0bcbc,0xcb1e9b352df2e9b2,0xfb0ecbfbcbfbcbfb,0x2b2b9b2b2b9b1ecb,0x1d2e2b0e9b0e2b0b,0xcb0e2b9b2b9b1e2b,0xfbcb0efb2b9b2b9b,0x2ecb0b7d0b7dcbfb,0xfb0ecbfbcbfbcbfb,0xc7e9b0c3e9b1ecb,0x9b0b9b9b0b2d2d0b,0xe5b1e0b1e9b452df,0xd1d2d1d9b1d1e9b1,0xb2b9b9b0e0c0e5b2,0xeebbbebbb1e5b1e9,0xbfbfb6bebebdcdc2,0xd3c05504cbbbb4b6,0xbebeb3c3c0b0e1c7,0xbebeb0b0bebeb8d0,0xb35f9b35f2e9b7d0,0x552df0e9b2b9b5b9,0xb3c9b3c9b3c652df,0xb4c0b752dfda0df9,0xb5b5b2d0c2d0c4c0,0xb3c5b5b3c5b5b9b9,0xb0b5b9b4b9b4b2e9,0xb4c0b9b9b852df9,0x9b5b5b2d0c2d0c4c,0x5b5b9b9b2b2b9b2b,0xbb0eebbb3c5b5b3c,0xdcdc0eeb0b0eeb0b,0x4cbb6bfbfb6bebeb,0xe1c7d3c0550bb0b,0xeb4b4bebeb3c3c0b,0xb0b4b102df4b0beb,0x35f1e9b0b7d0bebe,0xc2b9b5b0e9b35f9b,0x952df4b1e9b3c9b3,0x2d0c2d0c4c0b4c0b,0x3c5b5b3c9b9b5b5b,0xe9b4b1e9b0b5b5b,0x4c0b4c4b5b0e9b4b,0xd0c9b9ba52df9b0b,0xc1c1c3c5b5b2d0c2,0xb9b3c5b5b3c9b9b3,0x5b5b2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 358 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w4,w6,w71,w5,w32,w126,w189],[w26,w4,w6,w5,w32,w126,w189],[w287,w4,w6,w5,w32,w126,w189],[w4,w6,w19,w143,w5,w32,w126,w189],[w144,w4,w6,w19,w5,w32,w126,w189],[w136,w4,w6,w19,w5,w126,w189],[w4,w6,w5,w51,w32,w126,w189],[w4,w6,w116,w5,w32,w126,w189],[w4,w6,w5,w32,w126,w142,w189],[w2,w4,w6,w5,w32,w126,w195],[w2,w4,w6,w143,w5,w32,w126,w189],[w144,w2,w4,w6,w5,w32,w126,w189],[w197,w2,w4,w6,w5,w32,w126],[w136,w2,w4,w6,w5,w126,w189],[w0,w3,w6,w5,w32,w126,w189],[w3,w4,w6,w5,w32,w126,w251,w189],[w4,w6,w5,w32,w126,w251,w189],[w323,w4,w6,w5,w32,w126,w189],[w324,w3,w4,w6,w5,w32,w126,w189],[w3,w4,w6,w5,w32,w126,w252],[w3,w6,w5,w8,w32,w126,w189],[w3,w4,w6,w5,w32,w126,w195],[w3,w4,w5,w32,w126,w129,w189],[w137,w3,w4,w5,w32,w126,w189],[w3,w4,w6,w5,w32,w126,w147,w189],[w144,w3,w4,w6,w5,w32,w126,w189],[w197,w3,w4,w6,w5,w32,w126],[w136,w3,w4,w6,w5,w126,w189],[w6,w5,w8,w32,w126,w195],[w4,w6,w5,w8,w9,w32,w126,w189],[w14,w4,w6,w5,w8,w32,w126,w189],[w13,w4,w5,w32,w126,w189],[w4,w6,w5,w8,w32,w126,w129,w189],[w4,w5,w8,w32,w126,w129,w189],[w137,w4,w5,w8,w32,w126,w189],[w295,w4,w6,w5,w8,w32,w126,w189],[w4,w6,w143,w5,w8,w32,w126,w189],[w4,w6,w5,w8,w32,w126,w147,w189],[w159,w4,w6,w5,w8,w32,w126,w189],[w144,w4,w6,w5,w8,w32,w126,w189],[w298,w4,w6,w5,w32,w126,w189],[w136,w4,w6,w5,w8,w126,w189],[w0,w4,w6,w5,w29,w126,w189],[w4,w6,w5,w29,w126,w189],[w0,w4,w6,w5,w32,w126,w124,w189],[w4,w6,w5,w32,w126,w124,w189],[w299,w4,w6,w5,w32,w126,w189],[w0,w4,w6,w5,w132,w32,w126,w189],[w0,w4,w6,w5,w32,w126,w216],[w0,w20,w6,w5,w32,w126,w189],[w0,w4,w6,w5,w32,w126,w195],[w0,w6,w5,w32,w126,w195],[w0,w4,w5,w32,w126,w129,w189],[w137,w0,w4,w5,w32,w126,w189],[w0,w4,w6,w143,w5,w32,w126,w189],[w0,w4,w6,w5,w32,w126,w147,w189],[w159,w0,w4,w6,w5,w32,w126,w189],[w0,w144,w4,w6,w5,w32,w126,w189],[w197,w0,w4,w6,w5,w32,w126],[w136,w0,w4,w6,w5,w126,w189],[w4,w6,w5,w32,w126,w325,w189],[w20,w4,w6,w5,w32,w126,w129,w189],[w20,w4,w5,w32,w126,w129,w189],[w137,w20,w4,w5,w32,w126,w189],[w295,w20,w4,w6,w5,w32,w126,w189],[w20,w4,w6,w5,w32,w126,w147,w189],[w144,w20,w4,w6,w5,w32,w126,w189],[w136,w20,w4,w6,w5,w126,w189],[w4,w260,w5,w32,w126,w189],[w4,w6,w5,w145,w32,w126,w189],[w326,w4,w6,w5,w32,w126,w189],[w146,w4,w6,w5,w32,w126,w195],[w197,w146,w4,w6,w5,w32,w126],[w4,w5,w32,w126,w172,w129,w189],[w137,w4,w5,w32,w126,w172,w189],[w4,w6,w161,w5,w32,w126,w189],[w261,w4,w6,w5,w32,w126,w189],[w136,w4,w6,w5,w126,w172,w189],[w327,w4,w6,w5,w126,w189],[w150,w4,w6,w5,w148,w32,w126,w189]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 358) (nx := stop_x_7) (decHints stop_P 6121 [0x1db141db1411e818,0xbde8db0e8db802fe,0xfbbb3bb3ecfb5e83,0x6c1ac100e35303ec,0x3fb334b3fbac16c1,0xcb4bfb4e17112f2e,0xb1db146e1b1fedfb,0xca0e8db2e8db841d,0xcb0aecfbbbabb0be,0x6c6c11ac1082f5a5,0x2fe11e8acac716c1,0xe0bafb2e8f0fbe80,0x7132facba22f3ba0,0xedfbcb930dffb4e1,0x841db1db146e142f,0x63f535db3e8dbdb5,0xb5bbbb55ecfb30e5,0xc1ac10e8ecec5fbb,0x2fe11e818ac16c16,0xfbebebfb3e85be80,0x5fb0e5fb1e1711e5,0xe5cb53b5e1e2f5eb,0xdbcbcb61f3b14140,0xecb8db3bdb8cb8,0xb808c4f3bcb8cb80,0x5c0322f3bcbcb33c,0xb553abab3055005c,0xb111bcb3b6beded6,0x114cbcb0e3b55cb1,0xdbdb10f0e8cbdb4,0xfcb10f88088cb0cb,0xcb3b6beded6b5573,0x7b1b1b1d0e110f1b,0x32ecb1d10f0e5cb5,0x5c5c0332facba12f,0xcb53b3abab305500,0x4c4cedcbcb10f1d5,0xbbcb0e6bcb6b6beb,0xebedebcbbbfbcbfb,0xcedeb0c0e6bebed,0xb4c0b2e6bcb1e6b,0x4c0b4c0ccb55cb4c,0xcb3e6bcb6b6b0b0c,0xfcbcbfbb1fcb4e6b,0xcb55fb000ecbfb42,0xb1cfb3ccb0fbe2f5,0xb0ccb55cb3cfb1cc,0xcb5cb0c7d00f00f0,0x1adb47b44a441e85,0x94cb4fb49417bdb4,0xe89db4e898774974,0xa3bafb5e899e8db0,0xecfb7bd1e7acba3b,0x5cb5a09ecabb9bba,0xc6c976c7acac770a,0xdfbcba30dffbac76,0x413db41e85e792fe,0x4fb49434434413db,0xe8db8774ab7494cb,0xb3ecfb5e89de8db0,0xe35303ecfbbb3b,0x76c6c376c7acac77,0x731e71e3fb33fbac,0x5e7d1fedfbcb4bfb,0x544fb494949452e8,0x97415db415db4544,0xe8db0e85be858774,0xbfb1e870e8db5db1,0x1f530e532e5fbebe,0xb55fb55fb7bd1e7e,0xbb5ecfbbb5ec5ecf,0xc7ac2e70e81e7bb5,0xe41b41e1bac76c76,0xe42b43c4ab0e490,0xb44e1b90e490e43c,0x1b15e412e41440e1,0xb0c15e1b73e1b75e,0x2f17b3b7b3b0c0b7,0xb0c0b040df0c1e1a,0x808cbcb555e181f0,0x3b300cb8cb893bcb,0xcb3055005c5c03cb,0x1453bcb533cb0eab,0xbdb8cb8db61f3b14,0x55cb3b0ecb3b8db3,0x111bcb7b6beded6b,0xcbcb3b3b7b55cb1b,0x88cb0cb09cb7b880,0xbdb7b0e8cbdb4114,0xbcb7b6b7bed6b55d,0xcb551b1b7b0e17b1,0x55005c5c03aa3cb,0xcb55b3cbab6abcb3,0xbcb1d0ecb0e7b57b,0x6c1cbcb7b7b5cb57,0xb5e16c16c183f711,0x11e1b5e13e1b11b1,0xb73c730e7bd0e71b,0xb60e7bd0e73c0e72,0x72e1b9e10e1b10e1,0xc7d7b0c0e1b73e1b,0x140df0c7b3b7b3b0,0xbcbbbfb93f7d0c7d,0xbedebedcbfbbbcbe,0xdebed0e6bcb6b6be,0xb0cedeb0c0e6bebe,0x92fcbcbfb6bcb1e6,0xfb550fbd1fcbcbfb,0x1c1ccbcb3cfb0cb5,0xe6b3c3ccbcb1cfb,0xcb0b8d0b8d0e6bcb,0xd0c0b81f0b0ccb55,0xe6bcb6b6bcb2e6b1,0xd7d1d0ccb55cbcb5,0xc0e45cb5cb0c93f7,0xf18e4104fe413e4a,0xd23b5e23aa31e491,0x34da3a3a3a34d114,0xf4bdc4b4bdc4d311,0xe44d114d4d114da1,0xf3e4eb44b4342420,0x344f2f344010f410,0x1331e23b27e4348b,0xe4bdca3f4b0e313,0x114d44b3f10f4bdc,0x4eb43410f424244d,0x15441544544544eb,0x2535238b3496fab4,0xdb582db520e52525,0x33eb3eb33abab382,0x38b3051305135335,0xbb5ec5ec4e5303f3,0x43abab3bb5bb5ec5,0xb6cabac33abab30e,0x48484db1e4ac36ca,0xb4bbbb44ec4344db,0xc44ac4544ecec44b,0x4fe4acac446c46c6,0xe500fe3255e21e30,0xb2e21e45410f5e33,0xdc4b4bdc13313b23,0x342420e44d114d44,0x632e410f0e4045c4,0x1e33b23e4345b344,0x420e491f0e470f4b,0xe42b41c41448c0e,0xc14460e4f2f0e41c,0x5e21e300fe413e4a,0xdc1e1315e31e123b,0x345e1c3f4bdc4b4b,0x343434d3f131e134,0x13aa34d1141e1434,0x123b9a6f2929293e,0x4d1a3a3a3a30e41e,0xf4b4c4b4b4c00fe1,0x741b491f0e45e113,0xe42b43c41441b0e4,0x14460e496f0e43c0,0xab31be413e4640df,0x3ab33e123b5e23ab,0xbdc1e131ab3ab3ab,0x2e25e1b2f4bdc4b4,0x26b25c25c26b26d,0xb0e28280e200e252,0x221b1b1e240f6221,0xf3b9d3b04fe2a6f,0x3b3e270f3b05f3b7,0xf3be3f3b3b350df,0xe2b6f0e70f650df7,0xf23b261f3b3b61f3,0x3bdb4e261f3b3b61,0x3b293b923b2db93b,0x3b3b93b3b93b93b9,0x20e9f0f3b21e90e2,0xb026b3b5c25c3b6b,0x8c3b3b1b203b5253,0xb991b1b3b98c229f,0x9292929292993b23,0x1e3b95e3b61f923b,0xbf0e70f750df70f9,0x3aa93b3b993b3b91,0x35005c5c03353cb,0xb0e390f0e315f7b3,0x5f3ab14143aa7b8,0xb37b1e37b27b293b,0x7bdc2bf4bc6f1e37,0xe349f7b4bdc7b4b,0x6f37b4d11ab14d4d,0xb97b0e27b7b4114d,0x4d33dc7b4bdc37b3,0x3cb3aa4d4d30e1ab,0xe3035005c5c0335,0xb33ab3aa7b5b0e36,0x50df1e37b33b70f7,0xc3ac16c170f4b33f,0x25f1e1ac16c16c1a,0x3731b3136e14d7e1,0xe32b33c30e11b37,0x35e160e303f0e33c,0xb3b1e4b33b1e37e1,0xe3c6f3e30e3be3f3,0xb04fbb4bf3f2e4b0,0xf9c2e0beb4bbb0be,0xc21df4b3bfbc0be6,0x8d0b4b4b0b1e4b0b,0xcb9c6b4bd40dfa1f,0x4b0b0b4b6b9ccb4b,0x3c4b070f54b5a3f0,0xf4b1c4b1c1cc3f4b,0xb8d0b8d3c3c260d,0x8d0b4ba1f8d13f0e,0xb4bb2f4b0b0b8d0b,0xbc4bbc9c4b260df0,0x4b0b9c1bfbcb6f9c,0x4b70f4b2bf4b0b4b,0xb4bf3f4b4b260df,0x3e1ab93bab0b4b4b,0x9e21df45f94c90b9,0xbab191f4e1f6f4bf,0x16bfab5bfab4cab4,0xc1e1acacde1331df,0x5f0b4c0bc60df4ca,0x413ba4a30ea25e15,0xb0ea22ab3bab21a1,0xea92a38a8db8dbad,0xdbdb1884881dbdb4,0xae60df6bd60dfa6b,0xc1b3b8caa1b1baa5,0x4d4daa3ba3ba0ba4,0x1407fd60df4d11a1,0xc34b3f0f90e3aa41,0x24d114d50f369f34,0xa0e3ab3ab0e32332,0x392828db8db9dba2,0x5f60df6b4b96b332,0xbab8cab8c1b1b395,0x14e827fbe817f4b1,0xb14ffb0b0bfb00fe,0xdffb1e17165fcbc,0xe25e189fedfbcb27,0x921214137f249294,0x28db9db29292245f,0x2922929828db9db8,0x9a3a30e29290e299,0x2905506b5c5c6bbd,0xb1b91218828817bf,0x470df1b40f8c98c1,0x90b20b224c24c75f,0x6f224d11214d4d22,0x292926d6d96d922a,0x6d926d0e247f2929,0xe26d96d2e21df6d,0x24f50f71ffdfd71f,0xf999f228bf50f34f,0x5c96b6d96dbdbd31,0x956d5906d6b95c6d,0x2541df441df6d6d0,0x1b1b6d96d9886d28,0xf71f1b940f66d969,0x1f57ffd71ffd470d,0xbd99bffd22470df7,0xd231f99bdbd2e9bd,0xb0e9db9db6e926db,0xb3e96d5e967f0e9d,0x9f0f2e94bf01fe93,0xb62f3b23f3bfaf3b,0x5c96b99bd1e950f3,0x99095959096b95c9,0xb929f8c998c91b1b,0x50f23f50ffaf23f1,0xa36d2241145e9b9f,0xb25928181128283a,0x90e24d114d924c20,0xb8db9db22f6f9292,0xc6bbd92290e2828d,0x8c1b1b905506b5c5,0x141450f50f1b68c9,0xe3ab3ab0e3d2f33,0xcb3b3b53939c9f32,0xe33b50f14fd2fcb5,0xdaa4c34b3d9fd2f0,0x3a350fad2f34d114,0xab1e3055005c5c03,0xa30ea7b50f4b3ab3,0xab7b1a141d41dfa4,0xbacbaa5a52cab5bf,0xdf0ea2aa962f24fc,0x5c5c03ea50fa380,0xa41a100a055aa00a,0xa90fabaa8b3a1014,0xa4ca4ce41df480df,0x1a14d4daa30ba0ba,0xf0e3932341144d1,0x4c4c330b4b33abf8,0xe380f334d114daa,0xcb5cb53b533ab3ab,0x4b80f33b34fcb80f,0x5c5c03350faa33,0x5f4b3ab3ab1e3055,0x7f2aabbf4a0e1a48,0x11011a440aa99aa7,0xa4d3a4ca0ba33faa,0xba30ea7b4d4da0e1,0xa86fa52cab6bfab7,0x2ea50f50f65facba,0xaa00a05c5c0aa50f,0xfa6abaa5b3a087f5,0xbdb5542e14150f50,0x33f505db5885585d,0xbb5bbbb55ec50545,0xc16c1ac1e1ecec55,0xc1e1be506fe1ac16,0x4d187f2e54cebeb4,0xb5e1cbf5eb3e51e1,0xceb4cbb9e0b4c4c0,0xf00f1e4ceb0bbb4,0xf0b0b4c0b4c0b4c0,0xe0b4c0b4c0b0b13,0xc55f0b0b0e4c0b4c,0x7f3d07f3d0b4c0b4,0xb4ccb4c6b0b6b0b1,0xf75f3d89f0bcb0b6,0xf00f4c50fb9f3d57,0x50f0bd40df0b4c00,0xf0b4c50f85fe41df,0xc000b0b4c7d00f00,0xb4c04ccbf50b0b54,0xc1c0b4c1c4c3c3c0,0x44c00f00f4c3c4c1,0x11f440b4420e423e,0x1e45c0e4e9f0e4ec,0x4e80df9b1e4f9f2b,0xfe80df8e4751df7e,0xe2dbf6e2aa21e497,0xca95fa01fa0badc2,0xfdcaa7fccae80df2,0xcccdcb7f0bdc0ba5,0x424242ccccc2c2cd,0x45c45c41ebb0b40b,0xfe80df9b4e51df2b,0xb3e5c1ebb209f209,0xb1e5c1ebb9b2b2b9,0xb9bebf2b2be80df9,0x2420e41e5c5ebb0b,0xeb44e9f01f4480f4,0x80f440cd4cd3e4eb,0xaf0e48b8b44061df,0xe244fbf261df4e40,0xb5f1313aa2e2c7f0,0x1f2afdc44f1afd7f,0xd442cf1cf0bdc0b1,0xf480f424244d114,0x544544544eb4eb48,0x8b8b4e7f8b415441,0x5c5f522525252525,0x52582db582db5225,0x51505d5f2e51eeb2,0xc4e58b3af1e8b150,0xbb5bb5ec5bb5ec5e,0x56c5ac2e50e41eeb,0xb48484db1e4ac56c,0x4bbbb44ec433f44d,0x44ac4544ecec44bb,0xfe4acac446c46c6c,0xbadc2e256e2aa204,0x54fcca8b2ca5a5ae,0x41e52cdcccdc3e5a,0xc445cd4d2f42420e,0x62e4cd0e400445c5,0x4e4f7f0e45b5b446,0x2f0fcd2e24408fad,0x371dfaa13132cd1e,0xbcd0b11fdccd18f,0xdcd4d114d44dcb7f,0x1c41448c0e423e4c,0xe41c1c1e4f9f2b44,0x4ac14460e4061df0,0xaab1e491f18e417e,0xaab1e1228f5e2aba,0xc1e14d1aabaabaab,0x6e148f7ddc7d72fd,0xb40e12424d3f13cf,0x40af44b4c4751df4,0xe41e14d14114f7f,0x92939aa33191fce1,0x3a31e123b9e5f292,0xc1e14d1a33f5fa3a,0x45e158f4b4c4b4b4,0xc41441b0e4741b1e,0xc3c1e4e51df2b443,0xdf14460e4e7f0e43,0x111e410e410e4840,0x410e410e410e4144,0xf5e2ab22ab14410e,0xabdcab7bab3e1268,0xfdc1e178f17bab7b,0x245e106f0bdc0b72,0xf4b497f72f40e124,0x4cf91f08f4fbf472,0x23b24bab3b2ab91f,0x1f3b24af3b5cf23b,0xb4bab4bab91f2119,0x1116fab5afab88fa,0xf4b72f72f4bab91f,0x1191f4b114b26f72,0xc5c226b26d2e291f,0xf522026b6b225c25,0xe28280e2001e2c5,0x21b1b1e240f6221b,0xe25cfe4fee2e5f3e,0x64fcdcd01f01fcd1,0xa0df31f3e2cd74f,0xa0dfcd31f98f5d5d,0x5d31f3e284f0ecd2,0xd5d31f2f0f231f5d,0x9f0ff0fdb4e231f5,0x3b93b92992f0f2db,0xe2f0ff0f9f0ff0f9,0xf6b20e93b3b21e90,0x9fcd5c25c5cdbf01,0xcd525c7f026b6b0,0x8c229f8c28f3b1b2,0x1e93b21b1b4a0df9,0xb68f92929292923b,0xf3b4a0df93b24af3,0x9cd3b94f3bcd3b01,0xfcd936f3b3b4a0df,0x993b3b9a8f0ecd09,0x6cf5cbcb53393b3b,0xe5c01f03d2fabf3,0xe3ab3ab30550e04b,0xab3ab33d2f314141,0xd3b33f0f392320e3,0x14daadc34b0e33bc,0x37a0df33a3cda4d1,0xa0aa5acba3acd4b3,0x400aa55a0e0a0e5c,0xfabaa1014a41a140,0x4f5fa7baa8b3aa90,0xab88fab7b1a1414a,0x1fa2aa994f64f2c,0xba0df46f2c4eacda,0xcfa0baa11fadc7cf,0xf34d11a14d4daa38,0x393234114d9f091d,0x11fdc33191df4b1e,0x5cbcb5334d114daa,0xe04b0e5c95f0380f,0x80f2e3ab3ab30550,0xb3b74f33ab3ab0e3,0xf4b9cf1e3cdaa334,0x3a1014a41a1404b8,0xe0a0e5ca0aa5acba,0xa6abaa00aad5f5a0,0x22aa44a0e1a45b3a,0x3adca0b0eaf0f9aa,0xa7baa4d4da0e1a4d,0xca0df2cab5afab7b,0xdf2cacd0eacdcda,0xe14d4d11cdcdaa8a,0xba136e14d4e191f4,0x3ca0e11b3b7a75d1,0xf4b2baebf2ba7f7d,0xfa3afd7f6a3c3c72,0xbd3ae132e1618f54,0xd3b4b7d7d4b3bdaa,0x3a3a35d36f3b98f5,0x7d72f4ba9cf346fa,0x1dfbb0b491df7d4b,0xbb0b56f691dfeb59,0xf9c2e0beb8dbbb7f,0x8f0b6afb4f0b891d,0xb11f11fcdacf0bc,0x6b8d160dfa1f8d1e,0xe0b6b9ccb8dcb9c,0xc0b0cd58d544f08d,0xb1c7d1c1c48f7d3,0xb8d0b8d3c3cd40df,0xb8d58f1e0ba1f8d0,0x26f21f06f0e0b8d0,0xcb4fd40df0b21f0b,0x4f84f9cb4f9cb4f9,0xcd0b7d7d0b9ca8fb,0xdd40df0bcdb8f7cf,0x7d7d0b0b491df7d7,0x35e140e1401fe10b,0x185db585db8e5355,0x335335337b37b31e,0xc4e51e14d1054305,0xbb5bb5ec5bb5ec5e,0x6c116c1acac4dbe1,0x2882dbdb929ac16c,0xb5c5c6b22dbdb988,0x7b88188212105506,0x8c98c1b1b9c91df2,0x214142292e21b40f,0xe299292292929292,0xdf3b97b32329290,0xb20b224c24c7af1b,0xd94d11214d4d2290,0x5c95c9d6b90e26d6,0xd906d5956d096b9d,0xb1b6d98af6d82826,0x9221b940f66d9691,0x292929292e5f226d,0xd3b9d3b6d926d92e,0xf223be0f3bbcf3b9,0xd96d3b3b31f90a1d,0x4fe0f9de0f1b0df9,0x99affd221b0df9da,0x31f993b3b2e93b3b,0xe9db0e9db926d3b2,0x5c96b93b6e96d02f,0x99095959096b95c9,0xb929f8c998c91b1b,0x1e95e3bbe93b3e91,0xfe0f2b0df60f93b,0x7b28185e966fe0f6,0x36d2241141128285,0x114d924c20b2327b,0x5c6b22db88db294d,0x98c1b1b905506b5c,0xf3b994e2921b68c,0x5c03353cb3aae0fe,0xb33d6f7b3035005c,0xf5fa7ba3390f0e38,0x7b293bbcf3ab1414,0xf4b337b37b1e37b2,0x7b4b7b7b4c7b4cd8,0x4d11ab14d4d0e30b,0xf27b7b411415f37b,0x4b7b37b997b25a1d,0x4d30e1ab4d334c7b,0x5c5c03353cb3aa4d,0xa3360e35b3303500,0xe37b33be0f3aba7b,0xbeb0bbb4ce0f4b1,0x4e0b4c4c0beb4cbb,0x4b4b1e4c4b0b0b4b,0xcb0b6b4c0b0b4c4c,0x60df0b4b6b0bcb4c,0xb4c00b54c50b04c1,0xc1c0b4c1c4c3c3c0,0xb4b4c0b4c0b3c4c1,0xb4c0b58f0e0b4c0,0xbc4b0b4c4c0b0e4c,0x6f3da4f7af3d4b3d,0x8f4b4c4b4b4ce0f6,0x7d4b4b0b4ce0f4bd,0x6d41e84c4b4b4c4c,0x1df74040404046d4,0x2e8db8db7e87746a,0x73e077a1df1e75e0,0xa447b44a4424245e,0x640404040417b441,0x8b0df7b0df2c4e8f,0x2dba8adb8b0df2aa,0xc9e00e42622c7e08,0xec0accf2ca7b0df2,0xc12e010ec0bb0bb0,0xf2c6caacac7b0df2,0x1344be0aca6c6caa,0xe4db38383db34413,0x10ec0bb0bb0ec00,0x6c336c3acac3312e,0x43443442424ac36c,0x3e34ab340404040,0xe4be03e39e01e37e,0x1b1e46a1df7441b1,0x3c4ab0e4e8f0e41b,0xdf1441443c0e42b4,0xe416e412e41445b0,0xd7bdc3e1269e213,0x1e176f17b67b5bdc,0x16c6e165bdc5b6dc,0x4dbe16c16c1dcf61,0xa1df7661bcc168e1,0xf7b3cc1b1b667cc7,0x2b5b3ccc37b6cccc,0x11601fe13c5b2bcc,0x5b0d0d5b5d7b7bbd,0xb7b0d7b5b5b1e65b,0x9260e5b65b7b67b5,0x250e2522e027e092,0x1df5055e08b926d9,0xb95225ea1df2e5da,0xe0bb0df0e096d668,0xc5c006b0e06b06b3,0x1e050023e05c2e05,0xe51b5db58282db5,0xc007e52552551b56,0xe5db585db5051e05,0xe03e92e057e01e93,0xd1e9fa1df2e53b55,0x6b0e06b06b4e09b,0x51b51e053e05c5c0,0x40e142e11b58c58c,0x383db383db304fe1,0xa1df55cb5cb5351e,0xb3bb3ec34e153b5d,0x1ac103435303ec3b,0x10e353e3ac16c16c,0xeb554b4c2e14d14d,0xcbdba42e146e1baf,0xbb0beca0e1db58a8,0xcd4a550aec4cbba,0xc4d16c16c6c11ac1,0x5cb5aa5506fe1aca,0x1df5ea1df55cb5cb,0x5acda0ba4c1e15fa,0xdf4c2e14d14d1a0e,0xfe05e1ecfeb55cb0,0xb1e51e0eb0df503,0xc5b2e051e04c0b4c,0x53e01e50b5b4c0b4,0xaf51e03e56b0e56b,0xb7d660b5becf2e5b,0x1c51c53c51e05005,0xbec0ebbecaebb3c5,0xc0cb5cb500fe11eb,0x4d105c5c01e101e5,0xb47b3e42420e45e1,0xfeb442b1dfeb4437,0xc44fcf8b4454fb0d,0x24451e4eb3e433f2,0xc07b7b554453e255,0xb14d4d7b011005c5,0x554d117]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w4,w6,w5,w148,w32,w126,w189],[w150,w4,w6,w304,w5,w32,w126,w189],[w4,w6,w304,w5,w32,w126,w189],[w150,w4,w6,w5,w149,w126,w189],[w4,w6,w5,w149,w126,w189],[w150,w4,w6,w5,w32,w126,w302],[w150,w4,w6,w5,w32,w126,w195],[w150,w4,w5,w32,w126,w129,w189],[w150,w137,w4,w5,w32,w126,w189],[w197,w150,w4,w6,w5,w32,w126],[w150,w136,w4,w6,w5,w126,w189],[w4,w328,w5,w32,w126,w189],[w4,w6,w5,w305,w32,w126,w189],[w162,w4,w6,w5,w32,w126,w189],[w175,w4,w6,w5,w9,w32,w126,w189],[w14,w175,w4,w6,w5,w32,w126,w189],[w4,w6,w5,w9,w32,w126,w195],[w14,w4,w6,w5,w32,w126,w195],[w4,w6,w5,w32,w126,w129,w195],[w4,w5,w32,w126,w129,w195],[w137,w4,w5,w32,w126,w195],[w295,w4,w6,w5,w32,w126,w195],[w4,w6,w143,w5,w32,w126,w195],[w4,w6,w5,w32,w126,w147,w195],[w159,w4,w6,w5,w32,w126,w195],[w144,w4,w6,w5,w32,w126,w195],[w4,w6,w184,w5,w32,w126],[w136,w4,w6,w5,w126,w195],[w68,w4,w6,w5,w32,w126,w189],[w144,w4,w6,w5,w9,w32,w126,w189],[w197,w4,w6,w5,w9,w32,w126],[w329,w4,w6,w5,w32,w126,w189],[w136,w4,w6,w5,w9,w126,w189],[w73,w4,w6,w5,w32,w126,w189],[w4,w6,w5,w32,w126,w242,w189],[w144,w14,w4,w6,w5,w32,w126,w189],[w197,w14,w4,w6,w5,w32,w126],[w136,w14,w4,w6,w5,w126,w189],[w122,w4,w6,w5,w32,w126,w189],[w4,w6,w229,w5,w32,w126,w189],[w200,w4,w6,w5,w32,w126,w189],[w197,w4,w6,w5,w32,w126,w129],[w136,w4,w6,w5,w126,w129,w189],[w207,w4,w6,w5,w126,w189],[w122,w4,w5,w32,w126,w129,w189],[w274,w4,w5,w32,w126,w129,w189],[w4,w5,w32,w126,w129,w147,w189],[w159,w4,w5,w32,w126,w129,w189],[w4,w229,w5,w32,w126,w129,w189],[w200,w4,w5,w32,w126,w129,w189],[w197,w4,w5,w32,w126,w129],[w136,w4,w5,w126,w129,w189],[w207,w4,w5,w126,w129,w189],[w312,w4,w5,w32,w126,w129],[w137,w4,w5,w32,w126,w147,w189],[w137,w159,w4,w5,w32,w126,w189],[w197,w137,w4,w5,w32,w126],[w137,w136,w4,w5,w126,w189],[w314,w4,w6,w5,w32,w126,w189],[w4,w6,w5,w308,w32,w126,w189],[w4,w330,w6,w5,w32,w126,w189],[w197,w295,w4,w6,w5,w32,w126],[w141,w4,w6,w5,w32,w126,w189],[w4,w5,w278,w32,w126,w189],[w4,w6,w143,w5,w32,w147,w189],[w197,w4,w6,w143,w5,w32,w126],[w151,w4,w6,w5,w32,w126,w147,w189],[w151,w4,w6,w5,w32,w126,w189],[w331,w4,w6,w5,w32,w126,w147,w189],[w159,w4,w6,w5,w32,w147,w189],[w197,w4,w6,w5,w32,w126,w147],[w136,w4,w6,w5,w126,w147,w189],[w152,w4,w6,w5,w126,w147,w189],[w152,w4,w6,w5,w126,w189],[w316,w4,w6,w5,w32,w126,w147],[w159,w4,w167,w6,w5,w32,w126,w189],[w159,w153,w4,w6,w5,w32,w126,w189],[w153,w4,w6,w5,w32,w126,w189],[w159,w4,w6,w5,w154,w126,w189],[w4,w6,w5,w154,w126,w189]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 358) (nx := stop_x_7) (decHints stop_P 5997 [0x41a447b44a442424,0xf454eb410f417b4,0xa533f2c4caf10f41,0x2dba8adbf8fdb52a,0x1df25252586b1df8,0xeb0e425252daf57b,0xca0e5a50fa380dfa,0xceba9b1df2ca33f2,0xfecabb380dfbbae,0xcac33f2c0a151a05,0xa6c6cab1df2c6caa,0x1dfeb55fb0dfebac,0x8b52c2ceb10f2cbb,0xe433f7b42420e45,0xeb44cb1dfeb2e47b,0xe43344abab44544b,0x4452e24451e4eb3,0x14d4d7b011005c5c,0x24557b7b554d117b,0x3443441344134424,0xab34d2f454eb44b4,0x1e383db383db0e34,0x323b5db1df252525,0xc3bb3bb3ec30e41e,0x3acac3303131303e,0x353e3ac36c6c336c,0x3eb1dfeb554beb6e,0x1df0e420e423e45e,0x4ec044cb1df0e42b,0x1e4fb1df2b1e45c4,0x6e45c7e42c0df9b,0x1e5c01e5c1e23e4,0xb0d05c5c01e5c1e2,0x5c007b0c1dfcccc8,0x245c05c01e5c005c,0x45c41ebb0b40b424,0xc0df9b41c1df2b40,0xb01e5c01ebb25252,0x5c5c01ebb9b2b2b9,0xc1df2b2b2c0df9b0,0xebbec0ebbecbb9b2,0x8c0e423e45c05c01,0x441c4ab0e4fcf0e4,0x441c1c1e4fb1df2b,0xe416e417e4ac1441,0xceb7bdc3e1259e23,0x5e13e51e18b11e5d,0xf0e41b0e4741b1e4,0xdf2b443c4ab0e4ca,0x1441443c3c1e41c1,0x6e412e413e49b0df,0x3e123c1df9e21441,0x17b8b7b6dc7c7bdc,0x64c0dfdc1e14c1df,0xe20e05e15c1df6dc,0xb0db1df0e27b1df0,0x206b6b1e05c05c06,0x221b2db28282db20,0xe01e21b1b1e240f6,0x5b1e25e09e20e026,0x5c8e05b6c1df668b,0x8255db4e21e023e0,0xb552daf5520e0db5,0xb6b1e05c05c06b03,0xc229f8c551b20506,0x2e520e521b1b558,0x92921e5021e05c0,0xb923c1df920e056e,0x97c1df668b95e08,0xf116c15e08c1df5e,0x16c16c1ac1df9c1d,0x78b1bcc168e14dbe,0xb1df7b3cc1b8b7cc,0xf7c3ccc37b54fcc9,0x62bcc2c1df2b0c1d,0x117cce13c3c5c0df,0xc7c61d7b7b8b2e16,0xc1df8b6c1df8b667,0x7b8b7b67b7c7b667,0x50bc1df0e65c0df6,0xb2e56b50e0db0df0,0xb1df0e5bb1df0e56,0x1c51c1c553c5050e,0x8d1e505fe03c3c55,0x65b0e050e00b8d0b,0x2e01e58b5b65c1df,0x51e01e508c1df05,0x2e05bbc1df668b5b,0xb8db7e800fe11e85,0x13e01e1715e04e8d,0xfaa9de140e1401fe,0xc1dfdba8adb9cc1d,0xe14d19e04e17e08d,0xbbb5c0bb0ecec004,0x1acac4d144e0ec0b,0xe13e0ac16c6c116c,0xdb38383db342e146,0xec0bb0bb0ec00e1,0xac16c16c1ac13e04,0xe01e17e01e306fe1,0xb255e13e04e14d19,0x213aa3dbdb90e82d,0x9ed6b3b298818821,0x14141b8c8c1b226b,0xbd925cb2e292e252,0x14d4d2052005c5c0,0xdf92818cbcb4d112,0x420e124112828ec1,0x5c5c050e2fc1df,0xe82db254d114d025,0x6b39cc1df3dbdb90,0x21b8c8c1b226b9ed,0xbcbbd9cb294e250e,0x47ab223b2ab1e1bc,0x1b76e1b5e2174717,0xe1b75e1b73e1b71b,0xbab7bab0cab7bab0,0x3c7ab3b8c8c3bab7,0x73b0e7673c72b0e7,0x6c776c70d1df3b1e,0xf0c1d8c0df0c776c,0xb8c8c0c1d1df8c0d,0x71177473b8c8c3b4,0x1e1b71b2d1df4771,0xdf0e73c0e72b73c7,0x76c76c0e760e73d1,0x231eab31b71e1bab,0x5e1b76e1b73e1b5e,0xc33ab3ab3ab3ab37,0x4b0c4b4b0cab38c8,0xcabab8c8cab4d1df,0xb1b71b70e1bab8c8,0x74717478e245f221,0x70e1b70e1b73e1b1,0xb71b1b75e1b70e1b,0xc7c7c0c70e1b70e1,0x1df2e7ab768b8b60,0x40f8c8c6d1df3b5d,0x7d1df60c6c0f0c3b,0xf72b73c0e73c73c7,0x60e1b68c8c0c8d1d,0x79d1df40f7768c8c,0x1df6d2776c6c776c,0x6d2627c26d5cf2e2,0x67c7c60e1b277262,0xd1df6bd1dfad1df6,0xed1df40fdd1df77c,0xf0e6c0f640f40f66,0xe1df7c77c0f6fd1d,0xdf40f1e60e1b1e60,0x40f672e1df40f1e1,0xe1b40f00fe1b40f7,0x4af68f4bf93b29f2,0x93c1df960c7c90c9,0x1df60c7c7c0c0e1b,0x8c8c4e1df3b63b3e,0xdf60c638f0c3b29f,0x68c8c668c8c0c5e1,0x40f1b71b47171747,0x3c7ab0e76e1df0e7,0xc0e70e1b3c0e72b7,0x2f6f221e1b676c76,0xd0c75e1b7be1b8e,0x7e1df65b665b0c0d,0x65b0c5b60c668c8c,0xb68c8c5b0d8c8c0c,0xab4ab1ab1ab431e3,0xd5b31eab3138e1df,0x1b1e35b665b5b0d0,0xab1bab9e1dfab7ab,0xd0d5b3abab3731b,0xab33eab5b1e65b5b,0x3cab2b32bab3c3ab,0xb6c36cabab36abab,0xeab360eab3ab3aba,0xab33abae1dfab330,0x7b5eab60e5b65bab,0xf7b5bf7bab8b7b1d,0xb8b7b67b7c7bab88,0x8b17b47b17b47b67,0x67c7c6ab7b7bab0e,0x63e1df8bad1df8b6,0x8b78b1b7b77b1b8b,0x7bab90f3babab90f,0xbab6abab7b7cab7c,0xbbe1dfab667b67ba,0xe63d0df6ab90faba,0x3c3d0df3c6ce1df0,0xe1df2b7c3c7b2b7b,0xeab6abab6ee1dfd,0xf10f90f6abab90f6,0x6cab0f1df90ffe1d,0x4390f7b6c6c90fab,0x1df4abab1311abab,0xb31bab737ab1b31f,0xf1df2babab3c3aba,0xabab3c3cabab2b32,0xbab6c36cabab390f,0x631eab38b3b3b8ba,0xab1e368b8b667c7c,0xd1df8b667c7c63ab,0x37cab33eab63b8bb,0x33ab3362eab3abab,0xeab3f1df0e64b6ab,0xb7b47b17b17b47b5,0x1b6677b4f1df7661,0x2b5b3c7b90f67b1b,0xb67b0eab3c5b2b7b,0x1df0e66cab6c6c6a,0xf7bab3b7b10f7b5f,0xb7b0d7bab5af7b6b,0x7b7bab1e5b7b67b5,0xb1e65b5b0d0d5bab,0xbab7bab66abab665,0xfab6abab67babab7,0xb6abab7f1df66f1d,0xabab5b60e5b65b6a,0x2f13b66abab65b0d,0x78fac840dfac131a,0x8f331df113ac116f,0xdf176f1e1c1116f7,0x33b3b333b3b314c1,0xed1df6d1df3b1e1c,0xe6c7e1df4e1df3b,0x9f1df38f1df31e1c,0x3be1dfae1df33e1c,0xdf2e1c7f1df6f1df,0x1df2b0b2b0b2baf1,0xf1df02f2bcf1dfbf,0xcff1df2bef1df2bd,0xb81f0b02f1e1c0e3,0xb26f06f55f0bb2f0,0x2f0e3c65c1df0b60,0xf64d1df02f1d1df0,0xe1df02ffd1df7d1d,0xf1dfce1df63e1c65,0x1e87e1caf1df1c63,0x4db4db0e4db2e8db,0xe4ec4bb4bb4ec41,0xc46c6c44ac400e45,0xe43b443e8acac446,0x7bfb2e83b9e83b8e,0xb1e77bcbcb3bfb3b,0xfedfbcb5d0dffb73,0x8adb2a7ba5e7002d,0x8adbdb0aadbdba0e,0x6baed6bdbdba8808,0xb1b1baa3b8ca1b3a,0xaa86fa52c7b7baa7,0xc5c0aa52eacbcba3,0xa5b3a03b5aa00a05,0x2df2c8ccbcba6aba,0x2c8c8e1b2c3b8c10,0x1e1b2c8c2c8c0c8c,0xd0c10e7173b73aa3,0xe1bbd7bbd7b0c7bb,0x3e1b73e1b71b1b73,0x2b0e73c7a3a3a3a3,0xdf0c773b0e7673c7,0x2df8c0df0c1d8c0,0x8dbdb58421515422,0xfb05db5db505db3e,0xec5fbbb5bbbb55ec,0xc76c76c7ac70e8ec,0xb2ebfb3b23b21e8a,0xe8580e73b775252f,0x2e5fbebebfb3e85b,0x55fb55fb73b1e73b,0xb6b6bebedebed5e7,0xbcbebedebed0e6bc,0xe6bebcbbbfbcbfbb,0xf9c1e6b0cedeb0c0,0xbfb002dfcbbc9c07,0xccb55cb0bcbcbfbc,0x6b1d0c1d1d1df1d0,0xcb6b6bcb6b6bcb3e,0xe1d0ccb55cb7e6b,0xb0e5fb0cb0c202df,0xcb1cfb3c3ccbcb0f,0x5cb5cb3cfb1c1ccb,0x414db4db2e8db1e8,0xec4bb4bb4ec4db0e,0xc6c44ac400e450e4,0x2e43e8acac446c46,0xe4fc1df5e409f443,0xf0f9e81e42d1df70,0x7b3cb3fb37bfb2e8,0xcb09ffb7302df1e7,0xe8585e7402dfedfb,0x52fb2ebfb3269f31,0xd1df771542154252,0xb0e858e851e80e73,0xebfb3e8db5db1e8d,0xb305db3533533fb3,0xe5fb7502df1e705d,0xecfb602df5eb5fb0,0xbb5bb5ecfbbb5ec5,0xc76c7ac2e70e81e7,0x8cbdb2992535ac76,0xeded6b35dbdb3b0e,0xb38cab8cab1b336b,0xc033aa7b310f31b1,0xbcb7b1e3035005c5,0xb1e353cbcba5a33a,0xb6c1bac1b6c1bcbc,0xb338c702df38cac1,0x8c38c38c3e1b71b1,0x302df71710e738c3,0xe72b73c71e1b71b,0x1b60e7502df0e73c,0xc4b4b0c1e31b71e,0xe1b70e1bbd1dbd5d,0xc4b4b0c5e30e1b76,0xebcbbbfb802df4b0,0xebedebedcbfbbbcb,0xedebed0e6bcb6b6b,0xfb0cedeb0c0e6beb,0x2dfcbcbfb0bcbcb,0x5cb50fb1e6bcb6b4,0xfb00cbcb5fb602df,0x6b3ccb1cfb1ccb3c,0xb4b9c17f4b6bcb1e,0x4b4d1df4b0ccb55c,0xcb2e6bcb0e6b1d0c,0x4b1d0ccb55cb4e6b,0x85cb5cb0c802df4b,0x2df0e4db44e8db1e,0x4bb4bb4ec430e490,0x4ac414db4db0e4ec,0xe8acac446c46c6c4,0xf86e456e437f0e44,0x8788ab0df9e8ab0d,0xdffb7d0df7bfb1e,0xb7a02df1e77b558d,0xb02dfebfb57d0dff,0x34313431e83b85e7,0x252fb24bfb321e31,0x8db80e7ab77bd0df,0xe83b7e835e83db2e,0x3ecfbbb3bb3ecfb5,0x7acac7703db3db30,0xb33fbac76c6c376c,0x4bfb731e70e3533f,0xb4a5e7c02dfebfb5,0xb86f4e8db8421a17,0xbbbabb0bfeca0e8d,0xc703bdbadb50aecf,0x776c76c6cd02df7a,0xfb7b2aa221e8acac,0xdf7710f252fb210f,0x86fbe886f80e75d1,0xa0e5a3ba3bafb2e8,0xb50bffb7e02df1e7,0xfbd8c5e7f02dfebf,0x70e1bbd40f8c012d,0x8c0c8c68c2e1b71b,0x76c0e76c76c768c6,0x1b70e1b112df740f,0xc0c3b5dbd3b1b1b7,0x2df768b8b60c7c7,0xe1b70e1b10e717a,0x75e1b70e1b70e1b7,0x8b60c7c7c0c71b1b,0xf0ce02df2e73768b,0xc73c7212df60c6c0,0xb312df72b73c0e73,0x6b06b00e6b1e00e1,0xe6b1e04e6b1e06b,0xc75f9c6b6bcb6bcb,0x5fbb02df51e07af9,0xc67d1df60c0b55fb,0xbcb0e6bcb0e6b8b0,0xbcb0e6b06b6b05e6,0xc02df5051e0cb0e6,0x8b0cf02df55fb5fb,0x1e00e6b0c212df66,0x1c1c551cfb3c3c55,0xec0ebbeccebb3cfb,0x5c00b20b21e81ebb,0x5e80e78d1df7705c,0xdf1e705c5c02e86b,0x12df0e20e82e7312,0x5c26bfb512df0e24,0x2db2db2026bfb5c2,0x1e740f7271b78280,0x22fb0e247f221b1b,0x727723e80e2522fb,0xfb7d0df7d0dffb0e,0x2df88d0df558d0df,0xfb7712df1e71e861,0x8812dfebfb57d0df,0x81e78ab0df81e73e,0xe26d25e85e0df78,0xfb5c25c26bfb226d,0x782802db2db2026b,0x1b740f720e71b1b7,0x522fb22fb0e26d22,0xfb0e72772e8280e2,0xdf556e0dffbfdfd,0x2dffb76d1e71e86e,0x73e8a12dfebfb591,0x4f05f3e81e78981e,0xe522e55e0bcf64f2,0x5b6ad1df65b6d520,0x5b0e03e50057e08b,0xdf0e05bb12df668b,0xe06b06b05c7e09e0,0x50053e05c5c006b0,0x5e585db585db51e0,0x251b540f61e51b1b,0x5c06b1e020e56d5,0x5db50506b6b1e05c,0x1b0e5651b5db5858,0xe053e03b74f34f3b,0xb5b6bd1df65b1e50,0x68b5b3e50e056e08,0xd12df5e05bc12df6,0x23e51e053e05c2e0,0x226d3b226de12df2,0xb2ae0dffb3b228bf,0x8612df8bd0df252f,0xb0e80e7cd1df771e,0xb6bfb5c3b5c9d6bf,0xf80bd0dfdb5db503,0xdf0e71b1b778f12d,0x3b9dfb1b740f7022,0xf4e8bd0df1e53bfb,0xffb7122df1e7f12d,0xe8322dfebfb5222d,0x223e81e783b81e73,0x226d522df6d422df,0xc0bf5c0bf6bfb0e8,0xfdb5db5019f6bfb5,0xdf71b78f12df8019,0x221b1b1e740f7622,0x20bffb0a1df2299f,0x1df771e819f252fb,0xffb0bf0bffb0e7dd,0xe8f12df819f1e519,0x50bffb7722df1e72,0x81e73e8822dfebfb,0x2df6d63e81e7886f,0xf6e60e1b6d40f692,0xde3fa22df40f7740,0xf6d667c7c66d98f6,0xc66d77712df66c1d,0x6c12dfb12df667c7,0xc0f6722df77122df,0x7c77c0f6b22df0e6,0x4e6b5e00e1bc22df,0xa4f84f57fb6f1e0,0x5ba12df55812df1e,0xe01f0df5b6fd1df6,0xdf55322df0d12df1,0x22df661f0df5b822,0xf0df5b1e00e6b5bb,0xc005e5c5d22df651,0x9bf21e786b80e6b5,0xf771e805c5c09af2,0x1e805c5c00e70e1d,0x1e786b87c22df1e7,0xe740f7740f1e73e8,0xb6d26d281b81b1b7,0xcfb1e86252fb27cf,0xffb1e86556fb7c7,0x1b4e8d22dfebfb5c,0xdb5051e05c007e58,0x94f62f3b3e5db585,0xb92e5e22df55e03b,0x57e08b5b63e1df65,0x5bf22df668b5b2e0,0xe06b06b0032df5e0,0x1e053e05c5c006b0,0x29f8c558c51b1b55,0x7e585db0e5db51b5,0xe594e5051e05c00,0x5c05c06b1e0132df,0x8c51b50506b6b1e0,0x65b5e01e3b1b58c5,0x5b0e056e08b5b63b,0xc1e1bbe05b3b668b,0xbbd29f8c232dfbd8,0x68c68c0c8c68c0e1,0x3b36fbd3b40fde1b,0x7c1dfbd60c7c7c0c,0xbf22df60c7c7c0c6,0x332df60c638f0c63,0xb07e6b0f0df06b6b,0x1bf1e00e6b5e01e6,0xc1df1e066fa8fb9f,0xdf0c65e1df60c08,0xdf0c0e0032df002f,0x81e00c332df662f0,0x32df0e4db2e8db1e,0xc4bb4bb4ec430e44,0x44ac4db0e414db4e,0x3e8acac446c46c6c,0x809e83e405e403e4,0xe07532df1e75e02e,0x1a427baa21e85e73,0xe76e1df775e0154a,0x807e8db0e8db4e80,0xc07632df1e79e05e,0x2e0db0ec0bb0bb0e,0xc6c576c7acac77db,0x4313435e73e0ac76,0x7ab775e01e31e813,0xec00e8db2e8db80e,0xb2e0db0ec0bb0bb0,0xbe8ac76c76c7ac7d,0x73e0731e79e02e80,0xdf68c776c7676c6e,0xc0d8c4e1b668c732,0x1710e75b8c68c0c8,0xe740f1b71b532df7,0x2b73c730e7632df0,0xb5dbd3b4e1b3c0e7,0xb5b665b0c0d0d0c3,0xc0d0d0c0e1b78e1,0x65b0c5b60c5b665b,0x10e4db48484db1e4,0xbb4bbbb44ec430e4,0xc400e410e4ecec44,0xacac446c46c6c44a,0xab0e405e404436e4,0x37e032231e48e1df,0x333f0df35e03abab,0x832c9f3be03832df,0x80e79e1df775e01e,0xe87932df1e75e01e,0x55e73e04e8db8db3,0xb1e03aa31e05cbcb,0x33e00e3ab337baa7,0x3001e35aa51e03aa,0x8e0b32dfa32df3e0,0x331e05c2e0a33a33,0xc5e3c32df33aab3a,0xe3bae3ac36c3ac36,0x1e313832df310e31,0xb35b665b5b0d0d5b,0x31b31b3932df3731,0xe65b5b0d0d5b1e37,0x3c0e32b33c1e35b1,0xe5b65b1e363e3633,0x5c5c030031e5aa60,0xfab7b3157b03500,0xa0e5aa558b37bab9,0x7b2520e50e7b4a45,0x557b7b57b0e57beb,0x2df5eb556f0df5dc,0xcc556b0df8b0e5d3,0x48484db1e45e32df,0xbb4ec410e400e4db,0xc410e450e4ec4bb4,0xacac446c46c6c44a,0x456e4d41df2e4244,0xbdc2e2e22df9e26e,0xb7b5570fdc250df7,0xbf32dfcccc6b0df8,0x42dfeb556f0dfdc7,0xa5cc58b8bdcccdc0,0x5005c5c030031e5a,0xb7bab8b37b457b03,0x1a17b55aa55390fa,0x7beb7b3e57b7b5a5,0xc54c557b7b57b0e5,0x14d4d0e50b5eb554,0x5c35c1e05e34d115,0xaa31e51e3ac0e030,0x3ab335aa505c5c03,0x35aa505c5c03aa1e,0xa33a331e01e5c01e,0x335c05c055c05c50,0xf3142df2c3aab3a,0xc38b8b32c32c32c9,0xf90f2c2c32c32c32,0xb7b1d7b9f0df242d,0xb7c7b346faac6f38,0xf32df7b67b8b7b67,0x7c63aa317b54fa1a,0x2df8bb12df8b667c,0x378b1ba7a1b8b6f2,0x6a6a33633a7c37ca,0x6342df0e64d0df0e,0xc3ca2ba3c4d0df3c,0xe3542df442df2b7,0xe51e0bf0df503fe0,0xd8f7cfe41df2bf1,0x65b0b2e5042df51e,0x2e01e58b5b6ce1df,0x6b0e56b50032df05,0x668b5b2e051e03e5,0xc551e05005b342df,0xc3c51c1c551c53c3,0xcec2e05c5c2e08e5,0xc5c07baa7b1e51e5,0xc0b55a5ad32df505,0xa58b2c7bde1df7c2,0x4e5a5a5501e5c05a,0xca8b2c2e055c05c0,0x5c055c5ca442df2,0x552bacf0df9b555c,0xecaebb9ba642df2b,0x5cbcb51ebbec0ebb,0x5c5c00b8cf0b49f,0xdf9b2bee1df2b9b,0x9b01e5c0cb5cb5cf,0xdf9b05c5c09b2b2b,0xc09b542df2b2bcf0,0xc90fab8b2cab5c05,0xabaa90fab5ab5ab2,0x5ab5ab2cab2cab8b,0xbabaaab1e5ac58b5,0xae32df2e5eb7beb7,0x8c8e5abaaab155a1,0xebabebaab558ca5a,0xe56a5aabab5ababa,0x52b51ca2ba1c51c5,0xf111e30eab642df,0xbeb1e35353480f38,0x34d114d534c4c330,0xe533ab3ab5533553,0x5c5c003305cb5cb1,0x51e3eb551e305500,0x380f443180f35533,0x3742dfeb1e35321e,0x1e53e353df0dfdc3,0xb3055005c5c00330,0x3ab5533551e3ab3a,0x553351e3eb5533ab,0x10e4db48484db1e4,0xec4bb4bb4ec400e4,0xc6c44ac410e450e4,0xe422e4acac446c46,0x1f1dfab3e453e432,0x2132df5e232231e4,0xb353dc37b33abab3,0xc3842df33ef0df37,0x3942dfeb55df0dfd,0x30b1e3abab33abab,0x50e350e3742df0e,0x31e55e35c35cec3e,0xab3305c5c01e5c1e,0x1e301e5c01e5c4e3,0xe305c035c2e00e5c,0x5c01e5c005c5c003,0x91df0b35cbcb55c0,0xf2b305c5c01ebb31,0x5cb3ff0df32b2f1d,0x2b2b301e5c01ebb3,0xf0df305c5c01ebb3,0xebbecbb3a42df33f,0x5c05c01ebbec0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w159,w144,w4,w6,w5,w32,w189],[w197,w159,w4,w6,w5,w32,w126],[w159,w136,w4,w6,w5,w126,w189],[w155,w4,w6,w5,w32,w126,w189],[w4,w253,w5,w32,w126,w189],[w197,w144,w4,w6,w5,w32,w126],[w4,w203,w6,w5,w32,w126],[w197,w136,w4,w6,w5,w126],[w136,w4,w332,w6,w5,w126,w189],[w136,w333,w4,w6,w5,w126,w189],[w136,w4,w6,w156,w5,w126,w189],[w136,w4,w156,w5,w126,w189],[w136,w4,w218,w5,w126,w189],[w136,w4,w6,w5,w157,w126,w189],[w136,w4,w6,w158,w5,w126,w189]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 358) (nx := stop_x_7) (decHints stop_P 965 [0x5c2e05e3b32df030,0xcb57e039e01e30e0,0xe3ab331e03aa35cb,0xa331e01e31e03aa1,0x36c3ac36c31e0a33,0x3105fe3b42df33ac,0xb373731b3842df31,0x3a42df2b333c1e31,0xb3b8b90f333c3c1e,0x67c7c639cf1e38b3,0x667c7c61e368b8b6,0x7c3363b8bc12df8b,0xc42df0e64b666e3,0xf0e50b0e5af0df05,0x51e06b2e56b5942d,0xfe03c51c51c53c50,0x4bb8f85f4b1e505,0xb5b63f1df65b051e,0x1e0d12df05001e58,0x668b5b0e050e01e5,0x4db1e41e05bc42df,0x10e433f0e4db4848,0x10e4ec4bb4bb4ec4,0x6c46c6c44ac400e4,0x2e4bbf3e4acac44,0x1e27e01e23e405e4,0xdfcccc0c0df5b5e0,0x277f21e8be07bd42,0x74f1df775e05a1df,0x5e02e8db8db7e80e,0xc5e73e07e42df1e7,0xf42df2c38f0df662,0x35b5b32c32c32c63,0x17b6a2c32c32c32c,0xf7661bad42df7b1a,0xf6a1b1b667ae42d,0x33c5b2ba2b5b3ca9,0xb3aa33b7b10f7b0e,0xa35b7b67b5b7b0d7,0xb1e65b5b0d0d5b3a,0xb65b6336a33a3a35,0xe125f2e10e6c60e5,0xcac0e1ac6e11e1c1,0x2df9102df91e11e1,0x22df012df91e1c70,0x1e1c732df232df99,0xfb42df142dfc32df,0xe1c052df2e1cf42d,0x1c0e3c4e1c052df3,0x52df2b7d2b7d2b1e,0x352df43f2b252df1,0x3c552df2b452df2b,0xdf3f7d93f7d43f0e,0xbc1df7d67d491df7,0x2df43f202df43f6,0xf43fb22df212df68,0xc42df342df66332d,0xebbebbbbbeb3ebb6,0x4ceb4ebb0bbbbeb8,0xb3e04c0b4c0b4ceb,0xc6beb0b9b2b0b2b9,0x2dfeb6b4ccbebcb4,0xb4c752dfebeb4c65,0xc2b3c9bec2e0ec0e,0x3e01eeb3c9b1c2b1,0xb0b9b1e09b2b2b9b,0xebbbbb1e09b7d2b2,0xb4ebb0cebbeb0ebb,0xb6bebcbebcbeb6be,0xe0ec00b0eeb0b0ee,0xb1c1ceb2b3c9bec2,0xb1eeb3c3ceb9b1c2,0x9b2b0b2b9b3e01e0,0xb2b2b9b3e01eeb0b,0x9b7d2b2b0b9b1e09,0xbbbbb6b6b8ebb1e0,0xb0e6b1ebb6b3ebb6,0x852dfcb6b6bcb6bc,0xb9c0bcbcbfbcbfb,0xbf1df2b9b1e00b9c,0xcb0e6b0ebb1d9b2b,0xe6b00e6bcb0e6b,0xdfcb9b0e6b2b0e6b,0xfba52dfcbcbfb952,0xcb9bec2e6bec6bcb,0x1c1ccb2b1cfb3c3c,0xf2b2b1d9b1e03cfb,0xb6b3ebb1e09b152d,0xcbb52df1ebb6b3eb,0xb891df0be6f0bcb,0x9b2bcf1df2b9b1e0,0x52dfcbd52dfc52df,0x52df9b0e6b0e0cbe,0xb1e09b062df2b2bf,0xb252df2b2b162df9,0x6b3ebb6b3ebb1e09,0x6af0b3bf1e6b1ebb,0x2bdf1df2b9b1e00b,0x4e6b03e6b001df9b,0xdf2b2b001df9b1e0,0xbbebdebb1e09b352,0xeeb1ebb0bbbbebbb,0xfeb0bc8f0bc21df1,0xb9b1e00b2eeb262d,0xb362df9b2bef1df2,0xbeb6bebcbeb6b2ee,0xebb9b2b2b9b3e0c,0xdf2b2b462df9b3e0,0xb9bec2e0ec09b452,0xc1ceb2b1c2b3c3ce,0xbbebbbbb1e03c9b1,0xb02ebbeb0ebbeb8e,0x562dfeb0b4eeb1eb,0x1e04bacf0b4bebeb,0x2df9b2bff1df2b9b,0xeb6bebcbeb6beb66,0xb2b2b9b3e01eebcb,0xc9bec2e0ec00ebb9,0x3e03c9b1c2b1c2b3,0x552df2b2b762df9b,0x1e09b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 175 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w4,w6,w19,w5,w32,w126,w189],[w2,w4,w6,w5,w32,w126,w189],[w3,w4,w6,w5,w32,w126,w189],[w4,w6,w5,w8,w32,w126,w189],[w0,w4,w6,w5,w32,w126,w189],[w20,w4,w6,w5,w32,w126,w189],[w146,w4,w6,w5,w32,w126,w189],[w4,w6,w5,w32,w126,w172,w189],[w150,w4,w6,w5,w32,w126,w189],[w175,w4,w6,w5,w32,w126,w189],[w4,w6,w5,w32,w126,w195],[w4,w6,w5,w9,w32,w126,w189],[w14,w4,w6,w5,w32,w126,w189],[w4,w6,w5,w32,w126,w129,w189],[w4,w5,w32,w126,w129,w189],[w137,w4,w5,w32,w126,w189],[w295,w4,w6,w5,w32,w126,w189],[w4,w6,w143,w5,w32,w126,w189],[w4,w6,w5,w32,w126,w147,w189],[w159,w4,w6,w5,w32,w126,w189],[w144,w4,w6,w5,w32,w126,w189],[w197,w4,w6,w5,w32,w126],[w136,w4,w6,w5,w126,w189]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 175) (nx := stop_x_8) (decHints stop_P 1853 [0x1e6b1e12edb81edb,0xdbdb0e1b11b1b1e1,0xe812f84edb87edb8,0x8bb8bb8ec0e8b1f0,0x8ac0e882f0e808ec,0xb22f1e6bac86c86c,0xe6b1b11e1b32fcbc,0x8db81edb5e1b42f2,0xb8ec8e2f0e863f0e,0xe8c4f0e8ec8bb8b,0xc886c86c6c88ac80,0x14140edb80edbaca,0xb73f1b1b14141e6b,0xedb83edb82edb0e1,0xd1fcbcb92f1e6b85,0xa2f2e6b1be1f1e1b,0xdb4640df81f45e1b,0xb4bec40e1db28482,0x93f83f04ec4bbb4b,0xca3f1ac40f2fa1f4,0xcac840df4d6c46c6,0x1181f4b3f0e1414a,0xf1496f1414141414,0xb23b24b33b23840d,0xd114d2c3f3b03f23,0xda6f3d3f34b34b34,0xf4b4d13f11840df4,0x160df4b160df160d,0x14d114d4d114db2f,0x1e105f01fe1b3f3e,0x81db1db1b6f9e3f9,0x94c90b91bf181db1,0x2e149f2bf9c6f15f,0x6f4c0b0b4c1640df,0x2e14d104ff3f25fd,0xe101ec1bb1bb1ec,0xc116c1acac1e1e6f,0xc0b880df4cac16c6,0xdf81f45e13bf0b4,0x40e1db28482db484,0x445fbbc21df11fec,0xdf04ecec11f11fbb,0xc405bff6f44bfe21,0xdf4d6c46c6c6bf1a,0x181f41414acac640,0x414141414331df1e,0xf191f407f91f55f1,0x2f0f2f0f2f0f640d,0x7ff0f69f2f0f2f0f,0x27f1e11f4d114d21,0x640df4d89f65f14f,0xd7bf2e11f4d37f11,0xdb1e14d114d4d114,0xc1840df11db18181,0x75f0e1ec1bb1bb1e,0xc116c1acac1100e1,0xe1331df7e1ac16c6,0x47f94c90b9393b3b,0x4b31e18bf34f924f,0x4d1441df399f34c3,0xb4c0b4b0df4c1e1,0x45b0df045e1541df,0xdbdb008457f800db,0xec467f0049bf004,0x1ac40e1ec0bb4bb,0x414acac006c46c6c,0x110400e141414141,0xb0df9b0df1462f14,0xd114d7e02ab0df2a,0xb9f119b0df4d5e04,0xc9e101100114e04d,0xc0cb5cb5ae100e15,0xb10d9f5c9f5005c5,0x5c5c01e181db181d,0xdf2e1d41df105500,0xdb0df01e14d1e41,0xc1bb1ec1ec1abf0e,0x5b0df2e185f1bb1e,0x4ac16c16c1ac3e1,0xfa1f4db28482db40,0x4cbf87ff6f477fbb,0xbb4f9fbbe9f5cec,0x1ac40e1ececeb0df,0xdf4d6c46c6c751df,0x414141414acac5b0,0xf1401e10415c45c1,0x5c025255b0df1497,0x14d095f5dbf2005c,0xf4d055005c5c04d1,0xb0df04da7f115b0d,0xd1105c110a5f0e0e,0x1181b7f811db1e14,0xf0e1e51df0e1dbdb,0x11ec1bb1bb1ec1eb,0xfe1ac16c16c1ac10,0xaf9061df93e1000,0x1e14d15e01e17e0,0x96f1b73f11b5e13e,0xc1c3c107f55f05f1,0xb0eac197f162f3c1,0xc1c3cfbf1b261df1,0xd7f1bb5fc7f1b3c1,0xf3c1c1c3c3e6c1af,0xe7f6c2cf1cf2af44,0x5f1c3c1c1c3c1e6c,0x3b2e3f21edb5e6cc,0x2cb21e6b12e8d5f8,0x1b261df1b1b061df,0x3edb8dbdb83edb0e,0xfcbcb3b1e6b7edb8,0xb8ec81b54f1e1b3a,0x8f7f0e808ec8bb8b,0x86c6c886c8acac1e,0xe85e1b08f2e6bac,0x1edb8db371df0e81,0xf0e8ec8bb8bb8ec8,0x86c86c8ac800e818,0xb32b6f3db81edbac,0xbf1b1b0af2cb21e6,0xb86edb80edb0e1bf,0x1b28f3cb31e6b4ed,0x1b3cf2e6b1b48f1e,0xf2dbdb8db80edb5e,0xf802501e6b47f215,0xe1bc7f1b1b12e8e5,0x80edb80edb80edb0,0xb8dbdb85edb80edb,0x5501e6b80edb80ed,0xf1e1b58f2e8f5f80,0xc8ec878f2e6b1b68,0x1b06f8bb8ec8bb8e,0xacac881e1b0edb1e,0xf03fac86c6c886c8,0x6b5c5c6b24f69fc6,0x5cf884cf0dbfc9f0,0xdf1b40fb5f40f1b,0x8f4af06b5c5c6b8e,0xe0df1b16f885af08,0xdf6b1b26f40f40f8,0xf0df6b64f06b00f0,0x1b6b5c1b74f5c880,0xdf1b1b040f1b0edb,0xdfdedb898f788e0,0xf17f2bfc3f1edb8e,0x1b095fd9f01e6b34,0x4f01e6b0e1bd7f1b,0x6b1b36f1e1b094f8,0xe810e85e1ba8f2e,0xe88e0dfdb8db6cf,0x8bb8ec87cf0e846f,0x86c8ac80edbec8bb,0xbf249f21edbac86c,0xb1af1b1b1e01e6b8,0x1e6b4edb88edb0e1,0x2e6b1b8cf1e1b1e0,0x3b92f22f3b5e1b0,0xfd6f310091df010e,0xf3ab44fab35e0327,0x191df080db04f0d,0x7e033b3b380db0db,0xec05f0df003abab3,0xc0ac1e0ec0bb0bb0,0x2e09cf2e0ac06c06,0x5be03b8f334f0df3,0x9f14f25fd3f5cbcb,0x491df055005c5c09,0x691dff6f515591df,0xdf8b90f2af90f8b1,0x5c5c0cb5cb58f0,0xb585db5084f54af5,0x1e5c0cb5cb585d,0xdf8b2e056f509cf,0x8b891df90f90f8f,0xdfec06af0e0af0df,0xbb5cec0bb5cecaf0,0xdf55c05c0acfc8f,0x8f0df8b505056f5f,0x6cc91df8b6c5acac,0xf1317afa1f3ac56c,0xdb58385db3bcf8a,0xa4fbb0a1df5cec1e,0xf5ececbf0df0bb5c,0x6c36c3ac38f0df56,0x65ff3f35cbcb5ac3,0xcfab3055005c5c03,0xc035cb35f0df3ab1,0xb3094f588f5005c5,0x56f50e01e5c03aba,0x66f335f0df309af0,0x5c0d8f0e0bf0df03,0xf01010e030ab05c0,0x6a1df800db05a1d,0xc08f0df00dbdb008,0xac1e0ec0bb0bb0e,0x6facac006c06c6c0,0x4fa6f86fd1f32f8,0xcf65b5e0441df89f,0xf3af86f9f0df5b62,0xe05b665b7e028f86,0xdf669f0df5b09af6,0xce8f6c6cbe05b7a1,0x1f11b5e6c0eac4e6,0xc1c3c137f113f1be,0x54f1b1a7f1b9f3c1,0xf1b3c1c1c3c48f1b,0xc3c8cf36f1b26f68,0x66f891dfb8f3c1c1,0xf1c3c1c1c3c7a1df,0xcfbb76fbbaafbbcc,0xbea1df6bbbda1dfd,0xb0eecbafbbfa1dfb,0xba2f42f6b3cbb1cb,0x541df7bf3bfb2f6,0x1cc5f1c3c0a5fabf,0xcf6b08f6b101df3c,0xc0a8f6b64f78f6b3,0xc0d8f6af03c1c1c3,0xc3cccf1c1c101df3,0x3c1c1c3]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 23 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w4,w6,w5,w32,w126,w189]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 23) (nx := stop_x_9) (decHints stop_P 48 [0x22f82fdbb1f12fdb,0xe2f63f1eec42f32f,0xeac92facac73fc4f,0xb1eece1fdbd1fdb0,0xc93f83fdb81fa2fd,0xa3ff2fa1f1eec1ea,0x2eecac96f1eacb3f,0x5eac03f]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xf5c2c200a58282
def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 7) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128662__k13

theorem PEqualNP.Outside.V_meta_128662__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69175507784401538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69175507784401538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128662__k13.upper, PEqualNP.Outside.V_meta_128662__k13.lower⟩
