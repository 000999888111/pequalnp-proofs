import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130309__k13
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xa0a0a0a0a0a0a0a
def w4 : Nat := 0x8888888888888888
def w5 : Nat := 0x2222222222222222
def w6 : Nat := 0xa0a0a0a0a0a0a0a0
def w7 : Nat := 0xeeeeeeeeeeeeeeee
def w8 : Nat := 0xfcfcfcfcfcfcfcfc
def w9 : Nat := 0x3030303030303030
def w10 : Nat := 0xc0c0c0c0c0c0c0c
def w11 : Nat := 0x4444444444444444
def w12 : Nat := 0xc0c0c0c0c0c0c0c0
def w13 : Nat := 0xcececececececece
def w14 : Nat := 0xa8a8a8a8a8a8a8a8
def w15 : Nat := 0xf2f2f2f2f2f2f2f2
def w16 : Nat := 0xd0d0d0d0d0d0d0d0
def w17 : Nat := 0xf4f4f4f4f4f4f4f4
def w18 : Nat := 0xb0b0b0b0b0b0b0b0
def w19 : Nat := 0xecececececececec
def w20 : Nat := 0x4c4c4c4c4c4c4c4c
def w21 : Nat := 0xc8c8c8c8c8c8c8c8
def w22 : Nat := 0x3232323232323232
def w23 : Nat := 0x5050505050505050
def w24 : Nat := 0xeaeaeaeaeaeaeaea
def w25 : Nat := 0x2a2a2a2a2a2a2a2a
def w26 : Nat := 0x5454545454545454
def w27 : Nat := 0xfafafafafafafafa
def w28 : Nat := 0xff00ff00ff00ff00
def w29 : Nat := 0xf0c0f0c0f0c0f0c
def w30 : Nat := 0xffccffccffccffcc
def w31 : Nat := 0x3322332233223322
def w32 : Nat := 0xffaaffaaffaaffaa
def w33 : Nat := 0xcc00cc00cc00cc
def w34 : Nat := 0x30f230f230f230f2
def w35 : Nat := 0xcf00cf00cf00cf00
def w36 : Nat := 0xddd0ddd0ddd0ddd0
def w37 : Nat := 0xf200f200f200f2
def w38 : Nat := 0xfff0fff0fff0fff0
def w39 : Nat := 0xdf00df00df00df00
def w40 : Nat := 0xf200f200f200f200
def w41 : Nat := 0x202020202020202
def w42 : Nat := 0x3300330033003300
def w43 : Nat := 0xdd00dd00dd00dd00
def w44 : Nat := 0x3000300030003000
def w45 : Nat := 0xff30ff30ff30ff30
def w46 : Nat := 0xf000f000f000f0
def w47 : Nat := 0xc0f0c0f0c0f0c0f0
def w48 : Nat := 0xf000f000f000f000
def w49 : Nat := 0xcfcccfcccfcccfcc
def w50 : Nat := 0xfcccfcccfcccfccc
def w51 : Nat := 0x2020202020202020
def w52 : Nat := 0x2200220022002200
def w53 : Nat := 0xf000f000f000f00
def w54 : Nat := 0xfc00fc00fc00fc00
def w55 : Nat := 0x5f005f005f005f00
def w56 : Nat := 0xfa00fa00fa00fa00
def w57 : Nat := 0xffff0000ffff0000
def w58 : Nat := 0xf0f00000f0f00000
def w59 : Nat := 0xffccff00ffccff00
def w60 : Nat := 0xf0ff0000f0ff0000
def w61 : Nat := 0xf3ff0000f3ff0000
def w62 : Nat := 0xff000000ff000000
def w63 : Nat := 0xff0cff0cff0cff0c
def w64 : Nat := 0xff0c0000ff0c0000
def w65 : Nat := 0x8aa08aa08aa08aa
def w66 : Nat := 0xf300f300f300f300
def w67 : Nat := 0xf3f30000f3f30000
def w68 : Nat := 0xff000000ff0000
def w69 : Nat := 0xcccc0000cccc0000
def w70 : Nat := 0xff0c0c0cff0c0c0c
def w71 : Nat := 0xfcf00000fcf00000
def w72 : Nat := 0x33ff000033ff0000
def w73 : Nat := 0xcc00cc00cc00cc00
def w74 : Nat := 0xf0fcf0fcf0fcf0fc
def w75 : Nat := 0xf0fc0000f0fc0000
def w76 : Nat := 0xaa22aaaaaa22aaaa
def w77 : Nat := 0xf0c0f000f0c0f00
def w78 : Nat := 0xff00ff00ff00ff0
def w79 : Nat := 0xaaa00000aaa00000
def w80 : Nat := 0xaaaaa000aaaaa
def w81 : Nat := 0xaaaa0000aaaa0000
def w82 : Nat := 0xfff00000fff00000
def w83 : Nat := 0xa0aaaaaaa0aaaaaa
def w84 : Nat := 0xa0aaa0aaa0aaa0aa
def w85 : Nat := 0xffff0f00ffff0f00
def w86 : Nat := 0xa0aa0000a0aa0000
def w87 : Nat := 0xaa00aa00aa00aa
def w88 : Nat := 0xaaa0a0a0aaa0a0a0
def w89 : Nat := 0xa0aaa0a0a0aaa0a0
def w90 : Nat := 0xffc0ffc0ffc0ffc0
def w91 : Nat := 0x3f003f003f003f00
def w92 : Nat := 0xc000c000c000c00
def w93 : Nat := 0xc000c000c000c
def w94 : Nat := 0xc0c00000c0c0000
def w95 : Nat := 0xf0f00000f0f0000
def w96 : Nat := 0xfcf0fcf0fcf0fcf0
def w97 : Nat := 0xcc000000cc000000
def w98 : Nat := 0xcc000000cc0000
def w99 : Nat := 0xff330000ff330000
def w100 : Nat := 0xfcfcf0f0fcfcf0f0
def w101 : Nat := 0x3300ff003300ff00
def w102 : Nat := 0xaaa0aaa0aaa0aaa
def w103 : Nat := 0xccc0ccc0ccc0ccc
def w104 : Nat := 0xccc0ccc0ccc0ccc0
def w105 : Nat := 0xf0000000f0000
def w106 : Nat := 0xcc0ccc0ccc0ccc0c
def w107 : Nat := 0xc0ccc0ccc0ccc0cc
def w108 : Nat := 0xf0000000f000000
def w109 : Nat := 0xc0ccccc0c0ccccc
def w110 : Nat := 0xfff0ff00fff0ff00
def w111 : Nat := 0xf00ff000f00ff00
def w112 : Nat := 0xcccccc00cccccc
def w113 : Nat := 0xfff0f0f0fff0f0f0
def w114 : Nat := 0xcc00cccccc00cccc
def w115 : Nat := 0xf0fff0f0f0fff0f0
def w116 : Nat := 0xafaaafaaafaaafaa
def w117 : Nat := 0xfffff0f0fffff0f0
def w118 : Nat := 0xffffff00ffffff00
def w119 : Nat := 0xff000000ff00
def w120 : Nat := 0xffffcc00ffffcc00
def w121 : Nat := 0xffff3300ffff3300
def w122 : Nat := 0xccff0000ccff0000
def w123 : Nat := 0x2222aaaa2222aaaa
def w124 : Nat := 0xff00cc00ff00cc00
def w125 : Nat := 0xffffccccffffcccc
def w126 : Nat := 0xcccc0000cccc
def w127 : Nat := 0x3333000033330000
def w128 : Nat := 0xffaa0000ffaa0000
def w129 : Nat := 0xcc880000cc880000
def w130 : Nat := 0x3322000033220000
def w131 : Nat := 0xa0f0a0f0a0f0a0f0
def w132 : Nat := 0xaa00aa00aa00aa00
def w133 : Nat := 0x5500550055005500
def w134 : Nat := 0xf0f0000ffff0000
def w135 : Nat := 0xffffccccffff0000
def w136 : Nat := 0xbbbb0000bbbb0000
def w137 : Nat := 0xfffff0f000000000
def w138 : Nat := 0xffffffff00000000
def w139 : Nat := 0xf0f0f0f0a0a0a0a0
def w140 : Nat := 0xf0f0ffff00000000
def w141 : Nat := 0xa0a0f0f0a0a0f0f0
def w142 : Nat := 0xffffcccc00000000
def w143 : Nat := 0xffff000000000000
def w144 : Nat := 0xffff0c0cffff0c0c
def w145 : Nat := 0xffff0c0c00000000
def w146 : Nat := 0xffff00000000
def w147 : Nat := 0xf3f3f3f300000000
def w148 : Nat := 0xf0f0f0f000000000
def w149 : Nat := 0xffff0c0c0c0c0c0c
def w150 : Nat := 0x3333ffff00000000
def w151 : Nat := 0xffaa3322ffaaffaa
def w152 : Nat := 0xf0f0fcfc0000cccc
def w153 : Nat := 0xcccccccc00000000
def w154 : Nat := 0x33330000ffff0000
def w155 : Nat := 0xcccccccccccc
def w156 : Nat := 0xf0ff0f00f0ff0f0
def w157 : Nat := 0x5555000055550000
def w158 : Nat := 0xfffffafaaaaaaaaa
def w159 : Nat := 0xffffffffaaaaaaaa
def w160 : Nat := 0x3333333300000000
def w161 : Nat := 0xfafaffffaaaaaaaa
def w162 : Nat := 0xffffaaaaaaaaaaaa
def w163 : Nat := 0xfffff0f0f0f0f0f0
def w164 : Nat := 0xf3f3f0f0f3f30000
def w165 : Nat := 0xfffff0f0ffff0000
def w166 : Nat := 0xcccccccccccc0000
def w167 : Nat := 0xf0f0f0f0
def w168 : Nat := 0xf0f0f0f0f0f0
def w169 : Nat := 0x3c3c3c3cf0f0f0f0
def w170 : Nat := 0xfcfc0000f0f00000
def w171 : Nat := 0x3333ccccffff0000
def w172 : Nat := 0xcfcfcccc0f0f0000
def w173 : Nat := 0xf0f0fffff0f00000
def w174 : Nat := 0xf0f0f0f0f0f00000
def w175 : Nat := 0xffff4444ffff4444
def w176 : Nat := 0xeaeaeeeeaaaaaaaa
def w177 : Nat := 0x3f3f0000ffff0000
def w178 : Nat := 0xfafaaaaaaaaaaaaa
def w179 : Nat := 0xc0ccccccccccccc
def w180 : Nat := 0xc0c0c0c0c0c0000
def w181 : Nat := 0xf0ff0f0f0f0f0f0
def w182 : Nat := 0xffffffff0000
def w183 : Nat := 0xf0f0f0f0000
def w184 : Nat := 0xffffc0c0ffffc0c0
def w185 : Nat := 0x3f3f00003f3f0000
def w186 : Nat := 0xcccc000000000000
def w187 : Nat := 0xcccc00000000
def w188 : Nat := 0xffff333300000000
def w189 : Nat := 0xccccc0c0ccccc0c0
def w190 : Nat := 0xcccc0c0ccccc0c0c
def w191 : Nat := 0xf0f00000f0f0
def w192 : Nat := 0xc0c0ccccc0c0cccc
def w193 : Nat := 0xc0c0c0ccccccccc
def w194 : Nat := 0xcccc0000cccccccc
def w195 : Nat := 0xffffc0c000000000
def w196 : Nat := 0x3f3f000000000000
def w197 : Nat := 0xc0c0ffff00000000
def w198 : Nat := 0xf0f0f0f00000000
def w199 : Nat := 0xffffc0c0ffff0000
def w200 : Nat := 0xc0c0c0c000000000
def w201 : Nat := 0x3f3f3f3f00000000
def w202 : Nat := 0xffffc0c0c0c0c0c0
def w203 : Nat := 0xc0c0ffffc0c0c0c0
def w204 : Nat := 0xf3f3000000000000
def w205 : Nat := 0xc0cffff00000000
def w206 : Nat := 0xc0c0000ffff0000
def w207 : Nat := 0xffffffffffff0000
def w208 : Nat := 0xf0f0000000000000
def w209 : Nat := 0xf0fffff00000000
def w210 : Nat := 0xfcfcfcfc0c0c0c0c
def w211 : Nat := 0xf3f3f3f3f3f30000
def w212 : Nat := 0xc0c0c0cffff0c0c
def w213 : Nat := 0xf0f0f0f00000f0f0
def w214 : Nat := 0xc0cffff0c0c0c0c
def w215 : Nat := 0xf0f00000f0f0f0f0
def w216 : Nat := 0xffffffff0c0c0000
def w217 : Nat := 0xf3f3ffff00000000
def w218 : Nat := 0xcccccccc0000cccc
def w219 : Nat := 0xffff0000
def w220 : Nat := 0xffffffff0f0f0000
def w221 : Nat := 0xfcfcf0f0cccc0000
def w222 : Nat := 0xc0c0000cccc0000
def w223 : Nat := 0xcccc0000c0c00000
def w224 : Nat := 0xccccccccc0c0c0c0
def w225 : Nat := 0xcccc00000c0c0000
def w226 : Nat := 0xcccccccc0c0c0c0c
def w227 : Nat := 0xf0f0fcfc00000000
def w228 : Nat := 0xf0f0fcfc
def w229 : Nat := 0xffff3333f0f03030
def w230 : Nat := 0xccccf0f0fcfc
def w231 : Nat := 0xfcfcfcfcf0f0f0f0
def w232 : Nat := 0xc0c0c0c00000000
def w233 : Nat := 0x30303030f0f0f0f0
def w234 : Nat := 0xcfcf00000f0f0000
def w235 : Nat := 0xf0f0c0c0f0f00000
def w236 : Nat := 0xf0f0c0c0f0f0000
def w237 : Nat := 0xfcfcccccf0f00000
def w238 : Nat := 0xc0ccccc00000000
def w239 : Nat := 0xccccc0c000000000
def w240 : Nat := 0x33333030fffff0f0
def w241 : Nat := 0xccccfcfc0000f0f0
def w242 : Nat := 0xcccc0c0c00000000
def w243 : Nat := 0xffff0f0f00000000
def w244 : Nat := 0xc0c0cccc00000000
def w245 : Nat := 0xffff00000f0f0000
def w246 : Nat := 0xf0f0000cfcf0000
def w247 : Nat := 0xf0f0f0f030303030
def w248 : Nat := 0xffff0000ffffcccc
def w249 : Nat := 0xfffff0f033333030
def w250 : Nat := 0xcccccccc
def w251 : Nat := 0xf0f0000cfcfcccc
def w252 : Nat := 0xf3f3333300000000
def w253 : Nat := 0xfffff0f00000f0f0
def w254 : Nat := 0xc0ccccccccc
def w255 : Nat := 0x3f3f333300000000
def w256 : Nat := 0x5555555500000000
def w257 : Nat := 0xc0c0000cccccccc
def w258 : Nat := 0x5050555500000000
def w259 : Nat := 0xffffaaaaffffaaaa
def w260 : Nat := 0xfffff0f00f0f0000
def w261 : Nat := 0xf3f3000033330000
def w262 : Nat := 0xccccc0c0cccc0000
def w263 : Nat := 0xc0c0cccc0000cccc
def w264 : Nat := 0xf0f0fffff0f0f0f0
def w265 : Nat := 0x333300003f3f0000
def w266 : Nat := 0xcccc0c0ccccc
def w267 : Nat := 0xffffccccffff0c0c
def w268 : Nat := 0x33330000f3f30000
def w269 : Nat := 0xccccc0c0cccc
def w270 : Nat := 0xfffff0f0f0f0
def w271 : Nat := 0x3f3f000033330000
def w272 : Nat := 0xc0ccccc0000cccc
def w273 : Nat := 0xf0f000000000000
def w274 : Nat := 0xcccc0c0c0c0c0c0c
def w275 : Nat := 0xc0c0c0c0c0ccccc
def w276 : Nat := 0xc0c0c0ccccc0c0c
def w277 : Nat := 0xc0ccccc0c0c0c0c
def w278 : Nat := 0xc0c00000c0c00000
def w279 : Nat := 0xc0c00000c0c0
def w280 : Nat := 0x3030f0f03030f0f0
def w281 : Nat := 0xcccc0000
def w282 : Nat := 0xfffffffff0f0f0f0
def w283 : Nat := 0xf0f0fcfcf0f0fcfc
def w284 : Nat := 0xf0f03030f0f03030
def w285 : Nat := 0xffffffff0000cccc
def w286 : Nat := 0xffff000033330000
def w287 : Nat := 0xf0f000000000
def w288 : Nat := 0xffff0000f0f00000
def w289 : Nat := 0xffff0000f0f0
def w290 : Nat := 0xffff0000fffff0f0
def w291 : Nat := 0xc0c0c0c0cccccccc
def w292 : Nat := 0xffff0f0fffff0000
def w293 : Nat := 0xf0f00000ffff0000
def w294 : Nat := 0xf0f0f0f0f0f0000

def s0_T : Nat := 0x7272727272727272
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x2,0x10,0x20,0x40]
def s0_QM : List Nat := [0x1,0x4,0x8,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x4e4e4e4e4e4e4e4e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x4,0x8,0x40]
def s1_QM : List Nat := [0x1,0x10,0x20,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0xe2e2e2e2e2e2e2e2
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x20,0x40,0x80]
def s2_QM : List Nat := [0x1,0x4,0x8,0x10]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0xd8d8d8d8d8d8d8d8
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x8,0x10,0x40,0x80]
def s3_QM : List Nat := [0x1,0x2,0x4,0x20]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x8282828282828282
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x80]
def s4_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w3,w4],[w5,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w4,w0,w2],[w5,w0,w2],[w6,w0,w1],[w3,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [0x110]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0xcacacacacacacaca
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x8,0x40,0x80]
def s5_QM : List Nat := [0x1,0x4,0x10,0x20]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x1212121212121212
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x10]
def s6_QM : List Nat := [0x1,0x4,0x8,0x20,0x40,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w7,w8],[w5,w9]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w1,w7,w2],[w5,w1,w2],[w0,w1,w8],[w9,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 4 [0x1010]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x8484848484848484
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,7],[0,1,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x4,0x80]
def s7_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x40]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w10,w4],[w11,w12]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w4,w1,w2],[w11,w1,w2],[w0,w12,w1],[w10,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [0x110]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0xacacacacacacacac
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x4,0x8,0x20,0x80]
def s8_QM : List Nat := [0x1,0x2,0x10,0x40]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 0x6464646464646464
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x4,0x20,0x40]
def s9_QM : List Nat := [0x1,0x2,0x8,0x10,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w0,w13],[w14,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w6,w0,w1],[w3,w0,w1],[w0,w1,w8],[w9,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [0x10]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x1818181818181818
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x8,0x10]
def s10_QM : List Nat := [0x1,0x2,0x4,0x20,0x40,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s10_d_2 : List (List Nat) := [[w4,w7,w2],[w0,w1,w15],[w0,w1,w16],[w0,w1,w17],[w0,w18,w1],[w0,w19,w2],[w20,w0,w2],[w0,w21,w2],[w22,w0,w2],[w3,w23,w1],[w1,w24,w2],[w25,w1,w2],[w14,w1,w2],[w26,w1,w2],[w10,w9,w0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 15 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w4,w0,w1,w2],[w0,w1,w7,w2],[w5,w0,w1,w2],[w11,w0,w1,w2],[w6,w0,w1,w2],[w0,w1,w2,w27],[w3,w0,w1,w2],[w23,w0,w1,w2],[w0,w12,w1,w2],[w0,w1,w2,w8],[w10,w0,w1,w2],[w9,w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 15) (nx := s10_x_2) (decHints s10_P 18 [0xb0ba119876543200,0x1b1b3b2]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 12 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 12) (nx := s10_x_3) (decHints s10_P 12 [0xba1987654320]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 0x4c084c084c084c08
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,10,11,14],[0,1,2,4,5,6,7,8,9,12,13,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x8,0x400,0x800,0x4000]
def s11_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x100,0x200,0x1000,0x2000,0x8000]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x40fa40fa40fa40fa
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,14],[0,2,8,9,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x4000]
def s12_QM : List Nat := [0x1,0x4,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0x72fa72fa72fa72fa
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,9,12,13,14],[0,2,8,10,11,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x200,0x1000,0x2000,0x4000]
def s13_QM : List Nat := [0x1,0x4,0x100,0x400,0x800,0x8000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0x0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0xf3e2f3e2f3e2f3e2
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,5,6,7,8,9,12,13,14,15],[0,2,3,4,10,11])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x2,0x20,0x40,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def s14_QM : List Nat := [0x1,0x4,0x8,0x10,0x400,0x800]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0x0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0xf8e2f8e2f8e2f8e2
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],true) := mkSlice (w := 1) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true),(0x3333333333333333,3,[0,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,6,7,11,12,13,14,15],[0,2,3,4,8,9,10])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x2,0x20,0x40,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_QM : List Nat := [0x1,0x4,0x8,0x10,0x100,0x200,0x400]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,4,3]]
def s15_d_3 : List (List Nat) := [[w29,w0,w1,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w1,w2,w28,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 3 [0x302]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (decHints s15_P 14 [0x42321e01e11e01e1,0x1e0]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 0xc832c832c832c832
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,4,5,11,14,15],[0,2,3,6,7,8,9,10,12,13])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x10,0x20,0x800,0x4000,0x8000]
def s16_QM : List Nat := [0x1,0x4,0x8,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x2e0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 0xccfaccfaccfaccfa
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,10,11,14,15],[0,2,8,9,12,13])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x400,0x800,0x4000,0x8000]
def s17_QM : List Nat := [0x1,0x4,0x100,0x200,0x1000,0x2000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0x0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 0xecd8ecd8ecd8ecd8
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],true) := mkSlice (w := 4) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],true),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false),(0x5555555555555555,3,[1,2,3],false)]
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
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,6,7,10,11,13,14,15],[0,1,2,5,8,9,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x8,0x10,0x40,0x80,0x400,0x800,0x2000,0x4000,0x8000]
def s18_QM : List Nat := [0x1,0x2,0x4,0x20,0x100,0x200,0x1000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,4,3]]
def s18_d_3 : List (List Nat) := [[w31,w0,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 1 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w0,w1,w2,w28,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 1) (nx := s18_x_3) (decHints s18_P 3 [0x312]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 1 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 1) (nx := s18_x_4) (decHints s18_P 14 [0x1e11e024321e01e1,0x1e0]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 0xe2aae2aae2aae2aa
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,10,14),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,7,9,13,14,15],[0,2,4,6,8,10,11,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x2,0x8,0x20,0x80,0x200,0x2000,0x4000,0x8000]
def s19_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x400,0x800,0x1000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0x0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 0xd8f0d8f0d8f0d8f0
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,5,6,7,11,12,14,15],[0,1,2,3,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x10,0x20,0x40,0x80,0x800,0x1000,0x4000,0x8000]
def s20_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x2000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0x0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 0xf808f808f808f808
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,11,12,13,14,15],[0,1,2,4,5,6,7,8,9,10])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x8,0x800,0x1000,0x2000,0x4000,0x8000]
def s21_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x100,0x200,0x400]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0x0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0xfc4cfc4cfc4cfc4c
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,6,10,11,12,13,14,15],[0,1,4,5,7,8,9])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x4,0x8,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s22_QM : List Nat := [0x1,0x2,0x10,0x20,0x80,0x100,0x200]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 0xfe72fe72fe72fe72
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,4,5,6,9,10,11,12,13,14,15],[0,2,3,7,8])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x10,0x20,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s23_QM : List Nat := [0x1,0x4,0x8,0x80,0x100]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,1,0,3]]
def s23_d_3 : List (List Nat) := [[w0,w1,w27,w28],[w33,w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 4 [0x3210]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 0x828a828a828a828a
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s24_B s4_B s4_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x2,0x8,0x80,0x200,0x8000]
def s24_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x7e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0xfe0afe0afe0afe0a
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,9,10,11,12,13,14,15],[0,2,4,5,6,7,8])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x2,0x8,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s25_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x80,0x100]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 0xca0aca0aca0aca0a
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s26_B s5_B s5_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,9,11,14,15],[0,2,4,5,6,7,8,10,12,13])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x2,0x8,0x200,0x800,0x4000,0x8000]
def s26_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x2000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0x0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 0xec2aec2aec2aec2a
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3],true) := mkSlice (w := 1) s27_B s10_B s10_L (by decide +kernel)
def s27_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],true)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,10,11,13,14,15],[0,2,4,6,7,8,9,12])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x2,0x8,0x20,0x400,0x800,0x2000,0x4000,0x8000]
def s27_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x100,0x200,0x1000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x8fe0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 0x12d012d012d012d0
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3],false) := mkSlice (w := 1) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],true) := mkSlice (w := 4) s28_B s2_B s2_L (by decide +kernel)
def s28_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(2,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(1,[(0,0,2)]),(1,[(3,1,2)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,6,7,9,12],[0,1,2,3,5,8,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x10,0x40,0x80,0x200,0x1000]
def s28_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x100,0x400,0x800,0x2000,0x4000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 15 15 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[1,0,2,3,9,5,15,16,18,21,17,19,11,6,20,22],[23,24,26,29,13,25,28,30,31,12,4,27,32,33,14,7],[8,10,34,35]]
def s28_d_1 : List (List Nat) := [[w5,w34],[w35,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_1 : LevelN true s28_T 1 s28_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 0) rfl rfl (by decide +kernel)
def s28_x_1 := toC16 s28_d_1
theorem s28_n_1 : 2 = s28_d_1.length := rfl
def s28_d_2 : List (List Nat) := [[w5,w35,w15],[w37,w5,w9],[w5,w35,w16],[w5,w35,w38],[w9,w36,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 2) (nx := s28_x_1) (decHints s28_P 4 [0x7766]) s28_cfg s28_l_1 s28_n_1 rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
theorem s28_n_2 : 5 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w5,w1,w39,w2],[w5,w9,w15,w28],[w5,w1,w2,w40],[w41,w1,w16,w28],[w5,w9,w16,w28],[w5,w42,w43,w2],[w5,w44,w2,w28],[w5,w9,w2,w45],[w5,w9,w35,w2],[w5,w35,w2,w28],[w5,w35,w2],[w5,w9,w28,w38],[w46,w5,w9,w28],[w5,w47,w2,w28],[w5,w42,w48,w2],[w5,w49,w2,w28],[w5,w0,w35,w2],[w7,w2,w50,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 5) (nx := s28_x_2) (decHints s28_P 15 [0x4080b48a68044a76]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 18 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w51,w5,w1,w2,w28],[w5,w1,w2,w15,w28],[w41,w5,w1,w2,w28],[w5,w1,w16,w2,w28],[w52,w5,w1,w2,w28],[w5,w1,w43,w2,w28],[w5,w9,w2,w28],[w5,w42,w2,w28],[w5,w1,w48,w2,w28],[w53,w5,w1,w2,w28],[w0,w1,w2,w54,w28],[w44,w0,w1,w2,w28],[w9,w0,w1,w2,w45],[w9,w0,w1,w35,w2],[w0,w1,w35,w2,w28],[w0,w1,w35,w2],[w9,w42,w0,w2,w28],[w0,w47,w1,w2,w28],[w42,w0,w1,w48,w2],[w0,w1,w2,w50,w28],[w0,w1,w49,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 18) (nx := s28_x_3) (decHints s28_P 73 [0xb10882b5a10765fb,0xb7113b105c4c0,0x5110c7bab6b5b4b9,0xcb8b9058b00bb93b,0x1b06b5b24b494040,0xbb1b241bab4db44,0x4cb1c8b]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 21 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w5,w1,w2,w28],[w0,w1,w2,w8,w28],[w9,w0,w1,w2,w28],[w42,w0,w1,w2,w28],[w0,w1,w48,w2,w28],[w53,w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 21) (nx := s28_x_4) (decHints s28_P 127 [0x2e03b550b8a760e1,0xfb006b555b4b2e09,0xab6c3003030e0131,0xc7b0e032b112b322,0x902b00cb8bbb0e20,0xb11eb1b1bdb0e030,0xb0eb1e01c337b02e,0xb5b9b22c0020db04,0xc27b07c029b19b19,0x8c03c11331e23222,0xe23246b3c232203]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 6 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 6) (nx := s28_x_5) (decHints s28_P 17 [0xb8020a0706e161e1,0x3b220]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 0x380038003800380
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3],false) := mkSlice (w := 1) s29_B s10_B s10_L (by decide +kernel)
def s29_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x80,0x100,0x200]
def s29_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 8191 3 13 8192 67117057 549755813887 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0xcfe0]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 0x1250125012501250
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s30_B s9_B s9_L (by decide +kernel)
def s30_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3333333333333333,4,[0,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,6,9,12],[0,1,2,3,5,7,8,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x10,0x40,0x200,0x1000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x80,0x100,0x400,0x800,0x2000,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 2 2 4095 4 12 4096 68736258049 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s30_d_3 : List (List Nat) := [[w0,w19,w2,w28],[w55,w0,w1,w2],[w22,w0,w2,w28],[w0,w1,w2,w56],[w3,w23,w1,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 5 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w6,w0,w1,w2,w28],[w0,w1,w2,w27,w28],[w3,w0,w1,w2,w28],[w23,w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 5) (nx := s30_x_3) (decHints s30_P 10 [0x6605413012]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 4 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 4) (nx := s30_x_4) (decHints s30_P 12 [0x7e01e11e054321e1]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 0x848c848c848c848c
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s31_B s7_B s7_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,7,10,15],[0,1,4,5,6,8,9,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x4,0x8,0x80,0x400,0x8000]
def s31_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x100,0x200,0x800,0x1000,0x2000,0x4000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x7e0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 0xfe0efe0efe0efe0e
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s32_B s2_B s2_L (by decide +kernel)
def s32_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,9,10,11,12,13,14,15],[0,4,5,6,7,8])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x2,0x4,0x8,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s32_QM : List Nat := [0x1,0x10,0x20,0x40,0x80,0x100]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0x0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 0xff4eff4eff4eff4e
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,6,8,9,10,11,12,13,14,15],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x2,0x4,0x8,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s33_QM : List Nat := [0x1,0x10,0x20,0x80]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 15 12 4 16 18764998447377 281474976710655 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 0xfe8cfe8cfe8cfe8c
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s34_B s2_B s2_L (by decide +kernel)
def s34_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,3,7,9,10,11,12,13,14,15],[0,1,4,5,6,8])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x4,0x8,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s34_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x100]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 0xac0cac0cac0cac0c
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s35_B s8_B s8_L (by decide +kernel)
def s35_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,10,11,13,15],[0,1,4,5,6,7,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x4,0x8,0x400,0x800,0x2000,0x8000]
def s35_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x100,0x200,0x1000,0x4000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [0x0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 0xeacceacceacceacc
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,10,14),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,3,6,7,9,11,13,14,15],[0,1,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x4,0x8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s36_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x400,0x1000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w0,w1,w2,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 0x4c08ffaa4c08ffaa
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,19,23),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_Z : List SliceD := []
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := fun _ h => by cases h
def s37_C : List (Nat × List (Nat × Nat × Nat)) := []
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,19,26,27,30],[0,2,4,6,16,17,18,20,21,22,23,24,25,28,29,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x2,0x8,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x4000000,0x8000000,0x40000000]
def s37_QM : List Nat := [0x1,0x4,0x10,0x40,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 0 0 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 0xfcf8f3e2fcf8f3e2
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s38_B s15_B s15_L (by decide +kernel)
def s38_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,5,6,7,8,9,12,13,14,15,19,20,21,22,23,26,27,28,29,30,31],[0,2,3,4,10,11,16,17,18,24,25])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x2,0x20,0x40,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s38_QM : List Nat := [0x1,0x4,0x8,0x10,0x400,0x800,0x10000,0x20000,0x40000,0x1000000,0x2000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_6 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x1bfe0]) s38_cfg (LevelN_nil true s38_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 7 := lowSearch s38_B s38_l_6 (by decide +kernel)

def s39_T : Nat := 0xf3e2ffaaf3e2ffaa
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,18,22),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s39_B s14_B s14_L (by decide +kernel)
def s39_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,21,22,23,24,25,28,29,30,31],[0,2,4,6,16,18,19,20,26,27])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x2,0x8,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s39_QM : List Nat := [0x1,0x4,0x10,0x40,0x10000,0x40000,0x80000,0x100000,0x4000000,0x8000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_4 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [0x0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 0xfcf84c08fcf84c08
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s40_B s23_B s23_L (by decide +kernel)
def s40_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[3,10,11,14,19,20,21,22,23,26,27,28,29,30,31],[0,1,2,4,5,6,7,8,9,12,13,15,16,17,18,24,25])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x8,0x400,0x800,0x4000,0x80000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s40_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x100,0x200,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x1000000,0x2000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_5 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0x5e0]) s40_cfg (LevelN_nil true s40_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T : Nat := 0xf8e208aaf8e208aa
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,11,15),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],true) := mkSlice (w := 1) s41_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s41_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s41_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s41_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_4 : SliceProp true s41_R s41_T (0x8888888888888888,5,[2,3,4],true) := mkSlice (w := 3) s41_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_5 : SliceProp true s41_R s41_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s41_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_6 : SliceProp true s41_R s41_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s41_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_7 : SliceProp true s41_R s41_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s41_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_8 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s41_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_9 : SliceProp true s41_R s41_T (0xaaaa0000aaaa0000,4,[1,2,3],true) := mkSlice (w := 17) s41_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_10 : SliceProp true s41_R s41_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s41_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_11 : SliceProp true s41_R s41_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],true) := mkSlice (w := 1) s41_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_12 : SliceProp true s41_R s41_T (0x3030303030303030,3,[0,3,4],false) := mkSlice (w := 4) s41_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_13 : SliceProp true s41_R s41_T (0xcc00cc00cc00cc00,3,[0,2,4],false) := mkSlice (w := 10) s41_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_14 : SliceProp true s41_R s41_T (0xaa00aa00aa00aa00,3,[1,2,4],false) := mkSlice (w := 9) s41_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_15 : SliceProp true s41_R s41_T (0x3333000033330000,3,[0,2,3],false) := mkSlice (w := 16) s41_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_16 : SliceProp true s41_R s41_T (0xcc00cc00cc00cc,3,[0,2,4],false) := mkSlice (w := 2) s41_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_17 : SliceProp true s41_R s41_T (0xff000000ff0000,3,[0,1,2],false) := mkSlice (w := 16) s41_B s2_B s2_L (by decide +kernel)
def s41_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],true),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0x8888888888888888,5,[2,3,4],true),(0x3333333333333333,4,[0,2,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],true),(0xf0f00000f0f0000,4,[0,1,3],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],true),(0x3030303030303030,3,[0,3,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xaa00aa00aa00aa00,3,[1,2,4],false),(0x3333000033330000,3,[0,2,3],false),(0xcc00cc00cc00cc,3,[0,2,4],false),(0xff000000ff0000,3,[0,1,2],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_17
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(4,[(3,0,1)]),(4,[(0,0,1)]),(4,[(3,0,2)]),(4,[(0,0,2)]),(4,[(1,0,1)]),(4,[(0,1,2)]),(4,[(1,0,2)]),(2,[(1,1,3)]),(4,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(11,[(3,1,2)]),(9,[(3,1,2)]),(0,[(3,1,3),(3,1,2)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,3,5,7,11,17,21,22,23,27,28,29,30,31],[0,2,4,6,8,9,10,12,13,14,15,16,18,19,20,24,25,26])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x2,0x8,0x20,0x80,0x800,0x20000,0x200000,0x400000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s41_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x1000000,0x2000000,0x4000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 35 35 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[3,1,2,5,10,7,8,6,0,12,4,11,16,13,17,15],[9,14,21,29,35,27,33,41,20,44,46,54,66,34,37,38],[45,47,49,61,28,42,43,48,23,52,53,56,58,76,32,98],[36,39,40,50,51,59,60,63,69,70,74,80,84,30,18,19],[55,57,25,26,62,64,65,67,68,71,72,73,77,82,89,90],[94,22,24,31,75,78,79,81,83,85,86,87,88,91,92,93],[95,96,97,99,100]]
def s41_d_4 : List (List Nat) := [[w10,w0,w58,w28,w59]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0x1b9]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 1 = s41_d_4.length := rfl
def s41_d_5 : List (List Nat) := [[w0,w12,w1,w60,w28],[w0,w1,w2,w61,w28],[w0,w1,w2,w62,w63,w57],[w0,w1,w2,w28,w64,w57],[w65,w10,w1,w2,w28,w57],[w65,w1,w2,w28,w57],[w33,w0,w2,w66,w57],[w53,w0,w1,w67,w28,w57],[w68,w0,w1,w2,w67,w28],[w10,w0,w2,w28,w59,w57],[w10,w0,w69,w58,w28],[w10,w0,w69,w2,w62,w28],[w10,w0,w1,w60,w28,w57],[w10,w0,w1,w60,w28],[w68,w10,w0,w1,w58,w28],[w0,w1,w2,w28,w70,w57],[w0,w1,w2,w71,w28,w57],[w72,w0,w1,w58,w2,w28],[w0,w73,w2,w59,w57],[w0,w1,w58,w74,w28,w57],[w0,w1,w2,w75,w28,w57],[w0,w1,w2,w75,w28],[w76,w1,w2,w28,w57],[w0,w69,w1,w2,w62,w59],[w77,w0,w1,w28,w57],[w0,w1,w58,w2,w28,w59],[w78,w0,w1,w28,w57],[w79,w0,w1,w2,w28,w57],[w80,w0,w1,w2,w28,w57],[w81,w0,w1,w2,w28,w82],[w83,w0,w1,w2,w28,w57],[w0,w1,w2,w60,w28],[w84,w0,w1,w2,w28,w85],[w84,w0,w1,w2,w60,w28],[w86,w0,w1,w2,w28,w57],[w81,w0,w1,w2,w60,w28],[w86,w0,w1,w2,w60,w28],[w87,w0,w1,w2,w60,w28],[w88,w0,w1,w2,w28,w57],[w89,w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 1) (nx := s41_x_4) (decHints s41_P 93 [0x53b3b1b3b55661b9,0x93394b554b3533b,0xb113b949227b919b,0x66461b9411b1b499,0x3313b6991b1b991b,0x969277990e73392b,0x6480691b299b669,0x520f20f8]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_x_5 := toC16 s41_d_5
theorem s41_n_5 : 40 = s41_d_5.length := by decide +kernel
def s41_d_6 : List (List Nat) := [[w0,w1,w2,w28,w90,w57],[w91,w0,w1,w2,w28,w57],[w53,w0,w12,w1,w28,w57],[w92,w0,w1,w2,w28,w57],[w10,w0,w1,w2,w28,w63,w57],[w0,w1,w2,w28,w63,w57],[w93,w0,w1,w2,w28,w57],[w10,w0,w1,w2,w66,w28,w57],[w0,w1,w2,w66,w28,w57],[w94,w0,w1,w2,w28,w57],[w0,w1,w2,w67,w28,w57],[w33,w10,w0,w2,w28,w57],[w10,w0,w69,w2,w28,w57],[w10,w0,w1,w48,w28,w57],[w10,w53,w0,w1,w28,w57],[w10,w0,w1,w58,w28,w57],[w10,w95,w0,w1,w28,w57],[w10,w0,w1,w2,w62,w28,w57],[w68,w10,w0,w1,w2,w28,w57],[w33,w0,w73,w2,w28,w57],[w0,w1,w2,w96,w28,w57],[w0,w97,w1,w2,w28,w57],[w72,w0,w1,w2,w28,w57],[w0,w73,w69,w2,w28,w57],[w0,w73,w1,w58,w2,w28,w57],[w0,w1,w2,w74,w28,w57],[w98,w0,w1,w2,w28,w57],[w0,w1,w2,w28,w99,w57],[w33,w0,w1,w58,w2,w28,w57],[w0,w1,w2,w100,w28,w57],[w0,w69,w1,w2,w28,w59,w57],[w0,w1,w2,w28,w59,w57],[w101,w0,w69,w1,w2,w28,w57],[w101,w0,w1,w2,w28,w57],[w0,w69,w1,w58,w2,w28],[w0,w69,w1,w2,w62,w28],[w102,w1,w2,w28,w57],[w103,w0,w1,w2,w28,w57],[w103,w0,w2,w28,w57],[w0,w1,w48,w28,w38,w57],[w0,w104,w1,w2,w28,w57],[w53,w0,w1,w28,w38,w57],[w0,w1,w2,w62,w28,w38,w57],[w0,w1,w2,w28,w82,w38,w57],[w0,w1,w2,w28,w82,w57],[w105,w0,w1,w2,w28,w57],[w0,w106,w1,w2,w28,w57],[w46,w53,w0,w1,w28,w57],[w0,w107,w1,w2,w28,w57],[w108,w0,w1,w2,w28,w57],[w53,w0,w1,w2,w28,w85],[w53,w0,w1,w2,w60,w28],[w0,w1,w2,w60,w28,w57],[w0,w1,w2,w60,w28],[w53,w0,w1,w58,w28,w57],[w53,w95,w0,w1,w28,w57],[w109,w0,w1,w2,w28,w57],[w0,w1,w2,w28,w110,w57],[w111,w0,w1,w2,w28,w57],[w68,w0,w1,w58,w2,w28],[w112,w0,w1,w2,w28,w57],[w0,w1,w2,w62,w28,w113,w57],[w0,w1,w2,w28,w113,w57],[w68,w0,w1,w2,w62,w28],[w0,w114,w1,w2,w28,w57],[w0,w1,w2,w115,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 40) (nx := s41_x_5) (decHints s41_P 1503 [0x10e3008780b70e0b,0x700701010170e013,0x131130b88572244,0xe0330b542250010,0xb9b4944001109544,0x330f8834007600b0,0x55d4b30e2335360e,0x10601353364b4b33,0x771010338786b76b,0x4c73c33171017076,0x237360e36b883722,0x103016da330e74b2,0x40f587d540f85856,0xb3bcb53531050510,0x225333b3b5610101,0x7360e3db8833b53b,0x7b84b87b0e644353,0x66ac412123310104,0xaa30e03bc4335775,0xe311aa4b3110330,0xe20aa94b91bcb5,0xb0330aa32233b311,0x4fb445c4494113e,0xb000b0b447702b0,0x60441b1b101010b,0x6ac6677600171614,0xb0bcc6c0e600611,0xb04b000b0b1b991b,0x11040e0b26263b4,0x4601b0445c494b7b,0x63b600db6121217c,0xb0b0b00466116622,0xfb3153c538d3449d,0xc23b70613373b360,0x139aa4b3118117cb,0x92b1310e386861f1,0x6229d100155332b9,0x2b3530360338dc83,0x21066031134b882b,0xe23aa554bec1e312,0x33fc733223113930,0x4b0032b04b1b9911,0x1310e386830f9ec2,0xd50f6011060c7733,0xf6b30e833622620,0x92b34b3730360336,0x4b81b1b4b7799733,0x3313131b4b4b1b8,0x31b033771212606,0x386871f4b312900c,0x6577566463312123,0x1d94123533126211,0x2b8786b76b2b6b21,0x7712127273fc73eb,0x370fbdad76070709,0x271272110e770f73,0x1280f8851b0e3211,0x80f5122133056021,0x2947b97b93b55933,0x4419bd4669161412,0x41b4227b95c49441,0x711b122dc1b1bdc9,0x1b1b1fb1b1b771d1,0x1e01e0b22441b1b1,0xb1b51e01e450b0b5,0x883454546e01e451,0x422351130110e00b,0x43531b31e030b0b3,0x1b31e00b30b34043,0x450b0b51e0434353,0x72b1e0454546e01e,0x382b8374008c7070,0xb22310011361332b,0x581e092b2b337362,0xf7723b473b00795,0x44913134a0f8cd89,0x82e702026652623b,0x67740e76731136b8,0x10110e030b80b836,0x904337004223137,0xb8355004070908c5,0x301101361331b381,0xf88594b53364b22,0x5641c40e5653113b,0x40e5659595c0f55b,0x58b564565544641c,0x6955245659595d0f,0x4ed83b8dd565563b,0x21b44913136c48b4,0x540e502206464726,0xbe0f466491b1b93b,0x69b45f0f8b58b3b3,0x4591b51b91b94cc6,0xb0b53b455465646,0xb3b0e240e03b4b4b,0xe263b46007499040,0x466226009681f670,0x112000b883006776,0x7b0030b411353732,0x2b78780b0b790433,0x702020270e01313,0x31130b8857224740,0xb1c452255002002,0x40e50041b51b1b05,0x63b561c43b998b8b,0x45227c40e8b42246,0x360331b8833b454,0x53391b34b1132112,0x131386801f0554b3,0x2b772240202641e5,0x82b8322457522822,0x72b1131221036033,0x4868fd2b2b992b33,0x22066461e713136,0x52621c46]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_x_6 := toC16 s41_d_6
theorem s41_n_6 : 66 = s41_d_6.length := by decide +kernel
def s41_d_7 : List (List Nat) := [[w0,w12,w1,w2,w28,w57],[w10,w0,w1,w2,w28,w57],[w0,w73,w1,w2,w28,w57],[w33,w0,w1,w2,w28,w57],[w0,w69,w1,w2,w28,w57],[w0,w1,w48,w2,w28,w57],[w0,w1,w2,w28,w38,w57],[w46,w0,w1,w2,w28,w57],[w53,w0,w1,w2,w28,w57],[w0,w1,w58,w2,w28,w57],[w95,w0,w1,w2,w28,w57],[w0,w1,w2,w62,w28,w57],[w68,w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_7 : LevelN true s41_T 7 s41_d_7 := levelStep_fast (nl := 66) (nx := s41_x_6) (decHints s41_P 787 [0x1e01e1a180a080e0,0xe09b0e01e1015ea,0xe101e1402020e05d,0x80ea2e42e03c2e07,0x7d6d4c31e101aa8a,0x4b2324eb3bcaccb3,0x1015ea0aa0a2e15c,0x6cc01e16c11fb6e,0xc44ec9d6068d07c6,0x19ea1e180ea80eaf,0xe1094c350f90310c,0xe160f2b2322b0d30,0x52b951e11d0e10c5,0x80ea2b52b594b9ad,0xcb3bd90310c1aa8a,0xf4b2324b8c30e109,0x1fb1e19ea1e1a190,0x4b9cd9771b6e10c1,0x180ea80ea74b71b9,0x9031211e25ea1e1a,0x1cb0f0d304eb3a0f,0x116c4e1d0fc0f8c3,0x2dd294941125e11d,0x80e01e0b1e2ed2e,0xb51e080e0f00b08,0xf0f01010e01e451e,0xb1b50cc1e01001f0,0x2020e0ab2e01e451,0xb9454546e0fd0040,0xb0b776b06600b2b0,0xb449c80b9c7879c6,0x1791f92b77906600,0xfd002b44919cb7,0xf0e060602dab62d6,0x72427b1fa1f74711,0x10e00b08080e000f,0x20e09c2e0c1f010,0x770b0b1e01e0b402,0x2b772b1e01e40b0b,0x74741e021f3e01e4,0x94c5abab8580bab5,0x50e09c2d6d1f9151,0xf1f3b2522e1f410f,0x6600b1b0b912f02f,0x3c00b44ab5ab0b50,0x1b449591b507c66,0x60631f021f002d60,0x5b0b5b0b3b54541f,0xb00b1e0800b080e0,0xe01e20b25b0b5b0,0xbad08d1e01022f01,0x2f0e04e2dd27bcd7,0x31f2e020242f0e03,0x85b3d651f2e203e2,0xe2441614eb64486,0x92024400f64410f6,0xb3d03d66405bdb5b,0x909d66401e25b3d5,0x41f606401e2db9db,0x5b45b1b5bdc6e202,0x85bbbb85bbb55bbb,0x1b41e25bbbb5bbb5,0x1552f1b11b0d54ec,0x2f051e2ed251b1b5,0x5411f510f50472f6,0x85b2c74d4e24d5e2,0x2b1712b8c72c6b87,0x400f792f3b0782f,0xb45b2b5b2c24d1e2,0x25b2c772c6b5b2c5,0xe22b772b4fc2b41e,0x24d2e251f23b7741,0x2e]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_x_7 := toC16 s41_d_7
theorem s41_n_7 : 13 = s41_d_7.length := rfl
def s41_d_8 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_8 : LevelN true s41_T 8 s41_d_8 := levelStep_fast (nl := 13) (nx := s41_x_7) (decHints s41_P 26 [0xd14c13c15d19bde8,0x22ebbcaccb7d1216,0x6c22fb5c]) s41_cfg s41_l_7 s41_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 9 := lowSearch s41_B s41_l_8 (by decide +kernel)

def s42_T : Nat := 0x30cb300030cb300
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,11,15),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false) := mkSlice (w := 1) s42_B s28_B s28_L (by decide +kernel)
def s42_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[8,9,12,13,15,18,19,24,25],[0,1,2,3,4,5,6,7,10,11,14,16,17,20,21,22,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x100,0x200,0x1000,0x2000,0x8000,0x40000,0x80000,0x1000000,0x2000000]
def s42_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x800,0x4000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_7 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [0x1efe0]) s42_cfg (LevelN_nil true s42_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 8 := lowSearch s42_B s42_l_7 (by decide +kernel)

def s43_T : Nat := 0xc832c8fac832c8fa
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s43_B s16_B s16_L (by decide +kernel)
def s43_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[1,3,4,5,6,7,11,14,15,17,20,21,27,30,31],[0,2,8,9,10,12,13,16,18,19,22,23,24,25,26,28,29])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x800,0x4000,0x8000,0x20000,0x100000,0x200000,0x8000000,0x40000000,0x80000000]
def s43_QM : List Nat := [0x1,0x4,0x100,0x200,0x400,0x1000,0x2000,0x10000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_5 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [0x6e0]) s43_cfg (LevelN_nil true s43_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 6 := lowSearch s43_B s43_l_5 (by decide +kernel)

def s44_T : Nat := 0xfffe40fafffe40fa
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s44_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_1 : SliceProp true s44_R s44_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s44_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_2 : SliceProp true s44_R s44_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s44_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_3 : SliceProp true s44_R s44_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s44_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_4 : SliceProp true s44_R s44_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s44_B s12_B s12_L (by decide +kernel)
def s44_Z : List SliceD := [(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xffff0000ffff,4,[0,1,2,3],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_4
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[1,3,4,5,6,7,14,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[0,2,8,9,10,11,12,13,15,16])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x4000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s44_QM : List Nat := [0x1,0x4,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x10000]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 5 5 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0,3,2,1,4,5,6,7,8,9]]
def s44_d_4 : List (List Nat) := [[w116,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 0 []) s44_cfg (LevelN_nil true s44_T 3) rfl rfl (by decide +kernel)
def s44_x_4 := toC16 s44_d_4
theorem s44_n_4 : 1 = s44_d_4.length := rfl
def s44_d_5 : List (List Nat) := [[w0,w1,w2,w28,w38,w57],[w53,w0,w1,w2,w28,w57],[w0,w1,w2,w28,w57,w117],[w0,w1,w2,w28,w57,w118],[w119,w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_5 : LevelN true s44_T 5 s44_d_5 := levelStep_fast (nl := 1) (nx := s44_x_4) (decHints s44_P 8 [0x12122105]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_x_5 := toC16 s44_d_5
theorem s44_n_5 : 5 = s44_d_5.length := rfl
def s44_d_6 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := levelStep_fast (nl := 5) (nx := s44_x_5) (decHints s44_P 26 [0x2121212321302fe0,0x4984437363531]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 7 := lowSearch s44_B s44_l_6 (by decide +kernel)

def s45_T : Nat := 0xccfa00faccfa00fa
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,0,4),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s45_B s17_B s17_L (by decide +kernel)
def s45_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[1,3,4,5,6,7,17,19,20,21,22,23,26,27,30,31],[0,2,8,9,10,11,12,13,14,15,16,18,24,25,28,29])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x40000000,0x80000000]
def s45_QM : List Nat := [0x1,0x4,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x1000000,0x2000000,0x10000000,0x20000000]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[0]]
def s45_d_4 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_4 : LevelN true s45_T 4 s45_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 2 [0x0]) s45_cfg (LevelN_nil true s45_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 5 := lowSearch s45_B s45_l_4 (by decide +kernel)

def s46_T : Nat := 0xfecc72fafecc72fa
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s46_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_1 : SliceProp true s46_R s46_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],true) := mkSlice (w := 4) s46_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_2 : SliceProp true s46_R s46_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s46_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_3 : SliceProp true s46_R s46_T (0xa0a0a0a0a0a0a0a0,5,[1,3,4],true) := mkSlice (w := 5) s46_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_4 : SliceProp true s46_R s46_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s46_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_5 : SliceProp true s46_R s46_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s46_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_6 : SliceProp true s46_R s46_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s46_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_7 : SliceProp true s46_R s46_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s46_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_8 : SliceProp true s46_R s46_T (0x55005500550055,3,[1,2,4],false) := mkSlice (w := 0) s46_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_9 : SliceProp true s46_R s46_T (0xcccc0000cccc,3,[0,2,3],false) := mkSlice (w := 2) s46_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_10 : SliceProp true s46_R s46_T (0xff000000ff00,3,[0,1,2],false) := mkSlice (w := 8) s46_B s0_B s0_L (by decide +kernel)
def s46_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],true),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xa0a0a0a0a0a0a0a0,5,[1,3,4],true),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xffff0000ffff,4,[0,1,2,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0x55005500550055,3,[1,2,4],false),(0xcccc0000cccc,3,[0,2,3],false),(0xff000000ff00,3,[0,1,2],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_10
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(3,[(0,0,2)]),(1,[(1,1,3)]),(0,[(1,1,3)]),(1,[(2,1,3)]),(0,[(2,1,3)]),(2,[(2,1,3)]),(3,[(3,0,2)])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[1,3,4,5,6,7,9,12,13,14,18,19,22,23,25,26,27,28,29,30,31],[0,2,8,10,11,15,16,17,20,21,24])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x200,0x1000,0x2000,0x4000,0x40000,0x80000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s46_QM : List Nat := [0x1,0x4,0x100,0x400,0x800,0x8000,0x10000,0x20000,0x100000,0x200000,0x1000000]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 18 18 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[2,4,5,0,3,6,1,8,7,9,10,11,17,18,19,20],[21,22,23,12,13,14,15,16,24,25]]
def s46_d_5 : List (List Nat) := [[w0,w1,w2,w28,w57,w120],[w0,w1,w2,w28,w121],[w0,w1,w122,w2,w28],[w123,w1,w2,w28,w57],[w101,w0,w1,w2,w57],[w0,w1,w2,w124,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_5 : LevelN true s46_T 5 s46_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 25 [0xe251717722597710,0x591e7118810]) s46_cfg (LevelN_nil true s46_T 4) rfl rfl (by decide +kernel)
def s46_x_5 := toC16 s46_d_5
theorem s46_n_5 : 6 = s46_d_5.length := rfl
def s46_d_6 : List (List Nat) := [[w0,w73,w1,w2,w28,w57],[w42,w0,w1,w2,w28,w57],[w0,w69,w1,w2,w28,w57],[w0,w1,w2,w28,w57,w125],[w126,w0,w1,w2,w28,w57],[w127,w0,w1,w2,w28,w57],[w0,w1,w2,w62,w28,w57],[w119,w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_6 : LevelN true s46_T 6 s46_d_6 := levelStep_fast (nl := 6) (nx := s46_x_5) (decHints s46_P 213 [0xb101366300774841,0x844101aa10e0212,0xb2113b9110136630,0x24210590e0101774,0x3920b0b90b45b284,0x6b120e0213320e62,0x489b8b2a0e259a22,0x7b5163630e252545,0x6632284485905010,0xb2552bbab5510013,0x100136635284429c,0x725225a1b1b51b22,0x3630119510148417,0x3a1518441012e016,0xe0110770e01366]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_x_6 := toC16 s46_d_6
theorem s46_n_6 : 8 = s46_d_6.length := rfl
def s46_d_7 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_7 : LevelN true s46_T 7 s46_d_7 := levelStep_fast (nl := 8) (nx := s46_x_6) (decHints s46_P 28 [0x32e40040e36331e4,0x7b6b5b4b3b002b1e,0xeb0db5e3]) s46_cfg s46_l_6 s46_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 8 := lowSearch s46_B s46_l_7 (by decide +kernel)

def s47_T : Nat := 0xecd8a0f0ecd8a0f0
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,0,4),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s47_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_1 : SliceProp true s47_R s47_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],true) := mkSlice (w := 4) s47_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_2 : SliceProp true s47_R s47_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s47_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_3 : SliceProp true s47_R s47_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s47_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_4 : SliceProp true s47_R s47_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s47_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_5 : SliceProp true s47_R s47_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s47_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_6 : SliceProp true s47_R s47_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) s47_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_7 : SliceProp true s47_R s47_T (0x4444444444444444,3,[2,3,4],false) := mkSlice (w := 2) s47_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_8 : SliceProp true s47_R s47_T (0xff000000ff0000,3,[0,1,2],false) := mkSlice (w := 16) s47_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_9 : SliceProp true s47_R s47_T (0xaa00aa00aa00aa,3,[1,2,4],false) := mkSlice (w := 1) s47_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_10 : SliceProp true s47_R s47_T (0x5555000055550000,3,[1,2,3],false) := mkSlice (w := 16) s47_B s8_B s8_L (by decide +kernel)
def s47_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],true),(0x3333333333333333,5,[0,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false),(0x4444444444444444,3,[2,3,4],false),(0xff000000ff0000,3,[0,1,2],false),(0xaa00aa00aa00aa,3,[1,2,4],false),(0x5555000055550000,3,[1,2,3],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_10
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(1,[(0,0,2)]),(1,[(1,0,2)]),(0,[(1,0,3)]),(1,[(3,0,2)])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[4,5,6,7,13,15,19,20,22,23,26,27,29,30,31],[0,1,2,3,8,9,10,11,12,14,16,17,18,21,24,25,28])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [0x10,0x20,0x40,0x80,0x2000,0x8000,0x80000,0x100000,0x400000,0x800000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s47_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x40000,0x200000,0x1000000,0x2000000,0x10000000]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 15 15 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[4,0,1,5,6,8,2,3,9,15,7,13,16,12,17,18],[14,11,10]]
def s47_d_3 : List (List Nat) := [[w46,w6,w1,w128]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_3 : LevelN true s47_T 3 s47_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 0 []) s47_cfg (LevelN_nil true s47_T 2) rfl rfl (by decide +kernel)
def s47_x_3 := toC16 s47_d_3
theorem s47_n_3 : 1 = s47_d_3.length := rfl
def s47_d_4 : List (List Nat) := [[w6,w1,w2,w28,w128],[w0,w129,w2,w28,w128],[w130,w0,w2,w28,w128],[w46,w0,w1,w2,w128]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_4 : LevelN true s47_T 4 s47_d_4 := levelStep_fast (nl := 1) (nx := s47_x_3) (decHints s47_P 2 [0x99]) s47_cfg s47_l_3 s47_n_3 rfl (by decide +kernel)
def s47_x_4 := toC16 s47_d_4
theorem s47_n_4 : 4 = s47_d_4.length := rfl
def s47_d_5 : List (List Nat) := [[w0,w1,w2,w28,w128],[w131,w0,w1,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_5 : LevelN true s47_T 5 s47_d_5 := levelStep_fast (nl := 4) (nx := s47_x_4) (decHints s47_P 16 [0x545004b83b1b4549,0x505]) s47_cfg s47_l_4 s47_n_4 rfl (by decide +kernel)
def s47_x_5 := toC16 s47_d_5
theorem s47_n_5 : 2 = s47_d_5.length := rfl
def s47_d_6 : List (List Nat) := [[w132,w0,w1,w2,w28,w57],[w0,w1,w2,w28,w32,w57],[w87,w0,w1,w2,w28,w57],[w133,w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_6 : LevelN true s47_T 6 s47_d_6 := levelStep_fast (nl := 2) (nx := s47_x_5) (decHints s47_P 115 [0x110e06b220677630,0x30342ba5530e035,0xb0b74767646aa0e,0xb40b8332422b2b8,0x8223677600411419,0xa7b033083811343,0x1b5b00e20067764,0x550a4503005110e,0x505b]) s47_cfg s47_l_5 s47_n_5 rfl (by decide +kernel)
def s47_x_6 := toC16 s47_d_6
theorem s47_n_6 : 4 = s47_d_6.length := rfl
def s47_d_7 : List (List Nat) := [[w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_7 : LevelN true s47_T 7 s47_d_7 := levelStep_fast (nl := 4) (nx := s47_x_6) (decHints s47_P 24 [0xe14b3b1b91e26776,0xe11e23e176761e21,0x5]) s47_cfg s47_l_6 s47_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 8 := lowSearch s47_B s47_l_7 (by decide +kernel)

def stop_T : Nat := 0xfcf8f3e24c08ffaa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,19,23),(3,0,8),(4,1,17),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,9,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,8,[0,1,2,4,5],true) := mkSlice (w := 8) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0x5555555555555555,8,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xffffffff00000000,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,7,[1,2,4,5],true) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xff00ff00000000,6,[0,1,2,4],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0x5555555500000000,6,[1,2,3,4],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,6,[0,2,4,5],true) := mkSlice (w := 10) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,6,[0,2,4,5],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x3333333333333333,5,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xffffffff,5,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xffff0000ffff,5,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0x5050505050505050,5,[1,3,4,5],false) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xf000f000f000f,5,[0,1,4,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,5,[0,2,3,5],false) := mkSlice (w := 18) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0x505050505050505,5,[1,3,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0x8800880088008800,5,[2,4,5],true) := mkSlice (w := 11) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xf0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xff000000ff0000,4,[0,1,2,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xff000000ff000000,4,[0,1,2,5],false) := mkSlice (w := 24) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xcccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0x3333333300000000,4,[0,2,3,4],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xf000f000f000f0,4,[0,1,4,5],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x3030303030303030,4,[0,3,4,5],false) := mkSlice (w := 4) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],false) := mkSlice (w := 6) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0x33003300330033,4,[0,2,4,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xffff00000000,4,[0,1,2,3],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0x1111111111111111,4,[2,3,4,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xff000000ff,4,[0,1,2,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0x4444444444444444,4,[2,3,4,5],false) := mkSlice (w := 2) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xcccc0000cccc,4,[0,2,3,5],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x555500005555,4,[1,2,3,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0xaa00aa0000000000,4,[1,2,4],true) := mkSlice (w := 41) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0x505050500000000,4,[1,3,4],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xf000f00000000,4,[0,1,4],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0xa000a000a000a,4,[1,4,5],true) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0x500050005000500,4,[1,4,5],true) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0x1111111100000000,3,[2,3,4],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0x555500000000,3,[1,2,3],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0xcc000000cc0000,3,[0,2,5],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0x1010101010101010,3,[3,4,5],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0xaa000000aa0000,3,[1,2,5],false) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0xc0c0c0c0,3,[0,3,4],false) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(0xff00ff00ff00ff,9,[0,1,2,4,5],false),(0xff00ff00ff00ff00,8,[0,1,2,4,5],true),(0xcccccccccccccccc,8,[0,2,3,4,5],false),(0x5555555555555555,8,[1,2,3,4,5],false),(0xffffffff00000000,7,[0,1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false),(0xaa00aa00aa00aa,7,[1,2,4,5],true),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false),(0xffff0000ffff0000,6,[0,1,2,3,5],false),(0xff00ff00000000,6,[0,1,2,4],false),(0x5555555500000000,6,[1,2,3,4],false),(0xcc00cc00cc00cc00,6,[0,2,4,5],true),(0xcc00cc00cc00cc,6,[0,2,4,5],false),(0x3333333333333333,5,[0,2,3,4,5],false),(0xffffffff,5,[0,1,2,3,4],false),(0xffff0000ffff,5,[0,1,2,3,5],false),(0x5050505050505050,5,[1,3,4,5],false),(0xf000f000f000f,5,[0,1,4,5],false),(0xcccc0000cccc0000,5,[0,2,3,5],false),(0x505050505050505,5,[1,3,4,5],false),(0xf0f0f0f00000000,5,[0,1,3,4],false),(0x8800880088008800,5,[2,4,5],true),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff000000ff0000,4,[0,1,2,5],false),(0xff000000ff000000,4,[0,1,2,5],false),(0xcccccccc,4,[0,2,3,4],false),(0x3333333300000000,4,[0,2,3,4],false),(0xffff0000,4,[0,1,2,3],false),(0xf000f000f000f0,4,[0,1,4,5],false),(0x3030303030303030,4,[0,3,4,5],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],false),(0x33003300330033,4,[0,2,4,5],false),(0xffff00000000,4,[0,1,2,3],false),(0x1111111111111111,4,[2,3,4,5],false),(0xff000000ff,4,[0,1,2,5],false),(0x4444444444444444,4,[2,3,4,5],false),(0xcccc0000cccc,4,[0,2,3,5],false),(0x555500005555,4,[1,2,3,5],false),(0xaa00aa0000000000,4,[1,2,4],true),(0x505050500000000,4,[1,3,4],false),(0xf000f00000000,4,[0,1,4],false),(0xa000a000a000a,4,[1,4,5],true),(0x500050005000500,4,[1,4,5],true),(0x1111111100000000,3,[2,3,4],false),(0x555500000000,3,[1,2,3],false),(0xcc000000cc0000,3,[0,2,5],false),(0x1010101010101010,3,[3,4,5],false),(0xaa000000aa0000,3,[1,2,5],false),(0xc0c0c0c0,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(41,[(3,1,2)]),(2,[(0,1,3),(1,0,2)]),(1,[(2,1,2),(3,5,3)]),(21,[(0,0,2)]),(6,[(2,0,1)]),(6,[(2,0,1),(0,2,3)]),(6,[(3,2,3),(2,0,1)]),(3,[(0,0,3)]),(1,[(0,1,3),(0,5,4)]),(1,[(0,1,3),(3,5,4)]),(21,[(3,1,2)]),(18,[(1,0,2)]),(3,[(2,0,3)]),(21,[(0,1,2)]),(2,[(1,0,2),(3,1,3)]),(2,[(1,0,2),(2,3,4)]),(3,[(0,0,4),(1,5,3)]),(3,[(0,0,4),(1,5,3),(0,1,4)]),(10,[(1,0,3)]),(21,[(2,1,2)]),(36,[(1,0,2)]),(6,[(1,1,2)]),(1,[(1,2,3),(0,5,4)]),(1,[(3,2,3),(3,5,1)]),(1,[(3,2,3)]),(1,[(3,2,3),(3,5,4)]),(2,[(3,1,3),(3,5,4),(1,0,2)]),(6,[(3,1,2)]),(6,[(3,1,3)]),(2,[(3,1,4),(1,0,2)]),(6,[(0,2,3)]),(6,[(3,2,3)]),(0,[(0,1,2)]),(0,[(0,2,3),(3,5,1)]),(0,[(0,1,2),(3,5,3)]),(0,[(0,1,2),(1,5,3)]),(2,[(3,1,3)]),(0,[(0,2,4),(3,5,1)]),(2,[(3,1,4)]),(0,[(3,2,3),(3,5,4),(0,1,2)]),(0,[(3,2,3),(0,1,2)]),(2,[(0,1,4)]),(0,[(2,1,2),(1,5,3)]),(0,[(2,1,2),(1,5,3),(0,3,4)]),(2,[(0,1,3)]),(0,[(2,1,2),(3,5,3)]),(2,[(0,1,4),(0,1,3)]),(0,[(2,1,2),(3,5,4)]),(0,[(2,1,2),(3,5,4),(3,3,4)]),(0,[(2,1,2)]),(0,[(2,1,2),(0,2,3)]),(0,[(2,1,2),(0,2,4)]),(2,[(2,3,4),(3,5,1)]),(5,[(2,3,4)]),(0,[(0,2,4),(3,5,3),(2,1,2)]),(0,[(3,3,4),(2,1,2),(0,2,4)]),(18,[(2,1,3)]),(0,[(2,1,2),(0,3,4)]),(18,[(0,1,3)]),(0,[(3,3,4),(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3),(0,1,3)]),(2,[(2,3,4)]),(0,[(0,1,3),(0,5,4)]),(0,[(0,3,4),(3,5,1)]),(2,[(0,3,4)]),(0,[(0,1,3),(3,5,4)]),(0,[(0,1,3),(0,1,4)]),(0,[(0,1,4),(1,5,3),(0,1,3)]),(0,[(0,1,3),(0,2,4)]),(0,[(2,1,3),(0,5,4)]),(0,[(2,1,3),(3,5,4)]),(0,[(2,1,3)]),(0,[(2,1,3),(0,2,3)]),(0,[(2,1,3),(0,2,4)]),(0,[(2,1,3),(0,3,4)]),(0,[(0,1,4)]),(1,[(0,1,4),(1,5,2)]),(2,[(2,1,4)]),(0,[(0,1,4),(1,5,3)]),(0,[(0,1,4),(1,5,3),(0,2,4)]),(2,[(3,1,3),(1,5,4)]),(0,[(0,1,4),(3,5,3)]),(2,[(0,1,3),(1,5,4)]),(0,[(0,1,4),(0,2,4)]),(2,[(0,1,4),(3,5,3)]),(2,[(1,1,4)]),(0,[(0,1,4),(0,3,4)]),(2,[(3,1,3),(3,5,4)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(0,2,4),(3,5,3)]),(0,[(0,2,3),(1,2,3)]),(0,[(1,2,3)]),(0,[(1,2,3),(0,5,1)]),(0,[(0,3,4),(1,2,3)]),(0,[(1,2,3),(0,5,4)]),(0,[(2,2,3),(3,5,1)]),(0,[(2,2,3),(3,2,3)]),(0,[(3,2,3),(3,5,1)]),(0,[(3,2,3),(3,5,4)]),(0,[(3,2,3)]),(0,[(3,2,3),(0,2,4)]),(0,[(0,2,4)]),(0,[(0,2,4),(1,5,3)]),(0,[(0,2,4),(3,3,4)]),(2,[(1,1,4),(0,5,3)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(1,[(0,3,4),(1,5,2)]),(0,[(3,3,4),(0,3,4)]),(0,[(3,3,4)]),(0,[(3,3,4),(3,5,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,19,26,27,30,33,37,38,39,40,41,44,45,46,47,51,52,53,54,55,58,59,60,61,62,63],[0,2,4,6,16,17,18,20,21,22,23,24,25,28,29,31,32,34,35,36,42,43,48,49,50,56,57])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x2,0x8,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x4000000,0x8000000,0x40000000,0x200000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM : List Nat := [0x1,0x4,0x10,0x40,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x80000000,0x100000000,0x400000000,0x800000000,0x1000000000,0x40000000000,0x80000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x100000000000000,0x200000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 163 163 134217727 37 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[4,7,5,8,18,20,9,14,13,10,16,2,17,15,22,19],[11,27,26,3,6,25,39,1,0,24,33,29,21,32,37,36],[46,41,43,31,12,34,44,38,40,49,62,48,23,114,28,30],[42,90,74,79,107,52,47,70,76,80,93,111,60,67,88,112],[68,163,165,137,73,164,166,167,168,169,173,174,176,56,61,77],[85,157,105,170,171,178,179,219,59,175,177,182,199,207,154,161],[172,65,180,181,71,187,188,194,195,196,197,204,208,319,365,184],[186,190,192,193,200,201,202,210,212,217,228,229,230,87,259,260],[263,276,284,285,320,140,51,63,183,189,198,203,205,206,209,211],[213,216,218,220,221,222,225,227,231,232,234,236,242,243,253,258],[113,264,267,268,269,270,278,127,331,388,142,191,130,214,215,223],[224,226,233,235,185,82,83,86,245,247,248,250,252,254,255,261],[266,272,274,275,279,286,287,293,296,297,298,305,307,326,330,332],[333,135,156,66,35,57,58,45,75,128,131,134,237,239,240,241],[244,246,249,251,257,262,265,271,273,277,280,281,288,289,292,295],[299,301,302,303,304,308,310,312,313,314,316,317,318,322,323,324],[325,327,329,338,342,344,358,366,371,385,386]]
def stop_d_5 : List (List Nat) := [[w134,w0,w1,w2,w32,w135],[w136,w1,w2,w32,w137,w138],[w1,w139,w140,w32,w57],[w136,w1,w2,w140,w32],[w141,w1,w140,w32,w57],[w134,w0,w1,w2,w32,w142],[w134,w133,w0,w1,w2,w135]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 10 [0x5c5cacacbcec5cbb,0x5cbb]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 7 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[w0,w12,w1,w140,w32,w57],[w0,w1,w2,w32,w143,w144,w138],[w0,w1,w2,w32,w57,w145,w138],[w146,w0,w1,w2,w147,w32,w57],[w10,w134,w0,w1,w32,w57,w138],[w146,w10,w0,w1,w148,w32,w57],[w0,w1,w2,w32,w57,w149,w138],[w150,w0,w1,w148,w2,w32,w57],[w0,w69,w2,w32,w135,w138],[w0,w1,w2,w151,w57,w138],[w0,w1,w2,w152,w32,w57,w138],[w0,w153,w1,w2,w32,w143,w135],[w0,w1,w148,w2,w32,w57,w135],[w154,w0,w153,w1,w2,w32,w143],[w134,w0,w153,w1,w2,w32,w57],[w155,w0,w153,w2,w32,w143,w57],[w156,w0,w1,w32,w57,w138],[w11,w1,w2,w32,w57,w137,w138],[w157,w1,w2,w32,w57,w137,w138],[w1,w2,w32,w57,w137,w158,w138],[w11,w1,w2,w140,w32,w57,w138],[w1,w2,w140,w32,w57,w159],[w160,w0,w1,w2,w140,w32,w57],[w11,w1,w2,w140,w32,w57],[w1,w2,w140,w161,w32,w57],[w157,w1,w2,w140,w32,w57],[w134,w0,w1,w2,w32,w125,w138],[w1,w2,w32,w57,w162,w163,w138],[w133,w0,w1,w2,w57,w145,w138],[w0,w1,w148,w164,w28,w57,w138],[w0,w1,w148,w67,w28,w165,w138],[w146,w0,w1,w148,w67,w28],[w155,w0,w2,w67,w28,w138],[w0,w166,w2,w147,w28,w57],[w10,w0,w166,w148,w28,w57],[w133,w0,w1,w2,w57,w149,w138],[w150,w133,w0,w1,w148,w2,w57],[w0,w69,w148,w2,w28,w135],[w167,w0,w69,w2,w28,w135],[w168,w0,w69,w153,w2,w28,w57],[w133,w0,w1,w2,w152,w57,w138],[w169,w0,w1,w28,w57,w138],[w0,w1,w2,w170,w28,w135,w138],[w171,w0,w1,w2,w28,w138],[w133,w0,w153,w1,w2,w143,w135],[w0,w1,w2,w140,w28,w135],[w134,w0,w1,w2,w28,w135],[w154,w133,w0,w153,w1,w2,w143],[w154,w0,w1,w2,w140,w28],[w0,w1,w172,w148,w28,w57],[w134,w133,w0,w153,w1,w2,w57],[w155,w133,w0,w153,w2,w143,w57],[w156,w133,w0,w1,w57,w138],[w0,w1,w148,w173,w28,w57],[w0,w136,w1,w2,w28,w137,w138],[w0,w1,w139,w140,w28,w57],[w168,w0,w1,w140,w28,w57],[w0,w166,w2,w140,w28,w57],[w0,w1,w174,w140,w28,w57],[w0,w1,w2,w140,w28,w175],[w0,w136,w1,w2,w140,w28],[w141,w0,w1,w140,w28,w57],[w1,w176,w2,w140,w28,w57],[w177,w0,w1,w2,w140,w28],[w1,w2,w140,w178,w28,w57],[w179,w0,w2,w140,w28,w57],[w95,w0,w166,w148,w28,w57],[w134,w0,w166,w2,w28,w57],[w180,w0,w166,w148,w28,w57],[w181,w0,w1,w28,w57,w138],[w0,w166,w2,w28,w143,w57,w163],[w182,w0,w1,w2,w28,w57,w163],[w183,w182,w0,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 7) (nx := stop_x_5) (decHints stop_P 401 [0xaecadcaaec5cabba,0xc6caabd8b9bec5ca,0x7ca5b8b9becbc9a6,0xebeb1d1d5cfb8c8c,0x5c0eebfbebebfb7c,0xeb5cfb8c8cebeb7c,0x5cfb7cebeb1ddbdb,0x60f65c89fa8b9b7c,0xcaa6cbc60f540dfa,0x99fa0fabbeba1ba6,0x9f8bbb4bbb9b4b9b,0xb5cabbabbbbbc9b9,0xcaabcecaa70fbbab,0x2eabbaaecacac3de,0xac5c5cacec3dbcbc,0xcaecec5c1ea5cb0f,0xbcec1ea70fbcabc5,0xfaacaa5c0eac3dec,0xbaecaaec3dacbbc0,0x3cd0f1b6cecacacb,0x7b3b227b3b23b9b9,0x3b3b8cfb3b3bbcbc,0x5997b6b6b5008cfb,0xb4c5bbbb2c7b57b5,0x7b6b6b5c5c0c7ca5,0x7b1e6b7b7babab7b,0xf0d7b7c7c71f7b6b,0xc8cfb28cfba50c71,0xb6bab6b773bab5c5,0x4ce0f60f770e6b73,0x5c3babac3c1e6b4c,0xf226b6b3b3b005c,0xc57b7bbbbba1bbce,0x50c5aa70fdcaa0f2,0xb6b0c5bbbbac3c3b,0x2c6b0c5bbbb5500a,0xac3c2b2b0c0c5c5c,0x50c0c2b2bacacb0f,0x5c3babaac0faca0c,0x3b53b5ac3c5c5c3b,0xb99ac3c3b5ac3c77,0x5500bbbb0e50c7b7,0x52c6b9d52c6bbbbb,0x2c7b57b55992c6b5,0x5ac3c9d5bbbb7bbb]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 73 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w1,w2,w32,w57,w184,w138],[w185,w0,w1,w2,w32,w57,w138],[w95,w0,w12,w1,w32,w57,w138],[w0,w1,w2,w32,w57,w144,w138],[w0,w1,w2,w67,w32,w57,w138],[w0,w1,w2,w147,w32,w57,w138],[w10,w0,w1,w58,w32,w57,w138],[w10,w0,w1,w148,w32,w57,w138],[w10,w0,w1,w2,w32,w143,w57,w138],[w146,w10,w0,w1,w2,w32,w57,w138],[w126,w0,w69,w2,w32,w57,w138],[w0,w186,w1,w2,w32,w57,w138],[w150,w0,w1,w2,w32,w57,w138],[w0,w69,w153,w2,w32,w57,w138],[w0,w69,w1,w148,w2,w32,w57,w138],[w187,w0,w1,w2,w32,w57,w138],[w0,w1,w2,w32,w57,w188,w138],[w126,w0,w1,w58,w2,w32,w57,w138],[w126,w0,w1,w148,w2,w32,w57,w138],[w126,w0,w1,w2,w32,w143,w57,w138],[w0,w153,w1,w2,w32,w57,w135,w138],[w0,w1,w2,w32,w57,w135,w138],[w154,w0,w153,w1,w2,w32,w57,w138],[w154,w0,w1,w2,w32,w57,w138],[w0,w153,w1,w148,w2,w32,w57],[w0,w153,w1,w2,w32,w143,w57],[w109,w0,w1,w2,w32,w57,w138],[w0,w1,w58,w32,w57,w117,w138],[w0,w189,w1,w2,w32,w57,w138],[w0,w1,w2,w32,w143,w57,w117,w138],[w0,w1,w2,w32,w57,w137,w138],[w0,w190,w1,w2,w32,w57,w138],[w191,w95,w0,w1,w32,w57,w138],[w0,w192,w1,w2,w32,w57,w138],[w0,w1,w2,w140,w32,w57,w138],[w0,w1,w2,w140,w32,w57],[w95,w0,w1,w148,w32,w57,w138],[w193,w0,w1,w2,w32,w57,w138],[w0,w1,w2,w32,w57,w165,w138],[w134,w0,w1,w2,w32,w57,w138],[w146,w0,w1,w148,w2,w32,w57],[w155,w0,w1,w2,w32,w143,w57,w138],[w155,w0,w1,w2,w32,w57,w138],[w0,w1,w2,w32,w143,w57,w163,w138],[w146,w0,w1,w2,w32,w143,w57],[w0,w194,w1,w2,w32,w57,w138],[w0,w1,w2,w28,w57,w195,w138],[w196,w0,w1,w2,w28,w57,w138],[w0,w197,w1,w2,w28,w57,w138],[w185,w0,w1,w148,w28,w57,w138],[w198,w185,w0,w1,w28,w57,w138],[w0,w1,w2,w28,w199,w138],[w177,w0,w1,w2,w28,w57,w138],[w177,w0,w1,w2,w28,w138],[w95,w0,w200,w1,w28,w57,w138],[w95,w201,w0,w1,w28,w57,w138],[w0,w12,w1,w140,w28,w57,w138],[w0,w12,w1,w140,w28,w57],[w134,w0,w12,w1,w28,w57,w138],[w146,w0,w12,w1,w148,w28,w57],[w0,w1,w2,w28,w57,w202,w138],[w0,w203,w1,w2,w28,w57,w138],[w0,w1,w2,w28,w143,w144,w138],[w0,w1,w2,w28,w57,w145,w138],[w0,w1,w148,w67,w28,w57,w138],[w0,w1,w2,w204,w28,w57,w138],[w205,w0,w1,w2,w28,w57,w138],[w0,w1,w2,w67,w28,w143,w138],[w146,w0,w1,w2,w67,w28,w138],[w0,w1,w58,w147,w28,w57,w138],[w206,w0,w1,w2,w28,w57,w138],[w0,w1,w2,w147,w28,w57,w207],[w146,w0,w1,w2,w147,w28,w57],[w10,w0,w1,w208,w28,w57,w138],[w10,w209,w0,w1,w28,w57,w138],[w0,w1,w148,w210,w28,w57,w138],[w10,w0,w1,w148,w28,w57,w165,w138],[w10,w134,w0,w1,w148,w28,w57,w138],[w10,w134,w0,w1,w28,w57,w138],[w10,w0,w1,w148,w28,w57,w207]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 73) (nx := stop_x_6) (decHints stop_P 2461 [0x8beb1e4b1e1b6c4b,0xbb9beb9b8b9b8b4b,0x5ba5baebfbebeb4b,0xba5b4b5beb1b4b1b,0x1b1bcbebcb1eeba5,0x9b3c8beb66bbbbeb,0x5ba5b5ba8b8b4b0e,0x1b1b6ccbcb3c5baa,0x4b1e1b6c4bbb663c,0x1b1bfbfb4bbbac1e,0xb0ea3cbb6c3cbb4b,0x60fbb0ea1ba5b5b4,0xeabb6ca1ba6ca1ba,0xbda6c6cbb4b4beb0,0xb9b8ba8beba1d0ea,0x4bebfbabd9beb9b8,0xa5beb1eaeb5b1b5b,0xacbebcb0eeb5ba5b,0xdfaeb6670feba0fa,0x9b8b9b8ba8baa230,0xb1babcacaaca9bac,0xa5ba5bafbfb5b4b5,0xcaab4fcbcb3cabca,0xcabc3cb4f3cbc663,0x8ba8b9b7c9b8baa7,0x4b61babbadadca9b,0xeabb5b65b6fbfb6,0x3cebeb3c7ccbcbad,0x1b0eab0fbbbbadaa,0x6c6c0eabbaaeb4ba,0x5b5babb6ca1ba1ba,0xa99aa96c6cbb4baa,0xa6a6abca6ca4ba1b,0xb6ca1baa4b6c6c0e,0xac0f4bbb7c5b5bab,0xfa9ccd0fbbbb6ca,0x1c630df3ca0f3cae,0x1caebbcaa4bfb5ba,0xfb0f6bceb9cc4baa,0xb5b5beb1cd0f730d,0xcfb1c8c7ceb5b5bd,0xe5bfb1c1ceb5b9c1,0xb8bfb8b9bfb9b8b1,0xcfb8c8c5cfb8c8c9,0xbfb1baa1b0efb7ca,0x8b7cfb3cfba9fcbc,0x66eb8b8b7c0e9b7c,0xccbcbb9f1baa1bfb,0xf0e7cfbfb5b665b7,0xb7c7cbc7cc9f7cd1,0x1c8c3c3c7c81ffbf,0x1cfb5b9c1cfbfb1c,0xb1e5beb0e6fbfb1c,0xfbeb91febfbfb66f,0xccc97cbc7c5c5b5b,0x1b1bfb10f1b7cfb1,0xb0e9beb8b5c81f6a,0xb1baa1bfbeb8b8be,0xeb52febeb0ecbebe,0x1d1d5cfb8c8c7c0e,0x7c5c1eebfb7cebeb,0x7cfc7cfc0e7cebeb,0x8b7c8b9b7c9b8bfc,0xb6fbbc7cfc0e7c9b,0xcbfca1ba1bfbfb6f,0x6c1eeb5b65b6cb7c,0x9cc3c1cfba1bc4fa,0xc65c1ba1bebf0f1b,0x40df9ccfb5b7cfb1,0x1c962fbdfb1c6eb0,0xf5cbb5b6fb3cebfb,0xdbd62fbd10f65b01,0xb9b8beb8bebeb1d1,0xebeb62fbd9beb9b8,0xb6eb6ebeb91febfb,0x4beb1b5cebeb5b65,0xeeb20fe1faeba1ba,0xeb20f0eebcbebcb0,0xb1c95b6eb65b5b0e,0xefb3c50f65b5b6e,0xb9bac9b8b8bac11f,0xc1baa1b65b5b68b9,0x665bfbfb50fcbcb3,0xac50f3c040df3c5b,0x3c3c5cfbfb3cbc1e,0x9bb5c995cbc3c50f,0x5ba5b66ad966bb2e,0xe1fad5cbbaa5c5ba,0x5c7cbb5bbbbb5b5c,0xcbbf1fbb66ad5cad,0x66fc9fc99fc5cbb5,0xeb5bfc5b66fc99fc,0xfcfc11febeb01f5b,0xbbbbcbc5ba1ffc5b,0xb0e9bfb8b66fcfcb,0xb1b5b5b0e1b8b8b4,0x6fba5b5ba6ccbcbf,0xb1e1b6c8c0e4bbb6,0xb6cfb1b1b4bbb6c4,0xba6cabb4bfbbb3cf,0xa10fabbaaeba1ba1,0x8babba1bb1fa4b0e,0x8ca9b8c9b8b9b8ba,0x5b0ea7c10fa8c0ea,0xb5b10fcbcbfb5baa,0xffbaa7c66fb5b1b4,0x6ca10f7cfbebeb10,0xadc0ea72fabbcc9a,0xba8b9b02f9b8b82f,0x5c5bfb5bfbabb9b8,0xcb92f0ea6a6abbbb,0x1b64b6bb92fcb92f,0x8b9b8b4b8baaebeb,0x1b6c8c0e4b9b8c9b,0x5b0e1b4bbb6c4b1e,0xaa5b6ccbcbfb1b5b,0x1eeb1b1bbb66fb5b,0x4bb1fa4b5c4bbbfb,0x1b0eabb4baa5c4ba,0x8babbeba1ba6c0ea,0x8ca9b8c9b8b9b8ba,0xea7c540dfa8c0ea,0x40dfcbcbfb5baa5b,0xa7c66fb4b5b5b1b8,0x4faa7c3cfbc4ffba,0x8ba8b9bbc9b8baad,0xa43fbbaabcadca9b,0xb5c5bfb5bfbabb1e,0xcb7d2ea6a6d9fbbb,0xbb7daa4b661bbccb,0xf2eabc3cbb3cecbb,0x2ea7d2eaa2f5ea53,0xbcbc5c1ea60fab2f,0xd9f3c7d5cec5cd9f,0xcbcecbc7d9ea3c5c,0x93c7dec3c3cbcbb3,0x1ba6ca4ba7ca99aa,0xca1baa4b6caa0e6a,0x4bebbb5c5c4babb6,0x8b8b4bbcbbbb6caa,0xb61b1b8b9b9b8c9b,0xebfb6ccbcbfb65b5,0x6c8c0e4ba66a3ceb,0x1b1b4bbb6c4b1e1b,0x5c4bbbfbfbadfb6c,0x6ceb0e4b1e1b6c4b,0x9beb9b8b9b8b4b8b,0xbeb5bfb10feb4bbb,0xa6a64b6eb1b4b1b5,0xbb1b1bcbebcb1eeb,0xac9b8b8b4ba66aeb,0xa6fb5b5bfb8b9b9b,0xca1b1b6ccbcb3c6a,0xb1e1b6c4baa3c663,0xc0f4b4bbb6cac0e4,0x6c1b1bbbf1f3ce4f,0xabc5c5c9ecbb1e3c,0x66ececbbaabc3c0e,0xbec966bb2e9bbec9,0xbb3cbbbb3c66d0fb,0xb5bcc9ececbcbbec,0xb8ca1f3cfbfbfc6e,0xbfb8b9b9b8c9b8b8,0x6fccbcbfb1baa1bf,0xb8c8c7c66eb65b5b,0xcfb7cfcfb8c8c5cf,0xf7cfb3cfbfcfbfb5,0xeb9eb1ba3ccc9a63,0x66bd9bd966db66bc,0x66ebebbb3ceb993c,0x9b8c9b8b9b8b8c8b,0xbcfb8c8c5cfb8c8c,0xfb1baa1bebebfb7c,0x6fb5b665bd1fcbcb,0xc7c5c7cfbebeb7c6,0x89b8b9b8bbbbb7cb,0xb75212133470b80b,0x331701310cbdbcbd,0xb0b28b9b9b8b0e37,0xdbcbcbdb0b220b20,0xb8b7757ac3c772b7,0x180b0b8bbbb9b8b9,0x70071dbcbcbdb122,0x29972b7757757711,0x4b1b4b2c0e051e12,0xc1e50e150d7b7b4b,0xbb00112299111e52,0x8448557b7b4b4bbb,0x1e30e1b4b1b1b1e1,0x31b81b81e174b4b7,0x1e31e136e178481e,0xb9b9b8b1e371b1b7,0xbcbdb122180b0b88,0xb2b1b4b700711dbc,0x2b1e12b8ab82b4b4,0xb4b2b72b572b1b1b,0x1b2b1e182bab84b2,0x184b4b872b571b2b,0xb4b70e1b4b1b1b1e,0x178581b81b81e174,0x3b50e13b71b1b75e,0xe1330e10c11b4b11,0xb1133223b5114450,0x2aba5abbbb53bbbb,0xab55ab0b0b1e5442,0xab55abab55ab2211,0xbaeca0caaba5a4da,0xeca30fdca60fecaa,0x54d5ab54d50e24ca,0xab0c1eab4d54d54d,0xfabab0cab0cab0c,0x30f4c4cab55dcab3,0x4c52110b0b114cdc,0xb114c14b4b1b4b22,0xb54c551b1b54caba,0x990e50e20eab0e5a,0xc2e52c5003b5bbbb,0x2559b8b9b8bbbbb4,0xb50b4d554d0b20b,0xcbdbcbdb55ab20b2,0x8b9b8b3003551010,0x220b20b0b2bbbb9b,0x71001dbcbcbdb0b,0x8c50dfa0f541e570,0xf000e33b3322448,0x87bd9b8b9b8b07f7,0x3b7212133470b80b,0x320207ebcbdbcbdb,0xdf7b7b11bcbc991e,0x22c83f2c73f2cf50,0x3b2c2c3b2c002c1e,0xb8b78b9b79b8bc2f,0xb70b17170b1ac3c9,0xb70ecb7db0b10b1a,0xb9b8b72b772b7dbd,0xbdb122180b0b88b9,0x7bcbc772002dbcbc,0xf2b82b8ac3c2b73b,0xe023b3b222c3bd2,0xb4228842b2b002b2,0xc2f3b3bbcbc2b2b7,0x11bbbb02b02b3b3b,0x6b5223355224456b,0x2080b0b88b9b9b8b,0x2b277dbcbcbdb02,0xb7b2babac3c222b0,0xe2f58bbbb72b2b77,0x2b2b252256b50058,0x70e277227887757b,0x3b6b00160dfb0f57,0x114b4b13b112b0e7,0x153b0b10b10b1b4b,0x3b511443b5514c0e,0x3b0ebbab11220b0b,0xab11b4b994b4b5,0xb502022c3b1e253b,0x3b4cab7b73f283f3,0x60df3b1252c2c225,0xb0b4c660df114c5,0xc0f6c4c224c4c211,0xc4cabab4c6c760df,0x5993b4c4c3b4c5d4,0xbbb522522c7b57b5,0x4c0e5f2f57bbbbb7,0x53b55]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w146,w10,w0,w1,w148,w28,w57],[w0,w1,w2,w28,w57,w149,w138],[w155,w10,w0,w2,w28,w57,w138],[w0,w1,w2,w211,w28,w57,w138],[w10,w0,w166,w2,w28,w57,w138],[w10,w0,w1,w174,w28,w57,w138],[w212,w0,w1,w2,w28,w57,w138],[w10,w0,w1,w213,w28,w57,w138],[w214,w0,w1,w2,w28,w57,w138],[w10,w0,w1,w215,w28,w57,w138],[w0,w69,w2,w28,w57,w188,w138],[w109,w0,w69,w2,w28,w57,w138],[w0,w192,w69,w2,w28,w57,w138],[w0,w69,w1,w2,w28,w57,w216],[w0,w69,w1,w2,w217,w28,w57],[w155,w0,w69,w2,w28,w57,w138],[w155,w0,w186,w2,w28,w57,w138],[w154,w0,w186,w1,w2,w28,w138],[w0,w69,w218,w2,w28,w57,w138],[w150,w0,w1,w148,w2,w28,w57],[w167,w150,w0,w1,w2,w28,w57],[w0,w69,w153,w2,w28,w135,w138],[w0,w69,w2,w28,w135,w138],[w154,w0,w69,w153,w2,w28,w138],[w0,w69,w153,w148,w2,w28,w57],[w167,w0,w69,w153,w2,w28,w57],[w0,w69,w153,w2,w28,w143,w57],[w219,w0,w69,w153,w2,w28,w57],[w0,w69,w1,w2,w28,w57,w220],[w0,w69,w1,w2,w140,w28,w57],[w0,w1,w148,w2,w221,w28,w57,w138],[w222,w0,w1,w148,w2,w28,w57,w138],[w222,w0,w1,w2,w28,w57,w138],[w0,w223,w1,w2,w28,w57,w138],[w0,w69,w224,w2,w28,w57,w138],[w0,w225,w1,w2,w28,w57,w138],[w0,w69,w226,w2,w28,w57,w138],[w168,w0,w69,w1,w2,w28,w57,w138],[w0,w69,w1,w213,w2,w28,w57,w138],[w126,w0,w1,w2,w227,w28,w57],[w228,w126,w0,w1,w2,w28,w57],[w187,w0,w1,w148,w2,w28,w57],[w167,w187,w0,w1,w2,w28,w57],[w126,w0,w1,w2,w28,w57,w220],[w126,w0,w1,w2,w140,w28,w57],[w0,w1,w2,w152,w28,w57,w138],[w126,w193,w0,w2,w28,w57,w138],[w0,w1,w2,w28,w57,w229,w138],[w230,w0,w1,w2,w28,w57,w138],[w126,w168,w0,w1,w2,w28,w57,w138],[w193,w0,w153,w2,w28,w57,w138],[w0,w153,w1,w2,w28,w199,w138],[w177,w0,w153,w1,w2,w28,w138],[w0,w200,w1,w231,w28,w57,w138],[w0,w1,w2,w231,w28,w57,w135,w138],[w154,w0,w1,w2,w231,w28,w57,w138],[w0,w153,w1,w148,w231,w28,w57],[w0,w153,w1,w2,w170,w28,w57,w138],[w219,w0,w153,w1,w2,w231,w28,w57],[w232,w233,w0,w1,w28,w57,w138],[w233,w0,w1,w2,w28,w57,w135,w138],[w233,w154,w0,w1,w2,w28,w57,w138],[w233,w0,w153,w1,w148,w28,w57],[w0,w1,w234,w2,w28,w57,w138],[w155,w0,w153,w2,w28,w57,w138],[w0,w186,w1,w2,w28,w135,w138],[w133,w0,w153,w1,w2,w57,w135,w138],[w0,w153,w1,w235,w28,w57,w138],[w236,w0,w153,w1,w28,w57,w138],[w167,w0,w153,w1,w2,w28,w57,w135],[w0,w153,w1,w2,w28,w143,w135],[w95,w0,w1,w2,w28,w135,w138],[w0,w1,w235,w28,w57,w138],[w0,w1,w148,w2,w28,w57,w135],[w167,w0,w1,w2,w28,w57,w135],[w0,w1,w2,w28,w143,w135,w138],[w0,w194,w153,w2,w28,w57,w138],[w187,w154,w0,w1,w2,w28,w138],[w154,w133,w0,w153,w1,w2,w57,w138],[w167,w154,w0,w153,w1,w2,w28,w57]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 73) (nx := stop_x_6) (decHints stop_P 1790 [0xb0e23bab3b23b3b2,0xc2f2c2e3b5599553,0xe3b860dfd0fecab,0x9b8b9b8bf4fe0f4c,0xb13b4c0d3b0b10b1,0xdb3b3b0b3b0b10b3,0x33b71f2020cbdbcb,0x8188181c80e18300,0xc8cfb78d2f2b0e84,0x9b8b9b8b7b40e3b4,0x40b10b510e45bbbb,0xb550e40b00b0400b,0x520022332dbcbcbd,0x648810e01898fb94,0xf580e088433868eb,0x554418818cfb84e2,0x41194b4b94455f2f,0x45005433461b1b61,0xb1e210b0b11b4b4b,0xb010b0b18b9b9b8,0x7222bdbcbcbdb00b,0x556b557bbbbb2002,0x2b2b17b119956b,0x4c157b0b0b1b0e4b,0xb18b9b9b8b9d522,0xbcbcbdb10b0b110b,0xb3bbcbc70072002d,0x1b4b4b4773314113,0xb347c7c51220b0b,0xdb0b11e30b0b440b,0xfb847b880b0b810b,0x7b842b81b818818c,0xb820bdb0b28cfb7b,0x7b2b882287b880b0,0x220e88cfb89fb97b,0xb83b0082b8688c65,0xcfb8afb80e7b0e82,0x8c8787b80c220e88,0xb0e82b87b82b83d8,0xfb3380b0b880bdb0,0xbdb8870e82b8848c,0xdb82b782b883b8cf,0xb8cfb7883b888cfb,0xb880082b80b0db00,0x80e27ab70b0b80b0,0x12f81f3b7c007227,0x3b6b2b73b73bab88,0x227b3b2b2b77880e,0x8cfb8fbfb87c7c00,0xb80c80c0e8483838,0x447b6b0e48481d8e,0xeb1d5c0c0cfb8448,0xb1e3570df1deb91f,0x3484848486b7b7b6,0xe31debeb1d484834,0x36ba3f7b7b93f6b3,0xb0b3e3eb1deb1d1e,0xb42e88cfb7b43840,0xe00c5c5c0c7c7b6,0xabab7b7b46b6b46b,0xb6b6b93f1e6b0b0b,0xb6b0e7b441e6b7b7,0x7b7b0e07b7c7c2c7,0xcbc7b7ba3f2c7b2c,0xb440b000b30e03b,0xb3f6b6b3340b30b3,0xb6b7b440b00b047b,0xe30e430e037c7c47,0xb2bac3c2b93c97b0,0xe2b62bac65222b7,0x2b1e7b0e2b7b3b00,0x22b6b2bac3c2ba3c,0x3d2bac2b72b2c752,0x2bab6b6b0c0c2b2b,0x6b20204202086b0e,0xdb0220888b9b9b8b,0x22800822b8dbcbcb,0x9b8b7b0e82b88cfb,0xdb1221888cfb9b8b,0xb8870082b8dbcbcb,0xd82230e038cfb7b7,0xe7b0c0b0b8338004,0x1888cfb9b8b9b8b0,0x882b8dbcbcbdb122,0x8cfb8fb3b3b780e0,0x80082c8661130e03,0x81407b7b0b0b8338,0x6b02b11841b3f3b5,0x226b0c6ba6b4ca6b,0x3d6b4c6b76b6b70c,0xe6b7b7b5c5cabab,0x7b7b3b03b06babab,0xc652257b7b97b4c9,0xe7b7c7c4d7b67b4,0x722770e27ab0e72c,0xab775c5c3b7c6b1e,0x3b6b6b73b7ab6b3b,0x3b227b1e3b7b770e,0x4c92c7b7c7c20f0e,0x7b4c652252b2b97b,0xb7c7c3b003b4d7b6,0x6b4ca7b7b2b7b7b2,0x6b756b752252b2ba,0xc5c5cabab3d6b4c,0x8b2babab2b6b6b0c,0x7b7b05ff0f9b8b9b,0x200c6babab0b80b8,0x10b0b1dbcbcbdb20,0xe186b6b206b0226b,0x8ab888c18818fb80,0x7c6b6b8cfb2b0e87,0x2c0e7b9b8b9b8b7c,0xdb7b7b21210b80b8,0x30030b00b0cbdbcb,0x2180b0b88b9b9b8b,0xb0b0dbcbcbdb12,0xc7b7c7c3003b033b,0x3b13b7b3b3b7b3b2,0x10bdb0b153b13b12,0x8cfb8fb80b0b8ab8,0x73b57886b88c1881,0x1888cfb84bfb8575,0x87843381b8eb8185,0x2b6b847574488784,0x8cfb84bfb857ab88,0x78781b88c8185188,0xf3b0e88cfb885788,0x550c573b6b72e803,0x23b20f42125315f2,0x75c5c99442b42215,0x3b7ab6b007757225,0x2b15f135826b3b6b,0x803f58406b076b2c,0x1213b38cfb3b570e,0x13b6b3b150c20f3b,0x1e0759913b2b4214,0xe76b7757bbbb3b5,0x1b4b9b8b9b8bab6b,0xbdb12213b10b80b8,0x72b0e02b711dbcbc,0xb80080bdb0b850e1,0x82b1e83b8cfb80b0,0x83b888cfb7b73b77,0xc474487487825f48,0x9f5cbb5b68cac1d8,0xbbbb6b4bbb4b65be,0x341bebeb1b155145,0x23b2440e54454e43,0x3b5c5c3ba5ca0e3b,0xb4e43341d3beb3b4,0x2c07b3b3b03b0e43,0x747334722f01f3b5,0x3b733b3388471e47,0x3133445c5c13f73b,0xb1e11e4331e3b311,0x1e4b1e30e1b4b1b1,0xbe11e41e31e1b1e1,0x89f89f1e31e1b1e3,0x9d9d6b6b180dfe1f,0x6b06b6b93f6b0c,0x6b35f1e6b20f6b6b,0x726b226b6b3b3b2e,0xb4c4c3b3b4c6b6b7,0xb20f20f17f71f3b3,0x20f02c7ba3f2c7,0x3b71f2271f3b3b2c,0x3b47338820f20f3b,0xb38cfb0301e37337,0x80b0b80b0b30bdb0,0xf6b8473b77880e38,0x78cfb71e83b1e825,0x9f0e8c65b5b61d3b,0x7b3b2c020f3b3b0f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w154,w0,w153,w1,w2,w28,w143],[w154,w0,w1,w2,w28,w117,w138],[w95,w154,w0,w1,w2,w28,w138],[w154,w0,w1,w2,w28,w143,w138],[w146,w154,w0,w1,w2,w28,w138],[w0,w153,w1,w2,w237,w28,w57,w138],[w0,w1,w2,w237,w28,w57,w138],[w238,w0,w1,w2,w28,w57,w138],[w0,w153,w1,w208,w2,w28,w57],[w0,w153,w1,w58,w148,w28,w57],[w0,w239,w1,w2,w28,w57,w138],[w240,w0,w1,w2,w28,w57,w138],[w0,w189,w153,w2,w28,w57,w138],[w0,w153,w1,w2,w28,w57,w137],[w0,w1,w241,w2,w28,w57,w138],[w0,w242,w1,w2,w28,w57,w138],[w0,w190,w153,w2,w28,w57,w138],[w0,w153,w1,w2,w28,w57,w243],[w0,w1,w172,w2,w28,w57,w138],[w0,w244,w1,w2,w28,w57,w138],[w0,w153,w1,w2,w140,w28,w57],[w95,w0,w153,w1,w148,w28,w57],[w193,w0,w153,w148,w2,w28,w57],[w134,w0,w153,w1,w2,w28,w57],[w0,w153,w1,w2,w28,w245,w57],[w155,w0,w153,w2,w28,w143,w57],[w168,w0,w153,w1,w2,w28,w57],[w0,w153,w1,w213,w2,w28,w57],[w246,w0,w1,w2,w28,w57,w138],[w95,w0,w1,w247,w28,w57,w138],[w0,w1,w148,w2,w28,w57,w248],[w0,w1,w2,w28,w57,w249,w138],[w250,w0,w1,w2,w28,w57,w137],[w251,w0,w1,w2,w28,w57,w138],[w250,w0,w1,w2,w140,w28,w57],[w250,w95,w0,w1,w148,w28,w57],[w250,w134,w0,w1,w2,w28,w57],[w0,w1,w2,w252,w28,w57,w138],[w109,w0,w1,w148,w28,w57,w138],[w109,w198,w0,w1,w28,w57,w138],[w179,w0,w1,w2,w28,w57,w138],[w179,w0,w2,w28,w57,w138],[w146,w0,w1,w208,w2,w28,w57],[w209,w0,w1,w2,w28,w143,w57],[w156,w0,w1,w58,w28,w57,w138],[w156,w0,w1,w28,w57,w138],[w0,w1,w58,w28,w57,w137,w138],[w193,w0,w1,w58,w28,w57,w138],[w146,w0,w1,w58,w148,w28,w57],[w0,w1,w2,w173,w28,w57,w138],[w0,w1,w2,w28,w57,w253,w138],[w11,w0,w1,w2,w28,w57,w137,w138],[w157,w0,w1,w2,w28,w57,w137,w138],[w0,w1,w2,w28,w57,w137,w158,w138],[w254,w0,w1,w2,w28,w57,w138],[w95,w0,w1,w28,w57,w243,w138],[w255,w0,w1,w2,w28,w57,w138],[w0,w192,w1,w148,w28,w57,w138],[w11,w0,w1,w2,w140,w28,w57,w138],[w0,w1,w2,w140,w28,w57,w159],[w256,w0,w1,w2,w140,w28,w57],[w257,w0,w1,w2,w28,w57,w138],[w0,w1,w2,w140,w28,w143,w57],[w0,w1,w2,w140,w28,w57,w207],[w219,w0,w1,w2,w140,w28,w57],[w146,w0,w1,w2,w140,w28,w57],[w11,w0,w1,w2,w140,w28,w57],[w0,w1,w2,w140,w161,w28,w57],[w258,w0,w1,w2,w140,w28,w57],[w0,w1,w2,w140,w28,w57,w259],[w157,w0,w1,w2,w140,w28,w57],[w0,w244,w1,w2,w140,w28,w57],[w257,w0,w1,w2,w140,w28,w57],[w0,w1,w208,w2,w140,w28,w57],[w134,w0,w1,w2,w140,w28,w57],[w0,w1,w148,w28,w57,w260,w138],[w193,w95,w0,w1,w28,w57,w138],[w95,w0,w1,w148,w28,w57,w207],[w146,w95,w0,w1,w148,w28,w57],[w168,w95,w0,w1,w28,w57,w138]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 73) (nx := stop_x_6) (decHints stop_P 2164 [0xb7c3f11f00ab6b74,0xb885c5c46b111e7a,0x42b881812b1772b2,0xc12b2b145f72b2b7,0x80db02b0e3b0cac3,0xab77878ac3c7002b,0xe73b887b1e73b,0xb6b416b553b7bcbc,0xf5bbbb9b8b9b8b00,0x552c2c0b00b0480d,0xbcbdb3e56b212151,0xb0b480df2332dbc,0x8b9b9b8b54c0b050,0x32dbcbcbdb122188,0x75787ab88cfb7823,0xb70b70b57bbbb775,0xb6b3b50b770b76b0,0x55bbbb996b0e757a,0x557b56b6b220e56b,0xb9b8b553b5006b6b,0xbdb1221888cfb9b8,0x4782b80e188dbcbc,0x100b0b08b9b9b8b4,0x8112bdbcbcbdb122,0x28cfb5c5c0b000b,0xe382280080b0b20e,0x5c5c443b3b0e4880,0xb20b20b73372247,0xb8b1e0440b770b44,0x10b00b0bbbb9b8b9,0x2b228dbcbcbdb122,0x8b9b8b0e540b000b,0xcbdb1221888cfb9b,0xb5744782b228dbcb,0x80b0b10e018cfb8f,0x550e48338eb11800,0x7eb1147bbbb7bb44,0x770b440b10b10b33,0x9b8b9b8b0057440b,0xc3b0c0b00b05c5c,0xb1223b213b3b0c2c,0x3b0b1331dbcbcbd,0xe3bd3f3b3b0b3b0e,0xb8b88b9b89b8b4c0,0xcb8db1221888cfb9,0x781183381dbdb80e,0x7a5c77b73b788ab8,0xb20b75227575c5c,0x3f6b773d77d770b2,0x770b3bab45f2b771,0xb3b996b700ab6b0b,0x553b3b7b0e3bd3f3,0x1e3b6b3b22555c5c,0xab6b3b57ab006b6b,0x75776b1e7bbbb3b5,0xb0b6b6b446b3b56b,0xc6b55ff1f77000b6,0x4c6b6b35f6b6b554,0xb550af6babab6b4c,0x3b17f3b3b00694c6,0x2c2c0b0b3b3b4c0e,0x7fa1f00741e00e57,0xb0b53b7b73b2e72,0xf3b71f55bbbb0077,0xb440060e93b50db3,0xb7b50b550b6b6b56,0xb9b8b6b56b7006b6,0xbdb022080b0b88b9,0x222b002b211dbcbc,0x899112bab0c11b4b,0x1b4b0c0e050e10c8,0xab59960e922130c1,0xfab0e56b0e50071e,0xbb00ab2256b1e580,0xb80b89b8b9b8bbb,0xdbcbdb20200e4545,0x227720b0b21010cb,0xe0440b0bbbbb4433,0x80b0b88b9b9b8b1,0x21001dbcbcbdb022,0xab5bbbb22ab0b0b5,0x77a5aba5ab1e5ab5,0xb2bab5ab5ab55225,0xb0bab5bbbb2b5a,0x6b553b50500c0550,0xbbbb0e50c7b7b995,0x556b56b0e580f6b5,0xc52c0ebb55000b0b,0xb9b8b2cdc55abab4,0xb17170b1bbbb9b8,0xdb0b10b17878ab7b,0x5882b0b0b7dbcbcb,0xe4b0507b221e1997,0x57b2c7b1b1b111b0,0x221199559d5511e,0xb1bbbbb7bbb11550,0x18b9b9b8b552c7b1,0x8dbcbcbdb10b0b0e,0xb4b870b0b82b0b0b,0x81b81b81e11b4b84,0x14b84b878582b8ab,0x582b8ab81b81b81e,0xb0e1b4b1b1b1e178,0x9e174b4b72b4b4b2,0x5771b1b72b1b1b2b,0x3c772b7277ab772b,0x572b0e7573b577ac,0xb5ac3c700710db01,0x1553e2442b771713,0x11b114411b4b1a4b,0xe4a6c6ca5151221b,0x556b1e21bebeb1b1,0xf1bab1feba4a4a6b,0x1b441b6ba5a1e337,0xeb1b51b1e31e41e3,0x11e5221e4bbbb1e3,0xe4b22331e122331,0xc1556b6b1b1b111b,0x9552265f56b2c6b0,0xb5002c6b9d5bbbb9,0x4bbbb9b8b9b8b553,0x3202030430b80b84,0xbcbcbdb5565f550e,0x33202b0222c2002d,0xb8439b8b9b8bbbbb,0xcbdb202033440b80,0xf32002332020cbdb,0xb9b72f79b99f9be3,0x59b702f382f75704,0x220888b9b9b8b8b2,0xb20330dbcbcbdb0,0x3b51144788cfb20b,0x3b51e43b5bbbb3b5,0xb28b9b9b8b113322,0xcbcbdb0b220b20b0,0xb7c7c882b0b0b7db,0xb0d227c7c9988ab7,0x7b7b0d007b07b117,0x2c9b0d7b227b7b2c,0xbad4f75572c6b79b,0xca577aa43fdca8b8,0xa2a2a275f5aab550,0xa76b2b52bdc553da,0x8b28b7a227ab7ab7,0x2b76b73d7bb778b2,0xb9b8baabaa78b78b,0xbcbcbdb0220888b9,0xb2280b0b822b008d,0xbab7bab71e8ab8cf,0xb73bab7a3c7ac3c7,0x2c1f757277abab7a,0xdac77007207db027,0xa5a2c6bbbbb2b773,0x585f50cabab9d5bb,0x295f1e50080f5ab5,0x2c6b0e2b72b72525,0xba2b6b2b77dc553d,0x6b2b5222b6b2bab2,0xc5ac3c776b2b6b2b,0xa72c7002bab7b7b4,0x72c0e75227ab7ab7,0xe7003babbcbc573d,0xc2c7a221eaab2b0,0xf6b0c2b3d0cec3d7,0xeaaba47f2b0c6ba5,0x1ea0caecaa53fec0,0xaa2feca0e7a7aaab,0xaab0cab0caeca6ba,0x2c3daa2a2a275f2c,0xab7a72b6b52b3dec,0x73d7bc0e7a227ab7,0xcaaabaa7a772b76b,0xaec0e2ba2b1ea6be,0x6b6b2a2aab6bab0c,0xbaa3c6b6b3d6b757,0xe22b2b0c2bab2ba2,0xc2b72b2c757fa2b0,0xab2faca2b2b3d2ba,0x72b2ca4c2ba2b2ba,0xb75c5c7a7ab5f75c,0x3d777d7d1e75227a,0x7f2b7713f6b7730f,0xb7ab6b0e7ab3bab6,0x522577a0caba6b73,0xab2bab0cab3dabab,0xabab7ababbcbc2b5,0x3c72cab7bab6bab7,0x7ab7ac3c7a7ac5f7,0xab73b57f3f7ab80f,0x3d777dac1e7c1f57,0xb6b2b772b72b730f,0xb5222b6b2bab2ba2,0xac3c776b2b6b2b52,0x2bab2c6b4c4c2b6b,0xb4b2b6b2b72b752b,0x1e26b153b7b3b991,0x110c0c20e023b500,0x6c0c0c110c0c2233,0x3b6b6b0c5d5c5c0c,0x52c0e52c7b7b993b,0x1e504f50cbbbb65f,0xb9955220c3b1e53b,0xb3bbcbc553b3b0d3,0x2b71131223b12b13,0xb2b53b1b4bc1f72b,0x2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w95,w0,w166,w2,w28,w57,w138],[w95,w0,w1,w174,w28,w57,w138],[w95,w0,w1,w213,w28,w57,w138],[w193,w0,w1,w2,w28,w57,w165,w138],[w193,w134,w0,w1,w2,w28,w57,w138],[w0,w1,w2,w261,w28,w57,w138],[w0,w262,w1,w148,w2,w28,w57,w138],[w146,w0,w1,w148,w2,w28,w165],[w0,w1,w2,w28,w143,w165,w138],[w146,w134,w0,w1,w148,w2,w28],[w0,w263,w1,w2,w28,w57,w138],[w134,w0,w1,w2,w28,w57,w207],[w134,w0,w1,w2,w28,w143,w138],[w146,w134,w0,w1,w2,w28,w57],[w146,w134,w0,w1,w2,w28,w138],[w0,w166,w1,w148,w2,w28,w57],[w0,w166,w148,w2,w28,w57],[w0,w194,w1,w148,w2,w28,w57],[w146,w0,w1,w148,w264,w28,w57],[w146,w0,w1,w215,w148,w28,w57],[w265,w0,w1,w2,w28,w57,w138],[w266,w0,w1,w2,w28,w57,w138],[w0,w226,w1,w2,w28,w57,w267,w138],[w268,w0,w226,w1,w2,w28,w57,w138],[w268,w0,w1,w2,w28,w57,w138],[w269,w0,w1,w2,w28,w57,w138],[w146,w0,w1,w2,w28,w245,w57],[w146,w270,w0,w1,w2,w28,w57],[w167,w0,w194,w1,w2,w28,w57],[w271,w0,w1,w2,w28,w57,w138],[w272,w0,w1,w2,w28,w57,w138],[w179,w0,w2,w28,w143,w57,w138],[w0,w1,w208,w28,w57,w163,w138],[w133,w0,w1,w2,w143,w57,w163,w138],[w0,w1,w2,w28,w57,w162,w163,w138],[w0,w1,w2,w28,w143,w57,w163,w207],[w168,w273,w0,w1,w28,w57,w138],[w168,w146,w0,w1,w2,w28,w57],[w0,w274,w1,w2,w28,w57,w138],[w0,w166,w2,w28,w143,w57],[w182,w0,w1,w2,w28,w143,w57],[w182,w0,w1,w2,w28,w57],[w180,w0,w166,w2,w28,w57,w138],[w275,w0,w1,w2,w28,w57,w138],[w275,w0,w1,w174,w28,w57,w138],[w276,w0,w1,w2,w28,w57,w138],[w146,w0,w1,w213,w2,w28,w57],[w277,w0,w1,w2,w28,w57,w138]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 73) (nx := stop_x_6) (decHints stop_P 1121 [0xbeb633844890ccc9,0xb85f50c0e055356e,0x4f550e354344bbb,0x6131e494b4b93355,0xf52c0e0551161b1b,0x13143414b31b4b95,0x2b7b2b99351b3221,0xc11b4b2b0e02b0e1,0xb8ab32b2b1e256b0,0x3ab80c1ab8abab30,0xab0c8ab52bab4c0b,0x8b9b2b9b8b16bab1,0x12b0b1ac3c9b8b2b,0x1abab2b82b80b12b,0xb2b0ecb2bdb0b10b,0xb84170b0b788dbd,0x1e76b7b8470121,0x56b7573b5bbbb3b5,0x7eb33117470ebb3b,0xb576b1e757000e37,0x573b5bbbb3b57bb3,0x88cfb9b8b9b8b7dc,0xb81dbcbcbdb12218,0x2b0e870081180b0,0x52b6bac3c250e2b0,0x2b5514f54c2b6b4c,0x10db0152b2b6b0e5,0xb3b573cac3c7002b,0x2b50e7ac7171577a,0xac3c77002b52c6b5,0x72b6b52b4c4c2b6b,0x50e72c117ab72c5,0x975573b575bbbb70,0x76b227b20e50064e,0xb0c1e65f2f57b5e5,0xbe90c54c5009d6b6,0x5d5f5e51e90e6966,0xe60e09d6b6b0c1e6,0x4f2e51e614f2e51,0xeab775c5c0c7c1e6,0xbab6b0eab002ab20,0x5722ab70c2c2cab7,0x73b73babbcbc9957,0xb9950e757ab73b57,0xb8b773b5003b5bbb,0xb220b00b0b08b9b9,0xb000b88dbcbcbdb0,0xb9b8b4d2c88ac3c0,0xbcbcbdb1221888b9,0xfb30030080b0b80d,0x82b387b7b2b0e88c,0xe82c0303b3b12c0,0xb100b0b08b9b9b8b,0xb88dbcbcbdb10b0,0x2c2b3b88ac3c0b00,0x888b9b9b8b3b2b2c,0xb0b0dbcbcbdb1221,0x2b883b8cfb300300,0xb57692e02c3b7b7b,0x66552c3b991e052,0xbabab1e3b6900750,0xc00223b3b7c7c2c7,0xb0b28b9b9b8b7b2,0x8dbcbcbdb0b220b2,0x8fb2bac3c70b0b78,0xb9b9b8b2b552b558,0x2dbcbcbdb1221888,0x2b88cfb700820b0b,0x3c7ac3c5778ab885,0x2b771bac7715174b,0xbab77ac3c2e72b77,0x77e5f3b72b0e7573,0xb29259b963f1baac,0x5e5f75f5f577f9b8,0xac3cc1f772b73b,0xbbb0e53b0d3b0077,0x84b9b8b9b8b2b2bb,0xcbdb10b0b0e11b4b,0xe170082b228dbcb,0x1e90e69665e9513b,0x61e31e41e61e41e3,0xe61e36b5577f551e,0xe9693e0440e01e31,0x62b5f5f2b2b442b1,0x87f6b51e41e9001e,0xe69665e91e01e65,0x31e61e31e61e41e3,0x68eb640e898fb95e,0x84e2f580e0884338,0x5d5f550e40e88cfb,0xb80118b9b9b8b445,0x32dbcbcbdb0010b0,0xe1811b4b84200223,0xb6141194b4b95140,0xb4b45005433461b1,0xb9b8b5140e1411b4,0xbcbdb00b0b0118b9,0xb84b20022b228dbc,0xc15886b81b111b4,0x60e90056b56b9d6b,0x9b9b8b0e2b7009d5,0xcbcbdb10b0b0e18b,0x1b4b8470082332db,0x5184481b811]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 288 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w12,w1,w2,w32,w57,w138],[w10,w0,w1,w2,w32,w57,w138],[w0,w69,w1,w2,w32,w57,w138],[w126,w0,w1,w2,w32,w57,w138],[w0,w153,w1,w2,w32,w57,w138],[w0,w1,w58,w2,w32,w57,w138],[w0,w1,w2,w32,w57,w117,w138],[w191,w0,w1,w2,w32,w57,w138],[w95,w0,w1,w2,w32,w57,w138],[w0,w1,w148,w2,w32,w57,w138],[w198,w0,w1,w2,w32,w57,w138],[w0,w1,w2,w32,w143,w57,w138],[w146,w0,w1,w2,w32,w57,w138],[w0,w278,w1,w2,w28,w57,w138],[w0,w12,w1,w2,w28,w57,w184,w138],[w0,w1,w2,w28,w57,w184,w138],[w279,w0,w1,w2,w28,w57,w138],[w185,w0,w12,w1,w2,w28,w57,w138],[w185,w0,w1,w2,w28,w57,w138],[w0,w200,w1,w2,w28,w57,w138],[w201,w0,w1,w2,w28,w57,w138],[w0,w12,w1,w58,w28,w57,w138],[w95,w0,w12,w1,w28,w57,w138],[w0,w12,w1,w148,w28,w57,w138],[w198,w0,w12,w1,w28,w57,w138],[w0,w12,w1,w2,w28,w143,w57,w138],[w146,w0,w12,w1,w2,w28,w57,w138],[w0,w1,w2,w28,w57,w144,w138],[w0,w1,w2,w67,w28,w57,w138],[w0,w1,w2,w147,w28,w57,w138],[w10,w0,w1,w58,w28,w57,w138],[w10,w0,w1,w148,w28,w57,w138],[w10,w0,w1,w2,w28,w143,w57,w138],[w10,w0,w1,w2,w28,w57,w138,w207],[w219,w10,w0,w1,w2,w28,w57,w138],[w146,w10,w0,w1,w2,w28,w57,w138],[w126,w0,w69,w2,w28,w57,w138],[w0,w278,w69,w1,w2,w28,w57,w138],[w94,w0,w69,w1,w2,w28,w57,w138],[w280,w0,w1,w2,w28,w57,w138],[w0,w186,w69,w1,w2,w28,w57,w138],[w0,w186,w1,w2,w28,w57,w138],[w281,w0,w69,w1,w2,w28,w57,w138],[w150,w0,w1,w2,w28,w57,w138],[w0,w69,w153,w2,w28,w57,w138],[w0,w69,w1,w58,w2,w28,w57,w138],[w95,w0,w69,w1,w2,w28,w57,w138],[w0,w69,w1,w148,w2,w28,w57,w138],[w0,w69,w1,w2,w28,w57,w138,w282],[w167,w0,w69,w1,w2,w28,w57,w138],[w198,w0,w69,w1,w2,w28,w57,w138],[w0,w69,w1,w2,w28,w143,w57,w138],[w219,w0,w69,w1,w2,w28,w57,w138],[w126,w0,w1,w2,w283,w28,w57,w138],[w126,w0,w1,w284,w2,w28,w57,w138],[w0,w1,w284,w2,w28,w57,w138],[w187,w0,w1,w2,w28,w57,w138],[w126,w0,w1,w2,w28,w57,w138,w285],[w126,w0,w1,w2,w28,w57,w188,w138],[w0,w1,w2,w28,w57,w188,w138],[w126,w0,w1,w58,w2,w28,w57,w138],[w126,w95,w0,w1,w2,w28,w57,w138],[w126,w0,w1,w148,w2,w28,w57,w138],[w126,w0,w1,w2,w28,w57,w138,w282],[w167,w126,w0,w1,w2,w28,w57,w138],[w126,w198,w0,w1,w2,w28,w57,w138],[w126,w0,w1,w2,w28,w143,w57,w138],[w219,w126,w0,w1,w2,w28,w57,w138],[w0,w200,w153,w1,w2,w28,w57,w138],[w0,w153,w1,w2,w231,w28,w57,w138],[w232,w0,w153,w1,w2,w28,w57,w138],[w233,w0,w153,w1,w2,w28,w57,w138],[w233,w0,w1,w2,w28,w57,w138],[w0,w186,w153,w1,w2,w28,w57,w138],[w0,w153,w1,w2,w28,w57,w135,w138],[w0,w1,w2,w28,w57,w135,w138],[w187,w0,w153,w1,w2,w28,w57,w138],[w154,w0,w153,w1,w2,w28,w57,w138],[w154,w0,w1,w2,w28,w57,w138],[w0,w153,w1,w58,w2,w28,w57,w138]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 6105 [0x1b8ba9b4b8b1b8ba,0xea1ba3e5b9b1b9b,0x4ba4b4ba5b9c5b1b,0xba5b4b4ba1c4ba1c,0xb1b5b5bcb5bcb4e5,0xba0f4b4b1b60f4b4,0xe5bbb4b61b64b4b1,0xa1ba4b1b02fe5ba1,0xe5bbba1ba4b1b70f,0xba9b9baa8ba1ebb5,0xcb4e5ba5b8b8baa9,0xeab0f0ea5b5bcb5b,0x5bd0fa6a60eac0f0,0xc5b3ea530df5ba3e,0xb0ea1caa1c2ea5b9,0xf2eae0fa03fe5ba5,0xbbbb91f5e5b1ea81,0x9b1c8b21f8b1c52f,0x3e5b9b1c9b1c8b1c,0xc5b9c5b1e1c21f1c,0xf5b1c21f5e1c21f1,0x5cafba5c4bfb5bf0,0x2e5bcb5bcb0e5b4b,0xe1f7c6fb67c01ffb,0x5b11f0e5bf0f9e5b,0x7cf1f3c10f5c3c5e,0xbc3c7c3c5e5b5c7c,0x9b1c9b9b1c1c8b1c,0x5bf0f5b8b8b31f1c,0x5b4b5caeba5c4beb,0x1feb2e5bcb5bcb0e,0x3e5bb1f7c6eb67ca,0xc5b9c5b1e1c31f1c,0xe5b1c31f5e1c31f1,0xcebeb72fae5bf0f8,0x2f5e5b5c7c7c82f5,0xb1c9b98b9eb7ceb0,0x95b2e99b98b98b99,0x1e691c2e90e61c2e,0xbbafba5c4bfb0e69,0x5b5bcb5bcb0e5b4b,0xa1ffb43fd4f01ffb,0x1f8e5b95b953f97f,0xb2e5b90e6961e5b1,0xb9966a2f95cbb5cb,0xa9966b2f996691e5,0x8b1b8ba6c4ba4b4b,0xa9b1b9b1b8ba9b4b,0xba4b4ba1e1b0ea1b,0xb1b4b4babb4ba6c4,0x1b5b1be4f4b5b4b4,0xf3c1e6c1be0faa4b,0xb1b1ebb3c72f230d,0xbcb1bcb4b4b1b4b4,0x61b64b4b1b0ea6c4,0xb63f0ea1ba1bbb4b,0xcbba1ba4b1baa4b1,0xcbb3c1ebb3c1e6c3,0x2eacd5eacd2eabb3,0xba8ba9ba8ba8bacd,0xbeb5c4eacdaa9ba9,0x7fa10febeb5c10fe,0xfbbbb5c5b0ea5ba0,0xa1eeb8ea63f3ea10,0xbbebcdcb0eacbacd,0xaebbbeb73fa4baeb,0x4b4b8b0ea6a6a83f,0xb8b8b4ba9b1b9b9b,0xc2f4b5b1b5b4b4b1,0x1bcb4b4b1b4b4b1b,0x64b4b1b0ea6c4bcb,0xc4ba4b4babb4b61b,0x4b4ba1e1b0ea1ba6,0xb4b4babb4ba6c4ba,0x10f6cebeb6c1baa1,0x1ba1b1ebb10febeb,0x1ba1bd2f1ea4b1ba,0xbbbeb6cebeb6ceba,0x8baebbbebbbebbbe,0xa8b8baa9ba9b9baa,0xcb3eae2fa5ba5b0e,0x961ea4baa90facba,0xadd2eaf4ff2faa6a,0xeaddaadd2ea90f5e,0xc4f6c6c5c1ea70f1,0xfbbbb5c3c5cc4f3c,0xc1ea12fad2f7eac4,0xcbbbb90f3c90f6c3,0xb96c2e9bc3cbb3c6,0xb98b98b99b4b9b98,0x696c2e90e61b5e99,0x93f4b5b4b4b1b91e,0xc1b81faa4b1b5b1b,0xd82fadf1f6ccccc6,0x4b1b0e69966a2f9a,0x4b1b6c4bcb1bcb4b,0xa9b3f4b4b1ba3f4b,0xa4b1b6ca1ba4b1b9,0xc6ca90e69612fa1b,0x6960e9666c9cc6cc,0x9b99b9ba98b905f9,0xba5ba5b0ea8b8b99,0xabbacbacb0ea0e6b,0x1f3e9a9bb0eabb0e,0x6941f2e90e6a5e94,0xfcccc5c1eabba91e,0xe40df5ce40df5c41,0x91eabb2eabba9669,0xcc41fcc41f690e6a,0xd2e98d3e96699669,0xb99b8d9b98b90e68,0x1e698d2e99b98b98,0xccccfcbb91ffcbb9,0x5f03f5bfc01f3cfc,0xf93c02ffc3c5b3c1,0x3c8dccccbb9966b2,0xf3ca3c4bbba25f4b,0xcc8d3c96693cbb73,0xcc8d3ccb3c8d8dcb,0x2f90e696693c8d8d,0xd98b922f90e69692,0xeb8b8b999b99b9be,0x13fbc5beb5bbca1f,0xeb4bbbaebabc4beb,0xe6edebcbebcbebed,0x6ed2e9ed3e922f90,0x1fbb91e69ed2e90e,0xd1febebd1fbb52fd,0xebbb9669bcebebbc,0x5f9bcebebbbedeb,0xebedebebedeb9966,0x8b1690e622f99669,0x1e184489b18b19b1,0x2b442b0e1b4b1b1b,0xb1db1e1a7f111e4b,0xe1b7f11db1cb1c,0x8481b81b81e15101,0x1b1b2b5ae148482b,0xb4b142b42b1e1b2b,0x414ba4a44b1b4b14,0x7f4143e11b11b0e1,0xb20b2880e145151b,0x2420b20b10b41e10,0x4554115b9c5b9c51,0xfeb1b14b4b12e45,0x2e34b3450df1b4b6,0x4b54b9b38b39b38b,0xe3431b441b14416b,0x1b11e40b3230b322,0xb30b1331133111b1,0x2e351513230b1230,0x1b51bcb3db3cb3db,0x335f3351e30e1eb,0x8b19b19b18b13303,0xb1cb1cb1db1e1411,0x8448510100e1311d,0x1e30e1b4b1b1b1e1,0x1e31b81b81e11e4b,0x1b1e31e136e14848,0xb2314a4b4ba1e31e,0xb224d20b0b120b0,0x4b11e5119c5b5b9c,0xe14d14b4b1b4b14b,0x5151e140e11b11b0,0xb0e514d1e1880e14,0xb8b4b9b2b9b3c8b2,0x40b124d0b2b0b422,0xbcbacdb2b0b122b2,0x5c3f2b0e1db1bcb2,0x16c444b45f2c02b0,0x1b4ba0f6c1b14b4b,0x54b2b4b444b2bb7f,0x1b5d41b14d41bb4b,0x540d2b51f4451f2b,0xf12b114111b11b14,0xb2b1b42b55f515d3,0xb1452b542bdc1b51,0x9b18b18b19b19b18,0xb4b1b1b1e184b4b8,0xf1174b4b71e4b0e1,0xcb1cbcb11db1e1c7,0x1e127f31e1dbdb11,0x81b81e151165f37f,0xf6e17858ab8ab81b,0x771b1b71e1b1e1e3,0x8b4b9b79b58b7755,0x7050b1250b70b527,0xb1bcb7cb5db70b10,0x4b0e1553735c3f7d,0xbb1b14b4b17b4bab,0xbb4b6b4bbb1b4bbb,0xb7bab1b155174b57,0xe524f7ab7bab7b1,0x175f515511b11b17,0xb57dc1b6b1b71151,0x14b444b1e1755771,0x444b0e1b4b1b1b1e,0xe10b10b110e22e4b,0x10b1156e134e10b0,0x145451e41e1b0b1e,0x5455e1b52e10e21e,0x14e20b20b2243e24,0x4a1a4b185fc1f4e2,0x50df1ba70f6ca0ca,0xb10e2bba5a4ca4a9,0x5e3f14d313411b11,0xc1e41b0c41b75f51,0x1b51b4c1b41b4540,0x1e4b191e14544cdc,0xe4b0e1b4b1b1b1e1,0xb1010b00b110e25,0xb1e10100e1d3f6e1,0x7bab7b1e1b0b1e10,0xe295f6e11e56d5ab,0x253e2a5f2e55e1b0,0xb9112257e20b20b2,0xabbbba7baaba19a4,0xe25a5abbabbabb1b,0x155f515511b11b10,0xb7b1b7bab1b50105,0xdc1bdc1b1e5ab7ba,0xbbb59cc92e51b51b,0x5cc6443b51ca1cab,0xf7515147f0d51716,0x455470072b332bc3,0xb21215150d0b80b8,0x55b9c5b9c554c52a,0x4113a41ca4550e45,0x80b0b811434357f5,0x9c5b5b9c1140e241,0xe45bbbb59cc950e4,0x447007433465eb60,0xa50e455a5f550e45,0xf1dab0feba1e24a4,0x38b39b38b2e3b50d,0x431e41e26babda9b,0x21e40b3130b342e3,0x20b0e20b235e232e,0xdb3cb3db2e31e20b,0xf30e2eb1deb1dcb3,0x4a33030367f2e3b5,0xba9b3c8b2b1e2fda,0xfacac0fb4fa9b2b8,0xbca2ca2ba42be50d,0x2ba7f4c0b412b1e2,0xd44fd2b4b4f4ac0b,0xe20b0e242c4fd2bf,0xdb2b1e2c5f8e20b0,0xb0e2dbaccb2bcbac,0xb04f2c02b02cf3f2,0x2bb4f2c2cac2b442,0x7baabad5f42b414f,0x9b78ba9b7b8b71e2,0xba060dfdcad0fada,0xb5171e27a57ada6,0xab7bab7b0b7c7fab,0x76d556d7ab7bab7b,0xe5f2e20b2020b202,0xb7bcb7cb7bdb77e2,0x277f7b3737bf3f7d,0x577557ad6b6bdc0e,0x242213e287f75f5f,0x6ca6c4ae5f5e233e,0x1bae0f6ca1a4b16c,0x1bba5a4ca4a360df,0x41b5d41b0b14c0b4,0xe21b11b1454fd1e,0xc1b41b1af51506f1,0x2e24544cdc1b51b4,0x5f6e2ee0df221229,0xba6caba202200e2c,0xba81f6ca1a4b16c7,0xba5a6ca6ca460df1,0xbab1b0b1ab0bab13,0x56d3bab7bab7b1b7,0xf06f11b11b13b6d5,0x5d1b0e24af3af12a,0x6f53b3b1b51b5d1b,0x45593bcc926f3b51,0xaf3b3b27263bcc64,0x33b2bf3f73b23b25,0xd700714f2b3b3b5f,0xcaa60df91f630df0,0x80b3b0b854451ca1,0x6f3b10d3b0bd7f3b,0xb9c0e3b4c23b2120,0xcc94550e4555b9c5,0x3346ebeb60e4597b,0x4242f5f57b0e0554,0xbb7b46af47b00200,0xe7f480e451ca4abb,0x516f55440b40b80b,0xc5b9c24212f7f415,0x7b5020451e4545b9,0xb8a51ca2250507af,0x9c08f150e25180b0,0x7bcc9443b59c5b5b,0xb332b67bcc644559,0x445bbbb7bbb50052,0x2235440e54c557b5,0x41ca2243438af3b4,0x8f140e24180b0b8a,0xc93b0e49c5b5b9c1,0x4463beb60e4593bc,0xb0e03b7d5f43b0e3,0xdf52f730df487f73,0x3b26f3b3b2e45c60,0x3db0e0b1e350e43b,0x844836f2e30e0b5e,0xbf0f5b9c1c0c1cfb,0xb1c6b1e3e60df9c5,0xb9c5b5b9c48481c7,0x39c5b5b9c48480e0,0xb9c1e36b7b7b6b1e,0x488fb1c81e35b9c5,0x4828f882888cfb84,0xb851f2b89c5b5b9c,0x8481188440e87b87,0x40e82b848482b81b,0xf88188fb81c87b7b,0xd2b89c5b5b9c4838,0xaf7b88001df7b88f,0x48221e88cfb8a489,0x82b848482b848484,0x9b19b18b17b7b40e,0x1e1410b10b0e18b1,0x210b1db1cb1cb1db,0x1e4510100e10b121,0x1e40e1b4b1b1b1e1,0x5e41e1b141e11e4b,0xc81e45e1b1e146e1,0x80888cfb84488fb1,0x5b5b9c0c80c846f8,0x4840e84800f2b89c,0xb847884482b84848,0x8bfb9bfb8b840e82,0xc5c3b3bfb84489b8,0x2b40f8cfb01fa9f8,0x6f34f877b7b72b44,0x8cdb813b2823b185,0xf44f2bdb8ccb8cb,0xb848484848484470,0x2b3ba9f3b8c78482,0x2b442b73b3b72b44,0xb81c872b4777b7b7,0xc80c848f8840f88f,0x482d2b89c5b5b9c0,0x464840e88cfb8949,0x82b844800882b868,0x78b49b79b48b740e,0x4272417440b70b43,0xb7db4cb7cb4db71,0xc1e440f470b40704,0xe1fb9f7cd1f3b3b7,0x7b71e4370dfc9f7c,0x3bc9f71e479e477b,0x3b3baaf71e43bb9f,0xe4777b7b71e4754f,0x1cfb8fb1c8844871,0xf9c5b11f5b9c1c0c,0x7b1c6b1c442c470d,0xc48483808004881c,0x804480e0b9c5b5b9,0xc5b5b9c0c80c8440,0x8f6b38baf366f489,0x42c9c5b5b9c0e0b5,0xb86f7b7b76f6b0c4,0xb9c5b9c5b9c5b9c6,0x42b4a6f7b496f6b5,0x3ac3c2bfb1c2b2ba,0xb10b2280b20b1183,0x2b42b112b0e22b10,0xb2b0b842b40e2b1b,0x2b330e40b28f2b80,0xe2b9c5b5b9c3342c,0x2c2c2b3342c2b7b0,0xb0b2b282fb2b1c2b,0xe0b2b81810b0b20,0x9c5b5b9c3338f82b,0xf2c2b2bcaf7b1e2b,0xb133ac3c2ba42b68,0xb1b2b42b412b0e22,0x40c2b331e42b40e2,0xbcc9cc90c2c3432b,0xdff1f7c7c1cfb1cf,0x84daf41186b6b670,0x7b2117b11488f78f,0x9d7abab6cccc6122,0xb0b80b8aaf79d0e0,0xf6b0cab6b6bab7b7,0x5b5b9c7b7b6b0c76,0x2c2c0c0c2b332b9c,0x9cc99d9d0c7b7b0c,0x7b1c7b1cfb7c7c7b,0x4d7b67bcc612217b,0x800464f7b83b003b,0xb81e7b2c7b47b400,0xb0c0b7b0b80beaf7,0xb5b9c5b9c7b0c0e7,0xfb1c1c0e7b32b32,0x8b6f83b040443b08,0x6d7b98f87b0e0b7b,0x7b2b332b9c5b5b9c,0x7b7b7c7c7b9cc97b,0x3b2c7b67bcc61221,0x2c7b54f3b7b0e07b,0xb7b0c1e7b86f1e7b,0x45282fb1c1c0c2c7,0xb7b80b0b85852424,0xc2b332b9c5b5b9c7,0xc5c0c7c0c9cc96d0,0x61227b2517b6b6b5,0xb7b7007abab60ccc,0xc2c6b6bab6b6bab7,0x3c2b9497b0c7b0c0,0xb42b332bfb1c2bac,0xb00b40f7862b4642,0x2b72b2b0b70b0080,0xb80b2b0b8472b0e0,0x6f6b42b3340b46f2,0x5b9c2bfaf0c2b449,0xb32b40e32b2b5b9c,0xb0b2b080fb2b1c2,0xb2b840f82b0b0b0,0xbf2b0c2b48f82b0e,0x9332b2b9c5b5b9c0,0x42b42b33ac3c2b94,0xe42b0e01e2b62b46,0x44a6f7b42b300f30,0x21e343a34c34332b,0xe33d34c310c30c2,0xc5c1c0c1cfb3b34c,0xb2e34330b80b0e85,0xb0b39c5b5b9c6b6,0x7b0c7ba11df6b0c3,0x3434b34c36bb11df,0x1b34c1e30c11320c,0xc1c0c1cfb4c350e3,0xe3433880b80b85c5,0xb30b0b39c5b5b9c0,0x44b6b6b336b7b7b6,0x19b18b19b18b14b4,0x334b0e1b4b1b1b1e,0xb1a7f10b0e12e4b,0x4543341e1b1fd1e1,0xdb1cb1cb1db1e145,0x100e1210b10b121,0x1b331b55e133e151,0x39b9b338b335352e,0x323134338b8b339b,0x3cb3cbcb33db3132,0xfb84482d2e3dbdb3,0xdeba1feb1d5c3b3b,0x877b7b71e3770df1,0x1d78483e34848484,0xb3b74f71e33beb3b,0xe371deb71e3784f3,0x34c3534c343934c4,0xc7c2d7b37b003e36,0xe834331c7b1c6b7,0xb9c6b7b7b6b0b80b,0xe30b30b0e35b9c5,0x4c33b336f434c34c,0xb0e307b0e34c34c3,0x1c7b1c6b7c7c0e37,0x7b6b880b80b83433,0x30b35b9c5b9c6b7b,0xb3b7c7b447b1e30b,0xdffc7cb1ffc7cfc3,0x9b7b8b74c334c870,0x47b77b7b79b78b7b,0x43336f447b47b43b,0xb756fab0b440f72d,0xb870df72dab42d70,0x23b173b334c3bfc3,0xc334c73b3b72713b,0x7cb7db7bcb7bdb74,0xb307b0b30777b7b,0x32b3a34c3e37b337,0x4c31223211351f4c,0xfb1cfb4c350e31b3,0xb80b8a70df72f1c,0x5b5b9c33fd343344,0xe36b7b7b6b30c9c,0xa34c3fd0c36b6b0c,0xb34c3122323132b3,0xfb1c1c0c3b350e31,0x9c5b5b9c3380b0b8,0xc7ba8f7b0c6b30c,0xc3433445c5cb8f6b,0x6b96bcc96b6b0e30,0x36b31bf6b6b1136d,0xc6116b0e26b0e16b,0xb074f76babab66bc,0x7c7c1cfb1c6b7006,0x80b6b0b8b70df82f,0xbab6b7b7b0b2bf6b,0xb5b9c7b7b0c6b6ba,0xb7b0c2e6b336b9c5,0x17b7b97bcc90e6b7,0x3b4d7b67bcc6122,0x7b003007b37b33b0,0xb1cfb7c7c221df7b,0xc0b80b82c0e7b1c7,0xb9c5b9c7b6b0e7b0,0x3b0307b7b37b34c5,0xb333b07b0321df7b,0xb7b80b0b8fb1c1c7,0xb4c337b9c5b5b9c6,0x2217b7b97bcc97b7,0xf3b7b0d7b67bcc61,0xe7b7c7c3b007b084,0x71f7b7b0c1e7b2c0,0xc9226b353556b223,0x6b0e26b10c6b96bc,0x7007abab66bcc651,0x7b80b0b8fb1c1c6b,0x6b336b9c5b5b9c7b,0x6b7b7b5c5c0c7c0e,0xc37b0c7b1e6babab,0x634c3533b32b3934,0x2f700302e300f6b3,0xb81cfb1c6bc70df0,0xbf0c6b4434330b80,0x2e37b5b9c5b9c6b3,0x6b1c1c7b2d37b37b,0x9c6b7b6b7b80b0b8,0x3934c1e37b9c5b5b,0x2e3634c3534c32b,0xb4434337c7c7b003,0xb889891c81c90e37,0xc8f882888cfb84bf,0xdf4886680e5b8658,0x824f784bf6b88621,0x1b88c81188d8f50e,0x58878ab8786b86b8,0x91c93ba5ca57573b,0x228d8f58555c5c1c,0xb3d3be70df3b10e5,0x883b3bf8f3be8f3,0x83b550c0d0c0b00b,0x65b5b673b5bf73b8,0xb0b3b3b44c21df,0x981c96bf3b0b003b,0x865b5b63b8588188,0xcfb8afb86d786b84,0xd88c87bf58221e88,0x8878ab8786b86b83,0x5951c97b73b73b6b,0x5b5b68800b0b023b,0xb00500b0b53b4456,0x855bbbb3b4bbb4b0,0x1b3bdc1b7bf58511,0xc8853b9bf3b8bf3b,0xb7509f753b0e50d0,0x18b19b19b18b153,0xcb1db1e1010b10b1,0x1df0e130e1db1cb1,0x1e4b0b101010b123,0xe4b0e1b4b1b1b1e1,0xd0c1e1b1c6f1e15,0x55e1b5ae11e50d0c,0xcfb8fbfb8891c91e,0xb6583b819f883888,0x83b0e84786b865b5,0xb88abf488c88c83b,0x3b78878ab87844f2,0xfd4f6b62fbd6b7b7,0xbe8f6b46b1c949e9,0xbf481debeb1d8bf6,0xf484400f46b4338a,0x40b40b00b0404866,0x3b44bbf453b446b4,0xb65b6cbf6b731df4,0xb0b474dbf74885,0x62fbd62f1e40b004,0xe9f1deb43feb1dbd,0x6b9b38b39b38b2e3,0xbaf3435e46b62fbd,0x430b3030b30303e3,0xebf2e31debeb1d1e,0x23231323b31df313,0x6b0cf20f20ffbf6b,0x1dcb3db3cb3db2e3,0xb4e31cf2e3eb1deb,0xc1c890b3033030b0,0x823f8840f8899881,0x8486680e5b86583b,0xe88cfb8fbfb82d7,0x833881d8eb83b83b,0x73b78878487894f4,0xb006b34491c1c94,0x5b653b3b500b0b6b,0xb006b00b0b48865b,0xf9f97f6b3c50f6b0,0x6b9bf6bf8f6b2c6b,0x48444f2b8ac6b50f,0xb46b858f6b84494f,0x76b2cf6b3b3b46b6,0x2b9b6b8b2b76b3cf,0xb2b0b402b8b6b9b,0xb16b22b26b12b06b,0xbdb6bcb2bcb6bdb2,0x2b040b2b40f44f2,0x50f3c50f443c0b6b,0xc3c53f50fac50f3c,0x2c2c6b2b442bf9fa,0x50f4ac400f400f6b,0x46b2b00f4400f2b4,0x42bac50f50fac42c,0xb2c2c6b5cf2b44cf,0xb6b2c2c6b2b442b6,0xbabba6cf42b429f2,0xf11855bbbb591c9b,0x11539f587cf5841d,0xbdcdc1b1226b2115,0x50b80b8442b332b1,0xb5b60e45542c2cfd,0x570050d6f753b565,0x54c5549f0e544]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w153,w1,w2,w28,w57,w117,w138],[w191,w0,w153,w1,w2,w28,w57,w138],[w95,w0,w153,w1,w2,w28,w57,w138],[w0,w153,w1,w148,w2,w28,w57,w138],[w0,w153,w1,w148,w2,w28,w57],[w167,w0,w153,w1,w2,w28,w57],[w198,w0,w153,w1,w2,w28,w57,w138],[w0,w153,w1,w2,w28,w143,w57,w138],[w0,w153,w1,w2,w28,w143,w57],[w219,w0,w153,w1,w2,w28,w57],[w146,w0,w153,w1,w2,w28,w57,w138],[w0,w1,w247,w2,w28,w57,w138],[w0,w1,w2,w28,w57,w248,w138],[w0,w1,w2,w28,w286,w57,w138],[w250,w0,w1,w2,w28,w57,w117,w138],[w250,w95,w0,w1,w2,w28,w57,w138],[w250,w0,w1,w148,w2,w28,w57],[w250,w0,w1,w2,w28,w143,w57],[w109,w0,w1,w58,w2,w28,w57,w138],[w109,w0,w1,w2,w28,w57,w138],[w191,w0,w1,w58,w28,w57,w138],[w0,w1,w208,w2,w28,w57,w138],[w209,w0,w1,w2,w28,w57,w138],[w0,w1,w58,w28,w57,w117,w138],[w0,w1,w58,w148,w28,w57,w138],[w198,w0,w1,w58,w28,w57,w138],[w0,w1,w58,w2,w28,w143,w57,w138],[w146,w0,w1,w58,w2,w28,w57,w138],[w0,w189,w1,w2,w28,w57,w138],[w0,w1,w2,w28,w143,w57,w117,w138],[w219,w0,w1,w2,w28,w57,w117,w138],[w0,w1,w2,w28,w57,w137,w138],[w0,w190,w1,w2,w28,w57,w138],[w287,w0,w1,w2,w28,w57,w138],[w0,w1,w2,w28,w57,w243,w138],[w191,w95,w0,w1,w28,w57,w138],[w191,w0,w1,w2,w28,w143,w57,w138],[w0,w192,w1,w2,w28,w57,w138],[w0,w1,w2,w28,w57,w220],[w0,w1,w2,w140,w28,w57,w138],[w0,w1,w2,w140,w28,w57],[w95,w0,w1,w148,w28,w57,w138],[w95,w0,w1,w2,w28,w143,w57,w138],[w95,w0,w1,w2,w28,w57,w138,w207],[w219,w95,w0,w1,w2,w28,w57,w138],[w146,w95,w0,w1,w2,w28,w57,w138],[w193,w0,w1,w148,w2,w28,w57,w138],[w193,w0,w1,w2,w28,w57,w138],[w0,w1,w148,w2,w28,w57,w165,w138],[w0,w1,w2,w28,w57,w165,w138],[w134,w0,w1,w148,w2,w28,w57,w138],[w134,w0,w1,w2,w28,w57,w138],[w0,w1,w148,w2,w28,w143,w57,w138],[w0,w1,w148,w2,w28,w57,w207],[w146,w0,w1,w148,w2,w28,w57,w138],[w146,w0,w1,w148,w2,w28,w57],[w0,w224,w1,w2,w28,w57,w138],[w0,w1,w2,w28,w288,w57,w138],[w289,w0,w1,w2,w28,w57,w138],[w0,w226,w1,w2,w28,w57,w138],[w0,w1,w2,w28,w57,w290,w138],[w0,w1,w2,w28,w245,w57,w138],[w167,w146,w0,w1,w2,w28,w57],[w0,w291,w1,w2,w28,w57,w138],[w0,w1,w2,w28,w57,w292,w138],[w0,w1,w293,w2,w28,w57,w138],[w198,w0,w1,w2,w28,w143,w57,w138],[w146,w198,w0,w1,w2,w28,w57,w138],[w0,w186,w1,w2,w28,w143,w57,w138],[w155,w0,w1,w2,w28,w143,w57,w138],[w155,w0,w1,w2,w28,w57,w138],[w0,w1,w208,w2,w28,w143,w57,w138],[w0,w1,w2,w28,w143,w57,w163,w138],[w168,w0,w1,w2,w28,w143,w57,w138],[w168,w0,w1,w2,w28,w57,w138],[w273,w0,w1,w2,w28,w143,w57,w138],[w146,w0,w1,w2,w28,w143,w57,w138],[w146,w0,w1,w2,w28,w143,w57],[w0,w1,w2,w28,w143,w57,w207],[w0,w166,w1,w2,w28,w57,w138]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 5893 [0x51c9495c5c3ba6ca,0x3441b3beb1b12214,0x22459f484cf43b0e,0x481e4e41df43b228,0x5440b40b80bf41df,0x65b63b3b43b0e454,0x70040051df72e45b,0x151df6b4181941c9,0x840e0b488cf84141,0x74465b5b654351df,0xbabba451df740e04,0xbeb1b122145bbbb6,0x5450e454e43341be,0x3b3b28291c1c9445,0x89cf83b23b2551df,0x75565b5b64480b0b,0x6ca751df73b0e03b,0x2e3f13b555c5c3ba,0xb2b1b3b5d1b1223b,0xc445cf2b3b3ebf33,0xb454545542c0c3b0,0x68e94c0e3bacf3b3,0x280b20b118009009,0xe61170e2710b10b2,0x80b70b8076b76b71,0x2e0ab6b3b50bc8f7,0x3b5076b7471e6007,0x95c97007600673e0,0x3b9979bb90c9ab97,0x580df69a2fad6599,0xb20b770e0ad96b9,0xf52725bf3b70b727,0x4f7fbf6b767ad609,0x51dfab6d0bab76b7,0xb656d3b3b6d50b79,0xdab6bab76f0c60ca,0x76bd6f767dc60e06,0x49f5653b6a51df6b,0xe0ad66b6acf3b53b,0x6d0e00b00b0069f3,0xe69669e9b51df6e0,0x6523b23b50e01e90,0xf84f3b0cfcbf3b1e,0x86f7b1e653b3b52c,0x53b51e6c6f0d7b0d,0xb0b72821e91e63b,0x870e0b781810b0b2,0xe96d0757471e6005,0x71e65170e2710064,0xe0ab6b3b5076b76b,0x962e9070e073b570,0x81e6573b7009002e,0xb70b3380b70b40f7,0x729f2b731cf3770,0xb6b0b19f780b70b8,0xe67007753b773e0a,0x79fc973e07006002,0x2ffc6fc93b9fc949,0x94979fc9880df69b,0x67fc63b73b70e04c,0xf470b7370b2d0b77,0x43b40d3cf6b373db,0x1dfab2d0b476fc46,0xb62d0e496f40b7c5,0x51df3b3bd6f76fc3,0x64676fc63b444c7d,0xb000b0e046e04c,0x69e92d3e0e51df3e,0xb6bf50e01e90e696,0xb456b34347b1e657,0x600f0e4a6f41e647,0x3831e91e64c4451e,0x840f870b0b30b0b7,0x6573b723f870e0b7,0xb70062e92d07001e,0x6cf470e3771e6573,0xe90e070770e04407,0x1e19b18b19b18b11,0xe11e01e90e696619,0x16d1e10b1c7f10b0,0xb14e0ab0cab0c1e6,0xe130e1db1cb1cb1d,0xb00b0e0f51df0,0xe01e63e0061df6e1,0xb2e3930e69665e95,0x1e41e09b38b39b38,0xb0e30b342e3431e6,0x32312e3531e61e00,0xb2e31e0161df0231,0xe035e0cb3db3cb3d,0xe9000b0b000b0034,0x8b99b98b90e69665,0xe640d451e03e99b9,0x2b56fab0b440f2b1,0x63e02b2d442d2b0b,0x52b22b1520d12b1e,0xb6cb6db61e02b544,0xb00b7e01e6cb6d,0xb1b122145a5bba5e,0x2022404043341b5e,0x49bbbb44261df450,0xe450e450b80b81c9,0xf52e45b65b655450,0xf0c502040040361d,0x5a5bba225050461d,0x1b061df150e2513b,0x1c9442b332b1b5dc,0x5b5b64480b0b891c,0xb561df50c0e01e56,0x55454554450c5bbb,0x5006d3e052c55bcf,0x90e0161df7e020e0,0x50b551e90e6966be,0xab0c1e656d1e50b5,0x1df2e51e60e0ab0c,0xe01e6bcf2e51e676,0x5e90e030047e02d3,0xe640d455e90e6966,0xe61e40b4ab0b4ab1,0xe62c445ab550d551,0xb1411a4b4ba0e05,0x3321e1b1224c20e1,0x4b14b4b14b4b1e52,0x1b1b14c3e140e11b,0xc11b11b0e1552b2b,0xfb8b850e14151510,0x80b42e18b4b9b89b,0x1bcb8cb8cdb8110b,0x9f824c0b80b428db,0x6c48861df7b08053,0x4f6c1b14b4b16c84,0x4b4c444ba7f1b4be,0x841b8118411bb4b5,0x548fd48428f81b1b,0xf10c1411b11b1458,0xb41ba61df515961d,0x14544cdc1b51b4c1,0xe10e21e1db0e246e,0x1b4b1b1b1e11e452,0x1e1b1e11e4b1e30e,0x31e10e21e11e41e3,0x8b11e4b1e31e1b1e,0x19b18b18b19b19b1,0x4b2b0e1b4b1b1b1e,0x10b0e174b4b72b4b,0xb1c61df1b61df10b,0xab2b1e1b106f1e10,0xb1e170e5d6f72b6b,0xdbdb11cb1cbcb11d,0xb1b2b9e1511a4f11,0xf72b55771b1b72b1,0x78b4b9b79b58b733,0x70511550b70b539f,0xdb1bcb7cb5db7110,0xbab4b0e125070527,0xbbbbb1b14b4b1bb4,0xb572c4b6b4bbb1b4,0xdcab1b11af0e5174,0xb17557ab6bab2c1b,0x1b71151151511b11,0x5ccf771b572c1b6b,0xfeba1a4b14a4a70e,0x1e21e3d80df1ba63,0x31b441b14416ba5a,0x1b11b11e41e2421e,0x51071df2f61df1e2,0x2eb1b51b1e21e351,0x4b1e2171df21e321,0xb4b1b1b2e191e11e,0x1961df1e15e4b0e1,0x6b2c1e1b1271df2e,0xe11e549f52c6b,0xe10100e10e23e101,0xf2e55e1b0e21e136,0x2e233e252256e2dc,0xba19a4b91bbabba1,0x5a2ca6babb1babbb,0xdc1b1a61df0e515a,0x11e52c6b6b2c1bdc,0x1b5010510e21b11b,0xc92e51b51b2c1b6b,0xb2ba3c2bac3c2b93,0x2b4c42b4c52b4c42,0x162bac63354c2b4c,0x72b2b27200100217,0x22b21ccf72b0e02b,0xac2b552b335212b1,0x2c332b50e30e2b1b,0x113471df534343a3,0x2b0e31b32c312232,0x33433e4bbbb59cc9,0x2b033f72b3565eb6,0xe355dcf0e50e3700,0x489b88ba9b48b850,0xca07ff80dfa1e28a,0x7ca7ba433af80df8,0xcb4db80b2e20b1e2,0xb410e30b8db4cb8,0x8483e244080459f8,0x4484f41df841e384,0xb7b8c43345e242e2,0xa090df73f34340d7,0x4332e4cc3393ba6c,0xb1b32b0e3521210e,0x353535cc3363b1be,0x1e4a56ba3007353e,0xf35351b5eb1b1221,0x339bb3bbbb33571d,0x2b0e350e433443cc,0x50e3533cc336dc33,0xfa1e2671dfa4a300,0x33a190dfdca83f92,0xa9b871df8b7771df,0xf4dc1e27a579b78b,0xab0b459f74334492,0x54051df70b7971df,0xe2171df2e27361df,0x92f33dc5e200e202,0x7cb7dbdccb92fdb7,0x3533713053307755,0x9b88b49b48b80e23,0xc1b14b4b16c80e48,0x334290df1b4bc2f6,0xb80b42e1bb4b54b4,0xdb1bcb8cb4db8110,0x48cf80b423230b8,0x5d84481184114408,0x484351df841e381b,0x1514413411b11b14,0x434dc1b51b4331b5,0xe18b19b19b18b13,0x1cb1db1e1410b10b,0xe11e4511311db1cb,0xb71e30e1b4b1b1b1,0x471e31e1b1e174b4,0xb1b71e31e136e174,0x4b4b1bb444b1e371,0x34bbb1b4bbbbb1b1,0x9b78b4b9b58b7bb3,0xc41b1541bb74b557,0x550b48cf743341bd,0x1b17554451df70b7,0x511a71df513511b1,0xc331b71151107110,0x57cb7db1bcb5db7d,0x3723052307dc71b5,0x1071df2320e13353,0xe23131431331313,0xe21be2a71df31331,0xdf1bad2feba4a4a3,0xb441b6ba5a1e3390,0xb1b51b1e31e41e31,0x32b3434393cc2e3e,0xe3571df6b363cc,0x31e46babbabbbb70,0xbeb1b353321210e4,0x9b4d8b8352e35eb1,0xdfa1e28a489b88ba,0x4a490df8cae2f840,0xe20b1e27ca7ba4ca,0xb4dcb8cb4ddb80b2,0xf8b7f4d0b80b418d,0xe2b71df7b0807b9c,0x851f48438f848483,0x8c1e2c71df6e2484,0xb44c0d7b7b8c4c44,0xe90e69661e21e947,0x17fcaf1e61e21e01,0x63e05e21e017fa8f,0xe2d71dfaaba5e01e,0xda9b78ba9b2c8b71,0xa6ba590dfdcaf2f7,0x1df7aae71df5a72c,0xbab9cf71e2c1f2f7,0xdabdc0b7081dfab0,0x51df7ab6bab2cab7,0x280f7561df580f57,0xb2cdb700fe200e20,0x6b070517db2ccb7c,0xf72c6b6b2c0e2a4f,0xecf77d730f57d530,0xfae6f7381df5fcf5,0x81dfa1e2581dfa80,0xfaf4f7da781dfa6,0x1dfa881dfa590df3,0xfa81df1e285f298,0x7d7d30f80fb81df8,0x280fb8f80f68f30f,0x81df30f7d7d30f9e,0xd30fd81dfe6ffcfc,0x1df2e292e27d30f7,0xe213e2e81df22c7,0xa4b16ca6ca220200,0xa790df1ba12f6ca1,0xde3f13ba5a2ca6b,0x1b5d5d1b1f81df0d,0xf55acf3b2c6b6b2c,0x3136b11b11b13bbc,0x51b2c1b6b1b0e26b,0xf3b5091df53b3b1b,0xc2b42b92b3c9191d,0x2b27262bac6334,0xe02b72b2b171002,0xba3c2bac3cecf72b,0x2c3b2b0c42b3b4c2,0x2b2291df2b122b21,0xe2b1bac2b3b3b353,0xe492ccc932b50e30,0xe055356ebeb6331,0xbb471df32cfcf52c,0x344344bb33a2c3bb,0xe3551f3433391df,0x491df3155091df55,0x53dc331b2c323212,0xa4f2b2b02032b1e3,0x2ba2b3c2b222b010,0xdf12b0e22b10c2b4,0x32b2b1b2bac2b591,0x337b2b42b92b3c93,0x52b0e01e2b62bac6,0x4c52b3cac3c381df,0xac553532b54c2b4c,0x3a32c35535332b2b,0xb32c312232313434,0x31e493bcc92b0e31,0xb0e03b73563beb63,0xb0e3544bcbce6f73,0x50e33b3b191df3b3,0x10b1ab1194b4b9,0xb78f61b1b6022ab2,0x4b2005022abab6ba,0x11b4b4b114b4b14b,0xab1b1b1ab3e1ab0e,0xb0e175951df7ab6b,0x791df1691df11b11,0xb8b8ab511510d151,0xab01e18b4b9b89ba,0xb8cbabdb8010b80b,0xab383ab88f8db1bc,0x2ab0b80b528891df,0x14b4b16c84b6cab8,0x4bc7f1b4b93f6c1b,0xb11ab4b54b6c4b6c,0xb81b5d85dab8118a,0xb85c8f8ab2bf86da,0xc271df11b11b16da,0xd1b5151f81df0c10,0x55abab1b51b5d1b5,0xb1b4b4b114b4b1ab,0x691df414b94b94b4,0xab991dfabab2af11,0x11b11b0e156bab6b,0xb1e151a4f6b16b3e,0x1b115126b2020106,0xf76b57111b61b61b,0x1e4226b0e052a91d,0xb4ba3feb1b14b4b1,0xb38b36c2e3990df1,0x416b4b54b9b38b39,0xb34342e31b441b14,0x11b11b11e40b0e30,0x3012303013311331,0xb3db35d2e3515132,0xe1eb1b51bcb3db3c,0x3030322e3b91df30,0x6babab78f94b4b92,0x1b60226b2001316b,0xb1226b0e0521161b,0x14b4b1b4b4b114b4,0xabab3af11791df4c,0x6b0e11b11b0e156b,0xb1b11516b1e151e1,0xb8b2bc91df76b571,0x88f2b8b4b9b2b9b6,0x1d91df6b0b2b0b6b,0xb6bdb2b0122b26b0,0x522b0e1db1bcb2bc,0xd81df6b02b0e91df,0x14b4b16c4b4c4b22,0x2ba4f1b4bb3f6c1b,0xb4b54b6c2b4b6c6b,0x14af660df4c95f16,0xb0af6b2b1b5d4c1b,0xf55a51df6b0af2b6,0x6b111b11b16b761d,0x1b5d6b2b51512b11,0x1df2b6b1b51b5d2b,0xa1df6b2be91df5f9,0xb471e964e91a1df0,0x60e077abab73b57a,0x772721312721711e,0x7f91df2b73b91df3,0x70e03b5217127210,0xe970e032f07001e6,0x5e51e01e90e6966b,0x9d6b6b9d1e6516f,0xe65e03a1df02a1df,0x51e6050e91df2e51,0x1e62023e0091df2e,0xab7ab71e9032f2e0,0xe270e17223227113,0x964e907001e61170,0x70073b57ab47900,0xa1df6b70e3771e60,0x7600672e03b5071,0xab7ab74f797ec92e,0xf72722e6f774a1df,0xdf52725a1df3b733,0x9ab90e06732f66a1,0xc65993b9979bb9ec,0x7ec96b932f6905fe,0x26f3b3ba5f57abab,0xab6bab9d632fab65,0xdf6b33f767dc60e0,0xa1dfc91df6b7a91,0xdf3b53bdcf5653b6,0x9b98b932f66b6191,0x69661e21e99b98b9,0xb2e20b24e01e90e,0x64f8db6cb6cb6db6,0xb07a1df4d3834d,0x4deaf81e63e20b2e,0xe0205e23e069f4d8,0x9661e21e95e01e63,0x99b98b99b98b90e6,0x64f2b1e61e21e01e,0xb0b2b8a1df4c0b4c,0x90df2b4cb90df4c2,0x6db63e000fe21e0b,0x3fe01e6cb6db6cb,0xb0e38b39b39b38b3,0x3cb3db35e2430b30,0x661e21e98e0db3cb,0x1e61e21e01e30e69,0x31e0207e21e042e3,0xb98b99b98b97e01e,0xe90e696619913e99,0x6110b80b3b114e01,0xfb6f8db6cb6cb6db,0xa1dfaa1df3839a1d,0x1183b110b2e00b0b,0xc6f0d80d98f83e6,0x63e03b13b161613e,0x696619911e95e01e,0x9b38b39b38b2e30e,0xb342e31e614411e0,0x31161611e00b0e30,0xe31e023112311311,0x3fe0cb3db3cb3db2,0xb90e696619911e90,0x1e01e99b98b99b98,0x4cb6f2b1e613b3b1,0xc2b0b2bca1df4c0b,0x611e0b51df02b4c4,0x3b1122b1123b1161,0xdb6cb6db63e02b11,0xe0da1dfde01e6cb6,0x7e0ea1df00da1df5,0x3b1e9da1df6e032f,0xb5fa1df2c3b2c84f,0x65e90e01e6523b23,0xe653b3b51e90e696,0x3b51e62c71f0d2c1,0x88ba9b58b81e63b5,0xabbbba1e28aab89b,0xe25a5abbabbabb8c,0xcb5db80b202020b1,0x1df5383558db5cb8,0x83e2550b80b5180b,0x58558ab8ab8ab8ab,0xdc8cdc8c7e252e25,0xabbeba1e24a4a5e5,0x38b39b38b2e3bb1d,0x42e31e41e25a5a9b,0x232e21e40b0e30b3,0xe33e20200e20235e,0x21e5cb3db3cb3db2,0xca13030352e3530e,0x2b8ba9b58b2bbba4,0xbbbacabbbba1e29b,0xb552b5a5a2ba6b2,0xc1e2520b2b1b1df5,0x52b6b6b2bacdc4ca,0xb5db2b220200e21e,0x512b0e2db5cb2bc,0x2b6b6b2bbe25502b,0x471e9552b552b1e5,0x2325772721e60057,0xe90752b735377171,0x7abab73b5901e960,0xe073b52571272107,0x22371e0700601e60,0x7ab71e9227113577,0x7001e65170e271ab,0x3771e60057471e90,0xb560e932f075570e,0x93c90e070e073b53,0xb7ab77fb3c7ac3c7,0xf2b70b7767ac6573,0x7734f782d7447729,0xb778cac773b3b7ab,0x779ccab90e72b772,0xb446ccab653b3b5,0x3f700ab03340330,0x83b3babfbfcab56f,0x7ab2b2b2d74434f7,0xab0d0cab7abc51df,0xb0e47babab8cfcab,0xab9b89bab8b84aba,0x282ab1840f34f88b,0xbabcb8cbabdb81ab,0xb4380ab0b80b408d,0xcfb84482dab0b80,0xf8cfb15ffc8c5c0c,0xab7b7bab4c44fb56,0x6f848484d7f82d48,0xc2d48419f82d4844,0xbab0c444c0cfc0c8,0xb7bab4c448cab7b7,0x98d73c947b4abab7,0x74774b3c7ac3c797,0xb73b572b1df7ab2d,0x90dfac7657577aba,0xf91df2b72776677e,0x71713b1df75ccf77,0x2b33f772b771bac7,0xb1dfa4b1df25f0e7,0xc4d3bcc93b93ba5,0xdf750d3b43b40d3b,0x3b1e72b2b27253b1,0x5cc63b63b3df90df,0x6b1df30303b3b11e,0x445953b930073b55,0x33023b5653b6773b,0xb4bbb4bbbbb70030,0x517153b3b0d0d3b3,0xc1b772b2b7b1df75,0x58b1df53b553b1bd,0x8b19b19b18b13b0e,0xe19b1df10b10b0e1,0x2101db1cb1cb1db1,0x1e4b510100e10121,0xe4b0e1b4b1b1b1e1,0x3bf0dfaf1e1b1e15,0xdf6e11e5d51df50d,0xdf2e55e1b52e1291,0x3b7ab747973c98b1,0xcf7752b717767ac6,0xb73bab7a3c7ac3ce,0x1df752727ab77aba,0x72b772b773dac77b,0x3533b3434393930e,0x479002e9690e0636,0x67007753b7700774,0x5e346e36e06002e,0xd93b949490e0db0e,0xc90a0df6922feb6b,0x44764461e41e3793,0x3b33f76eb3b61e37,0x76eb61e378b1df3b,0x90e69665e90e01e3,0x2b1e61e41e01e31e,0xab1df0401e32b44,0xb556b1df52b1e62e,0x5e01e31e63e01e32,0xb9030cb1df0bb1df,0x9669e99b98b99b98,0x2824184e093390e6,0xb8db6cb6cb6db614,0x80b2e00b00b41e30,0xe3485e644e7f8445,0xdf043341e65e0441,0xe042e063361e02a1,0x1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w166,w2,w28,w57,w138],[w0,w1,w174,w2,w28,w57,w138],[w0,w1,w174,w28,w57,w138],[w294,w0,w1,w28,w57,w138],[w0,w218,w1,w2,w28,w57,w138],[w0,w1,w213,w2,w28,w57,w138],[w219,w146,w0,w1,w2,w28,w57],[w0,w194,w1,w2,w28,w57,w138],[w146,w0,w1,w2,w264,w28,w57,w138],[w146,w0,w1,w215,w2,w28,w57,w138],[w0,w1,w215,w2,w28,w57,w138]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 698 [0x1e093390e69665e9,0x43341e64db1df45,0xdf0391df3351e61e,0x1df2e063361e03a1,0xb19b18b11e91e0ab,0x6966119190e19b18,0xf10b0e11e093390e,0x1f7f140e10b1eb1d,0xb1db14e043341e61,0x20e13121db1cb1c,0xe130e160e160e15e,0x5e063365e0491df0,0x3390e696619911e9,0x41e61fb1df411e09,0x1df13161611e0433,0xde25e063361e049,0x93390e69661e922e,0x3361e043341e61e0,0x9b98b99b98b95e06,0x84e01e90e69665e9,0xb6cb6db6152820c1,0x6b0b80b440f8db6c,0x648480b2e00b000f,0x63e000f48448f81e,0x5e01e61e00c4451e,0x19b18b19b18b11e9,0x1e01e90e6966191e,0xe10b10c1df10b0e1,0xf6b6b0bf1e6108f1,0xdb14e0e51df0560d,0x12120e1db1cb1cb1,0xe0591df6e15e0a4f,0xf3001c1df6e01e63,0x33e01c1dfae0cb1d,0x69665e90e05e347e,0xe61e31e61e41e30e,0x9b88b49b48b85e31,0x1f8c5c0c0cfb8448,0x3342a0df8cfb13fd,0x24180e3ab7b7bab4,0xdb4cb8cb4db81428,0xb440f80b403030b8,0x3848484848440b80,0xf0c8c448423f841e,0xb4a1dfab43340cd1,0xab4334abfa1df7b7,0x32c3344344ab7b7b,0xc31535221e34343a,0xccc93b93b0e33d32,0xa1df73b1e33e4bcb,0x3b30036eb3b673b5,0xc350e37003b0e6f7,0x3511325343434b32,0x593b950e31b32c1e,0x3653b6333e4bbbb,0x75337005033f7530,0xb444b50e3756a1df,0x1e19b18b19b18b14,0x4b334b0e1b4b1b1b,0xb12c1df10b0e12e,0x543341e1b118f1e1,0xb1cb1cb1db1e1454,0x10100e121010121d,0xe1b331b55e133e15,0x35352]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 171 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w32,w57,w138],[w0,w12,w1,w2,w28,w57,w138],[w10,w0,w1,w2,w28,w57,w138],[w0,w69,w1,w2,w28,w57,w138],[w126,w0,w1,w2,w28,w57,w138],[w0,w153,w1,w2,w28,w57,w138],[w250,w0,w1,w2,w28,w57,w138],[w0,w1,w58,w2,w28,w57,w138],[w0,w1,w2,w28,w57,w117,w138],[w191,w0,w1,w2,w28,w57,w138],[w95,w0,w1,w2,w28,w57,w138],[w0,w1,w148,w2,w28,w57,w138],[w0,w1,w2,w28,w57,w138,w282],[w167,w0,w1,w2,w28,w57,w138],[w198,w0,w1,w2,w28,w57,w138],[w0,w1,w2,w28,w143,w57,w138],[w0,w1,w2,w28,w57,w138,w207],[w219,w0,w1,w2,w28,w57,w138],[w146,w0,w1,w2,w28,w57,w138]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 171) (nx := stop_x_8) (decHints stop_P 1619 [0xedb9b2e8b9b2e8b,0xe8b9b8b8b9b2e8b,0xf1ecb5ba0f5b60f,0xb5b99c0f5bb0f5b7,0xf91f81fe0fd0f1ec,0x9901f5ecbf0f9952,0xb18b4b9b4b8b1e1f,0x60f5b9c12211e0b9,0xc4b1c4b150df9c5b,0x11e0b20b1c4b54b1,0x1f1db9ccb1cb5bdb,0x2f72fb1f1a1ff1f1,0xe0bd4f5010502f18,0x1243f12121be0b21,0x9ca2f21253f197f2,0x2f5b9c5b9c5b9c5b,0xb0e29b28b2e4f55b,0xb2cb2db21e0b20b8,0x7f0e263f0e2db2c,0xdf2e0b73f20200e2,0xc5ba0f5b9c1e2530,0xa1ca1ca1ca260df9,0x283f2e2ee0b20b1c,0x5b9c5b9c1e2c2f2e,0x2fe2fd2f5b9c5b9c,0xc8b49b48b21ff4ff,0xc21f1c21f1e0b9b1,0x60df9c5b70f5b9c1,0x21f1c21f1c4421fd,0x411f93f0b12f0b1c,0xb5bdb9cb3f42a3f2,0x5f0e0bdb9ccb5bc,0xe0b25f4015f0403f,0xc1e0b22f0e0b12f9,0xf35f4413f9c5b5b9,0xc5b9c55fd3f45fc3,0xf427f5b9c5b9c5b9,0x31f9b39b1c8b3437,0x65fb1f30b12f0b8b,0xcb5bdb375fe3f232,0xfc1f30e0bdb9ccb3,0xf1e0ba5f95f03085,0xb0f5b9c1c31f1c31,0x1c3331f970df9c5b,0x2f6e0b1c31f1c31f,0x47f9c5b5b9c6e0b1,0x3fc5f67fb5f57f33,0xf5b9c5b9c5b339cf,0xb99b1c8b9314f304,0x61c91c91e0b9b1c8,0x91c9d70df69c0f5b,0x2fd5f0b00b90091c,0x687ff5f277f2e5f0,0x6fdb6cb5bcb5bdb,0x1f2afee0df1af03f,0xb22f9e0b4af3afc,0x16f65b5b60b0b05e,0xe7f6afd7f5af26f,0x65b65b67aff7f0,0x36f18f008af08f6,0xb00b8b0e09b08b,0xcb0db028f0e020e,0xdf0e038f0e0db0cb,0xe69661e94e0b001,0x62e0b0ae0b1e01e9,0xe034f046f59af51e,0xc4b1e044f2e01e61,0x8b4b9b4b8b16c4b6,0x4bd0f6c1b12219b1,0xb6c4b6c4ba80df1b,0x8f0bfd11f1bb4b54,0x83f2243f10b1aaf4,0x7ffd13f1b5d5d1b1,0xdf54f1fd5516ffd4,0xb1bcb1cb1bdb1b80,0xbaf5010566f10e2d,0x12254f158f0e2121,0xd1b5d1b86f21276f,0xa6f5596fdc1b51b5,0xdae0fcda1e2cda4a,0xb0e28b2cd33af6fc,0x4cd1e2cdacda9b28,0x20b2caf243344f6f,0xf3e249af426f0b0e,0x2db2f6f33cd8e258,0xfcdf6fcdcb2db2cb,0xdaf368f2b80df2f6,0x4b8b122020278f23,0xb4b1f18b4b9b19b,0xa80df54f188f40b1,0xe2db1bcb1cb1bdb1,0x44beaf5010564f10,0x4b81f6c1b12216c4,0x54b6c334bb80df1b,0x41b5d41b1221bb4b,0x4f121214545af433,0xd331b2121b6f1e25,0xb235398fdc1b51b5,0xb20b0e28b0e29b28,0xcb2cb2db1e2faf20,0xbf01e2a80df22db2,0xab11dfa11df22020,0xa91f90fa1e2ddadd,0xddaddadda690dfdd,0xf90fdd1e297f2dda,0x51f57f51f35fdd90,0xf7e251f46f51fd7f,0xdd90fdd1e274f2b6,0x84f90fdd90fdd90f,0x16c96c91bfb8fa8f,0x22919b18b99b4b8b,0x9890df6952f6c619,0xb6d02f190096c96c,0x53f10b1221df2bf0,0xdc3f65d5d61c2f22,0x4f00e7f6af6db5f6,0xcb1cb1bdb10e06d3,0x13bf321df66f1db6,0x210e2621dfc8f64f,0xe02074f21276f121,0x4bf60065d65d6220,0xe21e9f8fe8f0d8f0,0x8b2e01e90e69661,0x45f1e61e29b08b0e,0x5bf2e069f67f69f,0x23e0205e20b0e00b,0xdb0cb0db2e01e60,0x6bf2e0c21df2e0cb,0xe08b0e09b08b1e0,0x890df007bf00b00b,0xf0e0db0cb0cb0db0,0x211e90e09bf0e08b,0x211e01e90e696612,0x6fc5fc6fd3f1e612,0x212121211e0f7f0c,0xb209f6e01e6022e0,0xb20b0e28b0e29b28,0xcb2db20e0231df20,0xf0e219f0e2db2cb2,0x1f941f9890df22ab,0xf69f0f41f61e2924,0xf2900941f941f979,0x55f679f24f61e2a2,0x4f007af24ff3f24f,0x6020e03e286f2e22,0x531df600679f679f,0xd98d98d98d9bbf00,0xd8b961f6901f8d68,0x8d98d99b8d8b99b8,0xd62dd2f2db2f9009,0xb2d03f731df661f2,0x2d27f0b2ddbfcbf0,0x44f008af08f2d04f,0x66febf661f61f62d,0x21cf0cffbf2b31df,0x4bf84f98f68f96f,0xb6cb61fdb6531df0,0x661f661f6cb61fd,0xf042f94f23f0e060,0x5e994f23f0e0141d,0x8b2e093390e6966,0x1e64e2f459b08b0e,0xb03cf02cf2e04334,0xf3351e60b00b0e00,0x5cf04cf2e0d8f0a8,0xb2e0633629f022e0,0x141df0cb0db0cb0d,0xe09b08b2e042f3e0,0x6cf00b00b0e08b0,0xb0db0841df0e020e,0x90e061f00db0cb0c,0xf51e01e90e69665e,0xf00f37f1e65f2f00,0x51e61e018f000f14,0x6e01e61e0b8f5daf,0xb99b39bed8b307cf,0x339f40b30b4c1f38,0x359f49f232d6f64f,0xe0db6cb3cb42fdb,0xd9ed94961f94f23f,0x942f69e1fed6ed9e,0x4f4f4e4f9009ed33,0x40036f4334642f46,0x1bf33a6f642f42f6,0x36bbf09f00f8fe8f,0xe094f23f600642f3,0x7cf0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 19 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w28,w57,w138]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 19) (nx := stop_x_9) (decHints stop_P 51 [0x9b8b9b8b9b0b0b8b,0xb9b8b0edb60fdbdb,0xba0f9b8b9b8b9b8,0xf0bb0f1edb0b70f,0xedb0be0f0bd0f0bc,0x1ff0f52f91f81f1,0xa1f5edbf1f11fe1f,0x82f72fb1f]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xfcf8f3e24c08ffaa
def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [7]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 17) (p2 := 19) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130309__k13

theorem PEqualNP.Outside.V_meta_130309__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18228587645045899178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18228587645045899178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130309__k13.upper, PEqualNP.Outside.V_meta_130309__k13.lower⟩
