import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127356__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xcccccccccccccccccccccccccccccccc
def w1:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w2:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w7:=0x44444444444444444444444444444444
def w8:=0xfafafafafafafafafafafafafafafafa
def w9:=0x88888888888888888888888888888888
def w10:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w11:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w12:=0x50505050505050505050505050505050
def w13:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w14:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w15:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w16:=0x55005500550055005500550055005500
def w17:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w18:=0xf000f000f000f000f000f000f000f000
def w19:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w20:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w21:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w22:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w23:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w24:=0xf000f000f000f000f000f000f000f00
def w25:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w26:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w27:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w28:=0x22222222222222222222222222222222
def w29:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w30:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w31:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w32:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w33:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w34:=0xcccc0000cccc0000cccc0000cccc0000
def w35:=0x4040404040404040404040404040404
def w36:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w37:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w38:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w39:=0xaf00af00af00af00af00af00af00af00
def w40:=0xbbbbbbbb00000000bbbbbbbb00000000
def w41:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w42:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w43:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w44:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w45:=0x30303030303030303030303030303030
def w46:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w47:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w48:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w49:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w50:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w51:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w52:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w53:=0xdddddddd00000000dddddddd00000000
def w54:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w55:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w56:=0xf000f000f000f000f000f000f000f0
def w57:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w58:=0x40404040404040404040404040404040
def w59:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w60:=0x8080808080808080808080808080808
def w61:=0x33003300330033003300330033003300
def w62:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w63:=0xaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeee
def w64:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w65:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w66:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w67:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w68:=0xdddd0000dddd0000dddd0000dddd0000
def w69:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w70:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w71:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w72:=0x44004400440044004400440044004400
def w73:=0x55ff000055ff000055ff000055ff0000
def w74:=0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c
def w75:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w76:=0xbf00bf00bf00bf00bf00bf00bf00bf00
def w77:=0xbfbf0000bfbf0000bfbf0000bfbf0000
def w78:=0xf300f300f300f300f300f300f300f300
def w79:=0xf4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0
def w80:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w81:=0xc000c000c000c000c000c000c000c00
def w82:=0x30f030f030f030f030f030f030f030f0
def w83:=0x3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a
def w84:=0x55505550555055505550555055505550
def w85:=0x70707070707070707070707070707070
def w86:=0xa222a222a222a222a222a222a222a222
def w87:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w88:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w89:=0x50005000500050005000500050005000
def w90:=0x54545454545454545454545454545454
def w91:=0x5d0c5d0c5d0c5d0c5d0c5d0c5d0c5d0c
def w92:=0x77007700770077007700770077007700
def w93:=0x80808080808080808080808080808080
def w94:=0xaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaa
def w95:=0xb0f0b0f0b0f0b0f0b0f0b0f0b0f0b0f0
def w96:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w97:=0xf3ff0000f3ff0000f3ff0000f3ff0000
def w98:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w99:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w100:=0x440044004400440044004400440044
def w101:=0x880088008800880088008800880088
def w102:=0x5000500050005000500050005000500
def w103:=0xd0d0d0d000000000d0d0d0d00000000
def w104:=0x32323232323232323232323232323232
def w105:=0x3f003f003f003f003f003f003f003f00
def w106:=0x4c0c4c0c4c0c4c0c4c0c4c0c4c0c4c0c
def w107:=0x50f050f050f050f050f050f050f050f0
def w108:=0x5f005f005f005f005f005f005f005f00
def w109:=0x88880000888800008888000088880000
def w110:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w111:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w112:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w113:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w114:=0xbbff0000bbff0000bbff0000bbff0000
def w115:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w116:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w117:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w118:=0xf0000000f0000000f0000000f0000000
def w119:=0xf444f444f444f444f444f444f444f444
def w120:=0xf500f500f500f500f500f500f500f500
def w121:=0xf7f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0
def w122:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w123:=0xff40ff40ff40ff40ff40ff40ff40ff40
def w124:=0xff000000ff000000ff000000ff00
def w125:=0x4440444044404440444044404440444
def w126:=0x8880888088808880888088808880888
def w127:=0xb0b0b0b000000000b0b0b0b00000000
def w128:=0xc00cccc0c00cccc0c00cccc0c00cccc
def w129:=0x32fa32fa32fa32fa32fa32fa32fa32fa
def w130:=0x3f0c3f0c3f0c3f0c3f0c3f0c3f0c3f0c
def w131:=0x40444044404440444044404440444044
def w132:=0x40cc40cc40cc40cc40cc40cc40cc40cc
def w133:=0x4f444f444f444f444f444f444f444f44
def w134:=0x50dc50dc50dc50dc50dc50dc50dc50dc
def w135:=0x50fa50fa50fa50fa50fa50fa50fa50fa
def w136:=0x5500ff005500ff005500ff005500ff00
def w137:=0x55550000555500005555000055550000
def w138:=0x80cc80cc80cc80cc80cc80cc80cc80cc
def w139:=0x88008800880088008800880088008800
def w140:=0x8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c
def w141:=0x8c888c888c888c888c888c888c888c88
def w142:=0x8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc
def w143:=0x8f008f008f008f008f008f008f008f00
def w144:=0x8f888f888f888f888f888f888f888f88
def w145:=0xa2a2a2a2aaaaaaaaa2a2a2a2aaaaaaaa
def w146:=0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w147:=0xae0cae0cae0cae0cae0cae0cae0cae0c
def w148:=0xb0b0b0b000000000b0b0b0b000000000
def w149:=0xb4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4
def w150:=0xbabababababababababababababababa
def w151:=0xbb00ff00bb00ff00bb00ff00bb00ff00
def w152:=0xc0cc0000c0cc0000c0cc0000c0cc0000
def w153:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w154:=0xc444c444c444c444c444c444c444c444
def w155:=0xc888c888c888c888c888c888c888c888
def w156:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w157:=0xce0ace0ace0ace0ace0ace0ace0ace0a
def w158:=0xcececececececececececececececece
def w159:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w160:=0xd0d0d0d000000000d0d0d0d000000000
def w161:=0xd5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0
def w162:=0xdc50dc50dc50dc50dc50dc50dc50dc50
def w163:=0xeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaee
def w164:=0xeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea
def w165:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w166:=0xf888f888f888f888f888f888f888f888
def w167:=0xfaff0000faff0000faff0000faff0000
def w168:=0xfeaafeaafeaafeaafeaafeaafeaafeaa
def w169:=0xfefefefefefefefefefefefefefefefe
def w170:=0xff70ff70ff70ff70ff70ff70ff70ff70
def w171:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w172:=0xffffff00ffffff00ffffff00ffffff00
def w173:=0xaaaa0000aaaa0000aaaa0000aaaa
def w174:=0xbb000000bb000000bb000000bb0000
def w175:=0xff000000ff000000ff000000ff0000
def w176:=0x2aa02aa02aa02aa02aa02aa02aa02aa
def w177:=0x40c040c040c040c040c040c040c040c
def w178:=0x4cc04cc04cc04cc04cc04cc04cc04cc
def w179:=0x80c080c080c080c080c080c080c080c
def w180:=0x8cc08cc08cc08cc08cc08cc08cc08cc
def w181:=0xa00aaaa0a00aaaa0a00aaaa0a00aaaa
def w182:=0xace0ace0ace0ace0ace0ace0ace0ace
def w183:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a
def w184:=0xb0b00000b0b00000b0b00000b0b0000
def w185:=0xcae0cae0cae0cae0cae0cae0cae0cae
def w186:=0xd000d000d000d000d000d000d000d00
def w187:=0xe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a
def w188:=0xeee0eee0eee0eee0eee0eee0eee0eee
def w189:=0x222a222a222a222a222a222a222a222a
def w190:=0x22a222a222a222a222a222a222a222a2
def w191:=0x22aaaaaa22aaaaaa22aaaaaa22aaaaaa
def w192:=0x28282828282828282828282828282828
def w193:=0x2a222a222a222a222a222a222a222a22
def w194:=0x2f222f222f222f222f222f222f222f22
def w195:=0x30330000303300003033000030330000
def w196:=0x36363636363636363636363636363636
def w197:=0x3b0a3b0a3b0a3b0a3b0a3b0a3b0a3b0a
def w198:=0x3f2a3f2a3f2a3f2a3f2a3f2a3f2a3f2a
def w199:=0x4040f0f04040f0f04040f0f04040f0f0
def w200:=0x4400ff004400ff004400ff004400ff00
def w201:=0x44044404440444044404440444044404
def w202:=0x44404440444044404440444044404440
def w203:=0x44440000444400004444000044440000
def w204:=0x444c444c444c444c444c444c444c444c
def w205:=0x44c444c444c444c444c444c444c444c4
def w206:=0x44f444f444f444f444f444f444f444f4
def w207:=0x48484848484848484848484848484848
def w208:=0x4c444c444c444c444c444c444c444c44
def w209:=0x4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e
def w210:=0x50550000505500005055000050550000
def w211:=0x51005100510051005100510051005100
def w212:=0x54fc54fc54fc54fc54fc54fc54fc54fc
def w213:=0x55aa55aa55aa55aa55aa55aa55aa55aa
def w214:=0x55ff550055ff550055ff550055ff5500
def w215:=0x5dd05dd05dd05dd05dd05dd05dd05dd0
def w216:=0x5f0a5f0a5f0a5f0a5f0a5f0a5f0a5f0a
def w217:=0x62626262626262626262626262626262
def w218:=0x66226622662266226622662266226622
def w219:=0x66666666666666666666666666666666
def w220:=0x72727272727272727272727272727272
def w221:=0x7700ff007700ff007700ff007700ff00
def w222:=0x77707770777077707770777077707770
def w223:=0x77887788778877887788778877887788
def w224:=0x78787878787878787878787878787878
def w225:=0x80888088808880888088808880888088
def w226:=0x80f080f080f080f080f080f080f080f0
def w227:=0x82828282828282828282828282828282
def w228:=0x84848484848484848484848484848484
def w229:=0x88088808880888088808880888088808
def w230:=0x88808880888088808880888088808880
def w231:=0x88888888000000008888888800000000
def w232:=0x888c888c888c888c888c888c888c888c
def w233:=0x88c888c888c888c888c888c888c888c8
def w234:=0x88cc00cc88cc00cc88cc00cc88cc00cc
def w235:=0x88f888f888f888f888f888f888f888f8
def w236:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w237:=0x8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0c
def w238:=0x99999999000000009999999900000000
def w239:=0xa0aa0000a0aa0000a0aa0000a0aa0000
def w240:=0xa0eca0eca0eca0eca0eca0eca0eca0ec
def w241:=0xa2aa2222a2aa2222a2aa2222a2aa2222
def w242:=0xa2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aa
def w243:=0xa2f2a2f2a2f2a2f2a2f2a2f2a2f2a2f2
def w244:=0xa6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6
def w245:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w246:=0xa8fca8fca8fca8fca8fca8fca8fca8fc
def w247:=0xaa000000aa000000aa000000aa000000
def w248:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w249:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w250:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w251:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w252:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w253:=0xaaff0000aaff0000aaff0000aaff0000
def w254:=0xacacacacacacacacacacacacacacacac
def w255:=0xae00ae00ae00ae00ae00ae00ae00ae00
def w256:=0xaeaaeeeeaeaaeeeeaeaaeeeeaeaaeeee
def w257:=0xb0b00000b0b00000b0b00000b0b00000
def w258:=0xb0f000f0b0f000f0b0f000f0b0f000f0
def w259:=0xb3bb0000b3bb0000b3bb0000b3bb0000
def w260:=0xbafabafabafabafabafabafabafabafa
def w261:=0xbb000000bb000000bb000000bb000000
def w262:=0xbb3b0000bb3b0000bb3b0000bb3b0000
def w263:=0xbb44bb44bb44bb44bb44bb44bb44bb44
def w264:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w265:=0xbbb0bbb0bbb0bbb0bbb0bbb0bbb0bbb0
def w266:=0xbbbf0000bbbf0000bbbf0000bbbf0000
def w267:=0xbbfb0000bbfb0000bbfb0000bbfb0000
def w268:=0xbf000f00bf000f00bf000f00bf000f00
def w269:=0xbfaabfaabfaabfaabfaabfaabfaabfaa
def w270:=0xbfbb0000bfbb0000bfbb0000bfbb0000
def w271:=0xbfbfbfbf00000000bfbfbfbf00000000
def w272:=0xc000c000c000c000c000c000c000c000
def w273:=0xc0eac0eac0eac0eac0eac0eac0eac0ea
def w274:=0xc4cc4444c4cc4444c4cc4444c4cc4444
def w275:=0xc8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0
def w276:=0xc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cc
def w277:=0xc8fac8fac8fac8fac8fac8fac8fac8fa
def w278:=0xcacacacacacacacacacacacacacacaca
def w279:=0xcc000000cc000000cc000000cc000000
def w280:=0xcc88cc00cc88cc00cc88cc00cc88cc00
def w281:=0xcccc00cccccc00cccccc00cccccc00cc
def w282:=0xcccc4444cccc4444cccc4444cccc4444
def w283:=0xcccc8888cccc8888cccc8888cccc8888
def w284:=0xcccccc00cccccc00cccccc00cccccc00
def w285:=0xcecceeeececceeeececceeeececceeee
def w286:=0xd0dd0000d0dd0000d0dd0000d0dd0000
def w287:=0xd5dd0000d5dd0000d5dd0000d5dd0000
def w288:=0xdcdc0000dcdc0000dcdc0000dcdc0000
def w289:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w290:=0xdd5d0000dd5d0000dd5d0000dd5d0000
def w291:=0xddcc0000ddcc0000ddcc0000ddcc0000
def w292:=0xddccddccddccddccddccddccddccddcc
def w293:=0xe0eee0eee0eee0eee0eee0eee0eee0ee
def w294:=0xe4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4
def w295:=0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
def w296:=0xeac0eac0eac0eac0eac0eac0eac0eac0
def w297:=0xeafaeafaeafaeafaeafaeafaeafaeafa
def w298:=0xeca0eca0eca0eca0eca0eca0eca0eca0
def w299:=0xecececececececececececececececec
def w300:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w301:=0xeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeae
def w302:=0xefaaefaaefaaefaaefaaefaaefaaefaa
def w303:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w304:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w305:=0xf200f200f200f200f200f200f200f200
def w306:=0xf222f222f222f222f222f222f222f222
def w307:=0xf2ff0000f2ff0000f2ff0000f2ff0000
def w308:=0xf2ff2222f2ff2222f2ff2222f2ff2222
def w309:=0xf3a2f3a2f3a2f3a2f3a2f3a2f3a2f3a2
def w310:=0xf4f0fff0f4f0fff0f4f0fff0f4f0fff0
def w311:=0xf4fc0000f4fc0000f4fc0000f4fc0000
def w312:=0xf4fcf4fcf4fcf4fcf4fcf4fcf4fcf4fc
def w313:=0xf5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0
def w314:=0xf8fc0000f8fc0000f8fc0000f8fc0000
def w315:=0xf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fc
def w316:=0xfa32fa32fa32fa32fa32fa32fa32fa32
def w317:=0xfa50fa50fa50fa50fa50fa50fa50fa50
def w318:=0xfaffaaaafaffaaaafaffaaaafaffaaaa
def w319:=0xfbaafbaafbaafbaafbaafbaafbaafbaa
def w320:=0xfbbb0000fbbb0000fbbb0000fbbb0000
def w321:=0xfbfafbfafbfafbfafbfafbfafbfafbfa
def w322:=0xfbfb0000fbfb0000fbfb0000fbfb0000
def w323:=0xfbfbf0f0fbfbf0f0fbfbf0f0fbfbf0f0
def w324:=0xfbfbfbfb00000000fbfbfbfb00000000
def w325:=0xfccc0000fccc0000fccc0000fccc0000
def w326:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w327:=0xfcffccccfcffccccfcffccccfcffcccc
def w328:=0xfe00fe00fe00fe00fe00fe00fe00fe00
def w329:=0xfefafefafefafefafefafefafefafefa
def w330:=0xfefe0000fefe0000fefe0000fefe0000
def w331:=0xff000000ff000000ff000000ff000000
def w332:=0xff40fff0ff40fff0ff40fff0ff40fff0
def w333:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w334:=0xffbb0000ffbb0000ffbb0000ffbb0000
def w335:=0xffbbff00ffbbff00ffbbff00ffbbff00
def w336:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def s1_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,5,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w2,w30],[1,2]),([w19,w0],[1,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w6,w2,w0],[1,2,5,3,0]),([w2,w11,w0],[1,2,4]),([w14,w2,w0],[3,4,2]),([w10,w2,w0],[3,4,1,5,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w2,w0,w3],[1,2,3,4,5,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0xacacacacacacacacacacacacacacacac
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,6,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0:=[([w2,w0,w3],[2,4,5,1,3,6])]
noncomputable def s2_D2:=(BL s2_G2x0)
theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 63 (rfl)
def s3_T : Nat := 0x6ef26ef26ef26ef26ef26ef26ef26ef2
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[2,3,0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0x55555555555555555555555555555555,3,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[3,0,1])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s3_B s1_B s1_L rfl,mkSlice (w:=8) s3_B s1_B s1_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,2)]))) (RN (RL (0,[(2,0,2)])) (RL (0,[(0,1,2)])))) (RN (RN (RL (1,[])) (RL (0,[(2,1,2),(3,3,0)]))) (RL (0,[(2,1,2)])))) (RN (RN (RN (RL (3,[])) (RL (1,[(0,0,2)]))) (RN (RL (1,[(2,0,2)])) (RL (1,[(0,1,2)])))) (RN (RN (RL (0,[])) (RL (1,[(2,1,2),(3,3,0)]))) (RL (1,[(2,1,2)])))))
def s3_t : Tabs := (14,25,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (6,12))) (RN (RL (10,8)) (RL (4,2)))) (RN (RN (RL (14,12)) (RL (6,3))) (RL (6,2)))) (RN (RN (RN (RL (7,3)) (RL (11,8))) (RL (11,15))) (RN (RN (RL (10,2)) (RL (9,0))) (RL (7,15))))) (RN (RN (RN (RN (RL (1,3)) (RL (14,2))) (RL (4,0))) (RN (RN (RL (14,15)) (RL (5,0))) (RL (9,8)))) (RN (RN (RN (RL (4,12)) (RL (10,0))) (RL (13,12))) (RN (RN (RL (11,3)) (RL (6,0))) (RL (13,15)))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w43,w2,w17,w0],[1,11,3,2,6,17,8,7,9,36]),([w63,w0,w3,w1],[1,2,5,3,4,7,29]),([w19,w17,w3,w1],[6,1,25,9,5,7,17,37]),([w2,w0,w18,w71],[1,6,2,5,18]),([w9,w51,w3,w1],[3,17,8,19,2,6,1,5]),([w2,w0,w79,w1],[1,6,2,5,3,28]),([w94,w0,w3,w1],[1,6,2,5,3,4,8]),([w2,w0,w121,w1],[1,6,2,9,26,28])]
noncomputable def s3_D3:=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
noncomputable def s3_G4x0:=[([w6,w2,w0,w8,w1],[7,4,6,10,3,5,12,8,26,27,29]),([w2,w0,w3,w41,w1],[1,6,9,8,4,5,2,3]),([w2,w11,w0,w8,w1],[7,6,9,2,8,11,5,13,3,27]),([w2,w0,w3,w122,w1],[6,1,9,7,4,5,26]),([w2,w0,w3,w27,w1],[1,6,2,5,7,4,8,3]),([w2,w0,w3,w71,w1],[1,6,2,5,4,3,11,29,28,0]),([w10,w16,w0,w3,w1],[2,5,8,15,6,14,3,27,26]),([w2,w0,w3,w69,w1],[6,1,9,7,4,5,26]),([w6,w12,w2,w0,w1],[7,4,5,16,3,8,13,6,26,27])]
noncomputable def s3_G4x1:=[([w29,w2,w0,w3,w1],[4,12,7,16,1,27,29,26]),([w2,w30,w0,w3,w1],[6,1,13,4,7,10,26]),([w19,w0,w3,w1],[1,9,10,4,7,34,26,5,37,28,0])]
noncomputable def s3_G4x2:=[([w46,w2,w0,w3,w1],[3,4,12,7,10,26,16,1,29]),([w16,w43,w2,w0,w1],[2,9,3,10,8,14,7,1,23,31]),([w57,w2,w0,w3,w1],[1,4,7,6,3,27,5,26,29,0]),([w9,w2,w17,w3,w1],[3,2,1,11,12,5,28,25,29,0]),([w72,w2,w0,w3,w1],[3,1,2,12,4,8,6,9,7,19,10,27,0]),([w47,w2,w0,w3,w1],[3,1,8,4,10,32,2]),([w81,w2,w0,w3,w1],[1,6,2,5,3,9,11,7,4,18,26,0]),([w2,w0,w51,w3,w1],[2,13,4,8,3,6,1,10,28,29,0]),([w2,w44,w0,w3,w1],[6,1,3,4,10,2,9,20,18,29,27]),([w16,w0,w3,w8,w1],[2,9,3,1,6,11,5,28,26,27]),([w16,w2,w0,w41,w1],[2,9,1,8,6,4,23,26,28,27]),([w6,w15,w0,w3,w1],[4,7,10,5,2,3,24,27,29,26])]
noncomputable def s3_G4x3:=[([w2,w64,w0,w3,w1],[1,2,3,12,11,19,4,10,7,20,28,26]),([w20,w0,w3,w8,w1],[9,3,2,4,7,6,12,14,8,5,26,27]),([w43,w2,w0,w1],[10,1,9,7,2,35,27,36,8,29,0]),([w102,w2,w0,w3,w1],[2,9,3,1,6,14,7,5,4,8,31]),([w2,w39,w0,w3,w1],[14,2,3,9,1,13,27,5,4,28]),([w92,w2,w0,w3,w1],[2,5,3,8,26,11,28,27,0]),([w108,w2,w0,w3,w1],[2,5,3,15,26,28,27]),([w2,w0,w3,w8,w1],[2,8,5,4,9,7,26,3,27]),([w2,w0,w41,w1],[1,6,9,2,4,8,10,28,29]),([w105,w2,w0,w3,w1],[12,2,1,9,3,27,10,15,28]),([w2,w48,w0,w3,w1],[9,13,4,8,3,5,2,1])]
noncomputable def s3_G4x4:=[([w35,w2,w0,w3,w1],[4,7,1,6,2,5,9,13,30]),([w38,w2,w0,w3,w1],[1,4,7,3,12,5,30,27]),([w2,w0,w49,w3,w1],[9,7,3,2,10,8,4,27]),([w6,w19,w0,w3,w1],[4,7,6,1,9,13,10,5,24,30])]
noncomputable def s3_G4x5:=[([w2,w0,w3,w120,w1],[6,1,9,3,2,31,5,26]),([w2,w0,w3,w80,w1],[9,7,3,2,8,6,27,5,11,26]),([w2,w0,w3,w78,w1],[1,6,2,5,3,33,4]),([w2,w37,w0,w3,w1],[1,6,7,3,10,4,8,2]),([w15,w0,w3,w1],[5,2,10,11,1,4,7,29,28]),([w2,w15,w0,w3,w1],[5,2,10,7,3,4,8,1]),([w2,w17,w0,w18,w3],[1,6,4,3,2,29,10,28,27,0]),([w6,w2,w17,w3,w1],[1,6,2,10,5,17,33,29,27,0]),([w16,w2,w17,w0,w3],[3,4,1,8,2,10,32,11,28,26,0]),([w2,w0,w3,w98,w1],[1,6,9,3,11,5,2,4])]
noncomputable def s3_D4:=(BN (BL s3_G4x0) (BN (BN (BL s3_G4x1) (BN (BL s3_G4x2) (BL s3_G4x3))) (BN (BL s3_G4x4) (BL s3_G4x5))))
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x1 : K true s3_T s3_t 3 s3_D3 s3_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x2 : K true s3_T s3_t 3 s3_D3 s3_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x3 : K true s3_T s3_t 3 s3_D3 s3_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x4 : K true s3_T s3_t 3 s3_D3 s3_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x5 : K true s3_T s3_t 3 s3_D3 s3_G4x5 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LN (LL s3_B s3_W s3_I3 s3_C4x0) (LN (LN (LL s3_B s3_W s3_I3 s3_C4x1) (LN (LL s3_B s3_W s3_I3 s3_C4x2) (LL s3_B s3_W s3_I3 s3_C4x3))) (LN (LL s3_B s3_W s3_I3 s3_C4x4) (LL s3_B s3_W s3_I3 s3_C4x5))))
noncomputable def s3_G5x0:=[([w14,w2,w0,w3,w1],[16,15,2,4,1,10,26,27,6,3,34,21,14,35,0]),([w10,w2,w0,w3,w1],[2,5,8,4,6,10,26,13,3,12,22,31,27,29,0])]
noncomputable def s3_G5x1:=[([w2,w11,w0,w3,w1],[6,1,7,15,9,10,2,27,29,5,39,26,0]),([w9,w2,w0,w3,w1],[3,8,4,26,9,1,5,29,12,11,2,27,28,0]),([w7,w2,w0,w3,w1],[3,4,7,13,1,2,12,16,29,8,11,26,27,28,0]),([w2,w0,w18,w3,w1],[1,6,9,5,7,3,2,27,28,10,8,4,26,29,0]),([w12,w2,w0,w3,w1],[5,2,4,8,1,3,27,14,6,30,22,11,26,28,0]),([w6,w2,w0,w3,w1],[1,4,8,6,5,10,29,33,27,16,26,0]),([w20,w2,w0,w3,w1],[16,11,10,9,4,1,7,26,28,8,38,27,0]),([w2,w17,w0,w3,w1],[1,6,13,11,2,4,29,28,10,26,27,0]),([w16,w2,w0,w3,w1],[2,5,3,1,8,10,28,32,26,15,27,0]),([w2,w0,w3,w8,w1],[9,7,2,4,12,3,8,5,6,11,27,26,21,29,28,0]),([w24,w2,w0,w3,w1],[1,2,9,6,13,4,14,15,10,28,3,5,27,26,29,0])]
noncomputable def s3_D5:=(BN (BL s3_G5x0) (BL s3_G5x1))
theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C5x1 : K true s3_T s3_t 4 s3_D4 s3_G5x1 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LN (LL s3_B s3_W s3_I4 s3_C5x0) (LL s3_B s3_W s3_I4 s3_C5x1))
noncomputable def s3_G6x0:=[([w2,w0,w3,w1],[1,6,9,13,7,4,2,10,28,3,8,5,29,0])]
noncomputable def s3_D6:=(BL s3_G6x0)
theorem s3_C6x0 : K true s3_T s3_t 5 s3_D5 s3_G6x0 = true := rfl
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := (LL s3_B s3_W s3_I5 s3_C6x0)
theorem s3_L : LowN true s3_R s3_T 7 := lowSearchT s3_B s3_I6 5 (rfl)
def s4_T : Nat := 0x6efe6efe6efe6efe6efe6efe6efe6efe
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s4_B s1_B s1_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,2),(3,3,1)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(2,1,2),(3,3,0)])))) (RN (RN (RL (0,[(2,0,2)])) (RL (0,[(0,1,2)]))) (RL (0,[(0,0,2)]))))
def s4_t : Tabs := (7,15,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (1,0)) (RL (3,0))) (RN (RL (13,15)) (RL (10,12)))) (RN (RN (RL (14,15)) (RL (5,0))) (RN (RL (11,15)) (RL (13,12))))) (RN (RN (RN (RL (2,0)) (RL (9,12))) (RN (RL (4,0)) (RL (6,0)))) (RN (RN (RL (4,12)) (RL (14,12))) (RL (7,15))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w2,w158,w3,w1],[2,3,6,7,4,8,1]),([w2,w0,w18,w8],[2,5,3,4,7,1,17]),([w12,w2,w0,w18],[2,7,4,12,5,3]),([w2,w0,w25,w1],[2,5,3,6,7,4,8]),([w2,w0,w66,w1],[1,3,2,7,6,8,4])]
noncomputable def s4_G3x1:=[([w9,w21,w3,w1],[6,7,4,8,9]),([w2,w0,w3,w120],[1,3,2,5,4,16]),([w2,w0,w18,w26],[1,3,4,7,2,18]),([w2,w0,w3,w70],[1,3,2,5,7,6]),([w2,w30,w3,w1],[1,3,2,5,6,4,20]),([w2,w0,w3,w78],[1,3,2,5,4,16]),([w19,w0,w3,w1],[1,3,2,5,6,4,22]),([w2,w0,w3,w98],[1,3,2,5,7,6]),([w2,w36,w0,w1],[1,7,6,5,2,8,4])]
noncomputable def s4_G3x2:=[([w2,w0,w67,w3],[1,3,8,2,7,6,16]),([w15,w0,w3,w1],[1,3,6,7,5,4,8]),([w45,w2,w0,w18],[1,7,4,15,3,5]),([w2,w64,w0,w3],[8,1,5,2,7,6,16]),([w2,w0,w27,w1],[1,3,6,5,4,2,8,16])]
noncomputable def s4_D3:=(BN (BL s4_G3x0) (BN (BL s4_G3x1) (BL s4_G3x2)))
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x1 : K true s4_T s4_t 2 s4_D2 s4_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x2 : K true s4_T s4_t 2 s4_D2 s4_G3x2 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LN (LL s4_B s4_W s4_I2 s4_C3x0) (LN (LL s4_B s4_W s4_I2 s4_C3x1) (LL s4_B s4_W s4_I2 s4_C3x2)))
noncomputable def s4_G4x0:=[([w2,w0,w3,w26,w1],[1,3,4,5,7,13,2,8,6,16,0]),([w14,w2,w0,w3,w1],[2,5,4,8,6,3,7,10,1,19]),([w10,w2,w0,w3,w1],[2,4,5,3,6,1,7,11,8,17,0]),([w45,w2,w0,w3,w1],[1,8,15,4,3,7,5,6,2,14,0])]
noncomputable def s4_G4x1:=[([w2,w11,w0,w3,w1],[1,3,4,8,6,5,7,13,2,21]),([w9,w2,w0,w3,w1],[6,7,4,8,3,5,2,1,0]),([w2,w0,w21,w3,w1],[6,7,4,8,3,5,1,2,0]),([w28,w2,w0,w3,w1],[6,4,7,8,1,5,2,3,9,16,0]),([w7,w2,w0,w3,w1],[6,4,7,8,3,2,1,5,9,16,0]),([w12,w2,w0,w3,w1],[2,8,12,4,5,7,3,6,1,11,0]),([w6,w2,w0,w3,w1],[1,4,3,6,5,2,7,14,8,18,0]),([w2,w0,w3,w8,w1],[2,5,4,3,7,10,1,8,6,16,0]),([w2,w0,w18,w3],[1,3,2,5,4,8,6,16,0])]
noncomputable def s4_D4:=(BN (BL s4_G4x0) (BL s4_G4x1))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LL s4_B s4_W s4_I3 s4_C4x1))
noncomputable def s4_G5x0:=[([w2,w0,w3,w1],[1,3,2,5,6,7,4,16,8,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0xaceeaceeaceeaceeaceeaceeaceeacee
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s5_B s2_B s2_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,9,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,4))) (RL (10,14))) (RN (RL (15,14)) (RL (6,14)))) (RN (RN (RL (2,0)) (RL (13,9))) (RN (RL (11,9)) (RL (1,9))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w2,w0,w3,w1],[1,3,2,5,7,8,6,4,9,10])]
noncomputable def s5_D4:=(BL s5_G4x0)
theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 5 (rfl)
def s6_T : Nat := 0xaefeaefeaefeaefeaefeaefeaefeaefe
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,8,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (2,0)) (RL (10,8)))) (RN (RN (RL (13,14)) (RL (9,8))) (RN (RL (9,12)) (RL (10,14))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w2,w0,w3,w1],[1,3,5,8,6,7,2,4])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 5 (rfl)
def s7_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,4,s7_C.map (mkCut true s7_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0:=[([w2,w0,w3],[1,2,4,3])]
noncomputable def s7_D2:=(BL s7_G2x0)
theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 63 (rfl)
def s8_T : Nat := 0xacfcacfcacfcacfcacfcacfcacfcacfc
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w2,w0,w3,w1],[1])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0x6ef2fefe6ef2fefe6ef2fefe6ef2fefe
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,2,18)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4]),(0xcccc0000cccc0000cccc0000cccc0000,4,[2,3,0]),(0x55555555555555555555555555555555,5,[1,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[2,0,1,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1,4]),(0xf000f000f000f000f000f000f000f,3,[0,1,4]),(0xf0f00000f0f00000f0f00000f0f0000,3,[3,0,1])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s9_B s3_B s3_L rfl,mkSlice (w:=8) s9_B s4_B s4_L rfl,mkSlice (w:=18) s9_B s1_B s1_L rfl,mkSlice (w:=0) s9_B s5_B s5_L rfl,mkSlice (w:=0) s9_B s6_B s6_L rfl,mkSlice (w:=0) s9_B s8_B s8_L rfl,mkSlice (w:=0) s9_B s7_B s7_L rfl,mkSlice (w:=16) s9_B s2_B s2_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,1,2),(0,4,3)]))) (RN (RL (0,[(3,0,3),(3,4,1)])) (RL (0,[(3,0,1),(3,4,3)])))) (RN (RN (RL (0,[(2,1,2),(3,0,2)])) (RL (0,[(1,0,2),(0,4,3)]))) (RL (0,[(3,2,3),(3,4,1)])))) (RN (RN (RN (RL (0,[(2,1,2),(2,4,0)])) (RL (0,[(0,1,3),(1,4,2)]))) (RL (0,[(2,0,2),(3,4,1)]))) (RN (RN (RL (1,[(2,1,2),(3,4,0)])) (RL (0,[(3,0,2),(3,4,3)]))) (RL (1,[(1,0,2),(0,2,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,1,2),(0,1,3)]))) (RL (0,[(3,2,3)]))) (RN (RN (RL (0,[(0,1,2),(1,4,0)])) (RL (0,[(2,0,2),(3,4,3)]))) (RL (0,[(0,2,3)])))) (RN (RN (RN (RL (2,[(0,0,2)])) (RL (0,[(3,2,3),(3,4,0)]))) (RL (0,[(2,1,2)]))) (RN (RN (RL (1,[(0,1,2)])) (RL (0,[(0,0,2),(3,4,3)]))) (RL (0,[(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(2,1,2),(3,4,3)]))) (RN (RL (1,[(0,0,2)])) (RL (0,[(3,0,1),(0,4,2),(2,3,5)])))) (RN (RN (RL (0,[(1,0,2),(0,1,2)])) (RL (1,[(2,0,1)]))) (RL (1,[(3,1,2)])))) (RN (RN (RN (RL (1,[(2,1,2),(1,4,0)])) (RL (0,[(0,2,3),(1,4,0)]))) (RL (0,[(3,0,1)]))) (RN (RN (RL (1,[(3,0,1)])) (RL (0,[(0,0,3),(1,4,2)]))) (RL (0,[(0,1,3),(2,4,0)]))))) (RN (RN (RN (RN (RL (2,[(2,0,2)])) (RL (0,[(0,0,1),(3,4,3)]))) (RL (1,[(0,0,1)]))) (RN (RN (RL (2,[(0,1,2)])) (RL (0,[(2,0,2),(3,0,3)]))) (RL (0,[(3,2,3),(2,4,0)])))) (RN (RN (RN (RL (1,[(0,2,3)])) (RL (1,[(0,2,3),(1,1,2)]))) (RL (0,[(3,0,2)]))) (RN (RN (RL (1,[(1,1,2)])) (RL (0,[(0,1,3),(3,0,3)]))) (RL (0,[(0,0,1),(1,4,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,1,2)]))) (RN (RL (0,[(2,1,2),(2,0,4)])) (RL (0,[(0,0,1)])))) (RN (RN (RL (0,[(1,0,2),(0,4,1)])) (RL (1,[(1,0,2),(0,4,3)]))) (RL (0,[(0,1,3),(1,4,2),(0,2,3)])))) (RN (RN (RN (RL (2,[(2,1,2)])) (RL (0,[(0,2,3),(0,1,3)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(0,1,2),(3,4,3)]))) (RL (2,[(2,1,2),(3,3,0)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,1,3),(1,4,0)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (1,[(2,1,2)])) (RL (0,[(2,0,2)]))) (RL (1,[(2,0,2),(3,4,1)])))) (RN (RN (RN (RL (0,[(2,1,2),(1,4,0)])) (RL (0,[(0,0,2)]))) (RL (0,[(0,2,3),(3,4,1)]))) (RN (RN (RL (0,[(1,0,2),(2,1,2)])) (RL (0,[(3,0,3)]))) (RL (0,[(0,0,1),(3,4,2)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,1,2),(3,4,3)]))) (RL (0,[(3,2,3),(1,4,0)]))) (RN (RN (RL (0,[(3,0,2),(3,4,1)])) (RL (1,[(3,0,1),(3,4,3)]))) (RL (1,[(2,0,1),(1,4,2)])))) (RN (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(0,2,3),(3,4,1),(1,0,5)]))) (RL (0,[(1,0,2)]))) (RN (RN (RL (1,[(3,0,2)])) (RL (0,[(0,0,3)]))) (RL (0,[(1,0,2),(0,0,3)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,0,2),(3,4,1)]))) (RL (0,[(3,2,3),(0,4,1)]))) (RN (RN (RL (0,[(3,0,1),(1,4,2)])) (RL (0,[(1,0,2),(3,0,3)]))) (RL (2,[(2,0,2),(3,3,1)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(0,0,3),(3,4,1)]))) (RL (0,[(3,0,3),(1,4,2)]))) (RN (RN (RL (1,[(3,0,1),(1,4,2)])) (RL (1,[(2,0,1),(3,4,3)]))) (RL (0,[(3,1,2)]))))))))
def s9_t : Tabs := (99,53,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RL (2,18)) (RL (22,28))) (RN (RL (29,28)) (RL (17,0)))) (RN (RN (RL (2,0)) (RL (1,8))) (RL (3,19)))) (RN (RN (RN (RL (23,19)) (RL (1,16))) (RN (RL (29,31)) (RL (20,16)))) (RN (RN (RL (27,31)) (RL (13,8))) (RL (12,0))))) (RN (RN (RN (RN (RL (30,28)) (RL (23,18))) (RN (RL (14,28)) (RL (26,28)))) (RN (RN (RL (12,28)) (RL (10,0))) (RL (20,18)))) (RN (RN (RN (RL (17,19)) (RL (30,18))) (RL (4,8))) (RN (RN (RL (27,19)) (RL (7,19))) (RL (5,0)))))) (RN (RN (RN (RN (RN (RL (15,31)) (RL (2,8))) (RN (RL (23,31)) (RL (1,19)))) (RN (RN (RL (26,18)) (RL (26,24))) (RL (25,31)))) (RN (RN (RN (RL (1,0)) (RL (9,0))) (RL (9,8))) (RN (RN (RL (22,18)) (RL (14,8))) (RL (25,28))))) (RN (RN (RN (RN (RL (30,31)) (RL (22,19))) (RN (RL (10,8)) (RL (5,19)))) (RN (RN (RL (4,0)) (RL (7,0))) (RL (3,0)))) (RN (RN (RN (RL (20,28)) (RL (21,19))) (RL (6,0))) (RN (RN (RL (12,8)) (RL (9,24))) (RL (17,18))))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w138,w21,w3,w1,w4],[11,1,5,16,7,4,3,9,55]),([w2,w77,w0,w27,w1],[6,2,7,5,17,10,27,3,12,14,8,13]),([w15,w0,w3,w97,w1],[4,6,7,5,16,1,3,2,19]),([w15,w0,w3,w22,w1],[4,6,7,5,16,1,3,2,19]),([w130,w15,w3,w1,w4],[7,2,3,1,4,6,12,16]),([w142,w21,w3,w1,w4],[11,1,5,7,3,13,9,56,58,59]),([w218,w47,w3,w1,w4],[5,8,1,11,3,6,9,12,34,13,54]),([w256,w0,w3,w22,w1],[6,4,7,5,16,11,3,2,15,8])]
noncomputable def s9_G4x1:=[([w82,w19,w0,w1,w4],[17,9,12,6,1,11,16,20,3,4]),([w217,w38,w3,w1,w4],[5,1,11,3,6,9,20,13,12,54]),([w15,w77,w0,w3,w1],[6,7,5,10,12,8,1,9,3,2,61]),([w19,w0,w71,w1,w4],[4,6,9,3,14,16,1,2]),([w15,w76,w0,w3,w4],[10,7,5,12,6,8,1,11,9])]
noncomputable def s9_G4x2:=[([w2,w30,w3,w54,w1],[6,4,3,9,7,2,14,16]),([w15,w44,w3,w1,w4],[4,6,7,5,16,1,3,2,19]),([w2,w149,w0,w1,w4],[5,6,7,17,10,12,24,8,1,2,57]),([w19,w0,w3,w97,w1],[4,6,9,3,1,2,14,16]),([w196,w2,w3,w1,w4],[7,27,4,10,1,2,3,13,15]),([w28,w106,w3,w1,w4],[12,2,1,17,6,9,4,16,7]),([w2,w274,w3,w22,w1],[6,4,5,16,3,9,1,11]),([w19,w0,w3,w22,w1],[4,6,9,3,1,2,14,16]),([w241,w0,w3,w22,w1],[6,4,9,3,5,16,1,11])]
noncomputable def s9_G4x3:=[([w2,w0,w3,w314,w1],[6,4,9,3,5,2,13,58,69]),([w140,w21,w3,w1,w4],[11,1,12,13,7,4,3,9,55]),([w2,w0,w3,w311,w1],[6,4,9,3,5,16,58,57]),([w244,w0,w3,w1,w4],[6,4,12,3,10,1,2,24,33,19,23]),([w15,w36,w0,w1,w4],[5,7,10,6,12,8,24,1,2,61])]
noncomputable def s9_G4x4:=[([w48,w0,w25,w1,w4],[9,8,1,2,3,13,20,6,10,54,55]),([w2,w0,w22,w25,w1],[9,4,2,14,8,3,1,17,18,16,55]),([w2,w0,w3,w308,w1],[9,4,14,8,3,16,7,5,6,18,54,69,58]),([w39,w0,w25,w1,w4],[9,1,2,3,13,20,58,10]),([w74,w15,w0,w1,w4],[12,13,14,10,6,8,1,19,3,2]),([w128,w2,w0,w118,w3],[6,4,5,7,3,15,1,9,39,56,103]),([w2,w152,w0,w118,w3],[6,4,18,5,12,8,7,39]),([w2,w285,w3,w22,w1],[9,4,14,2,8,3,1,6,5,18,16]),([w62,w15,w3,w1,w4],[7,2,3,1,4,6,24,8,10]),([w89,w0,w25,w1,w4],[9,3,1,11,13,16,8,58])]
noncomputable def s9_G4x5:=[([w243,w0,w25,w1,w4],[9,1,2,3,10,18,17,56,59]),([w91,w0,w8,w1,w4],[6,4,2,3,1,16,20,55]),([w2,w0,w25,w307,w1],[9,4,14,2,8,3,1,17,18,16,55]),([w62,w19,w3,w1,w4],[9,4,3,6,27,8,1,2,7,10]),([w2,w0,w286,w3,w1],[6,4,9,3,5,16,56,59])]
noncomputable def s9_D4:=(BN (BN (BN (BL s9_G4x0) (BL s9_G4x1)) (BN (BL s9_G4x2) (BL s9_G4x3))) (BN (BL s9_G4x4) (BL s9_G4x5)))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x2 : K true s9_T s9_t 3 s9_D3 s9_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x3 : K true s9_T s9_t 3 s9_D3 s9_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x4 : K true s9_T s9_t 3 s9_D3 s9_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x5 : K true s9_T s9_t 3 s9_D3 s9_G4x5 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LL s9_B s9_W s9_I3 s9_C4x1)) (LN (LL s9_B s9_W s9_I3 s9_C4x2) (LL s9_B s9_W s9_I3 s9_C4x3))) (LN (LL s9_B s9_W s9_I3 s9_C4x4) (LL s9_B s9_W s9_I3 s9_C4x5)))
noncomputable def s9_G5x0:=[([w55,w14,w0,w3,w1,w4],[10,1,7,2,18,3,60,14,17,19]),([w2,w0,w117,w8,w1,w4],[9,1,2,4,7,13,55,20,5,16,3,14]),([w35,w2,w37,w3,w1,w4],[1,2,6,4,7,3,9,20,5,13,32,27,69]),([w2,w114,w0,w3,w1],[55,2,17,11,5,9,7,15,8,12,6,63,112]),([w7,w2,w114,w0,w3,w1],[2,14,1,7,5,6,137,9,28,11,12,55,63]),([w43,w2,w0,w8,w1,w4],[2,9,15,1,7,5,10,26,14,13,3,54,59]),([w90,w0,w3,w8,w1,w4],[4,2,7,1,8,10,3,6,55,19,14,56]),([w6,w15,w17,w3,w1,w4],[2,1,4,6,7,12,64,9,5,3,26,10]),([w6,w2,w0,w3,w97,w1],[6,2,4,3,12,55,120,5,19,69,0])]
noncomputable def s9_G5x1:=[([w2,w0,w293,w3,w1,w4],[20,4,14,7,16,8,1,18,11,6,5,2,54]),([w2,w36,w0,w8,w1,w4],[9,1,2,8,7,10,5,17,55,12,54]),([w2,w0,w41,w8,w1,w4],[9,1,2,5,3,4,16,55,13,7]),([w2,w0,w3,w8,w328,w4],[9,1,2,3,8,4,5,55,7,14,13,57]),([w48,w0,w3,w8,w1,w4],[9,4,1,2,3,8,5,22,7,59,14,13,58])]
noncomputable def s9_G5x2:=[([w9,w0,w51,w3,w1,w4],[1,5,8,12,2,9,6,7,4,34,11,13,63,55,54]),([w47,w21,w3,w1,w4],[63,12,13,11,1,8,7,4,3,15,9,55,0]),([w47,w2,w21,w3,w1,w4],[5,11,8,12,15,2,7,9,1,6,54]),([w2,w44,w21,w3,w1,w4],[14,8,1,18,11,16,4,7,6,5,2,9,54]),([w6,w2,w0,w27,w1,w4],[6,10,2,12,4,14,8,1,3,35,7,56,19,16]),([w2,w0,w79,w1,w4],[55,4,2,3,6,5,11,15,8,12,9,7,85]),([w7,w0,w51,w3,w1,w4],[2,6,5,15,1,7,4,8,12,9,55,11,54]),([w7,w47,w2,w3,w1,w4],[2,7,1,5,3,6,17,13,63,55,12,11,56]),([w7,w2,w0,w79,w1,w4],[14,2,1,7,6,85,4,9,28,5,12,11,55]),([w131,w2,w0,w3,w1,w4],[2,5,1,7,20,14,6,17,13,4,9,12,59,57]),([w7,w2,w44,w3,w1,w4],[7,14,1,2,16,6,20,17,4,55,11,56,54]),([w138,w2,w0,w3,w1,w4],[11,6,1,5,16,3,17,58,57,54,0]),([w2,w0,w3,w8,w70,w4],[9,1,2,3,8,10,4,55,7,14]),([w2,w0,w165,w8,w1,w4],[9,1,2,5,3,4,16,55,13,7]),([w2,w0,w3,w321,w1,w4],[9,1,2,3,4,5,55,13,7,14,57]),([w2,w276,w0,w3,w1,w4],[4,6,5,11,1,12,20,13,58,57]),([w180,w2,w0,w3,w1,w4],[5,16,2,6,1,4,3,58,57,20,54]),([w132,w2,w0,w3,w1,w4],[6,2,5,1,21,13,20,17,58,57,4]),([w94,w0,w3,w1,w4],[55,4,2,3,6,5,11,15,8,12,9,7,64]),([w2,w94,w0,w3,w1,w4],[9,5,15,1,8,2,7,14,3,58]),([w141,w2,w0,w3,w1,w4],[5,1,6,2,9,3,14,17,13,54,58,7,32]),([w2,w0,w163,w3,w1,w4],[20,14,7,8,1,15,2,12,5,11,6])]
noncomputable def s9_G5x3:=[([w89,w0,w21,w3,w1,w4],[1,11,7,22,5,10,12,16,8,9,21,13,56,64,58,0]),([w188,w2,w0,w3,w1,w4],[2,3,1,7,4,14,10,64,6,5,15,19,23,56,58]),([w28,w89,w0,w3,w1,w4],[1,11,5,9,3,22,13,17,7,37,16,8,58,0]),([w125,w2,w0,w3,w1,w4],[14,2,1,7,13,3,6,4,64,9,19,58]),([w178,w2,w0,w3,w1,w4],[6,5,2,1,4,13,3,55,64,19]),([w142,w2,w0,w3,w1,w4],[6,11,1,5,3,17,13,58,64,59,54,0]),([w15,w11,w0,w3,w1,w4],[4,6,10,1,2,18,7,3,5,40,12,8,11]),([w2,w0,w295,w3,w1,w4],[9,1,2,5,7,12,4,20,13,58,57]),([w15,w0,w3,w78,w1,w4],[4,6,7,5,16,1,3,2,19,8]),([w2,w155,w0,w3,w1,w4],[6,4,1,5,2,9,12,20,13,7,11,54,58]),([w63,w0,w3,w1,w4],[3,12,13,8,6,11,1,7,10,56,129]),([w2,w63,w0,w3,w1,w4],[3,14,10,1,7,11,13,15,2,6,56,59,58]),([w57,w63,w0,w3,w1,w4],[12,8,5,10,2,1,4,6,7,19,3,54]),([w57,w86,w0,w3,w1,w4],[12,8,2,1,10,5,4,3,9,19,59,64,58]),([w63,w0,w18,w3,w1,w4],[4,6,7,1,3,2,19,13,8,23,10,5]),([w86,w0,w18,w3,w1,w4],[4,6,9,3,1,2,16,8,23,10,5])]
noncomputable def s9_G5x4:=[([w144,w2,w0,w3,w1,w4],[9,1,2,6,5,3,14,17,13,58,54,7,32]),([w108,w0,w21,w3,w1,w4],[5,16,1,11,7,22,4,18,21,58,54,0]),([w39,w0,w21,w3,w1,w4],[1,5,11,4,7,21,22,13,58,10,2,9,12]),([w28,w48,w0,w3,w1,w4],[5,1,8,9,4,22,2,3,6,7,48,20,10,13,55,54,0]),([w2,w269,w0,w3,w1,w4],[9,5,1,2,7,12,17,20,13,58,57]),([w128,w2,w0,w3,w22,w1],[6,5,8,4,16,7,11,9,3,50,55,132,56,0]),([w133,w2,w0,w3,w1,w4],[2,6,7,1,20,5,8,14,10,17,12,54,56]),([w2,w0,w3,w329,w1,w4],[9,1,2,3,4,5,55,13,7,14,57]),([w176,w2,w0,w3,w70,w4],[9,5,1,7,2,14,3,25,13,58,15,4]),([w6,w2,w0,w3,w22,w1],[6,2,4,3,12,55,16,5,68,19,56,0]),([w2,w17,w0,w3,w80,w4],[1,13,12,2,9,7,15,10,3,58])]
noncomputable def s9_G5x5:=[([w55,w2,w0,w8,w1,w4],[5,3,2,1,10,7,15,12,54,13,31,19,56]),([w16,w47,w21,w3,w1,w4],[5,16,1,11,3,15,58,8,9,21,56,54]),([w55,w12,w2,w0,w1,w4],[2,7,3,10,1,5,12,15,14,13,4,23,19,54,56]),([w48,w0,w21,w3,w1,w4],[4,8,1,5,12,15,11,32,7,6,2,9,58]),([w28,w39,w0,w3,w1,w4],[5,1,22,9,2,20,13,3,58,7,37,10,0]),([w194,w2,w0,w3,w1,w4],[1,9,4,8,22,5,3,2,56,18,29,58,57,0]),([w2,w0,w302,w3,w1,w4],[9,1,2,5,7,12,4,20,13,58,57])]
noncomputable def s9_G5x6:=[([w35,w15,w0,w3,w1,w4],[8,2,10,1,6,4,7,3,32,35,19,69]),([w38,w15,w0,w3,w1,w4],[12,8,5,10,11,1,7,60,59]),([w12,w2,w0,w3,w54,w1],[3,11,8,15,2,21,5,4,61,14,31,55]),([w58,w15,w0,w3,w1,w4],[10,1,11,8,12,60,3,6,64,0]),([w74,w2,w0,w3,w1,w4],[2,6,21,1,14,15,3,8,36,55,19,56,54,57]),([w83,w2,w0,w3,w1,w4],[1,9,4,11,14,8,7,55,2,24,34,54,59,57]),([w81,w19,w0,w3,w1,w4],[1,4,6,9,3,2,14,16,20,10,64,66,0])]
noncomputable def s9_G5x7:=[([w16,w0,w3,w25,w1,w4],[9,3,1,11,4,15,18,30,54,59,78,0]),([w6,w61,w15,w3,w1,w4],[2,10,17,6,1,18,3,9,5,12,16,33,19,0]),([w12,w220,w0,w3,w1,w4],[9,3,10,1,11,8,54]),([w58,w2,w0,w27,w1,w4],[1,10,6,7,5,17,14,27,11,4,3,8,13,12,85,0]),([w2,w11,w0,w27,w1,w4],[6,4,18,1,7,2,8,16,3,5,11,55,56]),([w35,w2,w0,w27,w1,w4],[10,2,6,4,8,5,1,12,35,27,7,19,13,69]),([w2,w0,w3,w22,w8,w1],[9,2,8,1,3,4,5,55,7,14,110])]
noncomputable def s9_G5x8:=[([w6,w2,w37,w3,w1,w4],[6,1,2,3,4,9,12,20,16,55,32,5]),([w12,w38,w21,w3,w1,w4],[10,1,11,8,3,5,59,12,9,26,56,54]),([w12,w15,w0,w3,w1,w4],[7,10,1,11,3,8,12,5,31,56,54]),([w2,w37,w3,w169,w1,w4],[10,1,2,4,7,27,13,15,9,42,6,12,56,0]),([w210,w2,w0,w3,w22,w1],[9,14,8,3,16,18,6,2,4,5,7,49,15,54]),([w2,w152,w0,w3,w22,w1],[6,4,5,16,18,8,11,7,19,9,56,0])]
noncomputable def s9_G5x9:=[([w12,w2,w0,w27,w1,w4],[7,8,1,3,15,11,5,2,4,12,47,54]),([w6,w19,w11,w3,w1,w4],[1,2,18,4,3,12,7,27,9,34,55,24,33,16,54]),([w19,w17,w0,w3,w1,w4],[4,6,14,1,2,16,9,3,10,34,8,11,0]),([w24,w19,w0,w3,w1,w4],[22,9,1,4,3,2,20,8,16,10,14,29,58,66,0]),([w19,w0,w18,w3,w1,w4],[4,6,9,3,1,2,16,8,23,10,14]),([w6,w130,w2,w3,w1,w4],[6,2,1,17,3,20,12,16,55,56,0]),([w2,w0,w3,w22,w318,w1],[9,14,8,7,16,4,2,18,5,37,6,15,54,58,68])]
noncomputable def s9_G5x10:=[([w2,w11,w0,w69,w1,w4],[4,6,1,2,9,12,5,13,20,16,3,14,27,52]),([w6,w2,w0,w122,w1,w4],[2,6,12,1,4,13,3,55,19,23,54,59]),([w81,w15,w0,w3,w1,w4],[1,4,6,7,5,16,3,2,13,10,19,78,60,0])]
noncomputable def s9_G5x11:=[([w9,w15,w0,w3,w1,w4],[12,10,5,1,8,2,6,15,3,4,7,19,56]),([w2,w37,w21,w3,w1,w4],[12,13,10,1,2,15,4,9,7,6,3,20,11,54]),([w38,w21,w3,w1,w4],[60,12,8,10,11,1,7,4,3,13,9,55,0]),([w7,w38,w2,w3,w1,w4],[7,2,1,10,5,8,6,3,12,60,11,17,59]),([w7,w15,w0,w3,w1,w4],[6,5,8,2,10,1,7,12,11,54,3,35,0]),([w35,w2,w36,w0,w1,w4],[10,2,1,8,6,7,17,24,9,5,12,0]),([w15,w0,w3,w8,w1,w4],[4,11,1,7,10,8,3,59,32,12,60]),([w35,w19,w0,w3,w1,w4],[8,2,1,10,6,4,3,9,14,12,24,19,0]),([w2,w0,w18,w71,w4],[55,4,2,6,11,9,7,13,5,8,14,16,57,103]),([w2,w44,w0,w18,w3,w4],[6,4,11,1,18,8,5,12,16,58])]
noncomputable def s9_G5x12:=[([w2,w0,w3,w166,w1,w4],[6,4,9,3,5,1,2,13,57,58,54]),([w2,w0,w3,w306,w1,w4],[9,4,14,10,1,2,3,17,5,54,15,23,59,58]),([w2,w0,w27,w8,w1,w4],[3,5,10,1,15,2,7,14,4,6,27,19,47,54]),([w2,w95,w0,w1,w4],[61,6,9,5,8,15,12,1,7,2,17,20,11,111,58]),([w7,w2,w95,w0,w1,w4],[14,10,2,1,8,5,7,6,9,28,17,12,11,111]),([w2,w0,w3,w119,w1,w4],[6,4,7,5,1,3,10,14,2,25,19,23,58,57]),([w177,w2,w0,w3,w1,w4],[6,2,1,4,3,12,13,55,57,5,19,60]),([w140,w2,w0,w3,w1,w4],[6,11,1,13,12,3,17,55,57,54,60,0]),([w106,w2,w0,w3,w1,w4],[6,2,12,1,21,17,55,4,11,23,57,54,59,56,0]),([w6,w15,w11,w3,w1,w4],[10,2,1,8,6,3,60,9,18,56]),([w255,w15,w0,w3,w1,w4],[7,5,1,11,21,13,6,2,10,9,12,41,8,57]),([w6,w242,w0,w3,w1,w4],[6,10,2,8,1,4,3,55,5,19,60,54])]
noncomputable def s9_G5x13:=[([w2,w153,w0,w8,w1,w4],[9,1,2,4,7,5,55,13,20,16,3,14]),([w20,w15,w0,w3,w1,w4],[7,5,1,11,21,13,6,2,4,15,12,57,54]),([w179,w2,w0,w3,w1,w4],[2,6,1,4,3,20,12,16,55,57,5,54]),([w2,w0,w3,w168,w1,w4],[9,1,2,5,3,4,14,13,55,7,57]),([w6,w94,w0,w3,w1,w4],[6,15,2,8,1,4,3,55,5,19,60,54]),([w6,w2,w44,w3,w1,w4],[6,1,3,2,4,20,12,16,59,5,19,58,0]),([w6,w2,w0,w71,w1,w4],[6,2,1,4,13,3,55,23,19,56,59,0])]
noncomputable def s9_G5x14:=[([w135,w0,w3,w8,w1,w4],[9,3,1,11,8,10,4,54]),([w2,w277,w0,w3,w1,w4],[9,4,1,2,5,16,7,55,20,57]),([w6,w107,w2,w0,w1,w4],[2,6,15,12,1,26,13,3,5,4,23,10,55,19,54,56]),([w211,w15,w0,w3,w1,w4],[7,5,16,1,11,3,8,10,38,57,58]),([w2,w0,w3,w319,w1,w4],[9,1,2,5,3,4,14,13,55,7,57]),([w6,w82,w2,w0,w1,w4],[6,2,8,12,1,4,11,13,55,5,17,33,59,56,0]),([w2,w76,w0,w3,w4],[17,15,9,5,1,6,11,8,12,7,2,20,58,109,59,152]),([w7,w2,w76,w0,w3,w4],[8,14,2,1,13,7,17,9,6,28,12,11,109,58,57,56]),([w16,w15,w0,w3,w1,w4],[7,5,16,1,11,3,58,57,10])]
noncomputable def s9_G5x15:=[([w19,w11,w0,w3,w1,w4],[4,6,10,1,2,18,9,3,14,27,12,20,11]),([w2,w0,w3,w70,w168,w4],[9,1,2,5,3,14,4,13,7,55,54]),([w2,w260,w0,w3,w1,w4],[9,5,1,2,7,17,55,20,13,26,57,54]),([w91,w2,w0,w3,w1,w4],[2,6,21,1,12,15,20,16,10,54,57,55,0]),([w24,w15,w0,w3,w1,w4],[22,7,1,4,3,2,8,13,10,5,19,29,60,58,0]),([w2,w0,w18,w3,w22],[61,4,2,3,6,11,18,5,12,9,7,8,16,68]),([w2,w0,w118,w3,w22],[6,4,9,3,5,12,1,18,8,7,15,61,39,68,0])]
noncomputable def s9_G5x16:=[([w6,w2,w0,w69,w1,w4],[2,6,12,10,1,4,5,3,9,13,24,33,19,23,54]),([w2,w0,w3,w167,w1],[55,4,2,3,6,5,11,15,8,12,9,7,108]),([w6,w19,w17,w3,w1,w4],[1,2,4,12,9,3,78,55,7,14,26,10]),([w110,w2,w0,w3,w22,w1],[9,5,16,2,18,7,8,54,58]),([w9,w0,w49,w3,w1,w4],[1,5,2,9,12,6,4,20,17,13,7,11,60,55]),([w7,w0,w49,w3,w1,w4],[6,2,5,10,1,8,7,4,12,9,11,17,59,54]),([w7,w2,w37,w3,w1,w4],[7,5,1,2,15,10,12,9,4,54,27,13]),([w20,w2,w0,w3,w54,w1],[9,21,5,2,13,6,10,55,4,15,14,41,54]),([w2,w147,w0,w3,w1,w4],[6,21,13,12,15,2,11,3,10,1,57,55,60])]
noncomputable def s9_G5x17:=[([w9,w2,w0,w3,w22,w1],[5,16,2,18,8,1,9,4,7,32,6,3]),([w2,w0,w21,w3,w22,w1],[14,2,8,18,11,16,4,32,7,6,5,9,1]),([w28,w2,w0,w3,w22,w1],[5,2,8,16,18,1,9,6,7,4,28,3,55,68,0]),([w7,w2,w0,w3,w22,w1],[14,2,18,1,16,8,5,7,4,9,6,28,11,55,68]),([w6,w2,w30,w3,w1,w4],[10,2,6,3,1,8,4,7,14,59,19,54]),([w15,w17,w0,w3,w1,w4],[4,6,5,1,2,13,7,3,10,12,33,8,11]),([w19,w0,w3,w78,w1,w4],[4,6,9,3,14,16,1,2,8])]
noncomputable def s9_G5x18:=[([w38,w2,w21,w3,w1,w4],[10,11,12,5,2,8,7,15,9,1,6,54]),([w2,w77,w0,w3,w1],[55,2,17,20,7,5,11,12,15,8,6,60,61]),([w7,w2,w77,w0,w3,w1],[2,5,10,1,8,12,6,7,9,28,17,11,60,59,0]),([w2,w0,w18,w3,w54,w1],[6,4,3,9,2,5,61,13,8,23,58]),([w15,w0,w18,w3,w1,w4],[4,6,7,1,3,2,19,13,8,23,10,5]),([w2,w44,w0,w3,w22,w1],[6,4,5,16,11,1,18,8,58])]
noncomputable def s9_G5x19:=[([w2,w0,w3,w8,w167,w1],[9,2,1,3,8,4,5,55,7,14,13,135]),([w2,w0,w297,w3,w1,w4],[9,1,2,5,16,7,4,20,55,57]),([w12,w0,w3,w25,w1,w4],[9,3,10,1,11,8,54]),([w6,w2,w36,w0,w1,w4],[6,10,2,8,1,21,24,17,14,5,59,0]),([w2,w0,w3,w8,w330,w1],[9,2,10,1,3,15,4,5,7,30,6,14,13]),([w35,w104,w2,w3,w1,w4],[1,10,2,7,3,15,24,13,14,19,60,0]),([w16,w2,w0,w3,w54,w1],[9,5,16,11,3,2,21,15,4,10,6,38,58]),([w60,w15,w0,w3,w1,w4],[10,1,6,4,12,3,15,25,2,7,5,24,33,19,23,0]),([w19,w15,w0,w3,w1,w4],[3,12,10,1,11,21,8,18,2,60,14,24,54])]
noncomputable def s9_G5x20:=[([w6,w85,w2,w0,w1,w4],[2,6,10,3,1,12,5,26,17,14,13,23,33,19,54,59,56]),([w2,w0,w3,w8,w54,w1],[9,2,10,1,3,15,4,5,17,36,14,13,61]),([w129,w2,w0,w3,w1,w4],[1,9,4,11,5,13,7,55,20,2,46,57]),([w24,w2,w0,w3,w54,w1],[6,9,2,4,3,22,20,5,8,13,29,68,56,58,61]),([w6,w61,w19,w3,w1,w4],[1,2,10,18,3,17,12,20,7,14,16,33,19,55]),([w2,w0,w3,w97,w1],[55,4,2,3,6,5,11,16,18,9,7,8,93]),([w2,w0,w159,w3,w22,w1],[6,4,5,11,18,12,8,56,29,58]),([w2,w48,w0,w3,w22,w1],[9,5,1,2,18,7,8,14,3,29,58])]
noncomputable def s9_G5x21:=[([w16,w0,w25,w1,w4],[63,16,9,3,1,11,17,15,18,58,54,0]),([w24,w2,w0,w25,w1,w4],[4,9,1,14,20,2,8,3,57,10,17,18,54,56,59,0]),([w186,w2,w0,w25,w1,w4],[4,9,1,2,3,20,14,8,10,17,18,29,54,56,57,55,0]),([w6,w45,w15,w3,w1,w4],[10,2,8,1,17,6,9,5,12,3,19,0]),([w6,w2,w37,w8,w1,w4],[9,13,10,1,2,15,3,4,6,59,56])]
noncomputable def s9_G5x22:=[([w2,w0,w305,w25,w1,w4],[9,4,1,2,3,14,10,17,15,8,23,54,55,57,0]),([w83,w2,w11,w0,w1,w4],[4,1,18,9,7,2,16,59,24,20,55,54,56]),([w2,w0,w18,w25,w1,w4],[9,4,1,2,3,14,10,17,15,13,8,54,59,57,0]),([w83,w2,w0,w8,w1,w4],[1,9,10,7,15,11,4,5,59,2,20]),([w6,w74,w2,w0,w1,w4],[6,10,2,1,26,8,12,3,14,16,15,19,59,56,0]),([w2,w0,w18,w3,w325,w1],[6,4,3,9,2,5,61,13,18,23,58]),([w6,w12,w15,w0,w1,w4],[2,10,8,11,3,26,1,7,54,56,0]),([w195,w2,w0,w3,w22,w1],[6,53,8,17,16,18,9,1,7,5,11,4,50,56])]
noncomputable def s9_G5x23:=[([w14,w2,w0,w3,w54,w1],[21,9,2,18,10,6,14,55,4,5,36,54]),([w10,w2,w0,w3,w54,w1],[9,25,10,2,15,3,4,14,5,17,31,23,61,56,54,0]),([w12,w74,w2,w0,w1,w4],[3,8,11,2,26,15,5,36,13,54,56,55]),([w2,w37,w3,w26,w1,w4],[6,4,1,2,5,3,9,42,13,7,55,12]),([w55,w20,w0,w3,w1,w4],[1,7,2,3,4,6,12,16,64,5,17,45,15,19]),([w10,w2,w0,w3,w22,w1],[9,25,2,7,4,3,14,55,16,5,68,54]),([w52,w0,w3,w8,w1,w4],[9,3,1,11,8,10,54]),([w6,w12,w0,w8,w1,w4],[2,8,10,1,3,11,6,36,59,5,44,54,56]),([w239,w2,w0,w3,w22,w1],[9,5,16,18,7,8,1,4,2,37,6,11]),([w181,w2,w0,w3,w22,w1],[9,5,8,16,7,18,1,6,2,4,49,11,55,110,0]),([w2,w0,w3,w22,w327,w1],[6,4,5,16,7,1,3,19,9,11,56,55,68])]
noncomputable def s9_G5x24:=[([w55,w16,w0,w3,w1,w4],[1,11,7,3,4,6,12,16,22,5,10,57]),([w12,w2,w0,w288,w3,w1],[3,11,8,15,61,6,4,14,5,31,60,55]),([w6,w62,w2,w3,w1,w4],[6,10,2,1,17,8,3,56,55,0]),([w107,w0,w21,w3,w1,w4],[10,1,11,8,7,4,13,26,45,59,54,64,0]),([w43,w0,w21,w3,w1,w4],[1,10,11,4,16,7,21,22,18,17,5,2,9,30,58]),([w2,w0,w3,w22,w26,w1],[6,4,8,3,5,55,56,19,13,12,39,68,93]),([w14,w15,w0,w3,w1,w4],[7,10,1,21,2,18,6,5,14,12,8,19,56,54,61]),([w6,w2,w11,w8,w1,w4],[1,2,18,9,7,4,3,55,34,24,16,54,59]),([w6,w15,w0,w8,w1,w4],[12,2,8,10,1,3,4,11,60,7,54,59]),([w10,w15,w0,w3,w1,w4],[3,10,1,7,11,4,15,25,12,6,5,23,55])]
noncomputable def s9_G5x25:=[([w6,w12,w19,w0,w1,w4],[8,2,10,11,3,26,1,18,14,5,9,56]),([w2,w0,w3,w312,w1,w4],[6,4,3,1,8,5,10,2,55,19,13,57,69,0]),([w2,w254,w0,w3,w1,w4],[6,5,15,12,11,1,3,60,10,55,13,57]),([w2,w278,w0,w3,w1,w4],[9,4,1,2,5,7,12,55,20,13,57]),([w2,w0,w3,w315,w1,w4],[6,4,3,2,20,5,55,13,12,57,69,0]),([w2,w44,w3,w26,w1,w4],[6,4,1,8,5,3,51,2,20,55,19,12,42]),([w12,w0,w25,w1,w4],[60,8,10,1,11,9,3,17,13,54,55,0])]
noncomputable def s9_G5x26:=[([w2,w0,w68,w18,w3,w1],[6,4,9,3,2,10,5,59,13,8,23,58]),([w43,w2,w0,w26,w1,w4],[2,6,15,5,21,16,3,55,4,12,13,30,10,19,61]),([w246,w2,w0,w3,w1,w4],[5,11,6,1,21,15,3,55,12,14,22,2,13,57,54]),([w6,w19,w0,w8,w1,w4],[8,2,1,10,3,12,4,5,9,14,17,6,18,24,19,54]),([w212,w2,w0,w3,w1,w4],[5,2,6,21,1,13,3,22,55,57,14,19,56]),([w2,w0,w41,w26,w1,w4],[6,4,1,5,3,16,2,55,13,19,101])]
noncomputable def s9_G5x27:=[([w197,w2,w0,w3,w1,w4],[14,1,9,4,11,10,16,7,55,2,43,54]),([w10,w48,w0,w3,w1,w4],[9,15,1,8,7,2,4,3,55,5,48,22]),([w6,w45,w19,w3,w1,w4],[1,10,2,8,17,3,55,7,14,12,19,0]),([w183,w2,w0,w3,w1,w4],[1,9,4,8,7,14,25,3,2,55,5,10,54]),([w6,w61,w2,w8,w1,w4],[1,2,9,13,3,17,16,55,20,33,19]),([w10,w90,w0,w3,w1,w4],[15,2,7,3,8,1,4,6,5,19,66,54])]
noncomputable def s9_G5x28:=[([w55,w15,w0,w3,w1,w4],[3,8,2,7,10,1,11,5,12,31,54,56]),([w6,w16,w0,w8,w1,w4],[2,16,4,5,3,1,55,13,11,10,24,54,0]),([w2,w30,w3,w26,w1,w4],[6,4,1,8,3,14,10,2,7,9,19,12,59,107,0]),([w10,w2,w0,w3,w70,w4],[9,15,1,8,7,2,25,3,55,5,4]),([w10,w82,w2,w0,w1,w4],[9,1,17,12,7,13,2,14,55,20,5,25,23,59]),([w6,w104,w2,w8,w1,w4],[10,1,2,9,13,3,15,7,4,17,12,33,19,44]),([w2,w0,w157,w3,w1,w4],[9,4,1,2,14,8,7,13,55,12,34,54])]
noncomputable def s9_G5x29:=[([w55,w12,w0,w3,w1,w4],[10,1,11,8,7,3,5,66]),([w16,w2,w0,w291,w3,w1],[9,11,5,16,3,6,15,4,58,10,38,63]),([w28,w43,w0,w3,w1,w4],[1,10,16,4,22,9,2,3,18,7,30,37,5,78,58,0]),([w52,w0,w3,w1,w4],[55,11,3,9,8,1,10,6,35,31,56,54,61]),([w6,w2,w17,w8,w1,w4],[9,13,1,2,4,16,55,3,46,10]),([w62,w2,w3,w1,w4],[55,17,2,6,10,1,18,7,9,26,27,56]),([w6,w19,w0,w25,w1,w4],[8,2,1,10,3,17,60,9,14,18,12,24,19]),([w6,w20,w0,w8,w1,w4],[2,1,3,13,6,55,16,4,17,22,15,24,19,54]),([w24,w2,w0,w68,w3,w1],[22,9,2,4,3,8,20,5,6,13,10,29,56,58,59,0]),([w10,w2,w0,w71,w1,w4],[9,1,14,7,2,13,4,3,55,25,23,59]),([w187,w2,w0,w3,w1,w4],[9,1,4,3,2,7,14,55,25,16,5,54])]
noncomputable def s9_D5:=(BN (BN (BN (BN (BN (BN (BL s9_G5x0) (BL s9_G5x1)) (BN (BL s9_G5x2) (BL s9_G5x3))) (BN (BL s9_G5x4) (BL s9_G5x5))) (BN (BN (BL s9_G5x6) (BL s9_G5x7)) (BN (BL s9_G5x8) (BL s9_G5x9)))) (BN (BN (BN (BN (BL s9_G5x10) (BL s9_G5x11)) (BN (BL s9_G5x12) (BL s9_G5x13))) (BN (BL s9_G5x14) (BL s9_G5x15))) (BN (BN (BL s9_G5x16) (BN (BL s9_G5x17) (BL s9_G5x18))) (BN (BL s9_G5x19) (BL s9_G5x20))))) (BN (BN (BN (BL s9_G5x21) (BL s9_G5x22)) (BN (BL s9_G5x23) (BL s9_G5x24))) (BN (BN (BL s9_G5x25) (BL s9_G5x26)) (BN (BN (BL s9_G5x27) (BL s9_G5x28)) (BL s9_G5x29)))))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x2 : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x3 : K true s9_T s9_t 4 s9_D4 s9_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x4 : K true s9_T s9_t 4 s9_D4 s9_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x5 : K true s9_T s9_t 4 s9_D4 s9_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x6 : K true s9_T s9_t 4 s9_D4 s9_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x7 : K true s9_T s9_t 4 s9_D4 s9_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x8 : K true s9_T s9_t 4 s9_D4 s9_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x9 : K true s9_T s9_t 4 s9_D4 s9_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x10 : K true s9_T s9_t 4 s9_D4 s9_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x11 : K true s9_T s9_t 4 s9_D4 s9_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x12 : K true s9_T s9_t 4 s9_D4 s9_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x13 : K true s9_T s9_t 4 s9_D4 s9_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x14 : K true s9_T s9_t 4 s9_D4 s9_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x15 : K true s9_T s9_t 4 s9_D4 s9_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x16 : K true s9_T s9_t 4 s9_D4 s9_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x17 : K true s9_T s9_t 4 s9_D4 s9_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x18 : K true s9_T s9_t 4 s9_D4 s9_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x19 : K true s9_T s9_t 4 s9_D4 s9_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x20 : K true s9_T s9_t 4 s9_D4 s9_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x21 : K true s9_T s9_t 4 s9_D4 s9_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x22 : K true s9_T s9_t 4 s9_D4 s9_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x23 : K true s9_T s9_t 4 s9_D4 s9_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x24 : K true s9_T s9_t 4 s9_D4 s9_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x25 : K true s9_T s9_t 4 s9_D4 s9_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x26 : K true s9_T s9_t 4 s9_D4 s9_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x27 : K true s9_T s9_t 4 s9_D4 s9_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x28 : K true s9_T s9_t 4 s9_D4 s9_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x29 : K true s9_T s9_t 4 s9_D4 s9_G5x29 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LL s9_B s9_W s9_I4 s9_C5x1)) (LN (LL s9_B s9_W s9_I4 s9_C5x2) (LL s9_B s9_W s9_I4 s9_C5x3))) (LN (LL s9_B s9_W s9_I4 s9_C5x4) (LL s9_B s9_W s9_I4 s9_C5x5))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x6) (LL s9_B s9_W s9_I4 s9_C5x7)) (LN (LL s9_B s9_W s9_I4 s9_C5x8) (LL s9_B s9_W s9_I4 s9_C5x9)))) (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x10) (LL s9_B s9_W s9_I4 s9_C5x11)) (LN (LL s9_B s9_W s9_I4 s9_C5x12) (LL s9_B s9_W s9_I4 s9_C5x13))) (LN (LL s9_B s9_W s9_I4 s9_C5x14) (LL s9_B s9_W s9_I4 s9_C5x15))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x16) (LN (LL s9_B s9_W s9_I4 s9_C5x17) (LL s9_B s9_W s9_I4 s9_C5x18))) (LN (LL s9_B s9_W s9_I4 s9_C5x19) (LL s9_B s9_W s9_I4 s9_C5x20))))) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x21) (LL s9_B s9_W s9_I4 s9_C5x22)) (LN (LL s9_B s9_W s9_I4 s9_C5x23) (LL s9_B s9_W s9_I4 s9_C5x24))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x25) (LL s9_B s9_W s9_I4 s9_C5x26)) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x27) (LL s9_B s9_W s9_I4 s9_C5x28)) (LL s9_B s9_W s9_I4 s9_C5x29)))))
noncomputable def s9_G6x0:=[([w20,w0,w21,w3,w1,w4],[76,12,2,13,21,7,11,8,1,4,10,54,17,15,55,63,57,0]),([w61,w2,w0,w3,w8,w1,w4],[11,1,17,5,9,10,4,55,7,3,8,2,43,14,13,57,0]),([w6,w2,w11,w0,w3,w1,w4],[6,10,2,1,4,8,18,11,56,0]),([w2,w0,w300,w3,w1,w4],[55,56,12,2,13,4,6,9,7,91,1]),([w16,w0,w3,w8,w1,w4],[55,3,11,9,4,1,5,65,6,141,17,30,54,63,0]),([w24,w2,w0,w3,w8,w1,w4],[20,1,7,2,4,8,5,55,65,3,14,54,59,71,0]),([w16,w2,w0,w292,w3,w1,w4],[16,11,5,3,6,15,1,55,63,4,10,38,12,86,57,0]),([w6,w2,w11,w3,w1,w4],[55,2,4,10,20,7,18,1,56,6,12,21,3,61,0]),([w6,w15,w0,w3,w1,w4],[8,2,10,6,1,3,12,11,60,21,64,67,7,24,87,56,0]),([w6,w2,w0,w3,w78,w1,w4],[6,2,1,4,3,12,10,55,75,5,19,8,0]),([w24,w2,w48,w0,w3,w1,w4],[20,1,2,7,5,8,14,3,22,58,13,15,29,54,89,57,0]),([w24,w2,w0,w159,w3,w1,w4],[22,1,11,4,8,5,12,6,20,58,13,10,29,82,56,0])]
noncomputable def s9_G6x1:=[([w9,w2,w17,w0,w3,w1,w4],[5,1,2,6,12,8,13,9,56,54,7,17,3,11,57,58,0]),([w72,w2,w0,w3,w1,w4],[55,17,2,5,11,9,7,15,8,12,112,4,3,10,63,91,86,0]),([w72,w7,w2,w0,w3,w1,w4],[5,1,2,7,14,80,6,10,9,28,12,11,56,63,58,0]),([w7,w2,w17,w0,w3,w1,w4],[14,2,1,13,6,7,8,56,58,57,9,17,21,12,11,54,0]),([w104,w2,w0,w3,w8,w1,w4],[10,1,11,8,17,5,4,9,7,30,15,2,14,60,54,72,71,0]),([w47,w2,w0,w3,w1,w4],[6,12,8,11,5,15,1,3,17,92,86,55,63,2,0]),([w81,w2,w0,w3,w1,w4],[55,4,2,3,6,5,11,16,18,93,7,8,20,13,10,54,82,0]),([w2,w0,w51,w3,w1,w4],[9,21,14,8,1,2,15,13,4,12,55,123,57,11,54,0]),([w50,w2,w17,w0,w3,w1,w4],[5,1,4,9,13,2,7,8,55,25,3,10,12,34,91]),([w2,w44,w0,w3,w1,w4],[6,4,14,8,1,11,16,18,20,82,102,5,2,58,54,56,0])]
noncomputable def s9_G6x2:=[([w9,w2,w0,w18,w3,w1,w4],[1,2,9,6,3,17,5,10,14,4,7,58,32,13,8,23,54,57,0]),([w2,w0,w21,w18,w3,w1,w4],[1,11,4,7,21,14,10,12,32,6,5,15,2,9,58,13,8,23,54,56,57,0]),([w28,w2,w0,w18,w3,w1,w4],[1,5,10,9,4,2,3,6,7,54,28,14,15,13,8,23,59,58,57,106,0]),([w7,w2,w0,w18,w3,w1,w4],[2,1,7,6,17,21,14,10,5,4,9,58,28,11,13,8,23,57,0]),([w16,w2,w0,w3,w8,w1,w4],[3,11,9,1,5,15,55,7,2,54,4,57,13,0]),([w102,w2,w0,w3,w8,w1,w4],[20,1,7,2,8,5,4,55,10,3,14,13,65,71,0]),([w89,w2,w0,w3,w1,w4],[61,3,11,6,7,5,15,2,12,10,58,4,16,8,81,65,56,0]),([w46,w2,w0,w3,w1,w4],[6,13,8,2,1,21,12,10,17,54,5,133,55,11,76,57,0]),([w2,w272,w0,w3,w1,w4],[61,4,6,1,8,2,9,15,5,12,7,20,3,13,18,11,58,54,99,0]),([w35,w6,w2,w0,w3,w1,w4],[8,2,1,10,6,4,3,7,5,12,24,19,54,67,0]),([w2,w17,w0,w51,w3,w1,w4],[1,13,12,2,9,7,8,4,58,21,15,34,54,57]),([w88,w2,w0,w18,w3,w1,w4],[9,1,2,3,4,14,7,58,25,65,16,8,23,59]),([w57,w2,w0,w3,w1,w4],[6,12,8,2,5,15,1,3,4,99,59,21,11,16,56,58,54,0]),([w57,w2,w0,w18,w3,w1,w4],[6,2,1,4,3,5,12,58,19,16,8,23,57,59,56,0])]
noncomputable def s9_G6x3:=[([w92,w2,w0,w3,w1,w4],[55,3,11,17,16,5,54,9,124,92,7,6,1,63]),([w2,w0,w21,w3,w8,w1,w4],[15,2,8,1,7,5,11,54,10,60,17,26,74,62,0]),([w16,w2,w0,w21,w3,w1,w4],[5,16,1,11,7,15,54,2,4,56,6,21,58,57,0]),([w28,w16,w0,w3,w1,w4],[63,16,1,5,11,6,9,3,4,15,18,92,54,7,37,0]),([w7,w2,w0,w3,w8,w1,w4],[8,2,1,10,7,5,17,54,4,56,6,15,26,11,59,62,0]),([w108,w2,w0,w3,w1,w4],[55,3,11,16,5,6,54,146,18,1,7,88,56,0]),([w2,w0,w18,w3,w8,w1,w4],[9,1,2,3,4,55,65,7,8,5,79]),([w105,w2,w0,w3,w1,w4],[55,17,11,20,5,7,2,82,12,4,6,143,54,59,0]),([w2,w0,w116,w3,w1,w4],[55,56,12,2,4,6,104,9,7,5,1,54,0]),([w2,w48,w0,w3,w1,w4],[9,14,8,1,15,2,7,13,22,12,3,89,58,54,11,56,57,0]),([w24,w110,w2,w0,w3,w1,w4],[20,1,7,2,5,8,14,22,58,16,10,3,29,89,130,57,0])]
noncomputable def s9_G6x4:=[([w2,w17,w0,w3,w8,w1,w4],[1,2,9,8,4,5,7,13,55,3,10,34,14,57,0]),([w6,w12,w2,w0,w3,w1,w4],[10,2,8,6,1,3,11,21,59,5,4,12,31,15,54,0]),([w16,w47,w2,w0,w3,w1,w4],[16,5,11,1,6,15,3,58,17,8,38,2,57,56,54,0]),([w2,w0,w3,w70,w4],[56,6,8,4,1,15,9,2,14,3,13,55,7,0]),([w2,w150,w0,w3,w1,w4],[56,8,14,13,1,9,2,21,10,17,15,55,54,57]),([w2,w264,w0,w3,w1,w4],[56,12,13,10,18,9,21,1,2,17,55,57,0])]
noncomputable def s9_G6x5:=[([w2,w64,w0,w3,w1,w4],[55,17,2,5,11,80,9,7,12,6,13,76,8,150]),([w7,w2,w64,w0,w3,w1,w4],[14,2,1,13,7,6,80,9,28,8,12,11,76,55]),([w20,w0,w3,w8,w1,w4],[55,2,3,9,13,6,10,4,8,1,17,113,54,22,15,11,76,0]),([w90,w2,w0,w3,w1,w4],[56,8,15,5,2,7,14,1,3,6,22,13,19,54,58,57,77,62,0]),([w24,w2,w44,w0,w3,w1,w4],[22,11,4,1,8,5,12,58,20,16,29,56,102,57,0])]
noncomputable def s9_G6x6:=[([w24,w9,w2,w0,w3,w1,w4],[1,22,9,2,5,8,6,20,14,3,58,13,10,4,7,32,29,54,56,57,0]),([w16,w0,w21,w3,w1,w4],[63,16,1,11,5,7,21,4,15,18,55,57,54,0]),([w24,w2,w0,w21,w3,w1,w4],[1,4,7,11,14,8,18,12,56,13,10,32,6,5,2,9,29,54,58,0]),([w2,w0,w67,w3,w1,w4],[55,56,3,4,2,13,54,58,6,9]),([w24,w28,w2,w0,w3,w1,w4],[1,4,9,5,8,20,2,3,55,13,10,6,7,28,14,18,29,54,56,57,90,0]),([w7,w16,w2,w0,w3,w1,w4],[14,2,16,1,7,15,11,54,5,58,57,17,21,63,56,0]),([w24,w7,w2,w0,w3,w1,w4],[1,22,7,2,14,18,6,5,58,13,10,4,9,28,12,8,11,29,56,57,0]),([w102,w2,w0,w3,w1,w4],[55,20,4,2,6,5,7,15,12,11,8,89,16,10,108,56,0]),([w2,w39,w0,w3,w1,w4],[55,2,22,20,5,7,12,11,81,61,56,142,0])]
noncomputable def s9_G6x7:=[([w2,w30,w0,w3,w1,w4],[4,6,12,8,11,1,10,14,7,54,94,107,56,58,77,62,0]),([w19,w0,w3,w1,w4],[87,6,9,12,8,54,10,3,11,1,66,78,56,57,0]),([w2,w11,w0,w49,w3,w1,w4],[1,18,2,10,9,7,12,4,59,21,5,27,20,54,72]),([w6,w2,w15,w0,w3,w1,w4],[8,2,15,1,3,12,21,11,7,5,6,24,54,56,70,0]),([w12,w38,w2,w0,w3,w1,w4],[8,11,15,1,6,5,3,61,17,12,31,56,54,70,0]),([w2,w0,w3,w25,w1,w4],[56,17,8,15,2,1,9,3,54,105,58,59,0]),([w29,w2,w0,w3,w1,w4],[6,12,8,2,1,21,10,14,17,54,125,55,11,16,66,57,56])]
noncomputable def s9_G6x8:=[([w2,w0,w3,w98,w1,w4],[55,4,2,3,5,6,11,65,12,9,7,8,56,134,0]),([w2,w0,w3,w98,w8,w1,w4],[9,1,2,3,4,5,13,55,7,14,8,65]),([w32,w2,w11,w0,w3,w1,w4],[15,1,9,12,2,7,18,4,55,25,3,14,27,20,74,72]),([w2,w37,w0,w3,w1,w4],[6,4,12,13,10,1,2,9,15,8,71,20,54,59,7,11,58,57,74,62,0]),([w2,w37,w0,w3,w8,w1,w4],[10,1,2,9,15,5,4,17,30,6,7,20,11,12,13,54,72,56,0]),([w2,w0,w3,w8,w169,w1,w4],[10,1,3,2,7,15,5,4,30,9,19,14,13,60,62,65,71,0]),([w12,w2,w0,w289,w3,w1,w4],[8,11,15,1,6,5,3,55,60,4,14,31,73,70,81,0]),([w15,w0,w3,w1,w4],[67,6,7,12,3,8,10,11,1,5,60,64,56,0]),([w2,w15,w0,w3,w1,w4],[3,12,10,1,7,5,11,8,67,15,64,2,60,6,59,58,62,73,56,0]),([w6,w19,w2,w0,w3,w1,w4],[8,2,1,21,12,18,3,10,9,14,6,24,19,67,54,56,70,0]),([w2,w17,w0,w18,w3,w4],[55,4,2,6,15,11,8,5,9,7,12,10,57,56,127,0])]
noncomputable def s9_G6x9:=[([w58,w7,w2,w0,w3,w1,w4],[10,1,5,2,8,12,6,7,14,9,28,17,11,62,80,56,60,59,0]),([w35,w7,w2,w0,w3,w1,w4],[8,2,1,10,5,12,6,7,14,4,3,28,17,11,59,0]),([w10,w45,w2,w0,w3,w1,w4],[15,1,8,11,17,9,7,25,14,59,5,3,12,24,0]),([w2,w0,w3,w80,w1,w4],[9,14,10,1,2,3,17,18,5,65,12,4,128,7,59,11,56,54,0]),([w2,w0,w18,w3,w80,w1,w4],[9,1,2,3,4,5,14,58,7,13,18,23,57,59,54]),([w2,w0,w18,w3,w326,w1,w4],[6,4,1,3,2,5,12,58,19,13,18,23,99,57,59,0]),([w6,w2,w0,w3,w8,w1,w4],[8,2,1,10,4,3,54,5,17,30,15,26,19,12,59,56,62,0]),([w2,w0,w3,w70,w1,w4],[55,56,2,4,3,5,6,84,9,7,14,1,54,0]),([w81,w6,w2,w0,w3,w1,w4],[6,2,1,4,3,12,55,75,10,5,19,56,0]),([w6,w2,w17,w3,w1,w4],[55,2,4,1,21,9,7,12,75,6,56,3,26,122,0])]
noncomputable def s9_G6x10:=[([w12,w2,w0,w21,w3,w1,w4],[10,1,11,8,7,5,54,15,2,4,56,6,26,59,67,0]),([w2,w0,w66,w3,w1,w4],[55,56,3,4,2,8,54,59,6,9]),([w28,w12,w0,w3,w1,w4],[60,8,1,10,11,22,9,3,4,5,13,17,54,7,37,55,0]),([w16,w2,w17,w0,w3,w4],[55,11,2,16,13,6,8,9,7,15,63,57,54,148,56]),([w6,w61,w2,w3,w1,w4],[55,17,2,1,10,56,18,9,7,21,16,20,3,33,19,0]),([w2,w0,w67,w3,w4],[56,6,8,54,1,4,3,9,2,5,13,55,59]),([w2,w0,w3,w120,w1,w4],[55,4,3,11,5,6,79,9,12,1,54,56,138,0]),([w24,w2,w0,w18,w3,w4],[61,4,3,1,15,2,20,10,6,58,7,18,8,5,12,57,11,0]),([w12,w0,w3,w8,w1,w4],[55,3,11,8,9,10,1,6,61,54,4,17,5,60,0]),([w2,w0,w3,w78,w1,w4],[55,4,2,3,5,6,11,75,9,7,12,8,121,54,0])]
noncomputable def s9_G6x11:=[([w6,w9,w2,w0,w3,w1,w4],[8,2,15,1,6,12,3,56,54,9,21,17,19,73,62,0]),([w6,w7,w2,w0,w3,w1,w4],[8,2,1,10,6,12,56,17,11,54,7,3,62,59,0]),([w6,w2,w0,w18,w3,w1,w4],[6,2,1,4,3,55,84,19,16,8,23,12,59,0]),([w12,w2,w0,w3,w8,w1,w4],[3,8,11,9,1,15,7,2,10,54]),([w2,w0,w49,w3,w1,w4],[9,21,12,13,10,1,2,4,15,8,55,74,54,11,57,71,62,0]),([w6,w19,w0,w3,w1,w4],[8,2,1,6,4,10,3,12,87,21,18,11,66,78,9,24,67,0]),([w6,w2,w17,w0,w3,w1,w4],[6,2,1,4,12,8,55,11,56,57,3,16,0])]
noncomputable def s9_G6x12:=[([w2,w0,w3,w22,w1],[68,6,9,4,14,3,8,2,11,7,55,5,18,12,59,0]),([w9,w2,w11,w0,w3,w1,w4],[15,1,2,12,6,9,10,18,56,54,7,17,3,20,11,59,71,0]),([w58,w2,w0,w3,w1,w4],[61,6,9,5,1,8,15,12,7,2,55,4,3,14,11,74,60,73,57,0]),([w35,w2,w0,w3,w1,w4],[8,2,1,3,6,4,10,12,13,7,62,15,11,9,14,67,58,57,71,77,0]),([w7,w2,w11,w0,w3,w1,w4],[10,2,1,18,12,6,56,8,11,59,9,17,21,54,62,0]),([w38,w2,w0,w3,w1,w4],[6,12,13,8,11,1,15,3,17,55,73,60,67,2,57,54,62,0]),([w6,w20,w2,w0,w3,w1,w4],[2,1,21,12,6,10,3,55,5,4,15,41,19,23,54,57,0]),([w2,w0,w3,w54,w1],[56,6,8,4,2,15,9,21,1,14,13,118,0])]
noncomputable def s9_G6x13:=[([w14,w2,w0,w3,w26,w1,w4],[18,2,21,6,10,55,66,4,5,36,14,19,12,88,61,0]),([w10,w2,w0,w3,w26,w1,w4],[10,1,3,4,14,15,25,8,2,56,5,17,35,27,19,12,59,54,77,79,94,0]),([w6,w16,w2,w0,w3,w1,w4],[2,6,15,1,3,12,16,11,21,55,5,4,10,38,54,57,0]),([w12,w0,w21,w3,w1,w4],[60,8,1,11,10,7,22,21,4,5,13,54,31,67,55,0]),([w7,w12,w2,w0,w3,w1,w4],[10,2,8,1,7,5,11,54,15,59,17,26,56,62,60,0]),([w2,w11,w0,w3,w8,w1,w4],[1,18,2,10,9,7,4,59,3,5,40,20,12,0]),([w35,w2,w0,w3,w8,w1,w4],[8,2,1,10,3,7,4,9,30,5,6,15,19,12,56,0]),([w60,w6,w2,w0,w3,w1,w4],[10,1,6,8,2,4,15,25,3,9,14,12,24,19,62,87,54,0]),([w6,w24,w2,w0,w3,w1,w4],[6,2,1,3,4,8,55,22,57,5,16,19,12,29,56,59,0]),([w24,w2,w0,w3,w22,w1],[55,22,20,2,4,7,5,18,12,11,8,16,90,29,0])]
noncomputable def s9_G6x14:=[([w2,w0,w3,w69,w1,w4],[4,6,9,8,11,3,1,10,5,54,116,13,58,57,71,119,62,117,0]),([w85,w2,w0,w3,w1,w4],[59,17,3,8,11,6,9,1,54,13,10,115,7,5,60,73,58,57,0]),([w2,w0,w25,w1,w4],[56,54,2,15,8,17,9,3,1,105,6,58,0]),([w2,w0,w66,w1,w4],[56,6,8,54,1,4,9,3,2,5,59,57,55]),([w45,w2,w0,w3,w8,w1,w4],[8,11,1,10,17,4,9,5,7,3,55,2,26,14,72,0]),([w2,w11,w3,w26,w1,w4],[55,4,2,56,15,18,20,7,1,21,3,40,27,10,12,0])]
noncomputable def s9_G6x15:=[([w10,w12,w0,w3,w1,w4],[55,3,11,15,8,6,61,7,1,54,5,4,17,35,31,60,0]),([w10,w24,w2,w0,w3,w1,w4],[9,1,4,8,7,14,25,20,55,2,57,5,16,3,29,54,59,94,0]),([w2,w0,w3,w122,w1,w4],[55,4,3,11,10,6,8,54,9,13,1,144,56,0]),([w6,w14,w2,w0,w3,w1,w4],[10,2,1,18,21,6,3,12,14,55,4,30,19,54,70,0]),([w10,w61,w2,w0,w3,w1,w4],[1,9,10,17,14,16,7,25,11,55,5,3,8,43,54,57,0]),([w2,w0,w3,w71,w1,w4],[55,4,2,3,18,6,11,13,9,7,8,126,56,57,54,58,0]),([w55,w2,w0,w3,w1,w4],[56,8,15,4,2,3,1,7,12,16,54,31,19,67,58,57,62,0])]
noncomputable def s9_G6x16:=[([w2,w0,w117,w3,w1,w4],[55,56,2,4,15,20,18,7,12,1,10,3,54,74,0]),([w10,w2,w0,w18,w3,w1,w4],[9,1,2,3,4,7,55,25,65,16,8,23,14,59]),([w107,w2,w0,w3,w1,w4],[61,3,8,11,1,7,6,15,13,54,55,4,56,0]),([w43,w2,w0,w3,w1,w4],[61,21,18,2,9,1,6,16,88,30,10,11,54,56,58,55,0]),([w82,w2,w0,w3,w1,w4],[61,17,8,11,9,15,13,2,55,4,7,26,56,57,54,58,0]),([w2,w0,w3,w165,w1,w4],[55,56,2,8,15,3,4,6,9,7,16,1,54,0]),([w12,w2,w0,w3,w26,w1,w4],[8,11,15,1,6,3,21,5,4,14,35,60,55,70,81,0]),([w2,w0,w3,w41,w1,w4],[55,4,2,3,15,6,8,11,16,9,7,101,57,54,56,58,0]),([w2,w36,w0,w3,w1,w4],[55,17,2,15,8,11,9,7,14,6,56,54,61,5,24,66,0]),([w7,w2,w36,w0,w3,w1,w4],[10,2,1,8,6,7,17,21,9,14,28,5,11,66,77,59,0]),([w10,w2,w17,w0,w3,w1,w4],[1,9,2,8,7,14,4,55,25,16,5,3,10,34,54,57,0])]
noncomputable def s9_G6x17:=[([w2,w0,w18,w3,w26,w1,w4],[6,4,1,3,2,55,84,19,8,5,75,61,0]),([w14,w0,w3,w8,w1,w4],[55,2,3,18,9,10,6,61,4,17,5,36,30,8,11,1,54,66,0]),([w20,w2,w0,w3,w26,w1,w4],[2,21,5,6,10,55,13,76,4,15,14,41,19,12,57,113,0]),([w2,w11,w0,w8,w1,w4],[10,1,2,9,4,18,7,5,12,17,72,8,13,20,16,55,3,14,11,54,56,83,0]),([w6,w45,w2,w3,w1,w4],[55,17,2,10,20,7,8,1,56,21,3,12,19,26,24,15,0]),([w2,w17,w3,w26,w1,w4],[55,4,2,56,5,13,6,9,7,21,3,14,84,1,20,12]),([w10,w2,w11,w0,w3,w1,w4],[15,1,9,2,18,7,4,55,25,3,14,27,12,20,72,0]),([w16,w2,w0,w3,w26,w1,w4],[11,3,5,6,15,1,21,55,63,4,10,14,38,12,13,57,86,0]),([w12,w2,w11,w0,w1,w4],[55,2,11,15,20,5,7,12,6,8,60,4,54,3,13,61,72,56,70]),([w2,w0,w3,w8,w26,w1,w4],[10,1,3,2,4,5,15,17,36,54,40,33,19,14,13,59,56,83,62,65,0]),([w10,w6,w2,w0,w3,w1,w4],[10,1,3,2,4,8,15,25,12,54,14,17,31,24,19,56,59,62,83,0]),([w24,w2,w0,w3,w26,w1,w4],[22,1,4,8,3,5,55,2,56,13,19,12,39,57,59,90,0])]
noncomputable def s9_G6x18:=[([w10,w16,w0,w3,w1,w4],[55,3,11,6,14,16,54,140,15,1,22,7,5,4,17,63,79]),([w14,w0,w21,w3,w1,w4],[66,8,2,12,11,21,18,7,10,1,4,22,16,54,17,5,60,55,0]),([w2,w153,w0,w3,w1,w4],[55,56,2,4,15,18,20,7,16,1,10,3,54,0]),([w2,w0,w68,w3,w1],[56,6,8,54,1,4,3,9,2,10,5,13,149,0]),([w6,w12,w2,w0,w1,w4],[8,2,15,6,3,1,12,5,11,26,70,13,16,22,55,60,14,54,4,83,0]),([w2,w0,w3,w27,w1,w4],[6,4,3,10,1,7,14,11,15,25,8,77,54,56,85,5,58,62,0]),([w7,w2,w0,w3,w27,w1,w4],[8,2,15,1,7,6,17,21,10,25,4,3,14,28,11,5,59,0]),([w6,w2,w0,w8,w1,w4],[8,2,1,3,5,4,12,10,83,17,15,54,13,26,11,16,56,9,6,72,70,0])]
noncomputable def s9_D6:=(BN (BN (BN (BN (BN (BL s9_G6x0) (BN (BL s9_G6x1) (BL s9_G6x2))) (BN (BN (BL s9_G6x3) (BL s9_G6x4)) (BN (BL s9_G6x5) (BL s9_G6x6)))) (BL s9_G6x7)) (BN (BN (BN (BL s9_G6x8) (BL s9_G6x9)) (BL s9_G6x10)) (BN (BN (BL s9_G6x11) (BL s9_G6x12)) (BL s9_G6x13)))) (BN (BN (BL s9_G6x14) (BN (BL s9_G6x15) (BL s9_G6x16))) (BN (BL s9_G6x17) (BL s9_G6x18))))
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x1 : K true s9_T s9_t 5 s9_D5 s9_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x2 : K true s9_T s9_t 5 s9_D5 s9_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x3 : K true s9_T s9_t 5 s9_D5 s9_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x4 : K true s9_T s9_t 5 s9_D5 s9_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x5 : K true s9_T s9_t 5 s9_D5 s9_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x6 : K true s9_T s9_t 5 s9_D5 s9_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x7 : K true s9_T s9_t 5 s9_D5 s9_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x8 : K true s9_T s9_t 5 s9_D5 s9_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x9 : K true s9_T s9_t 5 s9_D5 s9_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x10 : K true s9_T s9_t 5 s9_D5 s9_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x11 : K true s9_T s9_t 5 s9_D5 s9_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x12 : K true s9_T s9_t 5 s9_D5 s9_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x13 : K true s9_T s9_t 5 s9_D5 s9_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x14 : K true s9_T s9_t 5 s9_D5 s9_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x15 : K true s9_T s9_t 5 s9_D5 s9_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x16 : K true s9_T s9_t 5 s9_D5 s9_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x17 : K true s9_T s9_t 5 s9_D5 s9_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x18 : K true s9_T s9_t 5 s9_D5 s9_G6x18 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x0) (LN (LL s9_B s9_W s9_I5 s9_C6x1) (LL s9_B s9_W s9_I5 s9_C6x2))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x3) (LL s9_B s9_W s9_I5 s9_C6x4)) (LN (LL s9_B s9_W s9_I5 s9_C6x5) (LL s9_B s9_W s9_I5 s9_C6x6)))) (LL s9_B s9_W s9_I5 s9_C6x7)) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x8) (LL s9_B s9_W s9_I5 s9_C6x9)) (LL s9_B s9_W s9_I5 s9_C6x10)) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x11) (LL s9_B s9_W s9_I5 s9_C6x12)) (LL s9_B s9_W s9_I5 s9_C6x13)))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x14) (LN (LL s9_B s9_W s9_I5 s9_C6x15) (LL s9_B s9_W s9_I5 s9_C6x16))) (LN (LL s9_B s9_W s9_I5 s9_C6x17) (LL s9_B s9_W s9_I5 s9_C6x18))))
noncomputable def s9_G7x0:=[([w20,w2,w0,w3,w1,w4],[54,21,13,2,9,57,12,145,6,8,10,1,15,11,55,56,0]),([w2,w0,w3,w8,w1,w4],[9,97,10,3,8,1,17,2,5,54,65,4,15,7,30,6,11,56,100,0]),([w24,w2,w0,w3,w1,w4],[6,90,9,57,12,1,4,5,22,20,55,7,8,18,2,3,10,11,54,56,0]),([w2,w17,w0,w3,w1,w4],[6,4,14,1,57,114,9,13,2,55,12,7,56,8,11,54,0]),([w61,w2,w0,w3,w1,w4],[56,16,17,1,6,57,11,5,9,10,18,8,7,2,55,54,0]),([w9,w2,w0,w3,w1,w4],[54,5,15,2,151,9,3,8,6,1,92,12,56,7,32,17,11,96,0]),([w2,w0,w21,w3,w1,w4],[56,12,8,1,15,11,4,7,5,91,2,54,32,6,21,96,0]),([w28,w2,w0,w3,w1,w4],[56,54,2,5,15,9,3,1,13,4,8,6,7,28,136,57,69,0]),([w7,w2,w0,w3,w1,w4],[5,8,2,96,10,6,12,1,7,80,14,56,54,17,15,21,11,28,0]),([w2,w0,w18,w3,w1,w4],[6,4,9,106,3,57,1,12,5,2,59,7,10,15,11,8,54,56,0]),([w16,w2,w0,w3,w1,w4],[9,147,16,5,57,6,3,1,11,55,7,54,15,2,18,56,0])]
noncomputable def s9_G7x1:=[([w6,w2,w0,w3,w1,w4],[6,98,8,15,4,2,1,3,12,56,75,21,11,9,24,54,95,0]),([w12,w2,w0,w3,w1,w4],[9,100,10,3,8,6,1,11,55,5,81,7,15,54,4,31,2,56,97,0]),([w2,w11,w0,w3,w1,w4],[6,4,10,1,95,18,9,12,55,2,82,8,56,7,3,27,11,54,98,0])]
noncomputable def s9_G7x2:=[([w2,w0,w3,w26,w1,w4],[56,6,1,8,4,15,3,2,14,13,84,21,27,9,19,12,98,54,57,0]),([w14,w2,w0,w3,w1,w4],[54,21,18,2,9,131,12,6,55,16,14,8,88,4,5,30,11,1,59,56,100,0]),([w10,w2,w0,w3,w1,w4],[54,7,15,25,11,139,3,8,4,12,79,14,6,5,17,31,56,97,0]),([w45,w2,w0,w3,w1,w4],[56,17,8,1,11,6,15,9,14,55,5,104,3,12,7,2,24,54,95,0])]
noncomputable def s9_D7:=(BN (BN (BL s9_G7x0) (BL s9_G7x1)) (BL s9_G7x2))
set_option maxHeartbeats 0 in theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x1 : K true s9_T s9_t 6 s9_D6 s9_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x2 : K true s9_T s9_t 6 s9_D6 s9_G7x2 = true := rfl
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LN (LN (LL s9_B s9_W s9_I6 s9_C7x0) (LL s9_B s9_W s9_I6 s9_C7x1)) (LL s9_B s9_W s9_I6 s9_C7x2))
noncomputable def s9_G8x0:=[([w2,w0,w3,w1,w4],[6,4,9,69,12,10,3,1,8,5,2,57,7,15,11,0])]
noncomputable def s9_D8:=(BL s9_G8x0)
theorem s9_C8x0 : K true s9_T s9_t 7 s9_D7 s9_G8x0 = true := rfl
theorem s9_I8 : LevelNT true s9_T 8 s9_D8 := (LL s9_B s9_W s9_I7 s9_C8x0)
theorem s9_L : LowN true s9_R s9_T 9 := lowSearchT s9_B s9_I8 48 (rfl)
def s10_T : Nat := 0x6ee26ee26ee26ee26ee26ee26ee26ee2
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[2,3,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[3,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[2,0,1])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s10_B s1_B s1_L rfl,mkSlice (w:=4) s10_B s1_B s1_L rfl,mkSlice (w:=8) s10_B s1_B s1_L rfl,mkSlice (w:=0) s10_B s2_B s2_L rfl,mkSlice (w:=0) s10_B s2_B s2_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(0,0,2)]))) (RL (1,[(2,1,2),(3,3,0)]))) (RN (RL (0,[])) (RL (2,[(0,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,2)]))) (RL (1,[(2,1,2)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(2,1,2),(3,3,0)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,2),(3,3,1)]))) (RL (1,[(2,0,2)]))) (RN (RL (0,[(2,0,2)])) (RL (2,[(0,0,2)])))) (RN (RN (RL (1,[])) (RL (1,[(0,1,2)]))) (RN (RL (2,[(2,1,2)])) (RL (0,[(0,1,2)]))))))
def s10_t : Tabs := (19,22,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RL (6,4)) (RL (1,4))) (RL (13,15))) (RN (RN (RL (10,2)) (RL (7,4))) (RL (5,4)))) (RN (RN (RN (RL (1,3)) (RL (9,4))) (RL (11,3))) (RN (RL (6,2)) (RL (9,8))))) (RN (RN (RN (RN (RL (1,0)) (RL (5,0))) (RL (11,15))) (RN (RN (RL (10,8)) (RL (11,8))) (RL (1,8)))) (RN (RN (RN (RL (14,15)) (RL (9,3))) (RL (7,15))) (RN (RL (7,3)) (RL (14,12)))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w63,w0,w3,w1],[3,8,9,10,27,24,23]),([w86,w0,w3,w1],[6,8,5,1,27,23,24,31]),([w134,w2,w0,w3],[2,9,8,1,7,6,25,26,23]),([w46,w2,w11,w1],[2,6,8,3,10,7,14,5]),([w2,w0,w161,w1],[2,4,3,6,24,25]),([w132,w2,w0,w3],[2,8,9,6,4,7,25,24,23]),([w2,w0,w162,w3],[2,4,3,1,23,26]),([w91,w2,w0,w1],[2,9,11,1,5,26,24,25,23]),([w29,w2,w17,w3],[2,1,11,3,12,13,5]),([w106,w2,w0,w1],[2,5,9,1,4,14,26,23,24])]
noncomputable def s10_D3:=(BL s10_G3x0)
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0:=[([w16,w2,w11,w0,w1],[3,6,8,2,11,4,5,7,19,1,23,25,0]),([w6,w16,w2,w0,w1],[8,1,16,2,11,7,3,4,5,9,19,26,25,0]),([w20,w2,w11,w0,w1],[10,3,7,6,4,11,2,14,5,1,27,0]),([w2,w11,w0,w49,w1],[5,6,3,11,10,4,9,7,8,23]),([w42,w14,w2,w0,w3],[12,5,6,9,2,1,4,8,17,7]),([w32,w2,w11,w0,w1],[5,6,3,11,12,23,8,4,1]),([w6,w20,w2,w0,w1],[10,7,1,9,2,3,4,11,14,5]),([w82,w2,w17,w0,w3],[2,4,3,1,13,24,6,10,26]),([w105,w2,w11,w0,w1],[2,4,3,6,15,23,1,12,25]),([w14,w2,w17,w0,w3],[12,1,5,3,4,8,2,17,7,6,27,0])]
noncomputable def s10_G4x1:=[([w29,w2,w0,w3,w1],[2,5,12,9,13,23,26,21,27,0]),([w32,w2,w0,w3,w1],[1,5,3,11,4,12,23,6,26]),([w7,w9,w2,w3,w1],[8,5,7,27,1,6,3,20,14,2,10]),([w46,w2,w0,w3,w1],[2,8,5,9,10,24,22,7,14,25,27,0]),([w50,w2,w0,w3,w1],[1,7,3,8,4,6,10,24,25]),([w88,w2,w0,w3,w1],[1,3,4,23,32,6,24,25]),([w57,w2,w0,w3,w1],[2,8,4,9,30,24,23,0]),([w12,w2,w17,w0,w3],[3,1,11,2,8,4,7,5,18,6,24,26,0]),([w43,w2,w0,w1],[1,2,11,3,36,23,24,37,26,0]),([w47,w2,w0,w3,w1],[2,8,6,29,15,10,24,7,16,23,26]),([w2,w0,w51,w3,w1],[1,7,9,10,4,24,3,25]),([w42,w12,w2,w0,w3],[11,6,16,2,8,5,1,4,7,9,18,25,26,0])]
noncomputable def s10_G4x2:=[([w38,w2,w0,w3,w1],[2,8,5,1,28,23,13,14,16,10,24,25]),([w2,w39,w0,w3],[2,1,8,6,39,3,24,40,23,25,0]),([w2,w0,w3,w80,w1],[1,10,3,4,24,6,25,23,26]),([w50,w2,w17,w0,w3],[7,1,3,8,10,24,11,4,6]),([w2,w0,w49,w3,w1],[6,5,8,3,11,4,23,9,10,26]),([w2,w17,w0,w51,w3],[7,10,1,3,24,4,9,5])]
noncomputable def s10_D4:=(BN (BL s10_G4x0) (BN (BL s10_G4x1) (BL s10_G4x2)))
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x1 : K true s10_T s10_t 3 s10_D3 s10_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x2 : K true s10_T s10_t 3 s10_D3 s10_G4x2 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LN (LL s10_B s10_W s10_I3 s10_C4x0) (LN (LL s10_B s10_W s10_I3 s10_C4x1) (LL s10_B s10_W s10_I3 s10_C4x2)))
noncomputable def s10_G5x0:=[([w14,w2,w0,w3,w1],[9,12,5,1,23,2,26,15,8,41,25,24,0]),([w2,w11,w0,w1],[2,4,5,12,27,7,6,3,8,35,23,26,0]),([w6,w2,w0,w1],[2,5,4,26,27,8,1,9,7,11,3,30,0])]
noncomputable def s10_G5x1:=[([w2,w11,w0,w3,w1],[4,2,5,12,6,3,23,26,27,25,24,0]),([w9,w2,w0,w3,w1],[7,5,10,12,6,2,1,27,13,15,3,23,26,24,25,0]),([w7,w2,w0,w3,w1],[8,11,7,5,3,2,9,27,10,13,15,12,1,23,26,24,25,0]),([w2,w0,w18,w3,w1],[2,4,1,9,23,26,25,24,27,0]),([w12,w2,w0,w3,w1],[1,5,3,2,26,23,15,6,11,7,28,25,24,0]),([w20,w2,w0,w3,w1],[9,10,1,7,2,25,24,3,13,11,38,26,23,0]),([w2,w17,w0,w3],[2,4,7,10,27,5,1,3,11,34,24,25,0]),([w42,w2,w0,w3],[2,7,4,25,27,11,6,9,5,8,1,33,0]),([w2,w17,w0,w3,w1],[4,2,7,10,1,3,24,25,27,26,23,0]),([w16,w2,w0,w3,w1],[6,7,3,2,25,24,8,1,13,5,29,26,23,0])]
noncomputable def s10_D5:=(BN (BL s10_G5x0) (BL s10_G5x1))
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x1 : K true s10_T s10_t 4 s10_D4 s10_G5x1 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LN (LL s10_B s10_W s10_I4 s10_C5x0) (LL s10_B s10_W s10_I4 s10_C5x1))
noncomputable def s10_G6x0:=[([w2,w0,w3,w1],[2,4,1,7,5,6,10,26,3,11,27,25,0])]
noncomputable def s10_D6:=(BL s10_G6x0)
theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_C6x0)
theorem s10_L : LowN true s10_R s10_T 7 := lowSearchT s10_B s10_I6 5 (rfl)
def s11_T : Nat := 0x6ee2fffa6ee2fffa6ee2fffa6ee2fffa
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3]),(0xcccccccccccccccccccccccccccccccc,6,[2,3,0,4]),(0xff000000ff000000ff000000ff000000,4,[0,1,2]),(0xf0f00000f0f00000f0f00000f0f00000,4,[0,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[3,0,1,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[2,0,1,4]),(0xcccc0000cccc0000cccc0000cccc0000,4,[2,3,0])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s11_B s10_B s10_L rfl,mkSlice (w:=2) s11_B s4_B s4_L rfl,mkSlice (w:=24) s11_B s1_B s1_L rfl,mkSlice (w:=20) s11_B s1_B s1_L rfl,mkSlice (w:=0) s11_B s5_B s5_L rfl,mkSlice (w:=0) s11_B s5_B s5_L rfl,mkSlice (w:=18) s11_B s1_B s1_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,0,1),(3,4,3)]))) (RL (3,[(2,1,2)]))) (RN (RL (1,[(0,1,2)])) (RL (1,[(0,0,1)])))) (RN (RN (RL (0,[])) (RL (0,[(0,0,2),(3,4,1)]))) (RN (RL (3,[(0,1,2)])) (RL (0,[(3,0,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (2,[(2,0,2),(3,3,1)]))) (RL (0,[(3,0,2),(3,4,3)]))) (RN (RL (2,[(0,0,2)])) (RL (0,[(0,1,2)])))) (RN (RN (RL (1,[(3,0,2)])) (RL (0,[(0,2,3),(3,4,1)]))) (RN (RL (1,[(2,1,2),(3,4,0)])) (RL (0,[(3,0,3),(3,4,1)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,1,3),(2,4,0),(2,2,5)]))) (RL (1,[(0,2,3),(1,0,2)]))) (RN (RL (1,[(2,1,2)])) (RL (0,[(0,1,3),(3,4,0)])))) (RN (RN (RL (1,[(0,2,3)])) (RL (1,[(2,0,1),(1,4,2)]))) (RN (RL (1,[(2,0,2),(3,4,1)])) (RL (0,[(0,0,2)]))))) (RN (RN (RN (RL (0,[(0,0,1),(3,0,1)])) (RL (1,[(3,0,1),(3,4,2)]))) (RN (RL (3,[(0,0,2)])) (RL (0,[(0,1,2),(3,4,0)])))) (RN (RN (RL (1,[(3,1,2)])) (RL (0,[(0,2,3),(3,4,0)]))) (RN (RL (1,[(3,0,1)])) (RL (0,[(0,0,3),(3,4,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,0,1),(3,4,2)]))) (RL (0,[(3,0,1),(0,4,2)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(0,1,3)])))) (RN (RN (RL (2,[(2,0,2)])) (RL (1,[(2,0,1),(3,4,2)]))) (RN (RL (1,[(2,0,2),(1,4,1)])) (RL (0,[(3,0,1),(0,4,2),(2,3,5)]))))) (RN (RN (RN (RL (6,[])) (RL (1,[(0,2,3),(1,1,2)]))) (RN (RL (2,[(2,1,2)])) (RL (0,[(0,0,1)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (0,[(0,2,3)]))) (RN (RL (0,[(3,0,3),(3,4,2)])) (RL (0,[(0,0,3)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,0,2),(3,4,1)]))) (RL (0,[(0,1,3),(2,4,0)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(0,1,3),(1,4,0)])))) (RN (RN (RL (1,[(1,0,2)])) (RL (1,[(0,0,1),(1,0,1)]))) (RN (RL (1,[(2,1,2),(1,4,0)])) (RL (0,[(3,0,1)]))))) (RN (RN (RN (RL (3,[(2,0,2)])) (RL (1,[(3,0,1),(1,4,2)]))) (RN (RL (2,[(0,1,2)])) (RL (0,[(0,1,2),(1,4,0)])))) (RN (RN (RL (1,[(0,0,2)])) (RL (0,[(0,2,3),(1,4,0)]))) (RN (RL (1,[(2,0,1)])) (RL (0,[(3,0,2)]))))))))
def s11_t : Tabs := (69,52,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RN (RL (3,19)) (RL (25,28))) (RN (RL (23,31)) (RL (4,16)))) (RN (RN (RL (27,31)) (RL (7,2))) (RL (9,0)))) (RN (RN (RN (RL (17,19)) (RL (29,24))) (RL (10,2))) (RN (RN (RL (29,31)) (RL (22,19))) (RL (17,24))))) (RN (RN (RN (RN (RL (8,0)) (RL (23,20))) (RN (RL (30,31)) (RL (26,18)))) (RN (RN (RL (3,2)) (RL (6,0))) (RL (4,2)))) (RN (RN (RN (RL (22,20)) (RL (10,0))) (RL (1,2))) (RN (RN (RL (25,24)) (RL (4,28))) (RL (29,28)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (21,28))) (RN (RL (8,24)) (RL (21,19)))) (RN (RN (RL (23,19)) (RL (11,2))) (RL (17,20)))) (RN (RN (RN (RL (1,0)) (RL (29,20))) (RL (3,0))) (RN (RN (RL (21,20)) (RL (8,16))) (RL (12,0))))) (RN (RN (RN (RN (RL (4,20)) (RL (27,24))) (RN (RL (6,2)) (RL (22,18)))) (RN (RN (RL (26,24)) (RL (26,19))) (RL (17,16)))) (RN (RN (RN (RL (27,19)) (RL (8,2))) (RL (5,0))) (RN (RN (RL (15,31)) (RL (8,28))) (RL (30,28))))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w32,w46,w23,w4],[11,13,5,4,1,7]),([w215,w2,w0,w4],[6,2,1,4,11,57,54]),([w50,w29,w23,w4],[11,13,5,4,1,7])]
noncomputable def s11_D3:=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0:=[([w2,w267,w0,w3,w1],[1,6,10,8,2,3,11,12,7,9,61]),([w47,w2,w13,w3,w1],[6,5,2,9,3,8,1,12,11]),([w234,w2,w13,w3,w1],[11,5,2,9,1,12,8,3,6]),([w46,w2,w11,w23,w4],[6,5,4,1,13,14,11,56,20,16,0]),([w2,w0,w79,w99,w4],[6,5,10,1,3,2,4,22,11,56,55])]
noncomputable def s11_G4x1:=[([w2,w13,w0,w18,w23],[1,6,5,31,16,13,11,7,30]),([w2,w0,w27,w123,w4],[6,5,8,27,20,1,2,11,28,7,54]),([w2,w13,w76,w0,w3],[6,1,8,10,3,2,11,28,7,5,9]),([w2,w13,w37,w3,w1],[1,6,5,10,8,27,3,11,7,9,56]),([w2,w95,w13,w0,w1],[6,10,1,8,2,3,11,28,9,7,5]),([w2,w13,w268,w0,w3],[6,1,8,10,3,2,11,28,7,5,9]),([w2,w258,w13,w0,w1],[6,10,1,8,2,3,11,28,9,7,5]),([w2,w0,w3,w320,w1],[6,10,1,8,2,3,11,7,5,9,61]),([w224,w2,w0,w1,w4],[6,7,2,8,3,1,4,50,53,61])]
noncomputable def s11_G4x2:=[([w32,w46,w3,w1,w4],[11,13,7,4,12,18,2,1,3,0]),([w50,w29,w3,w1,w4],[11,13,5,4,2,3,1,7,12,18,0]),([w2,w13,w0,w3,w332],[1,6,10,8,3,5,14,11,12,16,13,9]),([w2,w13,w0,w3,w123],[1,6,10,8,2,3,11,12,5,9,54]),([w2,w13,w0,w3,w59],[1,4,6,10,8,3,11,24,5,13,9]),([w2,w13,w275,w3,w1],[28,5,10,8,27,3,6,58,9]),([w2,w13,w115,w3,w1],[1,6,8,7,3,9,2,11])]
noncomputable def s11_G4x3:=[([w43,w2,w13,w0,w1],[6,10,1,8,2,3,11,9,28,7,5]),([w2,w149,w0,w1,w4],[6,5,8,27,3,2,1,11,28,54]),([w2,w39,w13,w0,w3],[6,8,1,10,3,2,11,28,9,7,5]),([w2,w262,w0,w3,w1],[6,8,5,2,9,3,14,11,7,54]),([w60,w2,w0,w170,w4],[8,2,4,1,6,11,5,13,7])]
noncomputable def s11_G4x4:=[([w2,w13,w280,w3,w1],[28,5,10,8,27,3,6,58,9]),([w101,w2,w0,w121,w4],[10,2,4,1,6,11,5,13,7]),([w126,w2,w0,w23,w4],[2,10,4,1,6,11,5,13,7]),([w2,w263,w0,w3,w4],[6,5,10,1,3,2,4,11,22,56,55]),([w2,w0,w119,w23,w4],[6,5,10,1,20,4,16,22,11,2,7,53]),([w2,w154,w0,w23,w4],[6,10,1,2,4,20,16,11,5,22,7,53]),([w86,w2,w0,w23,w4],[7,2,1,13,10,4,16,6,54,0]),([w223,w2,w0,w3,w4],[6,7,3,10,2,1,4,23,55]),([w2,w65,w0,w41,w4],[6,2,1,20,4,16,11,5,22,7,55,54]),([w75,w2,w0,w41,w4],[7,1,2,13,4,16,54,6,20])]
noncomputable def s11_G4x5:=[([w9,w164,w3,w1,w4],[27,9,4,8,3,1,11]),([w2,w266,w0,w3,w1],[1,6,10,8,2,3,11,7,5,9,61]),([w2,w259,w0,w3,w1],[6,10,5,21,2,17,15,11,7,3,56]),([w2,w13,w0,w79,w1],[1,6,10,8,2,3,11,7,5,9,56]),([w2,w13,w96,w3,w1],[1,6,5,10,8,27,3,7,11,9]),([w2,w13,w0,w310,w1],[1,6,10,8,2,5,15,11,7,16,13,9]),([w2,w13,w44,w3,w1],[1,6,10,5,12,2,17,3,11]),([w2,w270,w0,w3,w1],[1,6,10,8,2,3,11,7,5,9,61])]
noncomputable def s11_G4x6:=[([w2,w13,w0,w41,w1],[1,18,6,10,8,2,11,25,5,13,9]),([w32,w20,w0,w23,w4],[6,7,1,16,5,17,54,8,4,0]),([w29,w2,w17,w23,w4],[6,5,4,1,13,14,11,54,21,16,0]),([w38,w2,w13,w3,w1],[6,7,5,2,9,21,1,8,11,3]),([w237,w2,w13,w3,w1],[11,5,21,1,7,10,2,8,6,3,9])]
noncomputable def s11_G4x7:=[([w19,w2,w0,w59,w4],[7,1,2,13,4,16,56,6,20]),([w50,w14,w0,w23,w4],[6,7,1,16,5,9,56,10,4,0]),([w2,w30,w0,w59,w4],[6,2,1,20,4,16,11,5,22,7,53,56]),([w2,w0,w287,w3,w1],[6,4,10,17,3,2,11,57,61]),([w2,w0,w290,w3,w1],[6,4,9,2,8,3,11,57,61])]
noncomputable def s11_D4:=(BN (BN (BN (BN (BL s11_G4x0) (BL s11_G4x1)) (BL s11_G4x2)) (BN (BN (BL s11_G4x3) (BL s11_G4x4)) (BN (BL s11_G4x5) (BL s11_G4x6)))) (BL s11_G4x7))
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x1 : K true s11_T s11_t 3 s11_D3 s11_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x2 : K true s11_T s11_t 3 s11_D3 s11_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x3 : K true s11_T s11_t 3 s11_D3 s11_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x4 : K true s11_T s11_t 3 s11_D3 s11_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x5 : K true s11_T s11_t 3 s11_D3 s11_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x6 : K true s11_T s11_t 3 s11_D3 s11_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x7 : K true s11_T s11_t 3 s11_D3 s11_G4x7 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LN (LN (LN (LN (LL s11_B s11_W s11_I3 s11_C4x0) (LL s11_B s11_W s11_I3 s11_C4x1)) (LL s11_B s11_W s11_I3 s11_C4x2)) (LN (LN (LL s11_B s11_W s11_I3 s11_C4x3) (LL s11_B s11_W s11_I3 s11_C4x4)) (LN (LL s11_B s11_W s11_I3 s11_C4x5) (LL s11_B s11_W s11_I3 s11_C4x6)))) (LL s11_B s11_W s11_I3 s11_C4x7))
noncomputable def s11_G5x0:=[([w9,w2,w13,w3,w1],[7,27,9,3,17,5,28,63,13,12,14,15]),([w7,w9,w2,w13,w3,w1],[2,3,9,8,59,20,21,23,22,57]),([w7,w2,w114,w0,w3,w1],[1,2,21,9,8,4,20,3,11,7,6,5,22,59]),([w46,w2,w0,w3,w33,w4],[20,4,1,8,13,10,2,3,21,15,36,55,54]),([w50,w2,w0,w3,w33,w4],[5,2,10,4,1,7,55]),([w60,w85,w2,w0,w1,w4],[3,4,1,8,2,6,7,11,5,23,56,0]),([w15,w0,w3,w1,w33,w4],[7,2,9,4,13,1,8,55,54,3,18])]
noncomputable def s11_G5x1:=[([w7,w47,w2,w3,w1,w4],[20,1,5,8,9,3,12,4,57,11,2,55,0]),([w7,w2,w0,w79,w1,w4],[2,3,1,9,8,4,11,7,6,5,22,56,53,55,0]),([w7,w2,w96,w3,w1,w4],[20,9,1,5,8,3,7,4,23,57,54,0]),([w131,w2,w0,w3,w1,w4],[1,10,8,6,5,2,3,4,11,7,54,12,9,53,0]),([w7,w2,w44,w3,w1,w4],[5,1,10,17,3,12,2,4,11,6,22,55,56,0]),([w10,w2,w0,w59,w4],[60,5,7,4,1,24,10,2,19,20,53,54,0]),([w141,w2,w0,w3,w1,w4],[4,6,10,8,1,3,2,5,23,7,9,57,55]),([w2,w0,w163,w3,w1,w4],[12,10,8,2,3,1,4,5,6,9])]
noncomputable def s11_G5x2:=[([w46,w9,w2,w3,w1,w4],[7,4,2,9,1,12,13,6,15,18,11,55,57]),([w139,w2,w0,w3,w171,w4],[2,9,1,4,6,7,16,19,13,23,11,5,55,0]),([w9,w2,w65,w3,w1,w4],[2,9,4,16,7,5,6,15,12,22,54,57]),([w126,w2,w0,w3,w1,w4],[4,10,8,1,3,2,6,11,5,13,7,0]),([w225,w2,w0,w3,w1,w4],[4,10,17,3,1,2,6,11,5,23,7]),([w58,w2,w13,w0,w3,w1],[3,6,1,10,2,8,11,20,28,12,5,9,87,56,0]),([w35,w2,w13,w0,w3,w1],[3,1,6,5,10,21,2,8,11,20,22,7,9,86,56,0]),([w72,w2,w0,w3,w99,w4],[2,1,6,5,8,10,3,21,4,19,12,22,20,54,0]),([w125,w2,w0,w3,w1,w4],[1,10,8,6,5,2,3,4,11,7,56,22,9,54,0]),([w2,w155,w0,w3,w1,w4],[6,10,8,2,3,1,4,23,7,5,9,57,53]),([w2,w154,w0,w3,w1,w4],[6,10,8,1,5,16,2,3,4,22,7,53,57,56,54,55,0]),([w2,w63,w0,w3,w1,w4],[5,10,8,2,3,1,4,6,23,11,9,53,57]),([w86,w2,w0,w3,w1,w4],[1,7,10,8,13,16,11,2,4,6,3,57,53,55,0]),([w208,w2,w0,w3,w1,w4],[1,6,10,21,17,5,2,4,7,56,22,3,57,53,0]),([w193,w2,w0,w3,w1,w4],[1,7,10,17,3,2,4,6,57,56,11,22,55,0])]
noncomputable def s11_G5x3:=[([w93,w2,w0,w69,w1,w4],[3,1,8,18,6,50,9,2,19,13,10,16,7,53,0]),([w9,w2,w0,w41,w1,w4],[10,8,4,1,2,7,6,11,5,23,25,12,9,18,55,62]),([w144,w2,w0,w3,w1,w4],[7,4,6,10,8,1,2,15,12,23,9,18,55,54]),([w7,w2,w0,w41,w1,w4],[2,1,8,9,18,20,6,5,11,7,22,25,13,62,55,0]),([w75,w0,w3,w8,w1,w4],[7,3,1,19,12,16,9,10,11,13,6,8,4,2,54]),([w84,w2,w17,w0,w3,w4],[10,1,4,8,5,7,3,6,42,24,16,54,55,78,56])]
noncomputable def s11_G5x4:=[([w9,w43,w2,w0,w1,w4],[10,8,3,2,4,1,11,5,6,9,23,7]),([w199,w2,w13,w0,w3,w1],[6,5,3,1,10,8,14,2,11,12,48,13,9,58,87,56,0]),([w2,w13,w0,w18,w3,w1],[1,6,5,31,16,13,11,7,9,17,3,2,0]),([w7,w43,w2,w0,w1,w4],[20,21,1,9,8,5,4,2,11,7,3,6,22,82,0]),([w133,w2,w0,w3,w1,w4],[5,1,6,10,18,12,15,2,17,21,53,54]),([w52,w2,w0,w1,w4],[2,12,3,8,18,1,26,5,41,56,33,57,54]),([w112,w0,w3,w8,w1,w4],[12,3,4,8,13,1,9,11,2,10,54,53,56])]
noncomputable def s11_G5x5:=[([w12,w2,w13,w0,w3,w1],[5,3,1,6,10,8,56,14,2,11,24,7,13,9,63,0]),([w9,w2,w0,w121,w1,w4],[10,8,4,1,2,7,6,11,5,23,15,12,9,18,55,0]),([w2,w0,w3,w317,w1,w4],[6,19,10,5,4,18,9,7,12,1,55,53]),([w134,w2,w0,w3,w1,w4],[18,6,10,1,7,12,9,11,20,15,54,55]),([w84,w20,w2,w0,w3,w4],[5,10,1,4,7,8,54,3,13,16,6,24,55,56])]
noncomputable def s11_G5x6:=[([w109,w2,w13,w3,w1],[27,9,3,17,6,7,14,5,13,12,58,15,59]),([w7,w109,w2,w13,w3,w1],[2,3,9,8,58,20,21,6,28]),([w198,w2,w0,w3,w1,w4],[4,7,2,19,8,1,5,15,17,29,12,18,53,56]),([w84,w14,w2,w0,w1,w4],[5,1,8,4,7,13,16,56,2,10,6,25,53,54]),([w31,w19,w0,w3,w1,w4],[7,2,19,1,16,11,13,3,22,8,10,12,4,60,55]),([w32,w16,w0,w3,w1,w4],[2,7,1,18,12,6,17,8,15,11,10,19,3,4,53]),([w58,w2,w0,w27,w1,w4],[3,1,6,5,27,8,10,20,2,19,7,28,21,56,0]),([w2,w13,w0,w3,w8,w1],[1,5,8,3,18,10,14,35,26,6,13,2,9,56,63,0])]
noncomputable def s11_G5x7:=[([w9,w2,w30,w3,w1,w4],[8,4,7,1,3,5,6,12,14,17,22,56,16,57]),([w29,w2,w17,w3,w1,w4],[6,7,4,2,16,13,3,5,1,14,15,21,53,54,0]),([w20,w2,w11,w0,w23,w4],[1,5,16,6,9,14,12,17,15,8,7,20,4,53,0]),([w32,w20,w0,w3,w1,w4],[6,2,7,1,16,19,12,3,11,10,8,4,53,54,0]),([w29,w9,w2,w3,w1,w4],[7,4,3,1,17,12,13,6,14,11,53,57]),([w230,w2,w0,w3,w1,w4],[1,2,9,6,16,5,15,12,19,13,4,53,55]),([w229,w2,w0,w3,w1,w4],[4,8,1,3,9,2,6,11,5,23,7]),([w42,w2,w30,w3,w1,w4],[6,4,12,20,5,16,1,15,2,22,55,21,14,121,57]),([w204,w2,w0,w3,w1,w4],[4,6,2,3,1,17,11,20,21,7,14]),([w189,w2,w0,w3,w1,w4],[4,7,2,3,1,5,17,9,6,57,54,56]),([w205,w2,w0,w3,w1,w4],[1,6,8,20,9,5,3,4,7,54,22,2,57,55,0]),([w190,w2,w0,w3,w1,w4],[1,7,9,8,2,3,4,6,57,54,11,22,53,0])]
noncomputable def s11_G5x8:=[([w9,w2,w156,w3,w1,w4],[7,4,27,9,16,5,6,15,12,11,54,0]),([w2,w37,w17,w3,w1,w4],[5,6,19,4,27,9,16,54,21]),([w7,w38,w2,w3,w1,w4],[21,1,5,10,8,4,7,2,57,11,3,9,53,0]),([w35,w2,w36,w0,w1,w4],[21,1,10,6,3,2,4,8,11,12,20,52,5,22,9,0]),([w7,w2,w115,w3,w1,w4],[1,5,8,9,2,7,3,4,11,6,22,53,54,0]),([w46,w2,w11,w3,w1,w4],[6,5,4,3,1,13,2,16,11,14,15,20,55,57,56,0])]
noncomputable def s11_G5x9:=[([w2,w0,w3,w166,w1,w4],[6,13,10,8,2,3,1,4,7,9,53,57]),([w7,w2,w95,w0,w1,w4],[2,21,1,9,8,4,3,11,7,6,5,22,53,56,119,0]),([w2,w0,w3,w119,w1,w4],[6,5,10,8,1,16,2,3,4,22,53,7,56,57,54,0]),([w6,w2,w65,w3,w1,w4],[6,4,7,21,1,5,2,3,16,22,20,14,15,53,57,74]),([w2,w273,w0,w3,w1,w4],[12,2,3,17,10,15,4,1,5,55,53]),([w9,w2,w0,w3,w59,w4],[10,8,4,1,3,7,6,11,5,23,24,12,9,53,60]),([w7,w2,w0,w3,w1,w334],[2,3,1,9,8,4,20,21,11,12,6,5,22,59]),([w7,w2,w0,w3,w59,w4],[3,1,10,4,21,6,5,11,7,22,24,8,13,9,60,53,0]),([w2,w0,w296,w3,w1,w4],[6,17,3,5,2,4,16,11,14,27,1,53,56,54,57]),([w31,w15,w0,w3,w1,w4],[7,2,4,10,1,21,5,3,6,8,9,18])]
noncomputable def s11_G5x10:=[([w7,w2,w0,w3,w123,w4],[2,3,1,9,8,4,11,12,6,5,22,54,53,55,0]),([w2,w0,w3,w316,w1,w4],[12,11,10,19,3,4,13,1,9,21,18,54,56]),([w31,w2,w0,w41,w4],[62,5,7,4,1,25,8,2,19,20,55,56,0])]
noncomputable def s11_G5x11:=[([w9,w2,w39,w0,w3,w4],[8,10,2,3,4,1,11,5,6,23,7,9]),([w9,w2,w0,w18,w23,w4],[4,1,9,2,10,7,6,11,5,23,31,32,30,16,53,0]),([w7,w2,w76,w0,w3,w4],[3,20,1,9,8,4,2,11,7,6,5,22,55,54,110,0]),([w100,w2,w64,w0,w3,w4],[2,1,9,8,3,4,20,6,11,7,21,51,5,22,0]),([w2,w13,w0,w3,w1,w33],[1,5,10,2,4,8,15,36,29,6,13,9,3,54,63,0]),([w7,w2,w39,w0,w3,w4],[21,20,1,9,8,5,4,11,3,7,2,6,22,89,0]),([w7,w2,w0,w18,w23,w4],[1,9,2,4,20,6,5,31,11,7,22,13,30,16,53,54,0]),([w24,w2,w65,w0,w3,w4],[6,1,21,10,3,2,4,16,15,54,11,5,22,55,56,53]),([w31,w2,w48,w0,w3,w4],[7,2,10,4,1,5,55]),([w2,w0,w161,w3,w1,w4],[6,19,8,5,2,4,18,12,17,27,1,53,56]),([w24,w75,w2,w0,w3,w4],[12,1,13,3,10,4,11,16,44,54,2,56,79,53]),([w88,w2,w0,w23,w4],[60,5,7,4,1,2,10,9,31,19,53,0]),([w57,w2,w0,w23,w4],[74,6,11,2,10,4,1,9,32,13,53,0])]
noncomputable def s11_G5x12:=[([w2,w13,w0,w3,w1,w99],[1,6,5,10,15,13,9,2,54,22,12,3]),([w10,w2,w113,w0,w1,w4],[7,3,8,4,1,5,12,53,2,56]),([w50,w12,w0,w3,w1,w4],[3,5,1,4,7,6,9,10,14,8,2,19,12,18,55]),([w42,w2,w0,w41,w4],[62,11,4,1,12,2,6,8,13,85,55,57,0]),([w42,w2,w48,w0,w3,w4],[4,1,10,2,15,3,8,13,44,12,79,55]),([w9,w143,w2,w0,w3,w4],[3,10,8,2,4,1,11,5,9,23,7,6]),([w101,w92,w2,w0,w3,w4],[2,4,10,1,3,6,7,11,5,54,23,0]),([w226,w9,w2,w0,w1,w4],[10,8,2,3,4,1,6,9,11,5,23,7]),([w213,w2,w0,w3,w4],[7,3,2,10,4,1,29,5,42,54,34,57,56]),([w16,w2,w65,w0,w3,w4],[2,1,21,6,3,10,4,20,16,54,11,5,22,55,0]),([w91,w2,w0,w3,w1,w4],[4,6,8,1,12,7,17,11,14,21,56,53]),([w16,w75,w2,w0,w3,w4],[7,2,1,9,13,3,4,16,54,12,0])]
noncomputable def s11_G5x13:=[([w19,w0,w3,w1,w33,w4],[7,2,1,13,16,19,4,17,8,10,6,12,11,3,56]),([w185,w2,w0,w3,w1,w4],[4,7,11,10,8,1,3,5,2,60]),([w2,w0,w164,w3,w1,w4],[5,2,9,3,8,4,1,19,6,54,57,0]),([w7,w2,w37,w3,w1,w4],[3,1,5,10,12,6,2,8,4,23,27,21,9,57,0]),([w20,w2,w13,w0,w3,w1],[16,5,2,9,13,6,3,15,55,8,11,29,7,54]),([w31,w2,w13,w0,w3,w1],[1,13,2,10,5,15,3,54,6,8,36,25,7,9]),([w56,w2,w30,w0,w1,w4],[6,1,20,8,2,3,4,16,14,11,5,22,56,53,54,55]),([w2,w147,w0,w3,w1,w4],[6,8,4,1,3,2,9,11,7,53,57]),([w2,w0,w301,w3,w1,w4],[7,10,8,2,3,1,4,5,6,9])]
noncomputable def s11_G5x14:=[([w202,w2,w0,w3,w1,w4],[1,10,8,6,2,3,4,11,19,7,9,53,55,61,0]),([w2,w11,w96,w3,w1,w4],[6,19,1,12,16,17,3,56,20,4]),([w232,w2,w0,w3,w1,w4],[4,6,10,8,1,3,2,11,5,9]),([w7,w2,w77,w0,w3,w1],[1,20,3,9,8,4,2,21,11,12,6,5,22,59]),([w72,w2,w13,w0,w3,w1],[2,9,6,1,8,3,11,21,28,7,5,90,54,0]),([w100,w2,w13,w0,w3,w1],[2,9,1,6,5,8,3,20,11,21,22,12,88,54,0]),([w200,w2,w13,w0,w3,w1],[6,5,2,9,15,1,8,3,11,7,47,13,58,90,54,0]),([w201,w2,w0,w3,w1,w4],[1,10,8,6,5,2,3,4,11,12,56,7,9,55,0]),([w20,w0,w49,w3,w1,w4],[5,9,2,1,13,16,6,4,15,8,7,54]),([w233,w2,w0,w3,w1,w4],[4,6,10,8,1,3,2,7,23,12,9,57,53])]
noncomputable def s11_G5x15:=[([w184,w2,w13,w0,w3,w1],[6,13,3,8,28,5,2,10,11,14,7,48,17,56,53]),([w29,w2,w0,w1,w23,w4],[11,15,4,1,17,2,20,13,18,53,55,54,0]),([w32,w2,w0,w1,w23,w4],[5,4,12,1,17,2,19,41,18,53,54,55,80,0]),([w56,w19,w2,w0,w1,w4],[7,1,13,2,8,4,16,11,45,3,56,54,81,55]),([w24,w2,w13,w0,w3,w1],[6,18,5,15,10,2,17,55,9,3,11,13,30,58,54,0]),([w135,w2,w0,w3,w1,w4],[12,18,15,10,1,7,14,9,5,4,55,54]),([w2,w0,w162,w3,w1,w4],[6,19,10,5,4,32,18,9,1,55,54]),([w16,w0,w49,w3,w1,w4],[5,1,2,18,12,9,19,53,3,54,55])]
noncomputable def s11_G5x16:=[([w7,w2,w0,w3,w322,w1],[2,3,1,9,8,4,20,21,11,7,6,5,22,59]),([w16,w2,w13,w0,w3,w1],[5,2,1,9,6,8,54,15,3,11,25,7,13,63,0]),([w129,w2,w0,w3,w1,w4],[18,7,14,10,1,19,12,9,26,4,55,54]),([w2,w64,w13,w0,w3,w1],[6,10,18,5,1,13,15,9,2,11,3]),([w2,w261,w13,w0,w3,w1],[6,10,5,15,13,9,2,1,11,8,7,46,3,54]),([w12,w0,w51,w3,w1,w4],[5,1,6,8,4,7,3,19,9,2,10,56,55]),([w2,w0,w3,w309,w1,w4],[7,11,19,20,4,13,18,17,21,27,1,57,53])]
noncomputable def s11_G5x17:=[([w235,w2,w0,w3,w1,w4],[12,18,6,10,1,7,8,14,3,23,9,4,53,56]),([w29,w2,w0,w8,w1,w4],[21,4,10,13,8,1,2,20,3,14,35,18,53,56]),([w32,w2,w0,w8,w1,w4],[5,3,8,4,12,1,18,53]),([w46,w2,w0,w3,w23,w4],[11,14,4,1,3,21,9,13,55,53,56,0]),([w50,w2,w0,w3,w23,w4],[5,4,1,7,3,9,19,42,55,56,53,78,0]),([w2,w13,w0,w3,w27,w1],[1,6,5,8,14,13,17,3,56,22,7,2]),([w222,w2,w0,w3,w1,w4],[5,1,6,10,8,4,7,14,15,12,9,18,53,55]),([w14,w20,w2,w0,w23,w4],[7,1,13,16,6,2,4,14,10,15,8,26,5,53,54,55]),([w14,w2,w17,w0,w23,w4],[1,7,16,6,9,15,5,17,14,10,12,21,4,53,0])]
noncomputable def s11_G5x18:=[([w9,w2,w0,w3,w170,w4],[10,3,8,4,1,7,6,11,5,23,14,12,9,53,0]),([w2,w13,w0,w3,w1,w23],[1,6,5,13,14,17,9,54,11,15,7,2,3,56,0]),([w50,w14,w0,w3,w1,w4],[6,3,7,1,16,19,5,2,8,10,12,4,55,56,0]),([w12,w19,w2,w0,w1,w4],[12,3,1,4,13,8,7,9,56,2,10,16,0]),([w174,w2,w13,w0,w3,w1],[6,13,2,10,28,5,3,8,11,15,12,47,9,54,55]),([w2,w265,w0,w3,w1,w4],[6,13,1,20,9,15,5,4,17,21,11]),([w14,w2,w13,w0,w3,w1],[16,5,3,17,13,6,2,14,53,10,11,26,7,56]),([w10,w2,w13,w0,w3,w1],[1,13,3,8,5,14,2,56,6,10,35,24,7,17]),([w12,w2,w30,w0,w1,w4],[3,1,20,6,2,8,4,21,16,11,5,22,56,53,0])]
noncomputable def s11_G5x19:=[([w6,w2,w113,w0,w1,w4],[4,8,3,1,2,14,10,13,45,7,81,53,56]),([w2,w13,w0,w3,w323,w1],[28,8,5,3,11,10,14,7,49,13,2,9,56,53,58,0]),([w240,w2,w0,w3,w1,w4],[4,6,10,3,17,1,2,11,12,55,57]),([w182,w2,w0,w3,w1,w4],[4,12,11,10,8,1,3,2,5,62]),([w84,w2,w11,w0,w1,w4],[8,1,5,10,12,4,2,6,16,41,25,56,53,80,54])]
noncomputable def s11_G5x20:=[([w206,w2,w0,w3,w1,w4],[5,1,6,8,4,7,14,3,9,20,56,55]),([w2,w36,w13,w0,w3,w1],[6,8,4,5,1,13,14,17,3,11,2]),([w2,w0,w3,w313,w1,w4],[6,19,5,4,2,17,18,12,8,7,1,53,55]),([w216,w2,w0,w3,w1,w4],[7,4,2,14,17,1,5,15,8,12,18,53,54]),([w56,w2,w13,w0,w3,w1],[6,4,5,14,8,3,9,53,2,17,11,13,30,58,54,0]),([w2,w0,w298,w3,w1,w4],[6,9,2,7,4,16,13,15,55,54,56]),([w2,w0,w157,w3,w1,w4],[7,2,9,14,8,3,4,1,5,53,55])]
noncomputable def s11_G5x21:=[([w6,w2,w0,w59,w4],[60,11,4,1,7,2,6,10,13,74,53,57,0]),([w10,w75,w0,w3,w1,w4],[7,3,19,1,16,11,12,2,22,10,13,8,4,62,53]),([w2,w257,w13,w0,w3,w1],[6,8,5,14,13,17,3,1,11,10,12,49,2,56]),([w2,w13,w0,w3,w1,w335],[28,10,5,2,11,8,15,12,46,13,9,3,54,55,58,0]),([w14,w0,w51,w3,w1,w4],[7,17,3,1,4,13,16,5,14,10,53,56]),([w10,w112,w0,w3,w1,w4],[12,3,4,1,8,5,20,2,6,10,17])]
noncomputable def s11_D5:=(BN (BN (BN (BN (BN (BL s11_G5x0) (BN (BL s11_G5x1) (BL s11_G5x2))) (BN (BN (BL s11_G5x3) (BL s11_G5x4)) (BL s11_G5x5))) (BN (BL s11_G5x6) (BL s11_G5x7))) (BN (BN (BN (BL s11_G5x8) (BL s11_G5x9)) (BN (BN (BL s11_G5x10) (BL s11_G5x11)) (BL s11_G5x12))) (BN (BN (BL s11_G5x13) (BL s11_G5x14)) (BN (BL s11_G5x15) (BL s11_G5x16))))) (BN (BN (BL s11_G5x17) (BL s11_G5x18)) (BN (BL s11_G5x19) (BN (BL s11_G5x20) (BL s11_G5x21)))))
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x1 : K true s11_T s11_t 4 s11_D4 s11_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x2 : K true s11_T s11_t 4 s11_D4 s11_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x3 : K true s11_T s11_t 4 s11_D4 s11_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x4 : K true s11_T s11_t 4 s11_D4 s11_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x5 : K true s11_T s11_t 4 s11_D4 s11_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x6 : K true s11_T s11_t 4 s11_D4 s11_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x7 : K true s11_T s11_t 4 s11_D4 s11_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x8 : K true s11_T s11_t 4 s11_D4 s11_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x9 : K true s11_T s11_t 4 s11_D4 s11_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x10 : K true s11_T s11_t 4 s11_D4 s11_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x11 : K true s11_T s11_t 4 s11_D4 s11_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x12 : K true s11_T s11_t 4 s11_D4 s11_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x13 : K true s11_T s11_t 4 s11_D4 s11_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x14 : K true s11_T s11_t 4 s11_D4 s11_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x15 : K true s11_T s11_t 4 s11_D4 s11_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x16 : K true s11_T s11_t 4 s11_D4 s11_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x17 : K true s11_T s11_t 4 s11_D4 s11_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x18 : K true s11_T s11_t 4 s11_D4 s11_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x19 : K true s11_T s11_t 4 s11_D4 s11_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x20 : K true s11_T s11_t 4 s11_D4 s11_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x21 : K true s11_T s11_t 4 s11_D4 s11_G5x21 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LN (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x0) (LN (LL s11_B s11_W s11_I4 s11_C5x1) (LL s11_B s11_W s11_I4 s11_C5x2))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x3) (LL s11_B s11_W s11_I4 s11_C5x4)) (LL s11_B s11_W s11_I4 s11_C5x5))) (LN (LL s11_B s11_W s11_I4 s11_C5x6) (LL s11_B s11_W s11_I4 s11_C5x7))) (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x8) (LL s11_B s11_W s11_I4 s11_C5x9)) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x10) (LL s11_B s11_W s11_I4 s11_C5x11)) (LL s11_B s11_W s11_I4 s11_C5x12))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x13) (LL s11_B s11_W s11_I4 s11_C5x14)) (LN (LL s11_B s11_W s11_I4 s11_C5x15) (LL s11_B s11_W s11_I4 s11_C5x16))))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x17) (LL s11_B s11_W s11_I4 s11_C5x18)) (LN (LL s11_B s11_W s11_I4 s11_C5x19) (LN (LL s11_B s11_W s11_I4 s11_C5x20) (LL s11_B s11_W s11_I4 s11_C5x21)))))
noncomputable def s11_G6x0:=[([w9,w20,w2,w0,w3,w1,w4],[2,9,4,16,7,3,6,55,54,11,5,15,8,23,29,12,57,0]),([w7,w20,w2,w0,w3,w1,w4],[2,1,9,5,3,13,16,6,20,4,11,7,8,22,29,67,54,55,0]),([w110,w2,w0,w3,w1,w4],[56,3,5,17,4,7,1,2,10,55,15,91,0]),([w31,w9,w2,w0,w3,w1,w4],[2,4,10,1,3,7,67,15,6,8,5,25,9,18,55,54,0]),([w31,w7,w2,w0,w3,w1,w4],[2,4,13,10,3,1,5,20,15,8,19,7,36,25,9,18,69,54,55,0]),([w2,w17,w0,w3,w33,w4],[54,2,9,19,15,4,16,7,8,5,17,3,55,1,21,57,77,0])]
noncomputable def s11_G6x1:=[([w72,w7,w2,w0,w3,w1,w4],[2,1,3,9,8,4,20,21,11,7,6,5,22,66,59,55,88,0]),([w100,w7,w2,w0,w3,w1,w4],[2,1,3,20,8,4,9,21,19,12,6,5,22,71,54,59,0]),([w2,w96,w0,w3,w1,w4],[54,6,2,19,10,3,17,4,1,7,66,53,56,55,0]),([w47,w2,w0,w3,w1,w4],[6,2,9,8,4,3,1,12,11,55,14,113,32,71,17,53,56,54,0]),([w2,w0,w51,w3,w1,w4],[7,2,9,3,17,4,1,5,19,55,104,66,53,56,0]),([w2,w112,w0,w3,w1,w4],[54,2,5,10,11,4,12,3,1,17,71,13,53,56,0]),([w2,w44,w0,w3,w1,w4],[56,6,3,17,11,2,10,4,1,12,55,83,0])]
noncomputable def s11_G6x2:=[([w7,w9,w2,w3,w1,w4],[2,3,1,9,17,4,12,7,5,6,13,14,57,20,21,59,15,18,0]),([w139,w9,w2,w0,w3,w1,w4],[2,9,1,3,4,16,7,6,8,11,5,23,15,12,67,55,0]),([w101,w9,w2,w0,w3,w1,w4],[2,4,10,1,3,7,6,8,19,13,23,15,12,9,18,69,54,0]),([w9,w2,w0,w18,w3,w1,w4],[4,16,2,3,7,6,31,32,11,5,53,1,23,12,9,17,56,55,54,0]),([w7,w2,w0,w18,w3,w1,w4],[1,6,5,31,13,16,3,2,11,7,53,22,4,9,17,56,55,54,0]),([w16,w2,w0,w3,w8,w1,w4],[7,1,18,12,10,8,14,19,53,56,3,5,26,6,38,2,9,4,55,54]),([w46,w2,w0,w3,w1,w4],[6,2,21,4,1,10,13,55,11,14,3,115,69,15,9,53,56,54,0]),([w20,w2,w0,w3,w33,w4],[54,2,7,9,16,13,4,8,29,17,44,34,5,3,55,21,1,75,0]),([w6,w2,w0,w3,w1,w33,w4],[4,1,8,15,13,2,7,17,5,20,56,19,29,6,43,3,18,54,53,0]),([w2,w65,w0,w3,w1,w4],[54,6,2,19,3,20,4,16,5,67,10,1,53,56,55,0]),([w50,w2,w0,w3,w1,w4],[7,2,3,4,10,1,5,19,55,103,67,9,53,56,54,0]),([w75,w2,w0,w3,w1,w4],[54,2,7,9,1,13,3,11,16,69,4,12,53,56,55,0]),([w88,w2,w0,w3,w1,w4],[7,10,8,4,2,3,1,5,31,55,99,53,19,57,0]),([w57,w2,w0,w3,w1,w4],[6,20,21,4,1,32,55,11,2,10,8,53,3,97,13,0])]
noncomputable def s11_G6x3:=[([w9,w2,w0,w3,w8,w1,w4],[3,4,8,1,10,12,7,14,18,19,5,26,2,9,70,53,56,64]),([w16,w9,w2,w0,w3,w1,w4],[2,1,18,9,7,12,8,6,3,11,5,23,25,66,55,54,0]),([w7,w2,w0,w3,w8,w1,w4],[3,1,5,10,8,18,21,14,56,19,7,53,35,26,6,4,13,2,9,57,0]),([w2,w0,w41,w1,w4],[56,6,5,8,4,19,55,1,12,2,80,18,54,0]),([w2,w48,w0,w3,w1,w4],[56,5,8,4,7,1,15,55,2,10,92,12,18,54,0]),([w2,w17,w0,w3,w8,w1,w4],[4,14,10,16,19,5,3,9,18,26,6,12,55,21,7,40,2,56,57,54,0]),([w42,w2,w0,w3,w8,w1,w4],[4,14,10,1,3,13,12,9,18,7,54,21,26,6,19,39,2,56,55,0]),([w43,w2,w0,w1,w4],[82,2,3,7,53,6,55,8,11,4,1,5,54,81,0])]
noncomputable def s11_G6x4:=[([w7,w2,w64,w0,w3,w1,w4],[2,1,9,18,21,6,5,15,13,20,11,7,22,3,54,55,117,0]),([w2,w11,w0,w1,w23,w4],[76,6,4,19,16,5,17,2,53,12,9,1,20,72,56,0]),([w92,w9,w2,w0,w3,w1,w4],[2,1,18,9,15,7,6,12,3,11,5,8,23,54,55,0]),([w24,w9,w2,w0,w3,w1,w4],[1,18,10,2,17,6,7,15,12,55,9,3,11,5,23,30,54,0]),([w7,w16,w2,w0,w3,w1,w4],[2,1,18,9,5,8,20,6,54,55,11,7,15,3,22,25,13,57,0]),([w24,w7,w2,w0,w3,w1,w4],[1,6,5,18,10,17,15,2,56,9,3,11,7,22,13,30,55,57,53,54,0]),([w20,w2,w0,w3,w8,w1,w4],[7,1,10,18,13,3,16,12,9,14,19,8,26,6,34,2,54,55,0]),([w31,w2,w0,w3,w8,w1,w4],[7,4,1,3,5,10,12,9,18,19,14,8,33,15,38,2,54,55,0])]
noncomputable def s11_G6x5:=[([w2,w30,w0,w3,w1,w4],[56,6,3,19,2,21,4,16,5,65,8,1,55,54,53,0]),([w2,w11,w0,w3,w1,w33,w4],[4,16,2,5,15,8,19,17,29,6,1,7,20,53,27,12,3,54,57,56,0]),([w56,w6,w2,w0,w1,w4],[56,11,7,13,4,1,8,14,3,2,9,15,53,20,18,57,55,0]),([w93,w9,w2,w0,w3,w1,w4],[3,17,1,4,2,16,7,6,10,11,5,23,14,12,65,53,0]),([w60,w9,w2,w0,w3,w1,w4],[3,4,1,8,2,7,6,10,19,13,23,14,12,17,68,56,0]),([w12,w2,w0,w3,w1,w33,w4],[5,1,4,7,8,10,15,19,2,55,54,37,29,6,12,9,3,18,53,56]),([w29,w2,w0,w3,w1,w4],[6,20,3,4,1,8,13,68,14,53,93,15,17,18,55,54,56,0]),([w32,w2,w0,w3,w1,w4],[7,2,3,4,8,1,5,19,53,107,65,12,17,18,55,54,56,0]),([w19,w2,w0,w3,w1,w4],[56,3,17,7,13,2,1,11,16,68,4,55,54,53,0])]
noncomputable def s11_G6x6:=[([w12,w16,w2,w0,w3,w1,w4],[5,1,4,8,7,10,12,18,6,53,14,2,15,56,3,24,25,9,54,55]),([w31,w6,w2,w0,w3,w1,w4],[4,1,3,15,7,2,13,60,6,8,5,20,25,43,54,57,53,55,0]),([w58,w7,w2,w0,w3,w1,w4],[3,1,2,9,8,4,21,20,11,12,6,5,22,64,86,53,0]),([w35,w7,w2,w0,w3,w1,w4],[3,1,2,21,9,4,8,20,19,7,6,5,22,70,56,59,0]),([w10,w12,w2,w0,w1,w4],[56,5,8,4,1,7,3,20,24,53,10,41,37,12,9,2,18,62,0]),([w2,w0,w3,w80,w1,w4],[7,10,8,4,2,3,1,5,31,55,100,53,19,9,57,0]),([w2,w0,w3,w8,w1,w33,w4],[7,4,12,18,10,19,8,1,5,33,15,34,14,2,9,53,56,3,55,54]),([w2,w37,w0,w3,w1,w4],[56,6,3,19,8,2,9,4,1,12,64,18,55,54,53,0]),([w2,w15,w0,w3,w1,w4],[56,3,5,8,11,4,7,1,2,9,70,13,18,55,54,0]),([w14,w2,w0,w8,w1,w4],[56,3,12,16,13,18,8,10,26,9,53,7,45,33,2,4,20,73,0]),([w2,w0,w3,w59,w4],[54,6,5,10,4,1,7,19,53,3,78,56,0])]
noncomputable def s11_G6x7:=[([w12,w9,w2,w0,w3,w1,w4],[3,1,4,8,10,12,7,6,2,11,5,23,24,9,64,53,56,0]),([w9,w2,w0,w3,w1,w33,w4],[2,9,4,1,8,7,12,15,19,5,29,3,18,71,55,54,66]),([w7,w2,w0,w3,w1,w33,w4],[2,1,9,5,8,4,20,15,54,19,7,55,36,29,6,13,3,18,57,0]),([w31,w24,w2,w0,w3,w4],[54,5,15,19,4,1,10,3,12,2,55,17,7,8,21,53,0]),([w42,w16,w2,w0,w3,w4],[54,20,11,12,13,4,1,3,14,55,8,10,2,21,17,57,85,0]),([w2,w39,w0,w3,w4],[89,2,3,6,7,55,5,53,10,4,1,11,56,79,12,0]),([w12,w2,w17,w0,w3,w1,w4],[1,5,3,4,7,6,10,16,9,14,55,2,24,15,12,21,40,53,54,0]),([w2,w0,w18,w23,w4],[54,6,5,19,4,53,1,9,7,2,10,13,30,16,96,0])]
noncomputable def s11_G6x8:=[([w9,w2,w0,w3,w1,w171,w4],[2,9,4,1,8,7,6,15,12,19,13,23,3,18,54,55,0]),([w31,w16,w2,w0,w3,w4],[54,5,10,4,1,12,2,21,25,55,8,42,38,7,17,3,60,0]),([w42,w24,w2,w0,w3,w4],[54,11,12,13,4,1,10,15,3,2,55,17,14,21,53,57,0]),([w2,w113,w0,w3,w1,w4],[54,7,10,4,14,12,3,1,8,53,5,18,95,56,0]),([w7,w2,w0,w3,w1,w99,w4],[2,1,9,18,21,6,5,15,13,20,19,12,22,3,54,55,0]),([w12,w20,w2,w0,w3,w1,w4],[5,1,4,3,7,10,13,16,9,6,14,2,15,8,24,29,55,54,0])]
noncomputable def s11_G6x9:=[([w2,w13,w0,w3,w1],[63,2,3,9,17,28,5,14,15,13,7,56,53,55,54,59,0]),([w7,w2,w13,w0,w3,w1],[2,3,9,17,4,1,6,5,63,20,21,14,15,18,13,58,0]),([w84,w2,w0,w3,w1,w4],[54,5,10,7,1,4,8,6,56,11,18,57,53,55,0]),([w2,w156,w0,w3,w1,w4],[56,6,3,19,17,2,9,4,16,5,54,72,0]),([w20,w2,w11,w0,w3,w1,w4],[1,5,16,6,3,2,14,12,15,53,8,29,7,20,27,4,55,57,56,54,0]),([w31,w2,w11,w0,w3,w1,w4],[4,12,2,16,5,15,3,1,19,76,6,8,25,7,20,27,53,56,55,0]),([w2,w0,w49,w3,w1,w4],[12,2,9,3,4,8,1,5,19,53,108,64,18,55,54,0]),([w38,w2,w0,w3,w1,w4],[6,10,3,4,2,8,1,7,11,53,15,120,32,9,70,18,55,54,56,0]),([w6,w20,w2,w0,w3,w1,w4],[4,6,3,1,7,2,13,16,11,75,5,20,15,8,29,43,55,54,53,0]),([w2,w115,w0,w3,w1,w4],[54,6,2,9,11,3,8,4,1,7,53,84,0])]
noncomputable def s11_G6x10:=[([w31,w12,w2,w0,w3,w1,w4],[7,4,1,5,3,10,9,15,6,8,19,2,37,25,12,18,55,54,0]),([w16,w2,w11,w0,w3,w1,w4],[1,5,2,18,12,6,8,16,17,15,53,3,14,25,7,20,27,55,56,0]),([w6,w16,w2,w0,w3,w1,w4],[4,6,8,1,7,2,11,32,18,17,56,5,20,15,3,14,25,43,55,53,0]),([w7,w12,w2,w0,w3,w1,w4],[3,1,4,5,10,8,21,6,56,53,11,7,14,2,22,24,13,9,57,0]),([w42,w12,w2,w0,w3,w1,w4],[4,1,3,12,6,10,11,32,9,54,7,21,14,2,24,15,39,18,53,55,0])]
noncomputable def s11_G6x11:=[([w9,w2,w0,w3,w69,w1,w4],[3,4,8,1,10,7,6,14,12,18,19,13,23,2,9,56,53,0]),([w14,w2,w0,w1,w23,w4],[73,5,16,6,4,13,17,7,2,53,11,9,10,20,1,56,0]),([w20,w2,w0,w3,w23,w4],[75,5,16,6,1,13,9,7,4,55,11,3,17,8,21,54,0]),([w14,w20,w2,w0,w3,w1,w4],[7,1,13,16,2,3,6,4,53,14,10,15,56,8,26,29,5,54,55,0]),([w10,w20,w2,w0,w3,w1,w4],[7,4,1,3,5,2,13,16,14,75,53,6,10,19,8,24,34,55,54]),([w10,w16,w2,w0,w3,w1,w4],[7,4,1,8,5,2,12,18,17,14,6,10,19,3,24,38,53,56,0]),([w10,w9,w2,w0,w3,w1,w4],[3,4,1,8,2,7,65,14,6,10,5,24,17,53,56,0]),([w10,w7,w2,w0,w3,w1,w4],[3,4,1,8,2,13,5,21,14,10,19,7,35,24,17,68,56,53,0]),([w2,w17,w0,w3,w23,w4],[77,6,4,19,1,5,9,55,7,3,17,21,16,72,54,0]),([w7,w2,w36,w0,w3,w1,w4],[3,1,17,4,20,6,5,14,13,21,11,12,22,2,56,53,118,0]),([w14,w2,w17,w0,w3,w1,w4],[1,7,16,6,2,3,15,5,14,53,10,26,12,21,40,4,55,57,54,56,0]),([w10,w2,w17,w0,w3,w1,w4],[4,7,3,1,5,14,2,19,16,77,6,10,24,12,21,40,55,54,53,0])]
noncomputable def s11_G6x12:=[([w2,w11,w0,w8,w1,w4],[56,3,19,14,4,12,16,10,5,8,9,2,53,20,58,76,0]),([w85,w9,w2,w0,w3,w1,w4],[3,1,4,8,10,14,12,6,7,2,11,5,23,9,56,53,0])]
noncomputable def s11_G6x13:=[([w16,w14,w2,w0,w3,w1,w4],[7,1,18,2,13,8,12,16,17,6,15,3,14,10,26,25,53,56,0]),([w9,w2,w0,w3,w1,w23,w4],[4,1,17,9,7,6,14,12,11,5,56,23,15,2,3,18,53,55,54,57,0]),([w56,w9,w2,w0,w3,w1,w4],[1,4,8,3,9,6,12,14,7,53,2,17,11,5,23,30,56,0]),([w7,w2,w0,w3,w1,w23,w4],[1,6,5,13,4,17,14,9,56,11,7,22,15,2,3,18,53,55,54,0]),([w56,w7,w2,w0,w3,w1,w4],[1,6,5,4,8,9,14,3,54,2,17,11,7,22,13,30,53,57,56,55,0]),([w14,w2,w0,w3,w1,w33,w4],[7,1,13,2,4,8,16,17,15,19,10,33,29,6,5,3,56,53,0]),([w10,w2,w0,w3,w1,w33,w4],[7,4,1,5,8,2,17,19,15,10,37,34,14,12,3,18,56,53,0]),([w7,w2,w0,w3,w27,w1,w4],[3,1,17,4,20,6,5,14,13,21,19,7,22,2,56,53,0])]
noncomputable def s11_G6x14:=[([w250,w2,w0,w3,w1,w4],[54,2,7,9,1,13,3,17,6,4,56,16,11,57,0]),([w9,w14,w2,w0,w3,w1,w4],[3,17,4,1,7,2,16,6,53,56,11,5,14,10,23,26,12,57,0]),([w7,w14,w2,w0,w3,w1,w4],[3,1,17,5,2,4,13,21,16,6,11,7,10,22,26,65,56,53,0]),([w249,w2,w0,w3,w1,w4],[54,2,7,5,9,4,3,1,8,14,53,94,0]),([w31,w14,w2,w0,w3,w1,w4],[7,4,1,3,5,2,13,16,15,73,55,6,8,19,10,33,25,53,56]),([w31,w10,w2,w0,w3,w1,w4],[7,4,1,5,3,2,19,60,53,14,8,15,10,37,38,12,54,55]),([w6,w12,w2,w0,w1,w4],[56,21,11,7,13,4,1,2,15,53,10,8,3,20,9,18,57,74,0]),([w42,w14,w2,w0,w3,w1,w4],[4,6,2,16,12,3,13,1,11,73,7,21,14,10,26,39,53,56,55,0]),([w42,w10,w2,w0,w3,w1,w4],[4,1,3,12,14,2,13,62,7,21,6,10,24,39,18,56,53,57,55,0]),([w56,w10,w2,w0,w1,w4],[56,5,14,19,4,1,8,7,3,2,20,9,12,53,10,18,55,0])]
noncomputable def s11_D6:=(BN (BN (BN (BN (BN (BL s11_G6x0) (BN (BL s11_G6x1) (BL s11_G6x2))) (BN (BL s11_G6x3) (BL s11_G6x4))) (BL s11_G6x5)) (BN (BN (BL s11_G6x6) (BN (BL s11_G6x7) (BL s11_G6x8))) (BN (BL s11_G6x9) (BL s11_G6x10)))) (BN (BL s11_G6x11) (BN (BL s11_G6x12) (BN (BL s11_G6x13) (BL s11_G6x14)))))
set_option maxHeartbeats 0 in theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x1 : K true s11_T s11_t 5 s11_D5 s11_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x2 : K true s11_T s11_t 5 s11_D5 s11_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x3 : K true s11_T s11_t 5 s11_D5 s11_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x4 : K true s11_T s11_t 5 s11_D5 s11_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x5 : K true s11_T s11_t 5 s11_D5 s11_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x6 : K true s11_T s11_t 5 s11_D5 s11_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x7 : K true s11_T s11_t 5 s11_D5 s11_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x8 : K true s11_T s11_t 5 s11_D5 s11_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x9 : K true s11_T s11_t 5 s11_D5 s11_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x10 : K true s11_T s11_t 5 s11_D5 s11_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x11 : K true s11_T s11_t 5 s11_D5 s11_G6x11 = true := rfl
theorem s11_C6x12 : K true s11_T s11_t 5 s11_D5 s11_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x13 : K true s11_T s11_t 5 s11_D5 s11_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x14 : K true s11_T s11_t 5 s11_D5 s11_G6x14 = true := rfl
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LN (LN (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x0) (LN (LL s11_B s11_W s11_I5 s11_C6x1) (LL s11_B s11_W s11_I5 s11_C6x2))) (LN (LL s11_B s11_W s11_I5 s11_C6x3) (LL s11_B s11_W s11_I5 s11_C6x4))) (LL s11_B s11_W s11_I5 s11_C6x5)) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x6) (LN (LL s11_B s11_W s11_I5 s11_C6x7) (LL s11_B s11_W s11_I5 s11_C6x8))) (LN (LL s11_B s11_W s11_I5 s11_C6x9) (LL s11_B s11_W s11_I5 s11_C6x10)))) (LN (LL s11_B s11_W s11_I5 s11_C6x11) (LN (LL s11_B s11_W s11_I5 s11_C6x12) (LN (LL s11_B s11_W s11_I5 s11_C6x13) (LL s11_B s11_W s11_I5 s11_C6x14)))))
noncomputable def s11_G7x0:=[([w20,w2,w0,w3,w1,w4],[55,13,9,16,2,114,6,3,7,4,69,14,5,8,29,1,54,56,53,0]),([w31,w2,w0,w3,w1,w4],[54,5,10,4,1,7,2,3,15,19,67,8,25,18,55,56,53,0]),([w2,w0,w3,w8,w1,w4],[56,3,12,4,5,8,1,14,19,10,18,64,26,2,9,53,55,54,0]),([w24,w2,w0,w3,w1,w4],[56,15,12,18,55,11,2,10,1,5,17,83,30,54,53,0]),([w2,w17,w0,w3,w1,w4],[55,19,9,16,6,57,2,102,3,7,5,4,1,54,56,53,0]),([w42,w2,w0,w3,w1,w4],[54,11,20,57,4,14,1,3,12,13,10,18,55,56,53,0]),([w9,w2,w0,w3,w1,w4],[2,9,3,17,4,1,57,106,6,14,15,12,7,5,18,53,56,55,54,0]),([w7,w2,w0,w3,w1,w4],[2,112,3,57,6,4,9,17,20,21,1,14,15,5,13,7,18,53,56,55,54,0]),([w2,w0,w18,w3,w1,w4],[53,19,13,16,55,98,6,4,7,10,2,8,3,101,54,56,0]),([w16,w2,w0,w3,w1,w4],[55,12,18,9,2,109,6,8,11,1,5,14,7,71,3,25,17,4,54,56,53,0])]
noncomputable def s11_G7x1:=[([w2,w0,w3,w1,w33,w4],[54,2,7,4,5,1,10,8,15,19,66,29,17,3,18,55,53,56,0]),([w6,w2,w0,w3,w1,w4],[56,11,21,57,4,1,15,7,13,2,8,18,53,54,55,0]),([w12,w2,w0,w3,w1,w4],[53,7,4,116,6,3,8,10,11,1,5,15,12,9,70,2,24,18,56,54,55,0]),([w2,w11,w0,w3,w1,w4],[53,19,17,16,6,57,3,4,105,2,12,5,56,54,55,0])]
noncomputable def s11_G7x2:=[([w56,w2,w0,w3,w1,w4],[54,14,7,4,53,11,3,8,1,5,9,84,30,55,56,0]),([w14,w2,w0,w3,w1,w4],[53,13,17,16,3,4,111,7,6,2,68,15,10,26,56,54,55,0]),([w10,w2,w0,w3,w1,w4],[56,5,8,4,1,3,12,14,19,2,65,10,24,18,53,54,55,0]),([w2,w0,w3,w1,w23,w4],[56,6,5,54,4,1,7,72,9,17,18,53,55,0])]
noncomputable def s11_D7:=(BN (BN (BL s11_G7x0) (BL s11_G7x1)) (BL s11_G7x2))
set_option maxHeartbeats 0 in theorem s11_C7x0 : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x1 : K true s11_T s11_t 6 s11_D6 s11_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x2 : K true s11_T s11_t 6 s11_D6 s11_G7x2 = true := rfl
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LN (LN (LL s11_B s11_W s11_I6 s11_C7x0) (LL s11_B s11_W s11_I6 s11_C7x1)) (LL s11_B s11_W s11_I6 s11_C7x2))
noncomputable def s11_G8x0:=[([w2,w0,w3,w1,w4],[6,61,2,3,9,17,7,5,4,1,57,14,15,12,18,0])]
noncomputable def s11_D8:=(BL s11_G8x0)
theorem s11_C8x0 : K true s11_T s11_t 7 s11_D7 s11_G8x0 = true := rfl
theorem s11_I8 : LevelNT true s11_T 8 s11_D8 := (LL s11_B s11_W s11_I7 s11_C8x0)
theorem s11_L : LowN true s11_R s11_T 9 := lowSearchT s11_B s11_I8 48 (rfl)
def s12_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,8,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D0 : BTree StP := BL []
theorem s12_I0 : LevelNT true s12_T 0 s12_D0 := levelEmpty
noncomputable def s12_G1x0:=[([w2,w11],[1,3,2])]
noncomputable def s12_D1:=(BL s12_G1x0)
theorem s12_C1x0 : K true s12_T s12_t 0 s12_D0 s12_G1x0 = true := rfl
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := (LL s12_B s12_W s12_I0 s12_C1x0)
noncomputable def s12_G2x0:=[([w2,w11,w3],[1,6,3,2,5]),([w6,w2,w0],[1,4,0]),([w45,w2,w3],[1,6,0]),([w2,w11],[1,8,2,3]),([w2,w11,w0],[1,4,7,5,2])]
noncomputable def s12_D2:=(BL s12_G2x0)
set_option maxHeartbeats 0 in theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0:=[([w2,w0,w3],[1,2,5,4,6,3,7,0])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 63 (rfl)
def s13_T : Nat := 0xa8cca8cca8cca8cca8cca8cca8cca8cc
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,6,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (2,0)) (RL (6,4))) (RL (13,12))) (RN (RN (RL (11,10)) (RL (2,10))) (RL (13,5)))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w2,w0,w3,w1],[1,2,4,6,3,5])]
noncomputable def s13_D3:=(BL s13_G3x0)
theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 5 (rfl)
def s14_T : Nat := 0x88f088f088f088f088f088f088f088f0
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s14_B s2_B s2_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0:=[([w2,w0,w3,w1],[1])]
noncomputable def s14_D3:=(BL s14_G3x0)
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 5 (rfl)
def s15_T : Nat := 0xaaceaaceaaceaaceaaceaaceaaceaace
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  intro s hs; cases hs
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s15_t : Tabs := (0,8,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RL (1,0)) (RL (2,4))) (RN (RL (2,0)) (RL (13,5)))) (RN (RN (RL (6,5)) (RL (1,5))) (RN (RL (13,12)) (RL (2,10))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w2,w0,w3,w1],[1,3,4,6,7,8,2,5])]
noncomputable def s15_D3:=(BL s15_G3x0)
theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearchT s15_B s15_I3 5 (rfl)
def s16_T : Nat := 0x6aeaff0a6aeaff0a6aeaff0a6aeaff0a
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,1,5),(3,0,8),(4,5,21)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[3,4,0,1]),(0xcccccccccccccccccccccccccccccccc,7,[0,2,3,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[3,4,1]),(0xcccc0000cccc0000cccc0000cccc0000,4,[0,2,3]),(0xff000000ff000000ff000000ff000000,4,[0,1,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[4,0,1,2]),(0x55555555555555555555555555555555,4,[1,2,3,4]),(0x33333333333333333333333333333333,4,[0,3,2,4]),(0xf0f00000f0f00000f0f00000f0f00000,4,[0,1,3])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s16_B s10_B s10_L rfl,mkSlice (w:=2) s16_B s3_B s3_L rfl,mkSlice (w:=5) s16_B s1_B s1_L rfl,mkSlice (w:=18) s16_B s1_B s1_L rfl,mkSlice (w:=24) s16_B s12_B s12_L rfl,mkSlice (w:=0) s16_B s13_B s13_L rfl,mkSlice (w:=0) s16_B s14_B s14_L rfl,mkSlice (w:=0) s16_B s15_B s15_L rfl,mkSlice (w:=20) s16_B s1_B s1_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(0,2,3),(0,4,0)]))) (RL (1,[(2,0,2)]))) (RN (RN (RL (3,[(0,0,2)])) (RL (1,[(1,0,2)]))) (RL (0,[(0,0,1)])))) (RN (RN (RN (RL (7,[])) (RL (0,[(0,0,2),(3,4,1),(0,1,3)]))) (RL (0,[(0,1,3),(0,2,4)]))) (RN (RN (RL (8,[])) (RL (0,[(0,1,2),(3,4,0)]))) (RL (0,[(3,0,1),(3,4,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(0,0,2),(3,4,3)]))) (RL (0,[(1,0,1)]))) (RN (RN (RL (1,[(0,0,2)])) (RL (0,[(3,0,2)]))) (RL (0,[(1,0,1),(0,4,2)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,1),(0,0,2)]))) (RL (0,[(0,1,3),(0,0,4)]))) (RN (RN (RL (0,[(2,0,1),(3,4,2)])) (RL (0,[(3,1,2),(3,4,3)]))) (RL (0,[(2,0,1),(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,1),(0,4,2)]))) (RL (1,[(3,2,3)]))) (RN (RN (RL (0,[])) (RL (0,[(3,0,2),(3,4,3)]))) (RL (0,[(3,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,1,3),(0,0,2)]))) (RL (0,[(0,1,3)]))) (RN (RN (RL (1,[(3,0,3)])) (RL (0,[(0,1,3),(0,1,2)]))) (RL (0,[(2,0,1),(3,4,3)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(0,0,2),(3,4,1)]))) (RL (1,[(3,0,3),(3,4,2)]))) (RN (RN (RL (1,[(0,0,3)])) (RL (0,[(0,1,2)]))) (RL (0,[(1,0,1),(0,4,3)])))) (RN (RN (RN (RL (2,[(0,1,2)])) (RL (0,[(3,1,2)]))) (RL (1,[(0,2,3)]))) (RN (RL (1,[(3,0,2)])) (RL (0,[(0,0,2)])))))))
def s16_t : Tabs := (47,28,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RL (1,5)) (RL (30,28))) (RN (RL (22,6)) (RL (9,0)))) (RN (RN (RL (21,5)) (RL (27,26))) (RL (10,24)))) (RN (RN (RN (RL (22,18)) (RL (29,5))) (RN (RL (13,5)) (RL (17,0)))) (RN (RN (RL (29,31)) (RL (10,2))) (RL (8,24))))) (RN (RN (RN (RN (RL (1,0)) (RL (8,16))) (RN (RL (27,31)) (RL (1,16)))) (RN (RN (RL (22,20)) (RL (21,20))) (RL (19,18)))) (RN (RN (RN (RL (8,0)) (RL (30,26))) (RN (RL (23,31)) (RL (10,26)))) (RN (RN (RL (15,31)) (RL (12,5))) (RL (25,24)))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w73,w87,w2,w34,w3],[7,1,2,6,3,10,29])]
noncomputable def s16_D4:=(BL s16_G4x0)
theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
noncomputable def s16_G5x0:=[([w2,w151,w34,w3,w1,w4],[2,1,10,16,6,7,5,13,3,8,33]),([w73,w2,w34,w3,w1],[7,5,1,4,2,13,3,11,14,29,22,32,37,65,35,0]),([w2,w151,w34,w3,w4],[37,1,4,2,6,3,13,5,10,22,7,11,16,8,33]),([w191,w2,w34,w3,w1,w4],[3,4,1,13,5,11,17,33,21,9,31,35]),([w87,w2,w34,w3,w4],[37,1,4,2,36,7,3,10,5,6,8,29,0]),([w73,w87,w2,w0,w3,w4],[7,1,2,3,6,29,10,8,35,0]),([w214,w20,w2,w0,w3,w4],[7,1,18,8,6,3,29,10]),([w73,w20,w2,w34,w3,w1],[7,1,5,10,2,4,3,29,35,11,32]),([w221,w2,w34,w3,w1,w4],[3,14,5,13,16,20,1,12,33,9,31])]
noncomputable def s16_D5:=(BL s16_G5x0)
set_option maxHeartbeats 0 in theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_C5x0)
noncomputable def s16_G6x0:=[([w247,w2,w0,w3,w1,w4],[29,1,6,2,7,10,9,62,61,5,4,3,12,35,8,18]),([w87,w2,w0,w3,w1,w4],[29,1,6,30,8,5,7,10,2,35,14,3,34,33]),([w2,w0,w304,w1,w4],[30,31,2,1,6,5,8,29,38]),([w2,w65,w3,w1,w4],[29,1,2,70,11,21,5,3,8,45,32]),([w252,w0,w3,w1,w4],[30,29,2,1,5,8,6,31,38]),([w146,w0,w3,w1,w4],[31,2,1,4,29,43,5,9,7,12,6,32]),([w146,w2,w0,w3,w1,w4],[29,1,32,7,12,5,4,31,43,9]),([w2,w281,w3,w1,w4],[31,2,1,4,29,58,9,5,3,11,32,30]),([w2,w0,w303,w1,w4],[31,2,4,1,41,29,9,5,6,7,12,32]),([w136,w2,w0,w3,w1,w4],[29,1,20,17,2,5,7,12,73,35,14,9,19,34,33,32,30])]
noncomputable def s16_G6x1:=[([w137,w2,w34,w3,w1,w4],[36,4,31,1,3,29,2,13,6,8,0]),([w2,w282,w3,w1,w4],[31,2,1,4,29,75,32,34,36]),([w203,w2,w34,w3,w1,w4],[36,4,31,1,3,2,16,8,10,5,13,33,29,40,0])]
noncomputable def s16_G6x2:=[([w2,w279,w34,w3,w1,w4],[21,3,2,29,1,51,33,4,31,11,13,5,10,9,36,46,0]),([w109,w2,w34,w3,w1,w4],[10,12,4,31,3,2,33,13,5,16,49,9,42,29,0]),([w124,w20,w2,w0,w3,w4],[37,1,7,23,2,59,9,6,10,5,30,4,8,29,19,3,35]),([w87,w2,w0,w3,w4],[30,4,48,2,1,5,3,8,29,6,7,10,9,35,0]),([w2,w284,w3,w1,w4],[31,2,1,4,29,56,15,3,11,5,32,30,34]),([w2,w283,w3,w1,w4],[31,30,4,2,1,6,29,3,34]),([w16,w2,w34,w3,w1,w4],[36,29,1,20,17,13,11,12,2,4,14,8,33,31,44]),([w2,w0,w3,w333,w4],[30,29,2,1,4,3,5,8,21,34]),([w20,w2,w34,w3,w1,w4],[29,1,7,2,10,5,66,14,13,35,3,11,4,37,8,33,36,32,39,0])]
noncomputable def s16_G6x3:=[([w73,w20,w2,w0,w3,w1,w4],[7,1,6,3,8,29,35,10,11,2,0]),([w2,w253,w0,w3,w1,w4],[29,1,6,30,3,4,12,17,15,28,2,14,33,34]),([w20,w2,w0,w3,w4,w172],[37,1,6,18,8,67,7,4,3,10,29,11,23,30,35,0]),([w73,w2,w0,w3,w1,w4],[29,1,6,3,2,7,4,8,64,63,11,32,19,30,0]),([w248,w2,w0,w3,w1,w4],[29,1,32,7,8,4,57,14,3,23,15,22,9,34,33,30]),([w136,w111,w2,w0,w3,w1,w4],[6,3,2,9,15,7,10,29,17,20,5,1,32]),([w251,w2,w0,w3,w1,w4],[29,1,6,32,8,10,7,55,31,2,13,4,30]),([w111,w2,w34,w3,w1,w4],[31,4,1,12,2,10,74,29,36,32,3,9])]
noncomputable def s16_D6:=(BN (BN (BN (BL s16_G6x0) (BL s16_G6x1)) (BL s16_G6x2)) (BL s16_G6x3))
set_option maxHeartbeats 0 in theorem s16_C6x0 : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x1 : K true s16_T s16_t 5 s16_D5 s16_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x2 : K true s16_T s16_t 5 s16_D5 s16_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x3 : K true s16_T s16_t 5 s16_D5 s16_G6x3 = true := rfl
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x0) (LL s16_B s16_W s16_I5 s16_C6x1)) (LL s16_B s16_W s16_I5 s16_C6x2)) (LL s16_B s16_W s16_I5 s16_C6x3))
noncomputable def s16_G7x0:=[([w20,w2,w0,w3,w1,w4],[6,3,5,39,60,8,29,2,4,1,7,9,30,10,24,32,0]),([w31,w2,w0,w3,w1,w4],[29,1,45,5,71,8,6,7,3,4,9,2,25,30,39,0]),([w2,w0,w3,w1,w33,w4],[30,29,3,9,6,1,69,24,2,11,12,5,4]),([w2,w0,w3,w331,w1,w4],[29,2,1,6,52,53,5,4,7,3,11,9,8,18,30,31,0]),([w137,w2,w0,w3,w1,w4],[30,6,4,1,42,3,5,29,2,12,8,9,27,40,0]),([w2,w34,w3,w1,w4],[2,50,4,13,31,6,7,5,1,16,3,11,29,34,0]),([w124,w2,w0,w3,w1,w4],[29,2,1,31,41,9,6,5,4,8,7,3,12,19,30,34,38,0]),([w16,w2,w0,w3,w1,w4],[30,15,17,3,44,20,1,11,2,12,29,4,25,6,35,39,0]),([w2,w0,w3,w1,w4,w336],[31,30,4,1,6,29,3,26,2,5,8,9,34,38,0])]
noncomputable def s16_G7x1:=[([w175,w2,w0,w3,w1,w4],[29,14,6,3,1,46,15,54,2,4,5,7,11,8,19,30,41,0]),([w111,w2,w0,w3,w1,w4],[6,3,4,12,40,72,29,2,15,7,10,30,9,1,26,32,0]),([w173,w2,w0,w3,w1,w4],[29,1,31,11,68,9,6,7,3,4,2,27,13,40,30,0]),([w2,w0,w3,w1,w4,w172],[29,2,1,31,47,15,6,8,7,3,12,18,4,5,30,34,0])]
noncomputable def s16_D7:=(BN (BL s16_G7x0) (BL s16_G7x1))
set_option maxHeartbeats 0 in theorem s16_C7x0 : K true s16_T s16_t 6 s16_D6 s16_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C7x1 : K true s16_T s16_t 6 s16_D6 s16_G7x1 = true := rfl
theorem s16_I7 : LevelNT true s16_T 7 s16_D7 := (LN (LL s16_B s16_W s16_I6 s16_C7x0) (LL s16_B s16_W s16_I6 s16_C7x1))
noncomputable def s16_G8x0:=[([w2,w0,w3,w1,w4],[2,34,1,4,5,12,38,16,6,3,7,9,8,10,0])]
noncomputable def s16_D8:=(BL s16_G8x0)
theorem s16_C8x0 : K true s16_T s16_t 7 s16_D7 s16_G8x0 = true := rfl
theorem s16_I8 : LevelNT true s16_T 8 s16_D8 := (LL s16_B s16_W s16_I7 s16_C8x0)
theorem s16_L : LowN true s16_R s16_T 9 := lowSearchT s16_B s16_I8 48 (rfl)
def s17_T : Nat := 0x6aeaffea6aeaffea6aeaffea6aeaffea
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s17_B s4_B s4_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D5 : BTree StP := BL []
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := levelEmpty
noncomputable def s17_G6x0:=[([w2,w0,w3,w1,w4],[1])]
noncomputable def s17_D6:=(BL s17_G6x0)
theorem s17_C6x0 : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := rfl
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LL s17_B s17_W s17_I5 s17_C6x0)
theorem s17_L : LowN true s17_R s17_T 7 := lowSearchT s17_B s17_I6 48 (rfl)
def s18_T : Nat := 0xaaeefeeeaaeefeeeaaeefeeeaaeefeee
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,10,26)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  intro s hs; cases hs
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s18_t : Tabs := (0,13,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (1,0)) (RL (12,8))) (RN (RL (1,8)) (RL (18,26)))) (RN (RN (RL (2,0)) (RL (12,24))) (RL (2,4)))) (RN (RN (RN (RL (25,26)) (RL (12,4))) (RL (1,16))) (RN (RN (RL (1,4)) (RL (10,26))) (RL (18,16))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0:=[([w2,w0,w3,w1,w4],[1,3,9,10,12,13,2,4,5,6,7,8,11])]
noncomputable def s18_D4:=(BL s18_G4x0)
theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchT s18_B s18_I4 48 (rfl)
def s19_T : Nat := 0x88f0f8f888f0f8f888f0f8f888f0f8f8
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,19,27),(4,3,19)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s19_B s5_B s5_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D4 : BTree StP := BL []
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := levelEmpty
noncomputable def s19_G5x0:=[([w2,w0,w3,w1,w4],[1])]
noncomputable def s19_D5:=(BL s19_G5x0)
theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_C5x0)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchT s19_B s19_I5 48 (rfl)
def s20_T : Nat := 0xa8ccfccca8ccfccca8ccfccca8ccfccc
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,26,27),(1,0,2),(2,8,12),(3,4,12),(4,10,26)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s20_B s8_B s8_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D3 : BTree StP := BL []
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := levelEmpty
noncomputable def s20_G4x0:=[([w2,w0,w3,w1,w4],[1])]
noncomputable def s20_D4:=(BL s20_G4x0)
theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_C4x0)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchT s20_B s20_I4 48 (rfl)
def s21_T : Nat := 0xaea0aea0aea0aea0aea0aea0aea0aea
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := []
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  intro s hs; cases hs
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s21_t : Tabs := (0,8,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (9,8)) (RL (5,13)))) (RN (RN (RL (1,2)) (RL (6,12))) (RN (RL (6,4)) (RL (9,13))))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0:=[([w2,w0,w3,w1],[1,4,5,8,3,2,6,7])]
noncomputable def s21_D3:=(BL s21_G3x0)
theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchT s21_B s21_I3 5 (rfl)
def s22_T : Nat := 0xaaceeeeeaaceeeeeaaceeeeeaaceeeee
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,18,26),(4,5,21)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s22_B s5_B s5_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D4 : BTree StP := BL []
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := levelEmpty
noncomputable def s22_G5x0:=[([w2,w0,w3,w1,w4],[1])]
noncomputable def s22_D5:=(BL s22_G5x0)
theorem s22_C5x0 : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LL s22_B s22_W s22_I4 s22_C5x0)
theorem s22_L : LowN true s22_R s22_T 6 := lowSearchT s22_B s22_I5 48 (rfl)
def stop_T : Nat := 0x6ee2f2f2fffafafa6ee2f2f2fffafafa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,33,35),(2,0,4),(3,16,24),(4,8,24),(5,3,35)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[2,4,0,1,5]),(0xffff0000ffff0000ffff0000ffff0000,9,[0,1,2,3,5]),(0xffffffff00000000ffffffff00000000,9,[2,3,4,0,1]),(0xcccc0000cccc0000cccc0000cccc0000,6,[2,3,0,5]),(0xcccccccccccccccccccccccccccccccc,7,[2,3,4,0,5]),(0x33333333333333333333333333333333,5,[0,2,3,4,5]),(0x88888888000000008888888800000000,4,[2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[3,4,0,1,5]),(0xf0f0000000000000f0f0000000000000,4,[0,1,3]),(0x55555555555555555555555555555555,5,[1,2,3,4,5]),(0x11111111111111111111111111111111,4,[2,3,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[2,0,4,1,5]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,6,[2,4,0,5]),(0xf0f00000f0f00000f0f00000f0f0000,5,[3,0,1,5]),(0xf000f000f000f000f000f000f000f00,5,[4,0,1,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) stop_B s9_B s9_L rfl,mkSlice (w:=16) stop_B s11_B s11_L rfl,mkSlice (w:=32) stop_B s16_B s16_L rfl,mkSlice (w:=18) stop_B s4_B s4_L rfl,mkSlice (w:=2) stop_B s17_B s17_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSlice (w:=35) stop_B s12_B s12_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=52) stop_B s1_B s1_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=0) stop_B s21_B s21_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=10) stop_B s4_B s4_L rfl,mkSlice (w:=16) stop_B s5_B s5_L rfl,mkSlice (w:=8) stop_B s5_B s5_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(0,0,1)]))) (RN (RL (0,[(3,2,3),(3,5,4),(0,0,2)])) (RL (0,[(2,2,3),(1,5,0),(0,2,6)])))) (RN (RN (RL (0,[(3,2,3),(3,5,0)])) (RL (1,[(2,0,1),(3,5,4),(3,2,6),(2,0,7)]))) (RL (0,[(2,0,3),(3,0,2)])))) (RN (RN (RN (RL (3,[(0,0,2)])) (RL (0,[(0,0,2),(0,5,3)]))) (RL (0,[(3,2,3),(3,5,4),(0,3,6)]))) (RN (RN (RL (2,[(0,3,4),(2,5,0)])) (RL (0,[(0,0,2),(2,2,3)]))) (RL (2,[(0,0,3)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,2,3),(0,0,2)]))) (RN (RL (1,[(3,0,1)])) (RL (1,[(0,0,2),(3,5,1),(2,0,1),(3,7,3)])))) (RN (RN (RL (0,[(2,2,3),(3,5,0)])) (RL (0,[(2,2,3),(3,5,4),(3,0,2)]))) (RL (0,[(0,0,3),(3,5,2)])))) (RN (RN (RN (RL (2,[(3,0,4)])) (RL (0,[(3,0,2),(0,5,3)]))) (RL (1,[(1,0,2),(0,5,1)]))) (RN (RN (RL (0,[(3,2,3),(3,5,4),(0,0,6)])) (RL (1,[(1,0,1),(2,0,2)]))) (RL (1,[(0,0,1),(1,0,1),(3,5,6),(2,4,7)])))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,2,3),(3,0,3)]))) (RN (RL (2,[(2,0,4),(3,5,1)])) (RL (0,[(2,2,3),(3,5,0),(2,2,6)])))) (RN (RN (RL (0,[(3,2,3),(1,5,0)])) (RL (0,[(2,2,3),(3,5,1),(0,0,2)]))) (RL (2,[(1,0,4)])))) (RN (RN (RN (RL (0,[(0,0,2),(1,0,2),(3,5,6)])) (RL (0,[(0,2,3),(0,0,5)]))) (RL (1,[(1,0,2)]))) (RN (RN (RL (0,[(3,2,3),(3,5,4),(3,0,6)])) (RL (1,[(3,0,1),(1,5,2)]))) (RL (1,[(0,0,2),(1,0,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (1,[(0,0,1),(3,0,1)]))) (RL (1,[(3,0,1),(3,5,4),(2,0,2)]))) (RN (RN (RL (1,[(2,0,1),(3,5,2)])) (RL (0,[(2,2,3),(3,5,4),(3,0,6)]))) (RL (0,[(0,0,3),(3,0,2)])))) (RN (RN (RN (RL (2,[(2,0,3)])) (RL (1,[(0,0,1),(3,2,5)]))) (RL (1,[(3,0,2),(3,5,1)]))) (RN (RN (RL (1,[(0,0,2),(3,0,1)])) (RL (2,[(1,3,4),(0,5,0)]))) (RL (1,[(0,0,1),(1,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(0,2,3),(0,0,3)]))) (RN (RL (1,[(3,0,1),(3,5,2)])) (RL (2,[(2,3,4),(1,5,0)])))) (RN (RN (RL (2,[(3,3,4),(3,5,0)])) (RL (1,[(2,0,1),(3,5,3)]))) (RL (1,[(2,0,2),(3,0,2)])))) (RN (RN (RN (RL (3,[(3,0,2)])) (RL (1,[(0,0,1),(0,1,2),(3,6,0)]))) (RL (0,[(0,0,2),(3,0,3)]))) (RN (RN (RL (1,[(3,0,1),(3,5,4),(0,1,2)])) (RL (0,[(2,2,3),(3,0,2)]))) (RL (2,[(2,0,3),(3,5,1)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(1,2,3),(3,0,2),(2,5,6)]))) (RN (RL (1,[(3,0,1),(3,5,4),(0,0,2)])) (RL (1,[(2,0,1),(3,5,3),(0,0,2)])))) (RN (RN (RL (1,[(3,0,1),(3,5,4)])) (RL (0,[(2,2,3),(3,5,4),(0,0,6)]))) (RL (1,[(0,1,2),(1,5,0)])))) (RN (RN (RN (RL (0,[(0,0,3)])) (RL (1,[(0,0,1),(2,0,2),(3,6,1)]))) (RL (0,[(1,0,3),(0,0,2)]))) (RN (RN (RL (1,[(3,0,1),(3,5,4),(2,1,2)])) (RL (1,[(1,0,1)]))) (RL (1,[(0,0,1),(1,0,1),(3,5,6)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,2,3),(0,0,2),(2,5,6)]))) (RN (RL (1,[(3,0,1),(3,5,4),(2,2,5)])) (RL (0,[(2,2,3),(3,5,0),(3,0,2)])))) (RN (RN (RL (0,[(2,2,3),(1,5,0)])) (RL (2,[(2,3,4),(3,5,2)]))) (RL (1,[(0,1,2)])))) (RN (RN (RN (RL (2,[(3,3,4)])) (RL (1,[(1,0,1),(2,0,2),(2,5,6)]))) (RL (1,[(1,0,2),(0,1,2)]))) (RN (RN (RL (1,[(3,0,1),(3,5,4),(0,1,2),(3,7,0)])) (RL (1,[(2,0,1),(1,5,2)]))) (RL (2,[(0,3,4)]))))) (RN (RN (RN (RN (RL (2,[(0,0,3),(3,5,4)])) (RL (1,[(0,0,1),(3,0,1),(3,6,4)]))) (RL (1,[(2,1,2),(3,5,0)]))) (RN (RN (RL (1,[(0,0,2),(0,5,1)])) (RL (0,[(2,2,3),(3,2,3),(3,6,4)]))) (RL (0,[(2,0,2),(3,0,3)])))) (RN (RN (RN (RL (0,[(0,0,2),(1,0,2)])) (RL (0,[(0,2,3),(3,5,0)]))) (RL (0,[(3,0,2)]))) (RN (RN (RL (1,[(2,1,2),(1,5,0)])) (RL (1,[(1,0,1),(0,5,2)]))) (RL (0,[(0,2,3),(0,0,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (1,[(0,0,1),(2,0,2)]))) (RN (RL (2,[(2,0,4)])) (RL (1,[(3,0,1),(3,5,4),(1,2,5)])))) (RN (RN (RL (0,[(3,0,2),(3,5,3)])) (RL (1,[(2,0,1),(3,5,3),(2,0,2)]))) (RL (0,[(3,0,2),(2,0,2),(1,5,6)])))) (RN (RN (RN (RL (2,[(3,0,3),(3,5,4)])) (RL (2,[(0,3,4),(0,5,0)]))) (RL (0,[(1,0,2),(0,5,3)]))) (RN (RN (RL (0,[(3,0,3),(1,5,2)])) (RL (0,[(0,0,2),(3,5,3),(2,2,3)]))) (RL (1,[(3,0,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,0,1),(0,0,2)]))) (RN (RL (0,[(0,0,3),(3,5,2),(3,2,3)])) (RL (0,[(2,2,3),(3,0,5)])))) (RN (RN (RL (0,[(0,0,2),(3,0,2)])) (RL (1,[(2,0,1),(3,5,4),(0,2,6)]))) (RL (0,[(0,0,2),(1,5,3)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,1),(2,1,2),(3,6,0)]))) (RL (0,[(2,0,2),(3,5,3)]))) (RN (RN (RL (0,[(3,2,3),(3,5,4),(3,0,3)])) (RL (0,[(1,2,3)]))) (RL (0,[(0,2,3),(1,2,3),(3,5,6)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (1,[(0,0,1),(2,1,2)]))) (RN (RL (1,[(2,1,2)])) (RL (1,[(2,0,1),(3,5,2),(2,0,6)])))) (RN (RN (RL (0,[(3,2,3),(3,5,4)])) (RL (0,[(2,2,3),(3,5,1),(3,0,2)]))) (RL (2,[(0,0,4)])))) (RN (RN (RN (RL (0,[(3,0,2),(2,0,2)])) (RL (1,[(0,0,1),(0,2,5)]))) (RL (2,[(1,0,3)]))) (RN (RN (RL (1,[(3,0,1),(3,5,4),(3,2,6)])) (RL (0,[(3,2,3),(3,5,4),(1,0,5)]))) (RL (0,[(0,2,3),(3,0,2)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (0,[(0,2,3),(3,2,3),(3,6,4)]))) (RL (0,[(3,0,3)]))) (RN (RN (RL (2,[(2,3,4)])) (RL (1,[(2,0,1),(3,5,4),(3,2,6)]))) (RL (1,[(3,0,2),(2,1,2)])))) (RN (RN (RN (RL (0,[(0,0,2)])) (RL (1,[(0,0,1),(3,5,2),(2,3,6)]))) (RL (1,[(2,0,2),(3,5,1)]))) (RN (RN (RL (0,[(3,2,3),(3,0,2)])) (RL (0,[(1,2,3),(0,5,0)]))) (RL (0,[(0,2,3),(1,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,0,1),(0,1,2)]))) (RN (RL (0,[(3,2,3),(3,5,4),(2,0,5)])) (RL (0,[(2,2,3),(1,5,0),(0,0,2)])))) (RN (RN (RL (0,[(1,0,2),(0,0,3)])) (RL (2,[(2,3,4),(3,5,1)]))) (RL (0,[(0,0,3),(1,5,2)])))) (RN (RN (RN (RL (2,[(3,0,4),(3,5,3)])) (RL (1,[(0,0,1),(0,0,2),(3,6,1)]))) (RL (1,[(3,0,2),(3,5,3)]))) (RN (RN (RL (1,[(3,0,1),(3,5,4),(0,2,6)])) (RL (1,[(3,0,2),(0,5,1),(2,3,6)]))) (RL (1,[(0,0,2),(1,0,2),(3,5,6)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,0,1),(1,5,2)]))) (RL (0,[(3,2,3),(3,5,4),(3,0,2)]))) (RN (RN (RL (2,[(2,3,4),(3,5,0)])) (RL (0,[(2,2,3),(0,0,5)]))) (RL (1,[(0,0,2),(3,5,1)])))) (RN (RN (RN (RL (0,[(1,0,2)])) (RL (0,[(0,2,3),(3,0,5)]))) (RL (0,[(3,0,2),(1,5,3)]))) (RN (RN (RL (0,[(0,0,2),(3,2,3)])) (RL (2,[(1,3,4)]))) (RL (1,[(0,0,1),(2,0,2),(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (13,[])) (RL (1,[(1,0,1),(0,0,2),(2,5,6)]))) (RN (RL (0,[(3,2,3)])) (RL (1,[(2,0,1),(3,5,2),(2,0,2)])))) (RN (RN (RL (0,[(0,0,2),(3,5,3)])) (RL (0,[(2,2,3),(3,5,4),(0,0,2)]))) (RL (1,[(0,1,2),(3,5,0)])))) (RN (RN (RN (RL (2,[(3,0,3)])) (RL (0,[(0,2,3),(1,5,0)]))) (RL (0,[(2,0,2)]))) (RN (RN (RL (0,[(3,2,3),(3,5,4),(0,0,3)])) (RL (0,[(1,2,3),(3,0,2)]))) (RL (0,[(0,2,3),(1,2,3),(3,5,6),(2,4,7)]))))) (RN (RN (RN (RN (RL (2,[(0,0,4),(3,5,3)])) (RL (0,[(0,2,3),(3,2,3)]))) (RL (1,[(3,0,1),(3,5,4),(0,1,6)]))) (RN (RN (RL (0,[(3,0,3),(3,5,2)])) (RL (1,[(2,0,1),(3,0,1),(3,6,4)]))) (RL (1,[(0,0,2)])))) (RN (RN (RN (RL (0,[(0,2,3)])) (RL (1,[(0,0,1),(3,5,2)]))) (RL (1,[(2,0,2)]))) (RN (RN (RL (1,[(3,0,1),(2,0,2)])) (RL (0,[(1,2,3),(2,5,0)]))) (RL (1,[(0,0,1),(0,0,2)])))))))))
def stop_t : Tabs := (203,43,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RL (36,52)) (RL (20,16))) (RL (62,63))) (RN (RN (RL (24,16)) (RL (11,10))) (RL (39,35)))) (RN (RN (RN (RL (4,0)) (RL (24,8))) (RL (12,8))) (RN (RL (53,52)) (RL (1,2))))) (RN (RN (RN (RN (RL (26,10)) (RL (6,0))) (RL (59,43))) (RN (RN (RL (31,63)) (RL (9,10))) (RL (4,2)))) (RN (RN (RN (RL (1,0)) (RL (41,43))) (RL (55,52))) (RN (RL (3,2)) (RL (47,43)))))) (RN (RN (RN (RN (RN (RL (3,35)) (RL (14,10))) (RL (47,63))) (RN (RN (RL (54,52)) (RL (17,18))) (RL (26,18)))) (RN (RN (RN (RL (33,35)) (RL (7,2))) (RL (24,56))) (RN (RL (58,56)) (RL (5,0))))) (RN (RN (RN (RN (RL (55,63)) (RL (3,0))) (RL (6,2))) (RN (RL (61,63)) (RL (38,35)))) (RN (RN (RN (RL (20,52)) (RL (33,32))) (RL (9,8))) (RN (RL (59,51)) (RL (24,18))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D5 : BTree StP := BL []
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := levelEmpty
noncomputable def stop_G6x0:=[([w207,w52,w0,w3,w1,w4,w5],[16,19,2,46,4,44,3,1,10,7,8,9]),([w2,w30,w53,w3,w1,w4],[44,3,9,1,5,10,6,4,11,46,21,62,48]),([w29,w2,w68,w3,w1,w5],[44,9,1,5,2,8,6,60,4,46,12,21,11,48,49,47]),([w29,w2,w53,w3,w1,w4],[44,3,9,1,5,10,2,46,12,4,21,60,48]),([w103,w2,w0,w160,w3,w1,w4],[7,3,10,4,14,1,9,22,2,44,15,8,5]),([w145,w0,w53,w3,w1,w4],[44,9,3,7,5,1,10,4,22,204,46,21,12,8,48]),([w103,w145,w0,w53,w3,w1,w4],[4,3,10,7,17,1,14,16,8,19,44,22,12,5,9]),([w238,w2,w3,w1,w4],[44,27,32,3,163,164,10,6,1,7,23,4]),([w52,w228,w0,w3,w1,w4,w5],[4,3,1,11,9,2,44,7,46,24,14])]
noncomputable def stop_G6x1:=[([w32,w40,w0,w3,w1,w4],[44,9,3,7,5,1,46,2,17,4,24,13,21,33,98]),([w127,w2,w148,w0,w3,w1,w4],[7,3,12,4,9,1,22,2,44,5,8,15]),([w62,w227,w2,w3,w1,w4,w5],[18,11,4,3,27,2,9,44,10,14,7,1,46]),([w192,w62,w2,w3,w1,w4,w5],[16,19,2,11,1,4,44,46,18,15]),([w29,w2,w67,w3,w4,w5],[44,3,9,1,5,14,2,46,6,12,11,21,244])]
noncomputable def stop_D6:=(BN (BL stop_G6x0) (BL stop_G6x1))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1))
noncomputable def stop_G7x0:=[([w127,w2,w40,w0,w3,w1,w4],[44,3,12,4,7,5,6,16,1,8,97,96,40,19,15,13,47,45,0]),([w14,w2,w40,w0,w3,w1,w4],[44,9,3,46,11,5,1,4,6,2,118,108,13,12,18,7,15]),([w10,w2,w40,w0,w3,w1,w4],[44,46,2,16,19,5,1,119,120,12,7,6,13,23,4,45]),([w52,w2,w0,w3,w1,w4,w5],[44,45,9,3,1,14,11,6,8,16,64,2]),([w19,w2,w0,w25,w1,w4,w5],[45,46,18,11,12,4,2,236,5,44,3,1,49]),([w32,w2,w0,w66,w1,w4,w5],[44,46,2,16,19,5,1,240,6,241,47,49])]
noncomputable def stop_G7x1:=[([w103,w2,w0,w53,w3,w1,w4],[44,3,10,4,7,5,16,17,1,14,217,216,19,8,12,47,0]),([w6,w74,w2,w0,w1,w4,w5],[45,44,5,15,3,16,11,1,2,46,4,7,57,20,18]),([w2,w40,w0,w3,w27,w1,w4],[44,9,3,6,20,2,7,12,4,1,13,11,19,225,237,23,10]),([w10,w2,w39,w0,w3,w4,w5],[44,9,3,51,10,8,6,2,16,1,65,19,14,11,54]),([w10,w2,w0,w116,w3,w4,w5],[44,9,3,51,10,8,6,2,16,1,19,34,5,13,17,14,11,54,48]),([w14,w2,w0,w67,w3,w4,w5],[44,46,11,4,18,5,2,246,21,7,1,13,15,3,47,49,245,54,0]),([w10,w2,w0,w67,w3,w4,w5],[44,9,1,19,2,46,5,11,6,21,205,16,7,49,45,215,54]),([w83,w2,w11,w0,w1,w4,w5],[44,51,5,11,3,6,4,14,16,1,2,20,46,34,18,48,45])]
noncomputable def stop_G7x2:=[([w52,w14,w2,w0,w1,w4,w5],[44,51,5,11,3,12,4,1,64,46,2,18,16,49,45]),([w7,w2,w53,w3,w1,w4],[44,3,5,9,48,6,10,53,8,14,1,7,23,4,0]),([w2,w0,w160,w53,w3,w1,w4],[44,9,1,3,7,17,14,4,5,10,213,214,22,6,45,0]),([w10,w9,w21,w3,w1,w4,w5],[44,9,1,5,43,19,2,8,42,12,6,14,4,16,10,21,167,7,23,11,49]),([w209,w2,w0,w3,w1,w4,w5],[44,46,3,2,16,5,1,178,13,179,15,4,8,47]),([w52,w0,w3,w1,w4,w5],[45,7,9,3,1,14,64,11,10,2,44,8,16,47,0]),([w62,w2,w3,w1,w4,w5],[45,7,48,2,6,11,1,15,16,18,3,9,44,8,49,47,0]),([w2,w0,w294,w3,w1,w4,w5],[44,9,3,46,11,5,1,4,7,17,2,194,182,6,49]),([w2,w36,w40,w0,w3,w1,w4],[44,9,3,1,7,8,6,4,2,12,13,111,114,15]),([w10,w52,w2,w0,w1,w4,w5],[44,45,5,3,6,141,2,19,16,11,49,4,1,46,47])]
noncomputable def stop_G7x3:=[([w2,w76,w0,w3,w4,w5],[44,5,9,3,14,54,7,223,13,6,8,2,47,55]),([w2,w40,w11,w0,w3,w1,w4],[44,9,3,46,11,5,1,4,15,2,94,99,12,18,52,0]),([w2,w148,w40,w0,w3,w1,w4],[44,9,3,1,7,6,4,13,12,5,100,95,15,14,2,45,0]),([w14,w2,w0,w25,w1,w4,w5],[45,46,18,11,12,4,2,239,5,44,3,1,49]),([w10,w2,w0,w66,w1,w4,w5],[44,46,2,16,19,5,1,242,6,243,47,49]),([w143,w2,w0,w3,w4,w5],[44,5,9,1,3,7,10,47,2,201,31,8,24,14,11,15]),([w2,w77,w0,w3,w1,w5],[44,51,7,33,6,2,21,14,24,3,8,11,54]),([w6,w2,w36,w0,w1,w4,w5],[44,9,1,3,5,46,2,34,51,15,20,11,52,48])]
noncomputable def stop_G7x4:=[([w14,w2,w0,w68,w3,w1,w5],[44,9,1,11,46,3,4,5,60,7,2,208,17,18,49,0]),([w10,w2,w0,w68,w3,w1,w5],[44,46,2,19,16,1,5,62,4,6,209,7,8,49]),([w14,w2,w0,w53,w3,w1,w4],[44,9,3,46,11,5,1,4,60,7,2,211,17,18,49,0]),([w10,w2,w0,w53,w3,w1,w4],[44,46,2,16,19,5,1,212,62,7,23,4,49,45,0]),([w74,w2,w0,w3,w1,w4,w5],[45,44,3,11,16,7,2,10,12,1,4,18,24,47,8,54,55]),([w83,w2,w0,w3,w1,w4,w5],[45,44,9,3,1,11,13,17,8,16,14,47,6,54,55]),([w2,w11,w0,w27,w1,w4,w5],[44,45,9,20,7,3,27,5,46,34,1,6,2,11,48,53]),([w9,w19,w0,w3,w1,w4,w5],[44,9,3,7,5,2,1,52,4,11,13,24,18,21,33,12,197]),([w28,w29,w2,w3,w1,w4,w5],[44,3,9,1,2,5,12,10,8,221,60,46,6,4,47,52,0]),([w231,w2,w40,w3,w1,w4],[44,27,3,32,123,124,13,7,1,23,6,12,14,10,4,56]),([w7,w19,w0,w3,w1,w4,w5],[44,9,3,7,5,2,1,46,15,4,11,60,41,21,17,45,49,48])]
noncomputable def stop_G7x5:=[([w32,w9,w0,w3,w1,w4,w5],[44,9,3,7,5,8,1,2,52,4,24,13,16,19,21,33,6,11,190]),([w29,w9,w2,w3,w1,w4,w5],[44,3,9,5,10,2,1,8,52,13,24,4,14,21,191,15,11]),([w32,w7,w0,w3,w1,w4,w5],[44,26,3,46,20,7,1,2,17,117,62,15,4,8,49,47,0]),([w9,w2,w30,w3,w1,w4,w5],[44,3,9,5,10,2,1,4,52,7,11,13,21,198,17,24,14]),([w28,w2,w30,w3,w1,w4,w5],[44,3,9,1,2,5,6,10,4,11,46,39,62,21,12,45,52,48,0]),([w2,w36,w0,w3,w27,w1,w4,w5],[7,6,3,2,9,4,8,13,12,1,19,44,23]),([w6,w2,w39,w0,w3,w4,w5],[44,57,1,8,2,7,16,15,51,3,5,48,52]),([w6,w2,w40,w0,w3,w1,w4],[44,3,46,2,16,5,1,101,15,102,6,4,52,45])]
noncomputable def stop_G7x6:=[([w52,w2,w0,w1,w4,w5],[44,5,9,3,14,64,1,11,6,8,159,16,45]),([w2,w0,w3,w324,w1,w4],[44,45,7,5,9,3,1,15,24,6,14,12,21,56,54,55]),([w219,w2,w3,w1,w4,w5],[44,3,5,9,10,165,2,166,6,8,1,29,23,4,0]),([w9,w2,w40,w3,w1,w4],[44,27,3,32,10,185,2,186,1,15,6,12,7,13,4]),([w28,w2,w40,w3,w1,w4],[44,27,32,3,6,218,14,219,12,15,23,1,7,10,4,0]),([w2,w271,w0,w3,w1,w4],[44,51,2,5,7,6,14,1,3,24,21,10,55,56])]
noncomputable def stop_D7:=(BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BN (BL stop_G7x3) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BL stop_G7x6))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LL stop_B stop_W stop_I6 stop_C7x2)) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)) (LL stop_B stop_W stop_I6 stop_C7x6))))
noncomputable def stop_G8x0:=[([w2,w36,w0,w3,w1,w4,w5],[51,76,8,15,1,13,3,12,44,2,9,20,14,4,78,45,58,0]),([w7,w2,w36,w0,w3,w1,w4,w5],[44,26,3,1,2,20,6,7,12,4,8,13,76,110,15,14,23,45,78,0]),([w6,w14,w2,w0,w3,w1,w4,w5],[45,46,2,15,3,16,11,12,1,126,47,44,4,18,7]),([w55,w2,w0,w3,w1,w4,w5],[45,15,6,235,8,2,1,3,50,16,10,44,46,47]),([w14,w2,w0,w3,w8,w1,w4,w5],[45,44,9,3,11,14,22,74,12,18,4,1,47,49,0]),([w10,w9,w2,w0,w3,w1,w4,w5],[44,1,49,2,19,5,16,14,8,161,173,10,7,17,6,13,4,45,47,0]),([w14,w2,w0,w21,w3,w1,w4,w5],[44,46,11,4,18,5,2,180,3,6,181,17,12,29,15,7,9,1,49,0]),([w10,w2,w0,w21,w3,w1,w4,w5],[44,46,2,16,19,5,1,227,8,12,228,15,6,17,13,4,49,0]),([w2,w0,w117,w3,w1,w4,w5],[47,17,4,18,11,7,50,232,1,233,234,8,6,5,14,2,44,45,46]),([w10,w28,w2,w0,w3,w1,w4,w5],[44,46,2,16,19,5,1,222,62,45,15,13,6,23,4,8,49,59,47,0]),([w10,w7,w2,w0,w3,w1,w4,w5],[44,26,3,46,20,2,1,105,107,12,7,6,16,19,17,13,23,4,8,45,49,47,0]),([w10,w12,w0,w3,w1,w4,w5],[45,51,8,1,65,15,2,10,7,13,47,44,17,5,9,6,0])]
noncomputable def stop_G8x1:=[([w2,w0,w25,w1,w4,w5],[82,5,13,8,1,50,15,45,2,3,9,44,14,226,12,238,0]),([w2,w0,w66,w1,w4,w5],[84,7,6,5,88,2,44,8,17,10,9,1,3,87,4,50,47,0]),([w10,w2,w30,w0,w3,w1,w4,w5],[45,46,19,2,16,11,6,17,13,1,77,7,44,30,4,3]),([w2,w11,w3,w26,w1,w4,w5],[45,7,9,48,22,1,47,11,10,12,14,6,18,3,5,44,0]),([w2,w0,w3,w69,w1,w4,w5],[44,9,3,12,7,1,8,195,13,14,183,22,4,2,5,92]),([w85,w2,w0,w3,w1,w4,w5],[44,1,47,8,10,13,202,2,203,5,15,4,0])]
noncomputable def stop_G8x2:=[([w6,w2,w0,w8,w1,w4,w5],[44,45,3,9,8,1,5,2,10,12,16,22,28,6,31,25,7,13,17,48]),([w2,w0,w68,w3,w1,w5],[53,7,5,48,8,2,210,1,9,17,10,6,44,3,4,0]),([w2,w0,w53,w3,w1,w4],[48,7,8,5,1,53,2,44,17,9,10,3,14,4,89,0]),([w2,w0,w3,w27,w1,w4,w5],[45,7,6,9,3,8,2,80,1,44,10,17,19,20,47,61,0]),([w7,w2,w0,w3,w27,w1,w4,w5],[44,26,3,2,20,6,12,7,8,1,80,224,13,9,19,17,10,23,4,47,45,0]),([w9,w14,w2,w0,w3,w1,w4,w5],[44,9,1,2,5,49,3,4,11,14,171,10,170,15,6,13,18,29,7,8,47,45,0]),([w28,w14,w2,w0,w3,w1,w4,w5],[44,9,3,46,11,5,1,4,60,220,47,7,6,17,18,36,2,49,63,45,90,58,0]),([w7,w14,w2,w0,w3,w1,w4,w5],[44,26,3,46,20,11,1,4,104,103,6,15,13,12,18,7,36,2,49,45,47,58,0]),([w10,w12,w2,w0,w3,w1,w4,w5],[45,44,6,3,8,9,2,1,65,10,19,16,47,49,0]),([w6,w12,w2,w0,w1,w4,w5],[44,1,8,154,2,7,153,15,25,5,10,20,4,16,3,47,45,50,0])]
noncomputable def stop_G8x3:=[([w245,w2,w0,w3,w1,w4,w5],[44,5,9,3,10,53,8,2,48,1,7,6,45,14,47]),([w236,w2,w0,w3,w1,w4,w5],[44,5,9,3,10,53,8,2,48,6,1,13,4,47,45]),([w29,w14,w2,w0,w3,w1,w4,w5],[46,51,2,4,18,11,15,12,3,83,7,58,44,16,13,28,1]),([w14,w0,w3,w8,w1,w4,w5],[45,51,18,11,9,4,7,1,12,74,22,3,15,13,17,5,44,0]),([w12,w2,w11,w0,w1,w4,w5],[44,57,8,1,2,5,7,51,15,4,18,13,48,38,10,11,6]),([w2,w11,w0,w8,w1,w4,w5],[44,9,3,8,130,11,6,79,13,17,25,5,20,4,18,22,1,45,47,50,0]),([w6,w45,w2,w3,w1,w4,w5],[45,48,15,8,1,2,12,10,6,14,9,47,5,44,0]),([w10,w2,w11,w0,w3,w1,w4,w5],[45,46,19,2,16,6,11,17,1,152,47,44,14,4,18])]
noncomputable def stop_G8x4:=[([w2,w0,w67,w3,w4,w5],[48,7,5,8,1,17,206,2,10,44,9,6,3,4,207,0]),([w2,w39,w0,w3,w4,w5],[127,6,5,2,24,44,9,13,8,10,57,1,31,15,3,158,14,55,54,0]),([w12,w0,w3,w8,w1,w4,w5],[44,51,10,8,1,3,7,14,22,17,13,24,45,28,2,30,56]),([w2,w0,w116,w3,w4,w5],[48,7,5,8,1,53,2,112,9,13,10,6,44,3,47,55,0]),([w2,w0,w66,w3,w1,w4,w5],[47,10,17,8,4,1,7,44,84,2,6,88,9,87,50,59,0]),([w10,w14,w0,w3,w1,w4,w5],[45,51,18,11,85,15,6,2,13,1,8,17,7,28,30,4,47,46])]
noncomputable def stop_G8x5:=[([w10,w12,w2,w0,w1,w4,w5],[44,1,9,8,2,65,10,6,142,25,16,19,5,47,45,0]),([w10,w45,w2,w0,w3,w1,w4,w5],[45,44,3,6,8,140,2,13,1,16,19,47,14,46,0]),([w14,w2,w0,w299,w3,w1,w4,w5],[44,51,11,1,46,4,18,7,15,2,149,17,12,47,58]),([w2,w37,w0,w3,w1,w4,w5],[44,5,9,3,17,7,1,8,2,125,132,45,14,50]),([w10,w2,w0,w158,w3,w1,w4,w5],[45,46,19,16,2,6,135,13,17,1,44,15,5,3,61]),([w2,w15,w0,w3,w1,w4,w5],[44,5,9,1,2,8,93,6,10,106,45,15,3,47]),([w6,w19,w2,w0,w3,w1,w4,w5],[45,46,2,16,3,15,11,12,10,1,91,44,14,4,18,35]),([w14,w2,w0,w8,w1,w4,w5],[44,9,3,10,2,74,22,160,12,25,11,14,1,4,18,45,47,0]),([w10,w2,w0,w8,w1,w4,w5],[44,45,3,9,8,6,14,31,2,22,25,1,28,19,30,13,17,5,21,56]),([w32,w2,w11,w0,w3,w1,w4,w5],[46,57,2,18,4,11,6,17,51,59,14,44,16,19,10,27,1])]
noncomputable def stop_G8x6:=[([w14,w2,w0,w3,w26,w1,w4,w5],[45,44,9,37,11,22,134,12,18,10,4,7,47,1,46,0]),([w10,w14,w2,w0,w3,w1,w4,w5],[45,46,6,2,19,16,11,1,85,12,4,18,49,44,51]),([w2,w11,w0,w3,w8,w1,w4,w5],[44,51,11,3,6,17,14,8,4,18,79,9,22,1,45,46,0])]
noncomputable def stop_G8x7:=[([w2,w0,w49,w3,w1,w4,w5],[44,5,9,3,14,8,6,2,143,150,1,47,17,12,4,45]),([w9,w2,w11,w0,w3,w1,w4,w5],[44,9,3,5,52,11,1,4,7,2,13,175,174,50,6,10,18,47,45,0]),([w58,w2,w0,w3,w1,w4,w5],[44,51,7,5,2,6,14,1,3,24,8,21,11,17,10,20,55,54,69,56,0]),([w35,w2,w0,w3,w1,w4,w5],[44,45,3,26,2,6,7,1,12,8,15,14,20,10,24,5,21,11,55,54,56,0]),([w7,w2,w11,w0,w3,w1,w4,w5],[44,26,3,46,11,1,4,53,48,2,47,14,12,18,52,61,45,59,0]),([w38,w2,w0,w3,w1,w4,w5],[44,5,9,1,8,2,133,15,13,136,47,10,4,50]),([w6,w9,w2,w0,w3,w1,w4,w5],[44,3,52,2,5,16,1,7,176,13,177,14,50,12,4,8,45,47,0]),([w6,w7,w2,w0,w3,w1,w4,w5],[44,3,26,46,2,5,1,48,53,45,6,10,4,8,52,58,47,0]),([w2,w40,w0,w3,w1,w4],[81,15,5,8,1,2,44,6,13,86,9,12,3,4,66,0]),([w7,w2,w40,w0,w3,w1,w4],[44,20,26,3,6,81,86,7,13,8,2,12,1,15,23,4,56,0])]
noncomputable def stop_G8x8:=[([w6,w2,w15,w0,w3,w1,w4,w5],[45,46,2,16,3,15,1,10,12,93,44,6,5,63]),([w93,w2,w0,w3,w1,w4,w5],[47,4,18,11,10,13,188,189,15,90,8,1,44,6,5,9,17,12,3,59,58]),([w60,w2,w0,w3,w1,w4,w5],[45,7,196,8,2,1,19,16,14,12,9,44,17,5,15,6,63,61]),([w2,w0,w3,w25,w1,w4,w5],[45,15,9,3,14,1,8,50,2,82,12,44,63,0]),([w29,w2,w0,w3,w1,w4,w5],[83,1,8,13,2,44,15,5,3,12,151,9,47,20,16,58,46,4,45,63,0]),([w32,w2,w0,w3,w1,w4,w5],[148,8,10,1,2,44,5,6,147,17,9,19,59,47,16,46,4,38,45,50,61,0]),([w19,w2,w0,w3,w1,w4,w5],[91,2,1,10,5,44,15,8,122,12,9,45,11,3,14,46,4,18,63,28,47,50,58,0]),([w93,w9,w2,w0,w3,w1,w4,w5],[44,9,3,5,11,52,1,4,7,193,192,13,18,15,6,29,10,2,92,0]),([w60,w9,w2,w0,w3,w1,w4,w5],[44,1,2,52,19,5,16,7,8,199,200,17,12,29,10,13,4,47,0]),([w2,w11,w0,w49,w3,w1,w4,w5],[44,57,11,1,6,46,4,14,2,51,18,17,12,59]),([w2,w30,w0,w3,w1,w4,w5],[77,7,2,1,44,17,5,6,137,8,9,45,3,11,20,46,4,61,47,59,0]),([w12,w14,w2,w0,w1,w4,w5],[44,51,10,1,8,11,12,18,21,5,4,7,24,28,30,31,25,3,56])]
noncomputable def stop_G8x9:=[([w6,w12,w2,w0,w3,w1,w4,w5],[45,44,57,1,8,15,10,16,3,2,7,46,48,0]),([w2,w150,w0,w3,w1,w4,w5],[44,9,20,3,14,48,8,53,12,2,1,22,13,4,47,45]),([w12,w2,w39,w0,w3,w4,w5],[44,51,10,1,8,57,2,7,4,13,5,15,30,55]),([w6,w2,w11,w3,w1,w4,w5],[45,57,8,18,15,6,12,10,2,14,1,50,4,11,47,46]),([w7,w9,w2,w3,w1,w4,w5],[44,20,3,9,2,187,8,184,10,1,14,6,12,7,13,4,50,0]),([w9,w2,w21,w3,w1,w4,w5],[44,5,9,3,8,2,1,169,168,6,12,7,29,14,10,4,50,0]),([w28,w7,w2,w3,w1,w4,w5],[44,3,48,5,2,12,53,6,10,36,14,23,1,7,9,4,8,0]),([w90,w2,w0,w3,w1,w4,w5],[44,20,53,26,6,2,8,1,48,10,45,3,7,12,47]),([w6,w2,w11,w0,w3,w1,w4,w5],[45,46,15,3,2,16,11,48,18,17,4,1,52])]
noncomputable def stop_D8:=(BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BN (BN (BL stop_G8x4) (BL stop_G8x5)) (BN (BL stop_G8x6) (BL stop_G8x7))) (BN (BL stop_G8x8) (BL stop_G8x9))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LN (LL stop_B stop_W stop_I7 stop_C8x2) (LL stop_B stop_W stop_I7 stop_C8x3))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5)) (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7))) (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LL stop_B stop_W stop_I7 stop_C8x9))))
noncomputable def stop_G9x0:=[([w6,w2,w0,w3,w1,w4,w5],[7,121,1,8,2,45,3,5,15,16,113,9,68,10,50,12,6,13,18,35,70,0]),([w45,w2,w0,w3,w1,w4,w5],[48,13,1,8,53,20,109,7,14,9,2,44,10,5,6,35,4,70,47,0]),([w2,w11,w0,w3,w1,w4,w5],[7,17,9,145,3,70,146,5,6,8,4,11,18,50,14,1,47,10,27,68,0]),([w14,w2,w0,w3,w1,w4,w5],[10,73,2,1,155,156,7,5,12,9,4,18,8,47,20,11,15,13,25,28,50,67,72,0]),([w10,w2,w0,w3,w1,w4,w5],[10,138,8,1,2,6,45,19,5,16,67,139,13,9,17,20,7,25,30,50,73,71,0]),([w12,w2,w0,w3,w1,w4,w5],[6,131,1,2,8,44,10,7,157,9,72,3,4,15,13,5,47,25,30,50,71,73,0]),([w2,w0,w3,w8,w1,w4,w5],[10,71,8,1,44,2,13,3,6,9,128,129,14,4,17,22,28,45,25,7,18,5,50,72,67,0]),([w9,w2,w0,w3,w1,w4,w5],[5,75,8,1,2,44,10,7,172,9,13,25,3,162,4,14,50,6,18,29,66,0]),([w2,w0,w21,w3,w1,w4,w5],[50,5,9,8,1,229,15,230,231,6,17,2,44,29,7,3,10,12,4,66,0]),([w28,w2,w0,w3,w1,w4,w5],[48,5,53,89,15,10,9,1,17,8,2,44,7,6,23,3,14,4,75,69,0]),([w7,w2,w0,w3,w1,w4,w5],[5,115,1,2,116,66,7,20,6,44,26,8,3,13,4,12,50,10,23,9,75,0]),([w2,w0,w3,w26,w1,w4,w5],[48,7,53,144,20,9,37,22,10,13,44,1,12,8,2,27,6,5,45,68,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
noncomputable def stop_G10x0:=[([w2,w0,w3,w1,w4,w5],[7,55,10,5,8,1,2,69,25,56,6,9,4,15,13,3,18,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (7990215814399326970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 147393466221931123390322563145275210490
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨24, by omega⟩ ⟨56, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨56, by omega⟩ ⟨58, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨58, by omega⟩ ⟨63, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨24, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨56, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨58, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨63, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [8, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127356__k13

theorem PEqualNP.Outside.V_meta_127356__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7990215814399326970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7990215814399326970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127356__k13.Main.upper, PEqualNP.Outside.V_meta_127356__k13.LB.lower⟩
