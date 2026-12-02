import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127741__k13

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
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xffffffff00000000ffffffff00000000
def w4:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w5:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w6:=0xcccc8888cccc8888cccc8888cccc8888
def w7:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w8:=0x5500000055000000550000005500
def w9:=0xffff0000ffff0000ffff0000ffff0000
def w10:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w11:=0x33007700330077003300770033007700
def w12:=0x4444000044440000444400004444
def w13:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w14:=0xffffffffff00ff00ffffffffff00ff00
def w15:=0x33003300330033003300330033003300
def w16:=0xffffffffccccccccffffffffcccccccc
def w17:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w18:=0xffccffccffccffccffccffccffccffcc
def w19:=0xffffaaaa00000000ffffaaaa
def w20:=0x33332222333322223333222233332222
def w21:=0xffffffff00005500ffffffff00005500
def w22:=0xffffffff33007700ffffffff33007700
def w23:=0xf3f3a2a2f3f3a2a2f3f3a2a2f3f3a2a2
def w24:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w25:=0xffccff88ffccff88ffccff88ffccff88
def w26:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w27:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w28:=0xcccc88cccccc88cccccc88cccccc88cc
def w29:=0xffffaaaacccc8888ffffaaaacccc8888
def w30:=0xcccccccc00000000cccccccc
def w31:=0xffffffff33003300ffffffff33003300
def w32:=0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w33:=0xffffeeeeffffeeeeffffeeeeffffeeee
def w34:=0xffffffffcccc8888ffffffffcccc8888
def w35:=0x33336666333366663333666633336666
def w36:=0xffccaa88ffccaa88ffccaa88ffccaa88
def w37:=0xffffffff00004444ffffffff00004444
def w38:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w39:=0xf000f000f000f000f000f000f000f00
def w40:=0x33333333330033003333333333003300
def w41:=0xcccccccc00004444cccccccc00004444
def w42:=0x5500330077000000550033007700
def w43:=0xcc44cc00cc44cc00cc44cc00cc44cc
def w44:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w45:=0x30303030303030303030303030303030
def w46:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w47:=0xffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
def w48:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
def w49:=0xffffaeaeffffaeaeffffaeaeffffaeae
def w50:=0xffffffff0c0c0c0cffffffff0c0c0c0c
def w51:=0xcccc888800000000cccc8888
def w52:=0xff00ff0000000000ff00ff00
def w53:=0x22222222222222222222222222222222
def w54:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w55:=0xf300f300f300f300f300f300f300f300
def w56:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w57:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w58:=0xf3f3f2f2f3f3f2f2f3f3f2f2f3f3f2f2
def w59:=0xffffffffffffaaaaffffffffffffaaaa
def w60:=0x33337777330077003333777733007700
def w61:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w62:=0xf000f000f000f000f000f000f000f000
def w63:=0xffffffaaffffffaaffffffaaffffffaa
def w64:=0x44440c0c4c4c000044440c0c4c4c
def w65:=0x5544000055440000554400005544
def w66:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w67:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w68:=0x33330000333300003333000033330000
def w69:=0xffffaaaaff00aa00ffffaaaaff00aa00
def w70:=0xffffffffff00aa00ffffffffff00aa00
def w71:=0x3f0c3f0c3f0c3f0c3f0c3f0c3f0c3f0c
def w72:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w73:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w74:=0xff0cae0cff0cae0cff0cae0cff0cae0c
def w75:=0xffcceeccffcceeccffcceeccffcceecc
def w76:=0xffffaaff00000000ffffaaff00000000
def w77:=0xffffaaffff00aa00ffffaaffff00aa00
def w78:=0xfffffffff300f300fffffffff300f300
def w79:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w80:=0xff00aa00ff00aa00ff00aa00ff00aa
def w81:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w82:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w83:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w84:=0xccff88aaccff88aaccff88aaccff88aa
def w85:=0xccffccff00000000ccffccff00000000
def w86:=0xff000000ff000000ff000000ff000000
def w87:=0xff33aa22ff33aa22ff33aa22ff33aa22
def w88:=0x5555000044440000555500004444
def w89:=0xc0c5d0c0c0c5d0c0c0c5d0c0c0c5d0c
def w90:=0x333322223f3f2a2a333322223f3f2a2a
def w91:=0x3f0c3f083f0c3f083f0c3f083f0c3f08
def w92:=0x88888888888888888888888888888888
def w93:=0xcc008800cc008800cc008800cc008800
def w94:=0xccccccccffccffccccccccccffccffcc
def w95:=0xccff88ff00000000ccff88ff00000000
def w96:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w97:=0xecececececececececececececececec
def w98:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w99:=0xf000f000f000f000f000f000f000f0
def w100:=0xc005d000c005d000c005d000c005d00
def w101:=0x33303330333033303330333033303330
def w102:=0x55445544554455445544554455445544
def w103:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w104:=0xcccc8888c0c08080cccc8888c0c08080
def w105:=0xccccc8c8ccccc8c8ccccc8c8ccccc8c8
def w106:=0xcccccccc00004400cccccccc00004400
def w107:=0xcccccccc00cc00cccccccccc00cc00cc
def w108:=0xcccccccccccc8888cccccccccccc8888
def w109:=0xccccddccccccddccccccddccccccddcc
def w110:=0xcececececececececececececececece
def w111:=0xeecceecceecceecceecceecceecceecc
def w112:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w113:=0xfcfca8a8fcfca8a8fcfca8a8fcfca8a8
def w114:=0xfcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8
def w115:=0xffccaaccffccaaccffccaaccffccaacc
def w116:=0xffccbb88ffccbb88ffccbb88ffccbb88
def w117:=0xffffaaffcccc88ccffffaaffcccc88cc
def w118:=0xffccffcc00000000ffccffcc
def w119:=0xfffffafa00000000fffffafa
def w120:=0x4400000044000000440000004400
def w121:=0x5555000055000000555500005500
def w122:=0xffcc0000ffcc0000ffcc0000ffcc
def w123:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w124:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w125:=0xc0c08080c0c08080c0c08080c0c0808
def w126:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w127:=0xf0c0f080f0c0f080f0c0f080f0c0f08
def w128:=0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e
def w129:=0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a
def w130:=0x30f030f030f030f030f030f030f030f0
def w131:=0x33333333333322223333333333332222
def w132:=0x33337777000044443333777700004444
def w133:=0x33337777303070703333777730307070
def w134:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w135:=0xc0f380a2c0f380a2c0f380a2c0f380a2
def w136:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w137:=0xccccccccffffeeeeccccccccffffeeee
def w138:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w139:=0xf300a200f300a200f300a200f300a200
def w140:=0xf3f3e2e2f3f3e2e2f3f3e2e2f3f3e2e2
def w141:=0xfafafafafafafafafafafafafafafafa
def w142:=0xfefefefefefefefefefefefefefefefe
def w143:=0xff00bb00ff00bb00ff00bb00ff00bb00
def w144:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w145:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0
def w146:=0xffffaaeeffffaaeeffffaaeeffffaaee
def w147:=0xffffbbaaffffbbaaffffbbaaffffbbaa
def w148:=0xffffbbbbf0f0b0b0ffffbbbbf0f0b0b0
def w149:=0xfffffafafffffafafffffafafffffafa
def w150:=0xffffffff0f000f00ffffffff0f000f00
def w151:=0xffffffffcccc88ccffffffffcccc88cc
def w152:=0x330033000000000033003300
def w153:=0xcc00cc0000000000cc00cc00
def w154:=0xfcfcfcfc00000000fcfcfcfc
def w155:=0xfff0fff000000000fff0fff0
def w156:=0x444400cc44cc0000444400cc44cc
def w157:=0x5100000051000000510000005100
def w158:=0x55000f005f00000055000f005f00
def w159:=0x5550000055500000555000005550
def w160:=0xcc008800cc008800cc008800cc0088
def w161:=0xff000000ff000000ff000000ff0000
def w162:=0xff55aa00ff55aa00ff55aa00ff55aa
def w163:=0xff55ff00cc44cc00ff55ff00cc44cc
def w164:=0x33002200330022003300220033002200
def w165:=0x330033003f003f00330033003f003f00
def w166:=0x33003700330037003300370033003700
def w167:=0x33333333303030303333333330303030
def w168:=0x333333333f003f00333333333f003f00
def w169:=0x33337722333377223333772233337722
def w170:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w171:=0x3f332a223f332a223f332a223f332a22
def w172:=0x3f3f2e2e3f3f2e2e3f3f2e2e3f3f2e2e
def w173:=0x44444444444444444444444444444444
def w174:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w175:=0x50505050505050505050505050505050
def w176:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w177:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w178:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w179:=0xc0c0c0c4c0c0c0c4c0c0c0c4c0c0c0c4
def w180:=0xc0c0c4c4c0c0c4c4c0c0c4c4c0c0c4c4
def w181:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w182:=0xcccc8888ffccaa88cccc8888ffccaa88
def w183:=0xcccccccccc008800cccccccccc008800
def w184:=0xcccccccccc00cc00cccccccccc00cc00
def w185:=0xccff88ffcccc88ccccff88ffcccc88cc
def w186:=0xccffccffc0f0c0f0ccffccffc0f0c0f0
def w187:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w188:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w189:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w190:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w191:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w192:=0xf3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0
def w193:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w194:=0xff00ae00ff00ae00ff00ae00ff00ae00
def w195:=0xff00ff0033003300ff00ff0033003300
def w196:=0xff00ff0033007700ff00ff0033007700
def w197:=0xff00ff00cc00cc00ff00ff00cc00cc00
def w198:=0xff00ff00f000f000ff00ff00f000f000
def w199:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w200:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w201:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w202:=0xffffaafff0f0a0f0ffffaafff0f0a0f0
def w203:=0xffffafaaffffafaaffffafaaffffafaa
def w204:=0xffffbbbb00000000ffffbbbb00000000
def w205:=0xffffbbbbcccc8888ffffbbbbcccc8888
def w206:=0xffffbbbbff00bb00ffffbbbbff00bb00
def w207:=0xffffeeeeffffeaeaffffeeeeffffeaea
def w208:=0xffffffff00005544ffffffff00005544
def w209:=0xffffffff00cc00ccffffffff00cc00cc
def w210:=0xffffffff0c0c0808ffffffff0c0c0808
def w211:=0xffffffffcc00cc00ffffffffcc00cc00
def w212:=0x44440000000000004444
def w213:=0x55000000000000005500
def w214:=0x333322220000000033332222
def w215:=0x333366660000000033336666
def w216:=0xcccc88cc00000000cccc88cc
def w217:=0xff00aa0000000000ff00aa00
def w218:=0xffffeeee00000000ffffeeee
def w219:=0xffffffaa00000000ffffffaa
def w220:=0x1100000011000000110000001100
def w221:=0x1500000015000000150000001500
def w222:=0x5454000054540000545400005454
def w223:=0x5504000055040000550400005504
def w224:=0x5555000050500000555500005050
def w225:=0xaaaa0000aaaa0000aaaa0000aaaa
def w226:=0xff000000ff000000ff000000ff00
def w227:=0xa000a000a000a000a000a000a000a
def w228:=0xc444c000c444c000c444c000c444c
def w229:=0x220022002200220022002200220022
def w230:=0xfc54fc00fc54fc00fc54fc00fc54fc
def w231:=0xff55ff00f050f000ff55ff00f050f0
def w232:=0x2020202020202020202020202020202
def w233:=0x3005700030057000300570003005700
def w234:=0xc0c0d0c0c0c0d0c0c0c0d0c0c0c0d0c
def w235:=0xc0c4c4c0c0c4c4c0c0c4c4c0c0c4c4c
def w236:=0xc0c5d080c0c5d080c0c5d080c0c5d08
def w237:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w238:=0xf0c0e0c0f0c0e0c0f0c0e0c0f0c0e0c
def w239:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w240:=0x20202020202020202020202020202020
def w241:=0x30fc30fc30fc30fc30fc30fc30fc30fc
def w242:=0x32323232323232323232323232323232
def w243:=0x33003300ff00bb0033003300ff00bb00
def w244:=0x33003300ffffbbaa33003300ffffbbaa
def w245:=0x33332222ff33aa2233332222ff33aa22
def w246:=0x33333232333332323333323233333232
def w247:=0x33333322333333223333332233333322
def w248:=0x33333333000011003333333300001100
def w249:=0x33333333ff00bb0033333333ff00bb00
def w250:=0x33337733330077003333773333007700
def w251:=0x33cc778833cc778833cc778833cc7788
def w252:=0x33ff22aa33ff22aa33ff22aa33ff22aa
def w253:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w254:=0x3f0c2a083f0c2a083f0c2a083f0c2a08
def w255:=0x3f332f223f332f223f332f223f332f22
def w256:=0x3f3f3f2a3f3f3f2a3f3f3f2a3f3f3f2a
def w257:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w258:=0x50f050f050f050f050f050f050f050f0
def w259:=0x54545454545454545454545454545454
def w260:=0x55ff000055ff000055ff000055ff0000
def w261:=0x70707070707070707070707070707070
def w262:=0x80808080808080808080808080808080
def w263:=0xa888a888a888a888a888a888a888a888
def w264:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w265:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w266:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w267:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w268:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w269:=0xc0c0d0d0c0c0d0d0c0c0d0d0c0c0d0d0
def w270:=0xc0cc8088c0cc8088c0cc8088c0cc8088
def w271:=0xcc00cc44cc00cc44cc00cc44cc00cc44
def w272:=0xcc00dd00cc00dd00cc00dd00cc00dd00
def w273:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w274:=0xcccc8888cc008800cccc8888cc008800
def w275:=0xcccc8888cccc88cccccc8888cccc88cc
def w276:=0xcccc8888cccc8c8ccccc8888cccc8c8c
def w277:=0xcccc8888ccff88aacccc8888ccff88aa
def w278:=0xcccc8888cfcf8a8acccc8888cfcf8a8a
def w279:=0xcccc888ccccc888ccccc888ccccc888c
def w280:=0xcccc8c88cccc8c88cccc8c88cccc8c88
def w281:=0xcccc8c8ccccc8c8ccccc8c8ccccc8c8c
def w282:=0xcccccc88cccccc88cccccc88cccccc88
def w283:=0xcccccccc00cc44cccccccccc00cc44cc
def w284:=0xcccccccccccc88cccccccccccccc88cc
def w285:=0xccccd8d8ccccd8d8ccccd8d8ccccd8d8
def w286:=0xccccddccc0c0d5c0ccccddccc0c0d5c0
def w287:=0xccccddddc0c0d0d0ccccddddc0c0d0d0
def w288:=0xcccf888acccf888acccf888acccf888a
def w289:=0xcceecceecceecceecceecceecceeccee
def w290:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w291:=0xccffc8ffc0c0c0c0ccffc8ffc0c0c0c0
def w292:=0xccffcceeccffcceeccffcceeccffccee
def w293:=0xcfcc8a88cfcc8a88cfcc8a88cfcc8a88
def w294:=0xcfcc8f88cfcc8f88cfcc8f88cfcc8f88
def w295:=0xcfcfcececfcfcececfcfcececfcfcece
def w296:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w297:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w298:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w299:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w300:=0xeeeceeeceeeceeeceeeceeeceeeceeec
def w301:=0xf000f500f000f500f000f500f000f500
def w302:=0xf0c0f080f0c0f080f0c0f080f0c0f080
def w303:=0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
def w304:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w305:=0xf0ffa0aaf0ffa0aaf0ffa0aaf0ffa0aa
def w306:=0xf300f700f300f700f300f700f300f700
def w307:=0xf3f3b3a2f3f3b3a2f3f3b3a2f3f3b3a2
def w308:=0xf3f3f3a2f3f3f3a2f3f3f3a2f3f3f3a2
def w309:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w310:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w311:=0xfc30fc30fc30fc30fc30fc30fc30fc30
def w312:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w313:=0xfcfca8fcfcfca8fcfcfca8fcfcfca8fc
def w314:=0xff00ee00ff00ee00ff00ee00ff00ee00
def w315:=0xff00fa00ff00fa00ff00fa00ff00fa00
def w316:=0xff00ff0000005500ff00ff0000005500
def w317:=0xff00ff00ff00aa00ff00ff00ff00aa00
def w318:=0xff00ff00ff00ee00ff00ff00ff00ee00
def w319:=0xff00ff00ffccff88ff00ff00ffccff88
def w320:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w321:=0xff0caa08ff0caa08ff0caa08ff0caa08
def w322:=0xff0cff08ff0cff08ff0cff08ff0cff08
def w323:=0xff550000ff550000ff550000ff550000
def w324:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w325:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w326:=0xffccbbccffccbbccffccbbccffccbbcc
def w327:=0xffcceeccffc0eac0ffcceeccffc0eac0
def w328:=0xffccffc8ffccffc8ffccffc8ffccffc8
def w329:=0xffffaaaa00ff00aaffffaaaa00ff00aa
def w330:=0xffffaaaa33002200ffffaaaa33002200
def w331:=0xffffaaaa33332222ffffaaaa33332222
def w332:=0xffffaaaacc008800ffffaaaacc008800
def w333:=0xffffaaaaffccaa88ffffaaaaffccaa88
def w334:=0xffffaaaaffffeeeeffffaaaaffffeeee
def w335:=0xffffaaaaffffffaaffffaaaaffffffaa
def w336:=0xffffaabb00000000ffffaabb00000000
def w337:=0xffffbbaaf3f0b3a0ffffbbaaf3f0b3a0
def w338:=0xffffeeaaffffeeaaffffeeaaffffeeaa
def w339:=0xffffeeeef0f0e0e0ffffeeeef0f0e0e0
def w340:=0xffffeeeefcfcececffffeeeefcfcecec
def w341:=0xffffff00ffffff00ffffff00ffffff00
def w342:=0xffffffaaffccff88ffffffaaffccff88
def w343:=0xffffffff00001100ffffffff00001100
def w344:=0xffffffff00004400ffffffff00004400
def w345:=0xffffffff00cc44ccffffffff00cc44cc
def w346:=0xffffffff00ff00aaffffffff00ff00aa
def w347:=0xffffffff0f0f0a0affffffff0f0f0a0a
def w348:=0xffffffff33002200ffffffff33002200
def w349:=0xffffffff33332222ffffffff33332222
def w350:=0xffffffff33336666ffffffff33336666
def w351:=0xffffffffc0c0c4c4ffffffffc0c0c4c4
def w352:=0xffffffffcc008800ffffffffcc008800
def w353:=0xfffffffff000f500fffffffff000f500
def w354:=0xffffffffffccff88ffffffffffccff88
def w355:=0xffffffffffccffccffffffffffccffcc
def w356:=0xffffffffffffeeeeffffffffffffeeee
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
noncomputable def s1_G1x0:=[([w5,w136],[1,2]),([w178,w0],[1,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w7,w5,w0],[1,2,5,3,0]),([w5,w10,w0],[1,2,4]),([w46,w5,w0],[3,4,2]),([w44,w5,w0],[3,4,1,5,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w5,w0,w2],[1,2,3,4,5,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w110,w2],[1,3]),([w0,w191],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w44,w0,w2],[2,3,1,5,0]),([w0,w2,w141],[2,3,4]),([w0,w54,w2],[4,5,2]),([w53,w0,w2],[4,5,3,1,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w5,w0,w2],[1,2,6,4,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0xacacacacacacacacacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w5,w0,w2],[2,4,5,1,3,6])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x1bb81bb81bb81bb81bb81bb81bb81bb8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x33333333333333333333333333333333,4,[2,3,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,2,1])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=1) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,2)]))) (RN (RL (1,[])) (RL (1,[(1,0,1)])))) (RN (RN (RL (3,[])) (RL (0,[(0,1,2)]))) (RN (RL (0,[])) (RL (1,[(1,0,2)])))))
def s4_t : Tabs := (8,23,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (12,13)) (RL (7,6))) (RL (8,10))) (RN (RN (RL (3,2)) (RL (12,14))) (RL (9,1)))) (RN (RN (RN (RL (4,0)) (RL (7,13))) (RL (8,2))) (RN (RN (RL (3,1)) (RL (9,10))) (RL (11,10))))) (RN (RN (RN (RN (RL (4,6)) (RL (5,6))) (RL (5,1))) (RN (RN (RL (9,13)) (RL (7,1))) (RL (11,15)))) (RN (RN (RN (RL (8,0)) (RL (12,0))) (RL (7,15))) (RN (RL (5,13)) (RL (11,13)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w5,w0,w62,w201],[1,5,2,3,10,16,6,7,20]),([w263,w0,w2,w1],[3,18,12,4,9,24,27]),([w124,w5,w0,w38],[2,7,3,10,24]),([w5,w300,w2,w1],[2,5,8,4,18,26]),([w266,w0,w2,w1],[2,1,3,9,6,18,26]),([w101,w5,w0,w62],[5,1,6,12,2]),([w103,w111,w2,w1],[6,3,4,5,15,18,11,26]),([w61,w97,w2,w1],[8,4,3,18,2,9,26,24]),([w239,w5,w0,w38],[1,2,7,17,5,24])]
noncomputable def s4_D3:=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w99,w44,w5,w0,w1],[2,7,4,13,3,10,8,1,11,24,26]),([w5,w0,w2,w1,w38],[2,1,5,9,7,24,25]),([w227,w5,w0,w2,w1],[7,2,4,8,3,6,5,10,13,11]),([w265,w5,w0,w2,w1],[2,6,3,8,4,7,1,11,27,0]),([w99,w15,w5,w0,w2],[1,17,6,2,7,8,25,11,5]),([w264,w5,w0,w2,w1],[7,13,2,6,3,4,11,24])]
noncomputable def s4_G4x1:=[([w259,w0,w2,w27,w1],[4,5,1,8,2,16,14,7,19,10,28]),([w79,w5,w0,w2,w1],[1,5,6,2,9,8,4,20,27,24]),([w101,w5,w0,w2,w1],[5,1,14,12,8,2,7,22,27,25,0]),([w5,w97,w2,w1],[2,18,16,3,4,8,15,9,26,28,0]),([w5,w0,w97,w2,w1],[5,13,12,28,17,4,24,16]),([w5,w0,w110,w2,w1],[1,5,14,3,12,4,2]),([w232,w5,w0,w2,w1],[4,2,13,3,1,5,9,7,10,8,28]),([w61,w5,w0,w2,w1],[8,2,4,14,3,1,23,11,28,24]),([w177,w5,w0,w2,w1],[7,13,2,4,1,8,24,11,26]),([w5,w0,w290,w2,w1],[1,5,12,4,2,24,27])]
noncomputable def s4_G4x2:=[([w61,w0,w2,w1],[2,14,3,4,1,8,9,28,24,25,0]),([w5,w0,w2,w1,w324],[1,5,2,9,6,3,24]),([w46,w5,w0,w1,w38],[2,5,8,7,15,6,1,16,10,9,24]),([w44,w5,w0,w1,w38],[2,7,6,17,1,3,9,25,24,26]),([w72,w5,w0,w2,w38],[2,7,5,17,8,1,19,13,6,25]),([w66,w5,w0,w2,w38],[2,7,8,15,1,4,24,25,26]),([w46,w5,w0,w27,w1],[8,4,2,5,1,16,10,28,19,24,26]),([w5,w0,w2,w1,w320],[2,1,3,6,17,9,4]),([w44,w5,w0,w27,w1],[4,14,1,2,3,13,18,19,8,24,27,26]),([w44,w45,w5,w0,w1],[4,7,9,13,1,8,10,24,2])]
noncomputable def s4_G4x3:=[([w5,w0,w2,w310,w1],[2,1,5,4,7,11,25,6,24]),([w5,w0,w2,w1,w201],[1,5,2,9,6,7,8,3,4,26,0]),([w99,w5,w0,w2,w18],[1,12,6,17,4,11,5,13,16,20,27,25]),([w5,w0,w2,w1,w200],[1,5,7,6,9,24,16,8,25]),([w5,w0,w2,w57,w1],[2,1,5,8,7,19,25,6,24])]
noncomputable def s4_G4x4:=[([w5,w0,w2,w191,w1],[2,1,5,4,10,13,22,11,3,6,27,26]),([w61,w0,w2,w27,w1],[4,8,5,1,2,16,14,9,19,3,26])]
noncomputable def s4_G4x5:=[([w124,w5,w0,w2,w1],[7,4,2,1,24,26,25,11,0]),([w229,w5,w0,w2,w1],[10,1,5,6,2,9,7,13,29]),([w5,w111,w2,w1],[2,5,3,6,19,4,17,15,29,24,26,25,0]),([w5,w0,w111,w2,w1],[5,10,14,29,15,3,25,19]),([w5,w0,w289,w2,w1],[5,1,14,3,12,4,2]),([w103,w5,w0,w2,w1],[6,2,3,12,4,1,18,9,29,25]),([w176,w5,w0,w2,w1],[7,10,4,2,3,25,1,11,6,26]),([w134,w5,w0,w2,w1],[7,10,8,2,4,3,11,25]),([w5,w0,w62,w2,w18],[1,5,3,21,11,4,13,6,8,25,0]),([w72,w5,w0,w2,w18],[6,3,11,5,1,19,13,29,16,25,26]),([w66,w5,w0,w2,w18],[3,12,1,15,4,11,10,16,6,25,27,26]),([w103,w0,w2,w1],[18,3,1,12,4,6,9,29,25,24,0])]
noncomputable def s4_G4x6:=[([w5,w0,w96,w2,w1],[1,5,3,14,11,25,9,27]),([w5,w0,w2,w138,w1],[2,1,4,15,8,9,3])]
noncomputable def s4_G4x7:=[([w66,w15,w5,w0,w2],[3,7,2,10,1,6,13,25,11]),([w103,w0,w2,w1,w18],[3,6,5,1,9,16,11,12,18,4,26]),([w5,w0,w62,w38],[1,5,2,7,6,3,12,10,24,20,0]),([w102,w0,w2,w1,w18],[3,5,1,6,9,16,11,12,7,13,29]),([w5,w0,w2,w193,w1],[1,3,4,12,5,24,16,26,27,0]),([w39,w45,w5,w0,w1],[1,15,8,9,7,6,24,2,5]),([w5,w0,w2,w1,w199],[1,5,3,2,9,6,4]),([w66,w39,w5,w0,w2],[2,7,10,3,4,13,11,6,25,26]),([w81,w5,w0,w2,w1],[1,5,2,9,8,6,3,20,27,25]),([w39,w5,w0,w27,w1],[1,14,8,15,3,2,10,5,19,20,27,24]),([w5,w0,w62,w27,w1],[1,5,2,21,3,10,6,8,4,24,0])]
noncomputable def s4_D4:=(BN (BN (BN (BL s4_G4x0) (BL s4_G4x1)) (BN (BL s4_G4x2) (BL s4_G4x3))) (BN (BN (BL s4_G4x4) (BN (BL s4_G4x5) (BL s4_G4x6))) (BL s4_G4x7)))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
theorem s4_C4x4 : K true s4_T s4_t 3 s4_D3 s4_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x5 : K true s4_T s4_t 3 s4_D3 s4_G4x5 = true := rfl
theorem s4_C4x6 : K true s4_T s4_t 3 s4_D3 s4_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x7 : K true s4_T s4_t 3 s4_D3 s4_G4x7 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LL s4_B s4_W s4_I3 s4_C4x1)) (LN (LL s4_B s4_W s4_I3 s4_C4x2) (LL s4_B s4_W s4_I3 s4_C4x3))) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x4) (LN (LL s4_B s4_W s4_I3 s4_C4x5) (LL s4_B s4_W s4_I3 s4_C4x6))) (LL s4_B s4_W s4_I3 s4_C4x7)))
noncomputable def s4_G5x0:=[([w5,w0,w2,w1,w38],[1,5,2,7,8,6,9,14,12,25,24,26,27,0]),([w5,w0,w2,w27,w1],[5,4,1,8,2,14,27,21,30,24,25,26,0]),([w46,w5,w0,w2,w1],[8,2,4,24,5,3,26,9,12,1,15,27,25,28,0]),([w44,w5,w0,w2,w1],[2,4,7,12,1,3,13,17,26,9,24,27,25,0]),([w45,w5,w0,w2,w1],[1,5,8,4,7,14,9,24,27,2,26,25,0]),([w99,w5,w0,w2,w1],[17,2,9,1,6,4,24,7,13,8,14,20,25,26,27,0])]
noncomputable def s4_G5x1:=[([w53,w5,w0,w2,w1],[3,4,6,8,2,5,9,27,17,15,26,24,25,0]),([w5,w0,w62,w2,w1],[1,5,2,21,10,13,7,24,4,3,25,6,8,26,27,0]),([w72,w5,w0,w2,w1],[6,2,3,5,4,7,25,26,14,1,17,11,27,24,29,0]),([w66,w5,w0,w2,w1],[2,3,7,14,4,1,10,15,9,26,25,27,24,0]),([w5,w0,w2,w1,w18],[5,3,1,6,9,12,27,21,31,25,24,26,0]),([w15,w5,w0,w2,w1],[1,5,6,3,7,12,2,25,27,9,26,24,0]),([w39,w5,w0,w2,w1],[15,9,2,1,8,3,25,7,10,6,12,20,24,26,27,0])]
noncomputable def s4_D5:=(BN (BL s4_G5x0) (BL s4_G5x1))
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x1 : K true s4_T s4_t 4 s4_D4 s4_G5x1 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LN (LL s4_B s4_W s4_I4 s4_C5x0) (LL s4_B s4_W s4_I4 s4_C5x1))
noncomputable def s4_G6x0:=[([w5,w0,w2,w1],[1,5,2,3,14,4,12,7,27,9,26,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,8,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w5,w10],[1,3,2])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w5,w10,w2],[1,6,3,2,5]),([w7,w5,w0],[1,4,0]),([w45,w5,w2],[1,6,0]),([w5,w10],[1,8,2,3]),([w5,w10,w0],[1,4,7,5,2])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w5,w0,w2],[1,2,5,4,6,3,7,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,8,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w297,w2],[1,2]),([w0,w298],[1,6])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w46,w0,w2],[1,4,3]),([w175,w0,w2],[1,4,2,7,0]),([w0,w54,w2],[3,5,1,6,2,0]),([w53,w0,w2],[7,3,1])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w5,w0,w2],[2,5,4,8,3,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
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
noncomputable def s7_G2x0:=[([w5,w0,w2],[1,2,4,3])]
noncomputable def s7_D2:=(BL s7_G2x0)
theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 63 (rfl)
def s8_T : Nat := 0x2ce42ce42ce42ce42ce42ce42ce42ce4
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[2,1,0])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s8_B s5_B s5_L rfl,mkSlice (w:=8) s8_B s6_B s6_L rfl,mkSlice (w:=4) s8_B s7_B s7_L rfl,mkSlice (w:=0) s8_B s3_B s3_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,1,2)]))) (RL (0,[(0,1,2)]))) (RN (RL (1,[])) (RL (1,[(2,0,1)])))) (RN (RN (RL (2,[])) (RL (0,[(2,1,2)]))) (RN (RL (0,[])) (RL (1,[(0,0,2)])))))
def s8_t : Tabs := (9,26,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RN (RL (2,3)) (RL (11,9))) (RN (RL (10,8)) (RL (5,3)))) (RN (RN (RL (11,3)) (RL (10,4))) (RL (13,12)))) (RN (RN (RN (RL (6,14)) (RL (6,0))) (RL (6,4))) (RN (RN (RL (7,3)) (RL (7,4))) (RL (2,4))))) (RN (RN (RN (RN (RL (2,0)) (RL (2,1))) (RN (RL (13,15)) (RL (6,3)))) (RN (RN (RL (5,1)) (RL (11,8))) (RL (13,9)))) (RN (RN (RN (RL (5,4)) (RL (13,14))) (RL (5,12))) (RN (RN (RL (10,14)) (RL (5,0))) (RL (7,15)))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w5,w0,w2,w311],[2,10,4,1,7,28,29]),([w26,w61,w0,w2],[1,4,7,18,5,9,10,28]),([w82,w130,w0,w2],[1,4,2,11,27]),([w61,w17,w0,w2],[1,7,4,5,3,18,9,11]),([w5,w17,w97,w2],[1,7,8,2,5,3,4,9,6]),([w5,w17,w110,w2],[18,7,4,5,3,9,2,11]),([w241,w5,w0,w2],[3,4,1,9,11,7,30,27])]
noncomputable def s8_G3x1:=[([w61,w10,w0,w1],[4,3,7,8,1,12,18,9,28]),([w253,w5,w0,w1],[8,4,3,15,1,12,21,30,28,27]),([w82,w17,w273,w2],[8,7,31]),([w26,w7,w45,w5],[4,1,7,2,11,21,28]),([w83,w0,w2,w1],[4,3,1,2,5,15,6,9]),([w174,w5,w17,w2],[4,2,6,5,3,1,7,29]),([w83,w17,w0,w2],[4,6,1,5,3,2,9,15]),([w5,w136,w17,w2],[2,4,5,3,8,6,18]),([w26,w83,w0,w2],[1,4,6,8,2,3,5])]
noncomputable def s8_D3:=(BN (BL s8_G3x0) (BL s8_G3x1))
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C3x1 : K true s8_T s8_t 2 s8_D2 s8_G3x1 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LN (LL s8_B s8_W s8_I2 s8_C3x0) (LL s8_B s8_W s8_I2 s8_C3x1))
noncomputable def s8_G4x0:=[([w44,w53,w0,w2,w1],[5,1,8,2,4,3,22,24,12,11,9,30,0]),([w5,w73,w0,w2,w1],[1,5,4,3,2,11,9,27]),([w26,w46,w5,w0,w2],[16,9,10,5,3,2,4,7,26,8,1]),([w26,w44,w5,w0,w2],[5,3,9,17,8,4,2,1,7,24,10]),([w130,w5,w17,w0,w2],[1,4,11,2,5,9,8,27,28,0])]
noncomputable def s8_G4x1:=[([w5,w17,w0,w2,w27],[4,1,5,3,10,15,11,7,2,6,31,0]),([w26,w5,w0,w2,w27],[4,1,7,11,5,21,10,9,6,28,32,0]),([w5,w0,w97,w2,w1],[1,7,5,10,8,20,3,2,25,28,30,27,29,0]),([w5,w0,w110,w2,w1],[1,3,4,7,17,5,28,6,27,29,0]),([w240,w5,w0,w2,w1],[5,2,1,7,8,4,10,6,23,3,11,9,27,29]),([w61,w5,w0,w2,w1],[10,2,8,7,3,5,28]),([w177,w5,w0,w2,w1],[7,2,8,3,4,1,20,12,11,9,30,28,27,29]),([w45,w5,w0,w2,w1],[1,3,4,5,2,28,6,9,27,29]),([w26,w45,w5,w0,w2],[4,1,7,2,5,10,6,9,28,0])]
noncomputable def s8_G4x2:=[([w5,w17,w0,w2,w312],[4,1,2,11,16,3,10,8,5,27]),([w61,w0,w2,w1],[18,10,1,8,3,7,5,28,30,29,0]),([w261,w5,w0,w2,w1],[1,5,4,3,2,11,6,9]),([w45,w5,w0,w187,w2],[1,4,5,3,2,11,6,9,7,19,29]),([w258,w5,w0,w2,w1],[2,4,3,1,5,11,9,27]),([w45,w5,w17,w0,w2],[1,4,5,3,11,6,9,2,7,19,0]),([w130,w5,w0,w2,w1],[1,13,2,5,11,27,9,8,29]),([w46,w5,w17,w0,w2],[16,2,5,1,8,4,7,3,9,11,31,0]),([w44,w5,w17,w0,w2],[5,2,3,4,8,1,7,9,11,31,0]),([w92,w46,w0,w2,w1],[5,4,1,18,3,11,28,20,12,9,30])]
noncomputable def s8_G4x3:=[([w262,w5,w0,w2,w1],[5,2,16,4,1,10,7,3,15,6,9,0]),([w174,w5,w0,w2,w1],[4,3,1,6,8,2,12,10,27,29,0]),([w83,w5,w0,w2,w1],[6,8,2,17,3,5,4]),([w178,w5,w0,w2,w1],[2,10,5,3,1,28,30,27,29]),([w26,w5,w10,w0,w2],[4,1,5,6,28,2,10,7,21,9,32,0]),([w10,w0,w189,w2,w1],[5,1,13,3,2,10,7,15,6,9,0]),([w7,w5,w17,w0,w2],[4,1,5,3,2,7,10,6,11,19]),([w5,w136,w0,w2,w1],[4,8,6,3,17,22,12,30,28,27,29,0]),([w83,w0,w2,w1],[2,1,8,6,3,17,5,11,28,29,0]),([w7,w45,w5,w0,w1],[1,5,4,3,2,14,6,19,28,0])]
noncomputable def s8_G4x4:=[([w53,w92,w0,w2,w1],[7,5,6,3,30,4,12,2,9]),([w257,w5,w0,w2,w1],[6,8,4,3,1,27,12,10,29]),([w82,w0,w2,w1],[2,1,8,6,33,27,11,28,31]),([w82,w5,w0,w2,w1],[8,6,2,3,31,9,27]),([w124,w5,w0,w2,w1],[2,8,6,17,5,3,27]),([w237,w5,w0,w2,w1],[4,6,5,1,7,27,13,10,14,29]),([w7,w46,w5,w0,w1],[5,1,10,11,16,7,28,2,3]),([w5,w56,w0,w2,w1],[4,3,1,6,7,12,27,9,14,29])]
noncomputable def s8_G4x5:=[([w53,w5,w0,w2,w199],[7,6,1,2,3,12,10,23,8,9,27,30]),([w5,w0,w111,w2,w1],[4,3,1,6,7,5,27,10,29]),([w5,w10,w0,w27,w1],[4,3,7,8,1,6,12,2,15,21,14,28,0]),([w176,w5,w0,w2,w1],[8,6,2,5,13,27,20,9,30,29]),([w134,w5,w0,w2,w1],[2,10,8,7,16,3,28]),([w45,w5,w0,w2,w200],[1,4,5,2,7,10,14,19,9,27,28]),([w134,w0,w2,w1],[4,2,10,8,6,16,1,3,27,34])]
noncomputable def s8_G4x6:=[([w46,w5,w0,w62,w1],[2,10,7,1,8,5,34,28,30]),([w44,w5,w0,w62,w1],[10,2,4,13,7,1,6,14,5,28]),([w5,w10,w17,w0,w2],[4,5,3,1,2,11,7,9,15,6,31,0]),([w5,w0,w2,w98],[4,2,10,8,6,3,1,27,30,29]),([w26,w7,w5,w0,w2],[4,1,5,6,28,11,9,7,10,0]),([w5,w0,w96,w2,w1],[4,3,1,6,7,5,27,9,29])]
noncomputable def s8_G4x7:=[([w5,w10,w0,w2,w1],[4,3,5,1,2,28,7,9,30,0]),([w46,w5,w10,w0,w1],[16,6,1,2,5,8,25,22,3,9,28,30]),([w44,w5,w10,w0,w1],[5,3,17,2,4,1,7,8,28,30])]
noncomputable def s8_G4x8:=[([w5,w0,w188,w2],[4,2,3,6,1,5,7,31,11,27,29]),([w53,w5,w0,w188,w2],[7,3,6,1,2,8,4,31,9,29]),([w45,w5,w10,w0,w1],[1,3,4,7,8,28,6,14,12,2,9]),([w39,w46,w5,w0,w1],[9,10,16,3,8,14,5,1,2,28,30]),([w5,w0,w187,w2],[4,2,3,8,6,17,5,1,11,27,29]),([w5,w0,w296,w2,w1],[2,1,5,3,11,23,4,6,24,9,7,0]),([w83,w10,w0,w2,w1],[3,5,2,1,6,11,8,15,9,28,30])]
noncomputable def s8_G4x9:=[([w5,w0,w2,w193,w1],[4,5,1,6,7,3,27,10,29]),([w92,w5,w17,w0,w2],[6,8,3,31,7,1,2,9]),([w26,w92,w5,w0,w2],[6,7,4,3,30,2,1,10,20,9,8]),([w53,w5,w17,w0,w2],[7,6,1,8,4,32,3,2,31]),([w26,w53,w5,w0,w2],[6,7,1,31,3,4,10,9,22,8]),([w82,w17,w0,w2],[8,6,2,1,4,3,11,31,9,27,33,0]),([w82,w5,w17,w0,w2],[8,6,2,31,9,27]),([w5,w17,w0,w2],[4,6,1,3,5,2,7,11,27,31,29]),([w17,w0,w299,w2],[6,2,1,4,16,5,7,11,31,27,10,3,32])]
noncomputable def s8_D4:=(BN (BN (BN (BL s8_G4x0) (BL s8_G4x1)) (BL s8_G4x2)) (BN (BN (BL s8_G4x3) (BN (BN (BL s8_G4x4) (BL s8_G4x5)) (BL s8_G4x6))) (BN (BL s8_G4x7) (BN (BL s8_G4x8) (BL s8_G4x9)))))
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x1 : K true s8_T s8_t 3 s8_D3 s8_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x2 : K true s8_T s8_t 3 s8_D3 s8_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x3 : K true s8_T s8_t 3 s8_D3 s8_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x4 : K true s8_T s8_t 3 s8_D3 s8_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x5 : K true s8_T s8_t 3 s8_D3 s8_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x6 : K true s8_T s8_t 3 s8_D3 s8_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x7 : K true s8_T s8_t 3 s8_D3 s8_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x8 : K true s8_T s8_t 3 s8_D3 s8_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x9 : K true s8_T s8_t 3 s8_D3 s8_G4x9 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LN (LN (LN (LL s8_B s8_W s8_I3 s8_C4x0) (LL s8_B s8_W s8_I3 s8_C4x1)) (LL s8_B s8_W s8_I3 s8_C4x2)) (LN (LN (LL s8_B s8_W s8_I3 s8_C4x3) (LN (LN (LL s8_B s8_W s8_I3 s8_C4x4) (LL s8_B s8_W s8_I3 s8_C4x5)) (LL s8_B s8_W s8_I3 s8_C4x6))) (LN (LL s8_B s8_W s8_I3 s8_C4x7) (LN (LL s8_B s8_W s8_I3 s8_C4x8) (LL s8_B s8_W s8_I3 s8_C4x9)))))
noncomputable def s8_G5x0:=[([w5,w0,w2,w27,w1],[4,3,11,8,28,10,7,13,1,5,15,2,6,30,29,27,0]),([w46,w5,w0,w2,w1],[2,10,5,16,1,8,30,28,3,34,27,0]),([w44,w5,w0,w2,w1],[17,5,3,2,8,4,28,30,1,13,29,27,0]),([w45,w5,w0,w2,w1],[1,13,5,2,8,17,7,3,28,6,29,19,30,27,0])]
noncomputable def s8_G5x1:=[([w5,w10,w0,w2,w1],[4,3,5,2,1,6,17,13,14,28,30,7,15,27,29,0]),([w92,w5,w0,w2,w1],[6,3,5,8,2,4,7,30,9,11,1,13,28,27,29,0]),([w53,w5,w0,w2,w1],[7,5,6,1,2,8,3,30,9,11,4,29,28,27,33,0]),([w5,w0,w62,w2,w1],[4,2,10,13,7,1,27,29,6,30,28,0]),([w7,w5,w0,w2,w1],[1,13,5,3,11,6,10,28,2,7,19,14,30,29,27,0]),([w72,w5,w0,w2,w1],[10,2,14,7,4,1,29,27,30,28,0]),([w15,w5,w0,w2,w1],[13,1,14,8,27,2,29,11,35,28,0]),([w5,w17,w0,w2],[4,8,6,1,3,5,2,31,11,29,27,0]),([w26,w5,w0,w2],[1,4,7,6,29,9,10,3,5,8,32,2,0]),([w5,w17,w0,w2,w1],[4,8,6,2,27,1,29,11,31,5,30,28,0]),([w39,w5,w0,w2,w1],[9,4,10,27,1,29,7,6,5,30,28,0])]
noncomputable def s8_D5:=(BN (BL s8_G5x0) (BL s8_G5x1))
set_option maxHeartbeats 0 in theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C5x1 : K true s8_T s8_t 4 s8_D4 s8_G5x1 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LN (LL s8_B s8_W s8_I4 s8_C5x0) (LL s8_B s8_W s8_I4 s8_C5x1))
noncomputable def s8_G6x0:=[([w5,w0,w2,w1],[4,2,10,8,6,3,5,1,29,30,0])]
noncomputable def s8_D6:=(BL s8_G6x0)
theorem s8_C6x0 : K true s8_T s8_t 5 s8_D5 s8_G6x0 = true := rfl
theorem s8_I6 : LevelNT true s8_T 6 s8_D6 := (LL s8_B s8_W s8_I5 s8_C6x0)
theorem s8_L : LowN true s8_R s8_T 7 := lowSearchT s8_B s8_I6 5 (rfl)
def s9_T : Nat := 0xef20ef20ef20ef20ef20ef20ef20ef2
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,3,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[3,0,1])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s6_B s6_L rfl,mkSlice (w:=0) s9_B s7_B s7_L rfl,mkSlice (w:=0) s9_B s3_B s3_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,1)]))) (RL (0,[]))) (RN (RN (RL (2,[])) (RL (0,[(3,0,2)]))) (RL (0,[(1,0,1),(0,3,2)]))))
def s9_t : Tabs := (6,20,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (6,2))) (RL (9,13))) (RN (RL (9,8)) (RL (9,12)))) (RN (RN (RN (RL (10,8)) (RL (1,8))) (RL (10,3))) (RN (RL (1,3)) (RL (4,2))))) (RN (RN (RN (RN (RL (4,12)) (RL (7,8))) (RL (6,3))) (RN (RL (1,2)) (RL (11,13)))) (RN (RN (RN (RL (4,0)) (RL (10,14))) (RL (10,2))) (RN (RL (5,3)) (RL (11,3)))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D0 : BTree StP := BL []
theorem s9_I0 : LevelNT true s9_T 0 s9_D0 := levelEmpty
noncomputable def s9_G1x0:=[([w79,w126],[1,6,4])]
noncomputable def s9_D1:=(BL s9_G1x0)
theorem s9_C1x0 : K true s9_T s9_t 0 s9_D0 s9_G1x0 = true := rfl
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := (LL s9_B s9_W s9_I0 s9_C1x0)
noncomputable def s9_G2x0:=[([w126,w27,w1],[1,6,5,18,23,0]),([w79,w2,w142],[6,2,24,0]),([w79,w54,w2],[1,6,2,8,0])]
noncomputable def s9_D2:=(BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0:=[([w126,w0,w2,w1],[6,11,2,10,1,4,23,0]),([w5,w2,w98,w27],[1,8,2,15,11,6,4,3,24,22]),([w54,w2,w27,w1],[1,2,11,6,8,4,23,0]),([w2,w27,w142,w1],[2,11,13,6,1,5,23,0]),([w54,w2,w1,w18],[1,10,3,4,14,21]),([w242,w0,w2,w1],[10,13,2,11,6]),([w5,w0,w2,w98],[1,4,7,24,10,11,22,21]),([w79,w5,w2,w27],[1,16,2,7,8,15,3,9,0]),([w0,w2,w142,w1],[11,2,6,8,13,3,4,1,5]),([w79,w5,w0,w2],[16,1,3,17,9,23,21,0])]
noncomputable def s9_D3:=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w7,w5,w2,w1],[1,2,16,7,3,9,4,5,21,8,22]),([w0,w54,w2,w1],[4,11,2,10,6,1,5,9,23,21,0]),([w5,w0,w2,w1,w38],[1,3,7,5,20,9,2,4,22]),([w5,w2,w27,w1],[1,2,8,7,3,15,5,14,22,25,21,0]),([w5,w0,w2,w27,w1],[1,12,2,21,25,10,19,22,0]),([w5,w0,w2,w1,w18],[1,4,9,5,3,14,12,7,21,0]),([w15,w5,w0,w2,w1],[5,9,4,1,7,3,8,12,21,26]),([w0,w2,w141,w1],[3,2,12,7,13,10,1,5,22,23,0]),([w39,w5,w0,w2,w1],[5,3,7,1,4,9,10,8,2,22])]
noncomputable def s9_D4:=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
noncomputable def s9_G5x0:=[([w5,w0,w2,w1],[1,3,17,9,2,23,12,7,5,21,22,0])]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0x1afa1afa1afa1afa1afa1afa1afa1afa
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s1_B s1_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w5,w0,w2,w1],[1])]
noncomputable def s10_D4:=(BL s10_G4x0)
theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 5 (rfl)
def s11_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,8,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D0 : BTree StP := BL []
theorem s11_I0 : LevelNT true s11_T 0 s11_D0 := levelEmpty
noncomputable def s11_G1x0:=[([w189,w2],[1,2]),([w5,w268],[1,3,2])]
noncomputable def s11_D1:=(BL s11_G1x0)
theorem s11_C1x0 : K true s11_T s11_t 0 s11_D0 s11_G1x0 = true := rfl
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := (LL s11_B s11_W s11_I0 s11_C1x0)
noncomputable def s11_G2x0:=[([w5,w10,w2],[1,2,3,4,6,0]),([w45,w5,w2],[1,5,3]),([w5,w54,w2],[3,4,1]),([w173,w5,w2],[3,4,7,2,0])]
noncomputable def s11_D2:=(BL s11_G2x0)
set_option maxHeartbeats 0 in theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
noncomputable def s11_G3x0:=[([w5,w0,w2],[1,2,4,6,8,5,0])]
noncomputable def s11_D3:=(BL s11_G3x0)
theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 63 (rfl)
def s12_T : Nat := 0x88fa88fa88fa88fa88fa88fa88fa88fa
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,7,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w5,w0,w2,w1],[1,3,4,6,7,5,2])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 5 (rfl)
def s13_T : Nat := 0x1af01af01af01af01af01af01af01af0
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[2,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s13_B s6_B s6_L rfl,mkSlice (w:=0) s13_B s5_B s5_L rfl,mkSlice (w:=8) s13_B s11_B s11_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,1),(0,3,2)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,1)]))) (RL (0,[(1,0,1)]))))
def s13_t : Tabs := (6,13,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (12,14)) (RL (9,10))) (RN (RL (9,1)) (RL (7,3)))) (RN (RN (RL (12,13)) (RL (5,0))) (RL (9,8)))) (RN (RN (RN (RL (4,0)) (RL (4,1))) (RL (6,14))) (RN (RN (RL (5,1)) (RL (6,2))) (RL (5,13))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w5,w0,w2,w309],[1,3,2,6,5,4,18])]
noncomputable def s13_D3:=(BL s13_G3x0)
theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
noncomputable def s13_G4x0:=[([w175,w5,w0,w2,w1],[5,6,1,7,4,3,2,9,11,13,14,15]),([w46,w5,w0,w2,w1],[5,1,6,8,7,2,3,4,9,10,12,14,15]),([w44,w5,w0,w2,w1],[8,1,5,3,2,6,7,4,19,11,14]),([w5,w0,w2,w141,w1],[1,6,5,3,4,17,10,7,2,14,16,0])]
noncomputable def s13_D4:=(BL s13_G4x0)
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
noncomputable def s13_G5x0:=[([w5,w0,w2,w1],[7,15,2,5,6,16,3,1,4,14,0])]
noncomputable def s13_D5:=(BL s13_G5x0)
theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 5 (rfl)
def s14_T : Nat := 0x3ddfa5003ddfa5003ddfa5003ddfa50
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,0,4),(3,1,9),(4,0,16)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x33333333333333333333333333333333,7,[3,0,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0,4,3,1]),(0xcccccccccccccccccccccccccccccccc,6,[2,0,4,3]),(0x55555555555555555555555555555555,5,[2,1,4,3]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[4,1,2,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0x55005500550055005500550055005500,4,[2,1,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1,3,4]),(0xcccc0000cccc0000cccc0000cccc,3,[3,2,0])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s4_B s4_L rfl,mkSlice (w:=0) s14_B s8_B s8_L rfl,mkSlice (w:=2) s14_B s9_B s9_L rfl,mkSlice (w:=0) s14_B s10_B s10_L rfl,mkSlice (w:=17) s14_B s11_B s11_L rfl,mkSlice (w:=0) s14_B s12_B s12_L rfl,mkSlice (w:=1) s14_B s13_B s13_L rfl,mkSlice (w:=8) s14_B s11_B s11_L rfl,mkSlice (w:=5) s14_B s6_B s6_L rfl,mkSlice (w:=2) s14_B s3_B s3_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,1),(3,4,3)]))) (RL (1,[(0,1,2)]))) (RN (RL (0,[(0,0,3)])) (RL (1,[(2,1,3)])))) (RN (RN (RL (9,[])) (RL (0,[(2,0,3)]))) (RN (RL (3,[])) (RL (0,[(3,0,1),(3,4,3)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(0,0,1)]))) (RL (0,[(3,0,3)]))) (RN (RL (0,[])) (RL (0,[(0,1,3)])))) (RN (RN (RL (6,[])) (RL (1,[(0,1,2),(1,4,0)]))) (RN (RL (1,[(2,1,3),(2,0,2)])) (RL (2,[(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,0,2)]))) (RL (0,[(1,0,3)]))) (RN (RL (3,[(3,1,2)])) (RL (0,[(2,1,3)])))) (RN (RN (RL (2,[])) (RL (0,[(3,0,3),(1,4,2)]))) (RN (RL (1,[(2,1,3),(2,1,2)])) (RL (1,[(2,1,3),(0,0,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(3,0,1)]))) (RL (1,[(0,1,2),(3,4,0)]))) (RN (RL (0,[(3,0,1),(1,4,2)])) (RL (2,[(2,1,3)])))) (RN (RN (RL (5,[])) (RL (1,[(2,1,3),(0,1,2)]))) (RN (RL (0,[(0,0,3),(3,4,1)])) (RL (1,[(0,0,2),(3,4,1)])))))))
def s14_t : Tabs := (36,31,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RL (4,0)) (RL (4,2))) (RN (RL (23,21)) (RL (24,10)))) (RN (RN (RL (18,2)) (RL (18,10))) (RN (RL (23,7)) (RL (16,0))))) (RN (RN (RN (RL (9,8)) (RL (25,27))) (RN (RL (16,17)) (RL (20,17)))) (RN (RN (RL (18,26)) (RL (11,3))) (RN (RL (16,2)) (RL (12,8)))))) (RN (RN (RN (RN (RL (24,26)) (RL (14,30))) (RN (RL (4,5)) (RL (24,0)))) (RN (RN (RL (11,27)) (RL (6,2))) (RN (RL (20,28)) (RL (24,28))))) (RN (RN (RN (RL (25,29)) (RL (6,7))) (RN (RL (9,1)) (RL (19,3)))) (RN (RN (RL (19,17)) (RL (16,8))) (RL (13,5)))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0:=[([w68,w5,w138,w1,w9],[10,4,1,7,16,8,2,5,27,3,6,14,13,15,43]),([w68,w5,w190,w1,w9],[36,14,11,3,12,2,8,1,6,18,32,25,13]),([w123,w68,w2,w1,w9],[11,1,7,10,4,8,5,12,14,13,9,18,41,15,32,33,47])]
noncomputable def s14_D5:=(BL s14_G5x0)
set_option maxHeartbeats 0 in theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_C5x0)
noncomputable def s14_G6x0:=[([w72,w5,w0,w2,w86,w9],[32,22,2,4,39,24,13,23,16,7,10,9,14,3,20,11,6]),([w66,w5,w0,w2,w86,w9],[33,8,4,22,13,32,14,7,23,16,24,9,2,39]),([w123,w0,w2,w86,w1,w9],[36,4,11,33,9,2,5,51,3,10,1,15,32]),([w0,w2,w86,w1,w325,w9],[36,4,11,2,1,32,9,54,3,15,5,33]),([w5,w0,w2,w1,w323,w9],[32,1,2,9,33,13,7,4,60,16,28,35,34]),([w123,w0,w2,w1,w9],[33,9,13,1,47,10,5,7,2,16,4,32,35,36,0]),([w5,w0,w190,w1,w9],[33,34,8,53,14,12,6,10,3,37,36,35,0]),([w161,w68,w5,w2,w1,w9],[36,11,4,32,8,1,45,3,33,5,25,0])]
noncomputable def s14_G6x1:=[([w66,w68,w5,w2,w1,w9],[32,1,8,41,4,13,59,46,6,10,15,33,0]),([w260,w5,w0,w2,w1,w9],[32,1,2,30,64,6,44,63,19,8,17,12,39]),([w68,w5,w2,w86,w1,w9],[36,4,11,32,2,1,9,55,3,15,6,0]),([w68,w72,w5,w2,w1,w9],[4,1,32,19,9,6,5,41,62,61,15,3]),([w5,w0,w138,w1,w9],[33,34,7,6,2,43,16,20,3,1,32,0]),([w5,w0,w304,w1,w9],[34,33,8,29,7,32,5,12,42,37])]
noncomputable def s14_D6:=(BN (BL s14_G6x0) (BL s14_G6x1))
set_option maxHeartbeats 0 in theorem s14_C6x0 : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x1 : K true s14_T s14_t 5 s14_D5 s14_G6x1 = true := rfl
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LN (LL s14_B s14_W s14_I5 s14_C6x0) (LL s14_B s14_W s14_I5 s14_C6x1))
noncomputable def s14_G7x0:=[([w72,w5,w0,w2,w1,w9],[33,19,4,6,66,7,65,1,38,3,17,21,32,0]),([w66,w5,w0,w2,w1,w9],[33,13,8,1,67,38,7,6,34,32,10,17,35,46,0]),([w161,w5,w0,w2,w1,w9],[33,9,10,1,50,11,6,16,4,2,18,32,5,3,45,26,34,35,40,36,0]),([w68,w5,w2,w1,w9],[4,1,3,7,11,56,12,37,5,6,2,8,32,42,0]),([w5,w0,w2,w86,w1,w9],[10,48,9,40,33,13,32,1,2,3,11,4,12,21,38,0]),([w267,w5,w0,w2,w1,w9],[32,33,1,7,58,5,2,34,11,17,38]),([w225,w5,w0,w2,w1,w9],[32,33,1,12,57,8,5,34,10,17,38,44,35,37,0]),([w5,w0,w2,w1,w9,w341],[33,32,1,49,10,3,6,9,2,7,14,18,21,12,5,37,35,34]),([w226,w5,w0,w2,w1,w9],[32,31,52,20,7,5,3,2,9,1,14,13,33,12,26,39,37,34,35,40])]
noncomputable def s14_D7:=(BL s14_G7x0)
set_option maxHeartbeats 0 in theorem s14_C7x0 : K true s14_T s14_t 6 s14_D6 s14_G7x0 = true := rfl
theorem s14_I7 : LevelNT true s14_T 7 s14_D7 := (LL s14_B s14_W s14_I6 s14_C7x0)
noncomputable def s14_G8x0:=[([w5,w0,w2,w1,w9],[10,35,42,7,5,6,1,4,12,2,8,3,11,38,17,0])]
noncomputable def s14_D8:=(BL s14_G8x0)
theorem s14_C8x0 : K true s14_T s14_t 7 s14_D7 s14_G8x0 = true := rfl
theorem s14_I8 : LevelNT true s14_T 8 s14_D8 := (LL s14_B s14_W s14_I7 s14_C8x0)
theorem s14_L : LowN true s14_R s14_T 9 := lowSearchT s14_B s14_I8 48 (rfl)
def s15_T : Nat := 0x1efefe001efefe001efefe001efefe0
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,0,16)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0,2,3,4])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s4_B s4_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D6 : BTree StP := BL []
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := levelEmpty
noncomputable def s15_G7x0:=[([w5,w0,w2,w1,w9],[1])]
noncomputable def s15_D7:=(BL s15_G7x0)
theorem s15_C7x0 : K true s15_T s15_t 6 s15_D6 s15_G7x0 = true := rfl
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := (LL s15_B s15_W s15_I6 s15_C7x0)
theorem s15_L : LowN true s15_R s15_T 8 := lowSearchT s15_B s15_I7 48 (rfl)
def s16_T : Nat := 0x3a8fda803a8fda803a8fda803a8fda8
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,9,25)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0,3,2,4])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s8_B s8_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D6 : BTree StP := BL []
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := levelEmpty
noncomputable def s16_G7x0:=[([w5,w0,w2,w1,w9],[1])]
noncomputable def s16_D7:=(BL s16_G7x0)
theorem s16_C7x0 : K true s16_T s16_t 6 s16_D6 s16_G7x0 = true := rfl
theorem s16_I7 : LevelNT true s16_T 7 s16_D7 := (LL s16_B s16_W s16_I6 s16_C7x0)
theorem s16_L : LowN true s16_R s16_T 8 := lowSearchT s16_B s16_I7 48 (rfl)
def s17_T : Nat := 0xfeee2000feee2000feee2000feee2
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,0,16)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,4,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s9_B s9_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D5 : BTree StP := BL []
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := levelEmpty
noncomputable def s17_G6x0:=[([w5,w0,w2,w1,w9],[1])]
noncomputable def s17_D6:=(BL s17_G6x0)
theorem s17_C6x0 : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := rfl
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LL s17_B s17_W s17_I5 s17_C6x0)
theorem s17_L : LowN true s17_R s17_T 7 := lowSearchT s17_B s17_I6 48 (rfl)
def s18_T : Nat := 0x256fcfc0256fcfc0256fcfc0256fcfc
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,18,26),(4,1,17)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s13_B s13_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D5 : BTree StP := BL []
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := levelEmpty
noncomputable def s18_G6x0:=[([w5,w0,w2,w1,w9],[1])]
noncomputable def s18_D6:=(BL s18_G6x0)
theorem s18_C6x0 : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LL s18_B s18_W s18_I5 s18_C6x0)
theorem s18_L : LowN true s18_R s18_T 7 := lowSearchT s18_B s18_I6 48 (rfl)
def s19_T : Nat := 0x1ff01ff01ff01ff01ff01ff01ff01ff0
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,3,1])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s1_B s1_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0:=[([w5,w0,w2,w1],[1])]
noncomputable def s19_D4:=(BL s19_G4x0)
theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchT s19_B s19_I4 5 (rfl)
def s20_T : Nat := 0xeee2eee2eee2eee2eee2eee2eee2eee2
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[3,0,1])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s3_B s3_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0:=[([w5,w0,w2,w1],[1])]
noncomputable def s20_D3:=(BL s20_G3x0)
theorem s20_C3x0 : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_C3x0)
theorem s20_L : LowN true s20_R s20_T 4 := lowSearchT s20_B s20_I3 5 (rfl)
def s21_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := []
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  intro s hs; cases hs
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s21_t : Tabs := (0,9,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D0 : BTree StP := BL []
theorem s21_I0 : LevelNT true s21_T 0 s21_D0 := levelEmpty
noncomputable def s21_G1x0:=[([w54,w2],[1,3])]
noncomputable def s21_D1:=(BL s21_G1x0)
theorem s21_C1x0 : K true s21_T s21_t 0 s21_D0 s21_G1x0 = true := rfl
theorem s21_I1 : LevelNT true s21_T 1 s21_D1 := (LL s21_B s21_W s21_I0 s21_C1x0)
noncomputable def s21_G2x0:=[([w54,w2],[1,3,2,5]),([w0,w54,w2],[2,6,4]),([w5,w54,w2],[2,5,1]),([w53,w0,w2],[6,2,1,3,0]),([w173,w5,w2],[4,7,1,3,0])]
noncomputable def s21_D2:=(BL s21_G2x0)
set_option maxHeartbeats 0 in theorem s21_C2x0 : K true s21_T s21_t 1 s21_D1 s21_G2x0 = true := rfl
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := (LL s21_B s21_W s21_I1 s21_C2x0)
noncomputable def s21_G3x0:=[([w5,w0,w2],[1,4,2,3,7,8,9,0])]
noncomputable def s21_D3:=(BL s21_G3x0)
theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchT s21_B s21_I3 63 (rfl)
def s22_T : Nat := 0x3a803a803a803a803a803a803a803a8
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s22_B s21_B s21_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0:=[([w5,w0,w2,w1],[1])]
noncomputable def s22_D4:=(BL s22_G4x0)
theorem s22_C4x0 : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_C4x0)
theorem s22_L : LowN true s22_R s22_T 5 := lowSearchT s22_B s22_I4 5 (rfl)
def s23_T : Nat := 0x2fc02fc02fc02fc02fc02fc02fc02fc
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s23_B s21_B s21_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0:=[([w5,w0,w2,w1],[1])]
noncomputable def s23_D4:=(BL s23_G4x0)
theorem s23_C4x0 : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_C4x0)
theorem s23_L : LowN true s23_R s23_T 5 := lowSearchT s23_B s23_I4 5 (rfl)
def s24_T : Nat := 0x3aa03aa03aa03aa03aa03aa03aa03aa
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s24_B s7_B s7_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D2 : BTree StP := BL []
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := levelEmpty
noncomputable def s24_G3x0:=[([w5,w0,w2,w1],[1])]
noncomputable def s24_D3:=(BL s24_G3x0)
theorem s24_C3x0 : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := rfl
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_C3x0)
theorem s24_L : LowN true s24_R s24_T 4 := lowSearchT s24_B s24_I3 5 (rfl)
def s25_T : Nat := 0x2560256025602560256025602560256
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s25_B s11_B s11_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s25_t : Tabs := (1,0,s25_C.map (mkCut true s25_Z),RE,RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D3 : BTree StP := BL []
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := levelEmpty
noncomputable def s25_G4x0:=[([w5,w0,w2,w1],[1])]
noncomputable def s25_D4:=(BL s25_G4x0)
theorem s25_C4x0 : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := rfl
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LL s25_B s25_W s25_I3 s25_C4x0)
theorem s25_L : LowN true s25_R s25_T 5 := lowSearchT s25_B s25_I4 5 (rfl)
def stop_T : Nat := 0x333362773f0c6a4c333362773f0c6a4c
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,1,9),(4,6,22),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,9,[3,2,5,4,1]),(0xffff0000ffff0000ffff0000ffff,9,[3,2,5,0,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[0,4,3,1,5]),(0xffffffff00000000ffffffff,8,[3,0,4,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[5,3,0,4,1]),(0xa0a00000a0a00000a0a00000a0a0000,4,[3,1,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[2,0,4,5,1]),(0xf000f000f000f000f000f000f000f,5,[0,4,1,5]),(0xaa000000aa000000aa000000aa,4,[5,2,1]),(0xff000000ff000000ff000000ff00,6,[2,5,0,1]),(0x55005500550055005500550055005500,6,[2,5,4,1]),(0xffff000000000000ffff,7,[3,1,0,2]),(0x30303030303030303030303030303030,4,[5,3,0,4]),(0xf0f0f0f000000000f0f0f0f0,5,[3,0,4,1]),(0xf000f00000000000f000f00000000000,4,[0,4,1]),(0xff00ff0000000000ff00ff0000000000,5,[2,0,4,1]),(0x3030303030303030303030303030303,4,[5,3,0,4]),(0xf000f000f000f000f000f000f000f0,4,[5,0,4,1]),(0xcc00cc0000000000cc00cc00,4,[0,4,2]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[2,0,4,5]),(0x5555000055550000555500005555,4,[1,2,5,3]),(0xaaaa000000000000aaaa,3,[3,1,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s14_B s14_L rfl,mkSlice (w:=0) stop_B s14_B s14_L rfl,mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=4) stop_B s17_B s17_L rfl,mkSlice (w:=17) stop_B s2_B s2_L rfl,mkSlice (w:=8) stop_B s18_B s18_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=1) stop_B s11_B s11_L rfl,mkSlice (w:=8) stop_B s13_B s13_L rfl,mkSlice (w:=8) stop_B s13_B s13_L rfl,mkSlice (w:=0) stop_B s8_B s8_L rfl,mkSlice (w:=4) stop_B s20_B s20_L rfl,mkSlice (w:=4) stop_B s22_B s22_L rfl,mkSlice (w:=44) stop_B s21_B s21_L rfl,mkSlice (w:=40) stop_B s23_B s23_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=4) stop_B s24_B s24_L rfl,mkSlice (w:=10) stop_B s21_B s21_L rfl,mkSlice (w:=10) stop_B s25_B s25_L rfl,mkSlice (w:=0) stop_B s12_B s12_L rfl,mkSlice (w:=1) stop_B s7_B s7_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(2,0,3),(1,5,2),(3,1,4)]))) (RN (RL (2,[(1,0,1),(3,4,5)])) (RL (2,[(1,0,1),(0,5,2),(0,4,5)])))) (RN (RN (RL (2,[(1,0,1),(3,3,5)])) (RL (0,[(2,0,1),(1,5,4)]))) (RN (RL (2,[(1,0,1),(3,2,5)])) (RL (1,[(3,1,4),(1,0,5)]))))) (RN (RN (RN (RL (19,[])) (RL (1,[(3,1,4),(1,2,4)]))) (RN (RL (0,[(0,3,4),(0,0,3)])) (RL (3,[(1,1,2),(2,3,5),(2,4,6)])))) (RN (RN (RL (0,[(2,0,4),(1,5,2)])) (RL (0,[(2,0,4),(1,1,2)]))) (RN (RL (1,[(3,1,4),(1,5,2)])) (RL (1,[(0,1,4),(1,2,4)])))))) (RN (RN (RN (RN (RL (21,[])) (RL (1,[(0,0,4),(1,5,2)]))) (RN (RL (0,[(2,0,3),(1,5,2)])) (RL (1,[(0,1,4),(1,0,4),(3,5,6)])))) (RN (RN (RL (9,[])) (RL (0,[(2,0,4),(1,5,1)]))) (RN (RL (1,[(1,2,4),(1,1,2),(0,6,4)])) (RL (1,[(3,1,4),(2,0,4),(1,5,6)]))))) (RN (RN (RN (RL (12,[(1,2,3)])) (RL (0,[(1,2,4),(0,1,5)]))) (RN (RL (0,[(2,0,3),(3,1,4)])) (RL (0,[(0,1,4),(2,0,2),(3,6,4)])))) (RN (RN (RL (2,[(1,0,1),(1,2,3)])) (RL (3,[(1,1,2),(0,5,0),(0,4,5)]))) (RL (0,[(0,3,4),(1,5,2),(2,0,5)])))))) (RN (RN (RN (RN (RN (RL (14,[(1,0,1)])) (RL (1,[(1,1,2),(1,0,2),(2,6,4)]))) (RN (RL (2,[(1,0,1),(3,2,3)])) (RL (0,[(0,1,4),(0,0,4)])))) (RN (RN (RL (10,[])) (RL (2,[(0,3,4)]))) (RN (RL (0,[(0,0,4),(3,1,4)])) (RL (1,[(1,1,4)]))))) (RN (RN (RN (RL (17,[])) (RL (0,[(2,0,2),(1,5,4)]))) (RN (RL (3,[(1,1,2),(0,3,5),(2,3,5)])) (RL (2,[(1,0,1),(1,3,4),(3,4,5)])))) (RN (RN (RL (4,[(1,2,3),(2,4,5)])) (RL (1,[(2,0,4),(1,1,2),(3,5,6)]))) (RN (RL (2,[(1,0,1),(1,3,4),(0,3,4),(2,5,7)])) (RL (1,[(0,1,4),(2,0,4),(1,6,2)])))))) (RN (RN (RN (RN (RL (14,[])) (RL (0,[(3,1,4),(2,0,2)]))) (RN (RL (2,[(1,3,4)])) (RL (2,[(1,0,1),(2,3,4),(2,5,6)])))) (RN (RN (RL (5,[(1,0,1)])) (RL (0,[(1,1,2),(2,5,4)]))) (RN (RL (0,[(0,0,4),(1,1,2)])) (RL (1,[(0,1,4),(1,0,2)]))))) (RN (RN (RN (RL (11,[])) (RL (1,[(1,1,2),(0,5,4)]))) (RN (RL (2,[(3,2,3)])) (RL (1,[(3,1,4),(2,0,5),(1,2,6)])))) (RN (RN (RL (0,[(0,3,4),(3,5,0)])) (RL (2,[(1,0,1),(0,4,5)]))) (RL (3,[(1,1,2),(2,3,4),(1,5,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,1,4),(1,2,4)]))) (RN (RL (10,[(3,0,3)])) (RL (1,[(0,1,4)])))) (RN (RN (RL (4,[(1,2,3),(1,4,5)])) (RL (3,[(0,3,4),(2,0,5)]))) (RN (RL (1,[(1,2,4),(2,5,1)])) (RL (0,[(1,1,4),(2,5,2)]))))) (RN (RN (RN (RL (2,[(1,0,1)])) (RL (0,[(3,1,4),(2,0,4),(1,6,2)]))) (RN (RL (2,[(1,0,1),(1,2,4),(0,5,6)])) (RL (5,[(2,0,1)])))) (RN (RN (RL (8,[(0,1,2)])) (RL (0,[(1,1,2),(1,0,2)]))) (RN (RL (1,[(3,1,4),(2,0,4)])) (RL (1,[(0,1,4),(2,0,4)])))))) (RN (RN (RN (RN (RL (7,[])) (RL (1,[(2,0,2),(3,5,4)]))) (RN (RL (0,[(2,0,4)])) (RL (2,[(1,0,1),(0,3,4)])))) (RN (RN (RL (4,[(1,2,3),(0,4,5)])) (RL (1,[(1,1,2),(0,5,4),(1,0,2)]))) (RN (RL (1,[(2,0,4),(1,5,2)])) (RL (0,[(0,1,4),(2,0,2),(1,6,4)]))))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,1),(1,5,2)]))) (RN (RL (1,[])) (RL (1,[(3,1,4),(1,0,4),(2,6,3)])))) (RN (RN (RL (3,[(0,3,4)])) (RL (11,[(2,0,2),(0,2,3)]))) (RL (0,[(3,3,4)])))))) (RN (RN (RN (RN (RN (RL (7,[(1,0,1)])) (RL (1,[(0,0,4),(1,1,2)]))) (RN (RL (2,[(1,0,1),(3,2,3),(2,5,6)])) (RL (1,[(0,1,4),(1,0,4)])))) (RN (RN (RL (3,[(1,1,2),(2,3,4)])) (RL (0,[(3,2,4)]))) (RN (RL (0,[(1,2,4),(2,5,1)])) (RL (0,[(0,1,4),(2,0,2)]))))) (RN (RN (RN (RL (8,[(3,1,2)])) (RL (0,[(3,1,4),(2,0,4),(1,5,6)]))) (RN (RL (0,[(0,3,4),(3,1,4)])) (RL (0,[(0,1,4),(2,0,4)])))) (RN (RN (RL (3,[(1,1,2),(2,0,5)])) (RL (1,[(2,0,4)]))) (RN (RL (3,[(1,1,2),(1,4,5),(0,3,6),(2,0,7)])) (RL (1,[(0,1,4),(2,0,4),(1,5,6)])))))) (RN (RN (RN (RN (RL (18,[])) (RL (1,[(3,1,4),(3,2,4)]))) (RN (RL (2,[(1,2,4)])) (RL (2,[(1,0,1),(1,3,4),(0,3,4)])))) (RN (RN (RL (3,[(1,1,2),(0,3,4),(0,0,3)])) (RL (0,[(1,2,4),(3,2,4)]))) (RN (RL (1,[(3,1,4)])) (RL (1,[(0,1,4),(3,2,4)]))))) (RN (RN (RN (RL (13,[])) (RL (0,[(2,0,1),(3,5,4)]))) (RN (RL (2,[(1,0,1),(0,3,5),(1,4,6)])) (RL (1,[(3,1,4),(2,0,5)])))) (RN (RN (RL (2,[(1,0,1),(1,3,4),(0,3,5)])) (RL (3,[(1,1,2),(0,4,5)]))) (RL (0,[(0,3,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (18,[(1,0,1)])) (RL (0,[(1,0,4),(2,0,1),(3,6,4)]))) (RN (RL (3,[(1,1,2)])) (RL (0,[(0,1,4)])))) (RN (RN (RL (3,[])) (RL (1,[(2,0,1),(1,5,4)]))) (RN (RL (0,[(0,3,4),(1,5,0)])) (RL (0,[(3,1,4),(1,0,5)]))))) (RN (RN (RN (RL (4,[(1,2,3)])) (RL (1,[(3,1,4),(2,0,4),(1,6,2)]))) (RN (RL (2,[(1,0,1),(0,2,3)])) (RL (3,[(1,1,2),(0,3,5),(0,4,6)])))) (RN (RN (RL (5,[(1,0,2)])) (RL (1,[(2,0,4),(1,1,2)]))) (RN (RL (1,[(3,1,4),(0,0,4)])) (RL (0,[(0,1,4),(1,2,4)])))))) (RN (RN (RN (RN (RL (16,[])) (RL (1,[(0,0,4)]))) (RN (RL (0,[(0,0,3),(3,5,4)])) (RL (2,[(1,0,1),(0,3,4),(1,2,4)])))) (RN (RN (RL (6,[(1,1,2),(0,0,4)])) (RL (1,[(1,2,4),(0,1,5)]))) (RN (RL (0,[(1,2,4),(1,1,2),(0,6,4)])) (RL (1,[(0,1,4),(2,0,2),(3,6,4)]))))) (RN (RN (RN (RL (3,[(1,1,2),(0,3,4)])) (RL (0,[(1,1,2)]))) (RN (RL (2,[(1,0,1),(1,2,4)])) (RL (1,[(3,1,4),(1,0,4)])))) (RN (RN (RL (4,[(2,1,4)])) (RL (3,[(1,1,2),(2,0,5),(2,4,6)]))) (RL (3,[(1,1,2),(0,3,4),(2,5,6)])))))) (RN (RN (RN (RN (RN (RL (20,[])) (RL (1,[(2,0,4),(1,5,1)]))) (RN (RL (0,[(0,0,4)])) (RL (0,[(0,1,4),(1,0,4)])))) (RN (RN (RL (4,[(1,2,3),(3,4,5)])) (RL (0,[(3,2,4),(1,0,2)]))) (RN (RL (0,[(2,0,3)])) (RL (0,[(1,1,4)]))))) (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,2),(3,5,4)]))) (RN (RL (0,[(3,3,4),(3,1,4)])) (RL (2,[(1,2,3),(1,0,1),(0,6,3),(2,2,6)])))) (RN (RN (RL (0,[(0,3,4),(2,0,3)])) (RL (0,[(1,1,2),(1,0,2),(2,6,4)]))) (RN (RL (2,[(1,0,1),(1,2,3),(0,3,5)])) (RL (0,[(0,1,4),(2,0,4),(1,5,6)])))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(3,1,4),(3,2,4)]))) (RN (RL (0,[(3,3,4),(1,5,2)])) (RL (2,[(1,0,1),(1,3,4),(0,4,5)])))) (RN (RN (RL (3,[(1,1,2),(2,3,5)])) (RL (0,[(1,2,4),(1,1,2)]))) (RN (RL (0,[(3,1,4),(2,0,4)])) (RL (0,[(0,1,4),(1,0,2)]))))) (RN (RN (RN (RL (15,[(1,1,2),(0,0,3)])) (RL (1,[(2,0,1)]))) (RN (RL (0,[(3,3,4),(1,5,2),(3,1,4)])) (RL (0,[(3,1,4),(2,0,5),(1,2,6)])))) (RN (RN (RL (0,[(0,3,4),(3,5,0),(3,1,4)])) (RL (3,[(1,1,2),(0,4,5),(2,3,6)]))) (RL (0,[(1,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (19,[(1,1,2)])) (RL (1,[(1,0,4),(2,0,1),(3,6,4)]))) (RN (RL (2,[(1,2,3)])) (RL (1,[(0,1,4),(0,0,4)])))) (RN (RN (RL (3,[(1,1,2),(0,3,5),(2,0,6)])) (RL (0,[(2,0,1)]))) (RN (RL (0,[(0,0,3)])) (RL (1,[(1,1,4),(2,5,2)]))))) (RN (RN (RN (RL (6,[(1,1,2)])) (RL (1,[(2,0,2),(1,5,4)]))) (RN (RL (2,[(1,0,1),(1,2,3),(0,5,6)])) (RL (2,[(1,0,1),(1,2,4),(3,4,5)])))) (RN (RN (RL (0,[(3,1,4)])) (RL (0,[(2,0,4),(1,1,2),(3,5,6)]))) (RN (RL (2,[(1,0,1),(0,3,4),(2,5,6)])) (RL (0,[(0,1,4),(2,0,4),(1,6,2)])))))) (RN (RN (RN (RN (RL (17,[(1,1,2)])) (RL (1,[(3,1,4),(2,0,2)]))) (RN (RL (3,[(1,1,2),(0,0,5)])) (RL (3,[(1,1,2),(0,3,4),(2,0,6)])))) (RN (RN (RL (6,[])) (RL (1,[(1,1,2),(2,5,4)]))) (RN (RL (2,[(2,3,4)])) (RL (1,[(0,1,4),(2,0,2),(1,6,4)]))))) (RN (RN (RN (RL (13,[(1,1,2)])) (RL (0,[(1,1,2),(0,5,4)]))) (RN (RL (2,[(1,0,1),(1,3,4),(0,5,6)])) (RL (0,[(3,1,4),(1,0,4)])))) (RN (RN (RL (2,[(1,0,1),(0,3,5),(1,2,6)])) (RL (2,[(1,0,1),(1,2,4),(0,4,5)]))) (RL (2,[(1,0,1),(0,3,5),(1,2,6),(0,5,7)])))))) (RN (RN (RN (RN (RN (RL (16,[(1,2,3)])) (RL (0,[(0,0,4),(1,5,2)]))) (RN (RL (0,[(2,0,3),(3,5,4)])) (RL (0,[(0,1,4),(1,0,4),(3,5,6)])))) (RN (RN (RL (3,[(1,1,2),(0,3,5)])) (RL (0,[(1,1,2),(0,5,4),(1,0,2)]))) (RN (RL (2,[(1,0,1),(1,2,4),(2,6,3)])) (RL (1,[(0,1,4),(2,0,2)]))))) (RN (RN (RN (RL (2,[(1,0,1),(0,3,5)])) (RL (1,[(2,0,1),(1,5,2)]))) (RN (RL (0,[(0,0,3),(3,1,4)])) (RL (0,[(0,1,4),(3,0,4)])))) (RN (RN (RL (0,[])) (RL (2,[(1,0,1),(3,4,5),(1,3,6)]))) (RN (RL (0,[(2,3,4)])) (RL (1,[(0,1,4),(3,0,4)])))))) (RN (RN (RN (RN (RL (15,[])) (RL (0,[(2,0,2)]))) (RN (RL (3,[(2,3,4)])) (RL (2,[(1,0,1),(3,3,5),(2,4,6)])))) (RN (RN (RL (4,[(1,2,3),(2,1,4)])) (RL (0,[(1,2,4)]))) (RN (RL (0,[(3,1,4),(1,5,2)])) (RL (0,[(0,1,4),(3,2,4)]))))) (RN (RN (RN (RL (7,[(1,0,1),(0,4,2)])) (RL (1,[(2,0,1),(3,5,4)]))) (RN (RL (9,[(3,0,3)])) (RL (0,[(3,1,4),(2,0,5)])))) (RN (RN (RL (2,[(1,0,1),(1,3,4)])) (RL (2,[(1,0,1),(0,4,5),(2,2,6)]))) (RL (2,[(1,0,1),(2,3,4)])))))))))
def stop_t : Tabs := (248,104,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (2,10)) (RL (6,8))) (RN (RL (13,15)) (RL (56,58)))) (RN (RN (RL (9,5)) (RL (45,44))) (RL (6,10)))) (RN (RN (RN (RL (6,4)) (RL (24,16))) (RL (24,12))) (RN (RN (RL (37,39)) (RL (32,42))) (RL (37,23))))) (RN (RN (RN (RN (RL (46,42)) (RL (11,1))) (RN (RL (36,40)) (RL (46,39)))) (RN (RN (RL (27,43)) (RL (11,8))) (RL (37,21)))) (RN (RN (RN (RL (32,0)) (RL (33,40))) (RL (3,0))) (RN (RN (RL (11,10)) (RL (13,1))) (RL (3,10)))))) (RN (RN (RN (RN (RN (RL (19,35)) (RL (11,43))) (RN (RL (6,22)) (RL (25,43)))) (RN (RN (RL (36,4)) (RL (32,17))) (RL (34,50)))) (RN (RN (RN (RL (14,12)) (RL (33,4))) (RL (18,22))) (RN (RN (RL (3,1)) (RL (29,43))) (RL (41,42))))) (RN (RN (RN (RN (RL (9,8)) (RL (3,15))) (RN (RL (13,12)) (RL (2,4)))) (RN (RN (RL (14,42)) (RL (38,35))) (RL (9,10)))) (RN (RN (RN (RL (32,4)) (RL (28,20))) (RL (2,8))) (RN (RN (RL (36,44)) (RL (32,21))) (RL (2,35))))))) (RN (RN (RN (RN (RN (RN (RL (14,10)) (RL (46,43))) (RN (RL (33,21)) (RL (34,4)))) (RN (RN (RL (13,5)) (RL (28,12))) (RL (6,5)))) (RN (RN (RN (RL (6,7)) (RL (33,23))) (RL (18,16))) (RN (RN (RL (32,40)) (RL (19,39))) (RL (9,0))))) (RN (RN (RN (RN (RL (2,0)) (RL (11,5))) (RN (RL (24,8)) (RL (14,7)))) (RN (RN (RL (34,10)) (RL (33,0))) (RL (14,44)))) (RN (RN (RN (RL (34,42)) (RL (46,47))) (RL (36,39))) (RN (RN (RL (11,15)) (RL (56,40))) (RL (9,4)))))) (RN (RN (RN (RN (RN (RL (3,7)) (RL (19,7))) (RN (RL (33,17)) (RL (41,17)))) (RN (RN (RL (41,40)) (RL (41,5))) (RL (38,4)))) (RN (RN (RN (RL (34,35)) (RL (27,35))) (RL (3,35))) (RN (RN (RL (2,1)) (RL (3,8))) (RL (34,43))))) (RN (RN (RN (RN (RL (41,43)) (RL (2,7))) (RN (RL (14,4)) (RL (6,12)))) (RN (RN (RL (46,44)) (RL (41,21))) (RL (14,15)))) (RN (RN (RN (RL (9,1)) (RL (9,12))) (RL (37,40))) (RN (RN (RL (33,35)) (RL (26,10))) (RL (14,39)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0:=[([w64,w8,w40,w2],[1,39,2,28,11,10,17,8])]
noncomputable def stop_D3:=(BL stop_G3x0)
theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_C3x0)
noncomputable def stop_G4x0:=[([w6,w0,w2,w77,w21],[22,1,2,10,12,28,11,20,17,113]),([w11,w6,w0,w291,w4],[2,4,6,17,106,27,9,7]),([w8,w7,w6,w0,w78],[23,4,7,1,10,12,9,11,28,25,119]),([w8,w7,w6,w0,w22],[2,4,11,9,10,12,64,1,28,25])]
noncomputable def stop_G4x1:=[([w7,w35,w23,w1,w3],[17,9,15,1,29,34,107,2,5,22]),([w64,w8,w0,w2,w14],[2,29,39,16,12,8,28,1,25,18,125,105,0]),([w8,w40,w0,w2,w47],[2,7,10,1,18,28,31,8,9,4,107,120,110,0]),([w64,w40,w2,w1,w4],[1,7,2,31,6,8,11,9,15,39,121,110,0]),([w11,w0,w2,w333,w22],[28,4,2,11,7,10,1]),([w8,w104,w0,w2,w14],[2,28,11,10,18,56,29,39,1,8,17,115]),([w254,w91,w6,w0,w3],[3,15,28,7,49,55,48,8,125,228,105]),([w91,w135,w0,w4,w3],[6,15,8,34,49,25,7,12,5,105,125]),([w221,w91,w6,w0,w3],[3,15,4,7,107,49,29,20,8,108]),([w0,w185,w2,w4,w22],[32,2,16,11,4,3,7,10])]
noncomputable def stop_D4:=(BN (BL stop_G4x0) (BL stop_G4x1))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1))
noncomputable def stop_G5x0:=[([w11,w10,w6,w0,w95,w4],[2,15,3,17,7,106,105,22,9,27,0]),([w0,w2,w1,w4,w337,w3],[6,2,8,18,14,39,53,20,9,106,5,3,105,110]),([w251,w0,w2,w4,w3],[30,18,14,21,6,19,5,24,105,110,3,108]),([w8,w60,w0,w2,w4,w3],[6,4,3,2,24,106,22,27,23,63,105]),([w89,w6,w0,w2,w1,w3],[2,39,3,1,13,18,29,107,12,9,23,22,125])]
noncomputable def stop_G5x1:=[([w11,w10,w0,w4,w3,w34],[17,7,14,4,12,2,6,32,5,9,15]),([w11,w0,w2,w4,w22,w34],[6,4,2,12,11,7,3,140,22,105,110]),([w64,w0,w2,w13,w1,w3],[2,1,31,20,12,8,33,5,7,25,16,105,110,125,121,118]),([w0,w2,w326,w4,w3],[8,40,2,1,13,7,3,4,12,111,108,5,14]),([w28,w0,w2,w18,w4,w21],[2,3,13,4,105,11,26,22,18,111]),([w0,w2,w115,w4,w76],[106,111,3,13,2,4,11,8,15]),([w11,w0,w2,w4,w22,w16],[2,10,7,32,26,3,4,8,1,25,57,6,111,13,116,0]),([w8,w6,w0,w2,w3,w70],[5,1,11,12,10,14,24,2,28,61,105]),([w8,w6,w0,w2,w21,w14],[2,4,11,28,12,10,64,7,105,0]),([w0,w286,w2,w1,w4,w3],[6,2,14,18,12,24,10,5,107,27,113,114])]
noncomputable def stop_G5x2:=[([w10,w6,w0,w1,w4,w22],[22,15,2,4,106,37,9,8,7,136]),([w6,w0,w1,w49,w3,w50],[17,4,3,5,9,59,29,12,7,8,10,1,48,22,15,107]),([w12,w0,w1,w49,w3,w50],[17,5,7,1,3,29,33,8,9,12,72,48,22,15,105]),([w7,w6,w0,w1,w4,w22],[22,15,2,4,106,6,25,9,11,7,111,0]),([w6,w0,w2,w25,w4,w21],[2,3,18,22,4,6,11,105,110,64]),([w28,w0,w2,w4,w77,w3],[2,21,16,10,1,11,12,105,4,89,24,17,23,109,111]),([w0,w2,w4,w77,w21],[109,6,8,2,16,10,113,22,111,0]),([w8,w6,w0,w2,w116,w3],[2,13,7,3,4,28,108,22,9,23,105]),([w8,w6,w0,w2,w25,w21],[2,11,28,4,3,18,64,22,7,110,105,107])]
noncomputable def stop_G5x3:=[([w132,w10,w6,w1,w4,w3],[2,1,3,4,6,17,108,27,23,91,7,20,107]),([w11,w35,w0,w2,w3],[26,4,7,3,28,1,5,12,36,59,50,18,19,105,118,108]),([w11,w10,w6,w0,w4,w22],[2,4,15,3,22,6,7,106,37,9,27,28,136]),([w133,w0,w2,w13,w1,w3],[28,3,5,7,14,11,19,1,4,20,29,16,118])]
noncomputable def stop_G5x4:=[([w10,w28,w1,w4,w3,w151],[2,17,10,4,37,8,5,106,12,32,15]),([w35,w2,w1,w4,w3,w350],[4,5,28,1,32,59,14,113,8,12,3,105,108,110]),([w8,w7,w0,w4,w78],[127,23,11,17,3,37,1,12,10,9,4,111,119,0]),([w7,w11,w0,w4,w3,w34],[1,12,7,4,9,14,25,2,5,6,17,15]),([w7,w11,w6,w0,w95,w4],[2,3,15,17,7,106,105,6,22,25]),([w32,w2,w1,w4,w207,w16],[1,23,18,6,27,8,10,32,59,24,33,12,19,113,106,109,114]),([w8,w42,w0,w2,w29,w3],[28,2,4,11,109,7,5,105,113,108]),([w7,w11,w6,w0,w4,w22],[2,4,15,3,9,7,11,106,6,25,50,0]),([w35,w2,w25,w4,w3],[6,4,3,18,8,5,14,19,108,9,36,105,110]),([w42,w0,w2,w4,w117,w3],[11,8,4,5,10,7,109,113,105])]
noncomputable def stop_G5x5:=[([w11,w10,w6,w4,w3,w16],[4,1,7,3,2,17,20,8,22,23,9,10,32,27,15,106]),([w8,w6,w0,w2,w115,w3],[2,13,11,4,3,105,26,106,23,136]),([w8,w6,w0,w2,w18,w21],[2,13,3,4,11,105,64,26,7,18,136]),([w48,w11,w0,w4,w3],[116,32,11,12,7,17,3,14,19,2,5,105,111]),([w8,w104,w0,w2,w1,w3],[2,13,28,24,18,29,56,20,8,115,17,23,113,118,110,146,0]),([w8,w6,w0,w2,w77,w3],[2,11,16,1,12,10,105,24,5,61,7,28,17,108,0]),([w0,w2,w13,w1,w148,w3],[2,25,31,7,1,28,20,107,8,23,125,118]),([w8,w250,w0,w2,w4,w3],[6,4,3,2,24,12,106,26,27,23,105]),([w8,w40,w28,w2,w4,w3],[4,3,11,2,10,26,40,27,1,7,8,28,52,23,12,105,107]),([w8,w40,w0,w2,w4,w21],[2,10,6,4,3,26,22,1,8,17,58,9,27,52,12,105,120,107,113])]
noncomputable def stop_G5x6:=[([w11,w0,w2,w36,w3],[1,11,13,2,12,31,7,28,110,24,5,19,105,108,125]),([w11,w0,w185,w2,w4,w3],[32,11,4,10,3,2,7,1,16,13,23,12,105,0]),([w0,w2,w1,w327,w4,w3],[6,5,8,1,12,21,14,56,33,31,2,30,3,107,110,113]),([w7,w11,w0,w4,w3,w50],[17,12,7,1,3,9,25,5,32,90,2,22,15])]
noncomputable def stop_G5x7:=[([w8,w7,w0,w4,w31],[17,37,1,12,2,9,3,10,25,111,5,15,108,105]),([w42,w7,w0,w4,w3],[1,7,12,15,3,2,9,111,25,14,5,107,105]),([w8,w0,w2,w116,w3],[1,28,2,3,10,19,105,12,9,14,108,4,5,8,118]),([w8,w28,w0,w2,w36,w3],[2,3,4,13,11,105,1,26,23,106,136]),([w8,w0,w2,w36,w21],[109,28,2,4,10,11,105,13,3,22,26,106,136]),([w8,w0,w2,w36,w76],[106,136,11,8,4,2,12,22,15,3,110]),([w8,w133,w0,w2,w1,w3],[28,3,11,29,18,19,16,20,1,21,115,118,125]),([w19,w60,w0,w2,w1,w4],[6,2,4,22,27,11,21,20,63,3,7,110,113]),([w19,w10,w6,w1,w4,w16],[17,2,4,1,3,6,8,7,107,9,32,12,27,151]),([w35,w0,w2,w1,w37],[106,4,2,46,1,107,26,36,113]),([w42,w48,w0,w29,w4,w3],[2,9,3,4,8,19,1,17,22,108]),([w19,w8,w40,w0,w2,w4],[2,6,4,106,26,27,8,17,9,113,110,107])]
noncomputable def stop_G5x8:=[([w19,w11,w10,w0,w4,w3],[1,2,6,17,4,27,15,7,34,22,9,23,32,12,75]),([w19,w7,w11,w0,w4,w3],[1,17,4,9,5,25,15,7,34,6,22,12,75,108,112]),([w8,w6,w2,w75,w3],[2,3,19,31,1,9,8,10,24,105,5,108,110,107]),([w19,w8,w6,w0,w2,w14],[2,4,6,11,12,113,7,110,64,1,63]),([w6,w0,w2,w1,w74,w3],[3,1,39,30,13,29,55,9,8,125,71,2,15,22,105]),([w12,w0,w2,w1,w74,w3],[1,30,39,3,29,8,25,12,20,9,33,71,15,22,125,105]),([w8,w60,w6,w0,w2,w3],[2,3,28,4,24,1,7,22,27,10,63,23,108,105,110]),([w8,w6,w0,w2,w3,w22],[2,11,4,28,10,12,22,24,5,78,105,7,1]),([w64,w8,w0,w2,w1,w3],[2,13,29,16,20,12,8,25,60,33,18,23,110,125,105,118,0])]
noncomputable def stop_G5x9:=[([w7,w6,w0,w1,w4,w78],[1,15,3,23,4,106,6,25,9,11,7,111,0]),([w7,w11,w0,w4,w22],[12,7,15,3,37,22,2,4,9,25,111,10,106]),([w236,w6,w0,w2,w1,w3],[7,3,2,18,13,29,9,11,107,23,21,125,105,118]),([w90,w32,w2,w1,w4,w16],[23,1,18,6,27,24,10,221,14,46,9,19,113,109,114]),([w90,w0,w2,w1,w4,w16],[2,1,18,3,10,36,24,19,112,6,113,221]),([w7,w11,w0,w95,w4],[106,2,15,3,17,7,1,12,111,22,9,25,105])]
noncomputable def stop_G5x10:=[([w11,w10,w6,w18,w4,w3],[15,2,7,3,1,155,8,17,22,9,23,28,108])]
noncomputable def stop_G5x11:=[([w12,w7,w20,w23,w1,w3],[1,15,17,34,12,9,107,10,2,5,22,0]),([w7,w0,w307,w1,w4,w3],[17,7,3,1,29,34,107,15,22]),([w7,w0,w23,w1,w147,w3],[17,3,1,15,9,107,2,34,22,125]),([w7,w35,w1,w4,w3],[17,2,50,15,9,37,107,1,5,34,108,3,25,46,0]),([w162,w7,w0,w4,w3],[17,14,62,15,3,61,30,9,5,25,48,107]),([w216,w11,w0,w2,w4,w22],[2,7,10,4,32,11,106,6,13,52]),([w30,w11,w0,w2,w4,w22],[5,7,4,32,106,13,26,6,25]),([w11,w0,w2,w4,w22,w354],[6,4,12,11,2,7,106,140,111,116,105,0]),([w35,w58,w1,w4,w3],[6,26,17,3,2,25,107,34,110,11,5,21,105]),([w179,w6,w25,w4,w3],[106,6,15,149,3,105,23,27,48,155]),([w11,w0,w2,w4,w22,w355],[4,10,7,32,2,11,1,57,3,6,13,111,116,105,0]),([w51,w11,w0,w2,w4,w22],[2,4,6,11,12,7,106,27,36])]
noncomputable def stop_G5x12:=[([w7,w6,w0,w1,w4,w21],[17,22,2,4,106,107,11,9,111]),([w6,w0,w2,w25,w4,w22],[2,3,22,4,6,11,105,110,64,31]),([w11,w60,w0,w2,w4,w22],[6,4,2,11,10,7,106]),([w71,w0,w23,w1,w4,w3],[2,9,1,15,25,34,107,5,40,29,12,22,146,111,114]),([w8,w6,w0,w2,w31],[2,3,18,7,28,24,4,1,10,12,105,5,108,39]),([w11,w0,w2,w4,w3,w210],[6,18,14,2,32,12,5,7,11,110,118]),([w8,w6,w0,w2,w22],[2,4,11,28,3,16,136,106,105,7,12,10,0]),([w11,w20,w6,w0,w2,w22],[2,36,4,7,11,6,105,64,1,39,10,12,110]),([w51,w8,w6,w0,w2,w14],[2,4,28,11,106,1,63,113,110,105]),([w0,w23,w1,w74,w4,w3],[9,1,34,5,25,15,107,11,30,71,29,12,22,2,125]),([w11,w0,w2,w4,w3,w50],[9,18,5,7,32,1,12,3,22,90,2,13,125,108]),([w249,w41,w0,w2,w1,w4],[2,1,7,12,30,33,27,113,6,4,105])]
noncomputable def stop_G5x13:=[([w60,w0,w2,w1,w4,w24],[6,19,14,7,10,11,23,3,13,31,2,21,107,113]),([w158,w0,w2,w47,w4,w14],[6,2,7,11,18,8,31,116,21,15,110,113,107,105]),([w7,w135,w0,w1,w4,w3],[37,15,29,25,9,1,34,2,6,7,5,17,12,105,107,125]),([w7,w0,w84,w23,w1,w3],[29,37,34,9,25,1,7,2,12,6,5,62,15,107,105]),([w11,w106,w0,w2,w4,w22],[2,10,4,7,22,26,12,6,16,32,3,9,57,13]),([w8,w6,w0,w2,w24,w14],[28,11,23,21,10,12,7,39,18,1,113,107,119,0]),([w8,w40,w0,w2,w4,w24],[26,10,1,23,3,19,16,6,9,31,8,27,12,2,120,0])]
noncomputable def stop_G5x14:=[([w10,w106,w0,w1,w4,w21],[17,10,22,2,4,12,27,9,8,3,28,15,106]),([w7,w6,w23,w1,w33,w3],[17,15,29,1,34,2,12,107,6,5,9,11,22,114,0]),([w19,w11,w0,w2,w4,w16],[1,4,16,32,2,19,3,20,57,7,25,12,6,15,105]),([w8,w7,w0,w36,w4,w3],[15,3,2,9,33,1,105,11,108,22,6]),([w12,w7,w89,w0,w1,w3],[1,3,17,15,12,10,107,9,22]),([w8,w7,w0,w69,w4,w3],[15,21,2,9,30,25,1,11,108,22,6]),([w42,w48,w0,w4,w3],[116,11,8,7,12,17,3,14,19,2,5,105,111])]
noncomputable def stop_G5x15:=[([w127,w11,w0,w4,w3],[116,7,108,18,15,5,20,2,31,6,25,34,27,105]),([w215,w35,w2,w1,w4,w3],[2,1,28,4,14,32,3,113,36,8,12,5,13,110]),([w7,w6,w0,w1,w74,w3],[48,15,3,1,29,125,55,25,114,108,110]),([w8,w0,w2,w47,w14],[109,28,2,10,7,154,8,18,29,1,0])]
noncomputable def stop_G5x16:=[([w71,w135,w0,w1,w4,w3],[9,15,1,8,34,2,127,5,7,12,22,146,125]),([w91,w0,w4,w3],[106,6,8,5,7,3,15,116,107,127,0]),([w7,w11,w0,w23,w4,w3],[1,15,9,25,34,2,107,6,12,87,5,22,105,114]),([w7,w89,w6,w0,w1,w3],[17,3,15,1,29,7,107,2,11,22,125]),([w11,w132,w0,w2,w4,w3],[1,4,3,27,24,2,16,7,20,22,23,105,110]),([w104,w0,w2,w1,w4,w14],[2,6,7,21,11,22,19,36,8,10,3,28,31,39,1,151,105,0]),([w0,w2,w13,w4,w117,w3],[8,11,2,21,30,10,3,23,7,110,146,12,22,113]),([w42,w0,w2,w29,w4,w22],[6,4,2,8,3,11,109,106]),([w8,w32,w0,w2,w4,w14],[23,21,6,10,16,26,109,14,1,3,27,12,116,0]),([w168,w32,w0,w2,w1,w4],[7,10,14,31,106,6,13,9,109]),([w64,w0,w2,w1,w4,w14],[2,29,8,13,22,31,39,6,25,19,1,36,105,106,0])]
noncomputable def stop_G5x17:=[([w12,w7,w0,w1,w74,w3],[1,48,15,3,29,33,25,125,9,12,8,110]),([w51,w60,w0,w2,w1,w4],[2,22,4,11,6,7,63,106,27,3,110]),([w40,w0,w2,w1,w47,w4],[2,1,53,6,3,7,31,8,9,28,80,110,106,107,120,0])]
noncomputable def stop_G5x18:=[([w8,w7,w11,w6,w0,w3],[15,2,7,17,108,12,10,20,28,5,25,105,0]),([w60,w0,w2,w1,w4,w22],[6,4,2,22,11,7,10,106,3,105]),([w7,w11,w0,w4,w3,w22],[7,12,2,9,4,11,5,25,106,6,14,15]),([w0,w2,w1,w4,w205,w37],[8,2,4,1,7,3,26,20,113,25,46,110]),([w8,w71,w0,w4,w3],[116,8,12,9,2,1,15,10,108,14,5,34,40,105]),([w7,w11,w6,w0,w13,w3],[15,20,2,30,1,11,108,28,5,22,25,12,10,7,107]),([w7,w28,w0,w1,w4,w21],[17,20,15,3,10,2,4,111,22,11,37]),([w35,w2,w1,w4,w3,w34],[6,2,8,4,55,1,14,5,110,28,3,105]),([w8,w182,w0,w2,w3],[11,13,2,1,31,12,28,108,5,110,19,105,24,125,113])]
noncomputable def stop_G5x19:=[([w10,w41,w1,w4,w16],[106,4,2,1,17,7,112,33,6,15,27]),([w11,w40,w0,w2,w4,w22],[2,10,7,26,22,4,6,1,32,13,9,3,52,116,111]),([w6,w0,w23,w1,w49,w3],[17,3,9,15,37,107,34,29,12,66,1,114]),([w7,w6,w140,w1,w4,w3],[1,3,6,9,15,17,107,33,25,34,22,121]),([w8,w7,w0,w4,w77,w3],[2,9,30,25,109,1,5,10,11,6,107]),([w8,w10,w0,w36,w3],[136,15,3,1,2,48,8,10,5,28,12,108,9,105]),([w91,w6,w0,w4,w3],[106,5,15,3,7,149,6,105,116,164,0]),([w8,w7,w0,w36,w3],[109,9,106,5,11,33,105,28])]
noncomputable def stop_G5x20:=[([w8,w10,w6,w18,w3],[15,2,106,136,3,14,105,48,9,23,27,155]),([w6,w0,w55,w23,w1,w3],[3,7,29,11,49,2,12,6,105,25,66,15,17,23,95,22]),([w157,w7,w6,w0,w1,w3],[3,1,15,11,4,9,29,2,56,107,48,20,7,49,22,115]),([w8,w7,w6,w0,w13,w3],[15,21,2,30,11,17,1,108,107,22]),([w8,w7,w6,w0,w1,w21],[2,4,11,9,17,15,106,22,107,115]),([w0,w2,w1,w4,w148,w14],[6,2,8,39,22,19,31,7,154,25,151,113]),([w0,w2,w1,w4,w206,w24],[6,1,10,7,31,9,8,23,21,15,107,113,105]),([w42,w10,w0,w29,w4,w3],[15,4,6,2,8,1,3,17,22,9,23,10,146]),([w8,w7,w6,w0,w55,w3],[15,1,3,17,11,9,114,22,125,28,2,25,115,121,109,0]),([w100,w7,w6,w0,w1,w3],[3,2,7,29,11,12,9,21,15,105,1,28,25]),([w42,w7,w0,w29,w4,w3],[15,3,1,17,4,2,9,25,22,6,108]),([w11,w6,w0,w2,w330,w22],[2,11,7,4,28,10,106,105,55,39,0])]
noncomputable def stop_G5x21:=[([w7,w35,w6,w1,w4,w3],[2,17,34,3,127,11,15,1,108]),([w81,w11,w0,w4,w3],[18,14,2,9,7,15,3,10,25,111,5,12,105]),([w51,w11,w0,w2,w4,w14],[2,4,6,11,7,36,106,27,1,110,105]),([w6,w41,w2,w1,w4,w14],[6,2,4,27,33,11,22,113,105,12,110])]
noncomputable def stop_G5x22:=[([w11,w0,w58,w4,w3],[116,6,39,12,1,3,25,2,34,14,107,110,5,111]),([w90,w0,w2,w1,w4,w14],[6,2,21,10,11,56,27,36,22,19,7,31,12,1,105,113]),([w0,w2,w4,w202,w14],[116,6,7,16,10,2,8,26,1,111,22,31,113]),([w7,w6,w0,w139,w1,w3],[3,29,1,15,20,2,9,28,30,25,12,11,17,7,22,105,108]),([w42,w0,w112,w29,w4,w3],[6,4,15,1,8,3,17,110,49,22,9,23,108]),([w30,w8,w0,w2,w4,w77],[5,30,24,8,109,1,10,3,105,113]),([w10,w28,w18,w4,w3],[15,7,3,2,8,1,37,17,111,12,5,105,40,108]),([w7,w6,w0,w194,w1,w3],[3,30,29,9,20,48,15,21,125,107,11,105,108]),([w8,w7,w0,w115,w4,w3],[15,3,2,11,33,106,105,37,8]),([w43,w7,w6,w13,w1,w3],[3,30,9,108,15,20,110,17,7,115,105]),([w11,w0,w2,w4,w3,w151],[32,11,4,10,14,16,2,7,3,5,12,13])]
noncomputable def stop_D5:=(BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BL stop_G5x3))) (BL stop_G5x4)) (BN (BN (BN (BL stop_G5x5) (BL stop_G5x6)) (BL stop_G5x7)) (BN (BL stop_G5x8) (BL stop_G5x9)))) (BN (BN (BN (BN (BL stop_G5x10) (BL stop_G5x11)) (BL stop_G5x12)) (BN (BN (BL stop_G5x13) (BL stop_G5x14)) (BN (BL stop_G5x15) (BN (BL stop_G5x16) (BL stop_G5x17))))) (BN (BN (BL stop_G5x18) (BL stop_G5x19)) (BN (BN (BL stop_G5x20) (BL stop_G5x21)) (BL stop_G5x22)))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
theorem stop_C5x10 : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x11 : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x12 : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x13 : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x14 : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x15 : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x16 : K true stop_T stop_t 4 stop_D4 stop_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x17 : K true stop_T stop_t 4 stop_D4 stop_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x18 : K true stop_T stop_t 4 stop_D4 stop_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x19 : K true stop_T stop_t 4 stop_D4 stop_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x20 : K true stop_T stop_t 4 stop_D4 stop_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x21 : K true stop_T stop_t 4 stop_D4 stop_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x22 : K true stop_T stop_t 4 stop_D4 stop_G5x22 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LL stop_B stop_W stop_I4 stop_C5x3))) (LL stop_B stop_W stop_I4 stop_C5x4)) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x5) (LL stop_B stop_W stop_I4 stop_C5x6)) (LL stop_B stop_W stop_I4 stop_C5x7)) (LN (LL stop_B stop_W stop_I4 stop_C5x8) (LL stop_B stop_W stop_I4 stop_C5x9)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x10) (LL stop_B stop_W stop_I4 stop_C5x11)) (LL stop_B stop_W stop_I4 stop_C5x12)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x13) (LL stop_B stop_W stop_I4 stop_C5x14)) (LN (LL stop_B stop_W stop_I4 stop_C5x15) (LN (LL stop_B stop_W stop_I4 stop_C5x16) (LL stop_B stop_W stop_I4 stop_C5x17))))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x18) (LL stop_B stop_W stop_I4 stop_C5x19)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x20) (LL stop_B stop_W stop_I4 stop_C5x21)) (LL stop_B stop_W stop_I4 stop_C5x22)))))
noncomputable def stop_G6x0:=[([w0,w1,w4,w49,w3,w50],[109,9,17,8,37,132,29,5,1,15,168,0]),([w17,w0,w2,w1,w47,w4,w3],[2,13,7,6,18,26,32,109,105,1,23,107,110,108,132]),([w6,w0,w2,w1,w146,w3],[105,2,13,11,108,10,12,107,3,5,4,24,7,20,110]),([w0,w2,w1,w4,w148,w3],[129,1,29,107,25,6,19,14,313,8,105,146,0]),([w0,w2,w1,w4,w206,w3],[106,105,8,5,9,30,10,21,20,107,116,0])]
noncomputable def stop_G6x1:=[([w6,w0,w2,w1,w49,w3],[112,105,4,1,29,9,39,59,26,12,20,147,10]),([w8,w7,w6,w0,w2,w1,w3],[13,18,39,3,107,11,20,19,108,1,125,9,105,0]),([w0,w2,w1,w116,w4,w3],[106,105,5,8,9,4,19,3,1,107,116,108,114,118,0]),([w65,w0,w2,w1,w336],[106,107,11,10,21,105,7,8,15,120]),([w6,w0,w2,w1,w87,w3],[108,13,4,110,6,24,20,10,12,18,5,19,14,7,118,105]),([w12,w0,w2,w1,w87,w3],[105,2,21,19,1,16,8,33,7,10,12,30,108,5,20,118,110]),([w11,w6,w0,w2,w25,w4,w3],[2,3,13,11,7,4,6,106,105,129,110,112,0]),([w42,w0,w2,w1,w29,w4,w3],[11,4,3,2,7,6,108,110,23,109,106,105,0]),([w8,w0,w2,w1,w47,w3],[109,28,2,13,10,29,16,107,8,7,18,116,110,291,0]),([w158,w0,w2,w1,w47,w4,w3],[6,2,13,8,7,109,18,11,110,296,23,107,105,0])]
noncomputable def stop_G6x2:=[([w7,w11,w0,w2,w4,w3],[116,12,3,1,18,13,9,25,111,14,106,114,105,110,0]),([w0,w2,w1,w4,w344],[109,107,9,13,2,4,22,10,3,1,105,114]),([w56,w0,w2,w18,w4,w3],[109,112,10,18,1,26,4,21,105,15,13,146,108]),([w0,w2,w18,w4,w203,w3],[109,149,11,31,7,1,13,3,4,29,15,105,112]),([w0,w2,w1,w4,w343],[107,108,9,2,8,105,5,119,120,115]),([w8,w0,w2,w4,w3,w31],[106,5,105,6,26,8,12,111,9]),([w30,w11,w0,w2,w4,w3],[106,112,5,4,13,32,36,14,6,3,25,52,0]),([w129,w6,w0,w1,w4,w3],[106,107,15,31,4,5,3,6,11,105,108]),([w0,w2,w318,w4,w3],[107,108,9,2,8,105,5,119,120,115]),([w41,w0,w2,w1,w4,w16],[106,112,1,4,2,19,16,8,74,7,113,144,0]),([w231,w0,w2,w1,w4,w3],[116,7,8,21,30,6,14,16,19,5,12,111,71,108,112,105]),([w0,w109,w2,w1,w4,w21],[106,107,11,13,4,2,105,109,20,113,115]),([w28,w0,w2,w1,w4,w21],[105,2,13,11,21,4,16,20,10,107,113,22,26,134,0]),([w28,w0,w2,w1,w4,w76],[106,107,13,21,4,2,11,105,15,115]),([w284,w0,w2,w1,w4,w3],[106,107,14,16,4,13,2,3,11,5])]
noncomputable def stop_G6x3:=[([w19,w10,w0,w1,w4,w16],[106,4,17,2,1,8,15,317,107,25,20,6,134,143,0]),([w120,w0,w2,w18,w4,w3],[2,105,108,111,33,18,26,7,14,1,8,5,12,11,0]),([w28,w0,w2,w18,w4,w3],[112,10,3,2,18,26,13,108,4,5,12,105,1,14,11,0]),([w8,w28,w0,w2,w18,w4,w3],[2,3,13,4,106,105,11,26,18,23,111,0]),([w8,w0,w2,w115,w4,w3],[105,2,13,11,3,111,106,26,8,4,5,109,124,0]),([w8,w0,w2,w18,w4,w21],[109,105,2,13,11,3,22,111,26,1,10,18,4,0]),([w8,w0,w2,w18,w4,w76],[106,105,13,11,111,3,1,49,22,18,15,125,0]),([w0,w2,w1,w4,w208],[109,27,107,12,13,21,2,20,4,1,105]),([w26,w0,w2,w143,w4,w3],[108,105,111,10,40,30,8,3,5,21,12,4,14,1,26,16,0]),([w8,w15,w6,w0,w2,w3],[106,3,7,2,4,19,18,28,105,12,9,22,11,107,125,118,0]),([w0,w186,w2,w1,w4,w3],[106,116,6,7,1,32,14,19,53,111,40,93,105,110]),([w6,w0,w2,w25,w4,w3,w59],[4,18,3,1,2,6,24,106,105,110,5,14]),([w8,w11,w6,w0,w2,w3],[136,11,2,3,13,4,20,18,108,7,10,12,24,5,105,0]),([w51,w11,w0,w2,w4,w3],[112,4,12,1,2,13,11,32,106,14,140,27,110,3,23,0]),([w6,w0,w2,w1,w4,w3,w22],[2,14,4,6,106,24,20,5,105,134,140,0]),([w6,w41,w2,w1,w4,w3],[112,113,5,9,4,13,1,106,27,33,57,22,20,7,110,105,0]),([w43,w6,w0,w2,w13,w1,w3],[30,21,1,13,2,105,108,3,26,23,16,136,0]),([w8,w6,w0,w2,w3,w14],[106,4,28,2,24,21,10,14,12,39,18,105,1,23,107,0]),([w8,w6,w0,w2,w4,w3,w14],[2,21,4,11,6,106,105,22,1,24,23,110,109,0]),([w0,w287,w2,w1,w4,w3],[106,6,10,7,19,1,24,36,14,18,5,142,27,110,312]),([w163,w0,w2,w1,w4,w3],[106,109,16,32,4,1,33,30,2,21,24,3,23]),([w279,w0,w2,w1,w4,w3],[106,107,13,4,9,2,3,11,105,23,108,115]),([w166,w105,w0,w2,w4,w3],[112,10,105,4,1,3,14,6,152,109,107,111,223,117]),([w8,w32,w0,w2,w1,w4,w3],[5,13,6,10,18,109,106,105,112,1,27,17,12,0]),([w8,w0,w2,w75,w4,w3],[106,105,13,26,5,111,33,18,8,108,124,0]),([w183,w0,w2,w1,w4,w3],[106,112,21,14,5,4,16,13,8,6,9])]
noncomputable def stop_G6x4:=[([w15,w0,w2,w1,w47,w4,w3],[13,2,7,6,1,109,32,116,16,22,105,107,110,132,152,0]),([w12,w0,w2,w25,w4,w3],[106,149,1,2,33,20,8,14,105,18,23,110,109]),([w8,w6,w0,w2,w25,w4,w3],[2,3,13,11,4,6,106,105,18,23,110,107,0]),([w11,w6,w0,w2,w4,w3,w14],[2,21,4,11,7,6,106,105,14,1,24,23,20,110,140,0]),([w6,w0,w2,w13,w1,w3,w24],[12,28,1,20,24,31,7,5,106,107,125,110,118,0]),([w6,w0,w2,w13,w1,w3,w70],[30,12,28,1,24,5,106,105,2,20,21,0]),([w169,w0,w2,w1,w4,w3],[106,107,16,4,3,2,36,9,12,11,23,21,105]),([w12,w0,w2,w13,w1,w3,w24],[1,31,25,20,12,27,10,7,5,107,28,8,19,119,118,113,0]),([w20,w0,w2,w1,w4,w21],[106,107,36,9,4,2,11,105,109,20,10,113]),([w105,w0,w2,w328,w4,w3],[109,112,10,18,6,14,4,3,105,15,13,108]),([w90,w0,w2,w1,w4,w3],[110,27,16,36,24,2,142,226,1,10,220,56,22,105,112,146,0]),([w162,w0,w2,w4,w3],[105,6,13,2,107,1,8,58,3,5,60,106,16,17,14,9,0]),([w8,w0,w2,w4,w77,w3],[113,11,2,8,111,10,12,108,16,30,1,23,0])]
noncomputable def stop_G6x5:=[([w8,w6,w0,w2,w25,w3],[106,3,2,4,19,11,28,20,18,136,105,118,110,109,107,0]),([w164,w11,w6,w0,w2,w3],[2,13,105,11,12,10,108,20,31,1,5,7,28,19,110,55,24,118,107,0]),([w20,w0,w2,w1,w4,w37],[106,107,1,36,4,24,2,105,109,113,114]),([w255,w0,w2,w1,w4,w3],[106,105,21,19,10,7,8,9]),([w20,w56,w2,w1,w4,w3],[106,105,19,10,8,29,3,36,139,108,114]),([w0,w112,w1,w29,w4,w3],[106,6,4,5,25,17,15,31,3,196,8,111,0]),([w171,w0,w2,w1,w4,w3],[105,2,21,13,16,6,14,142,110,8,175,114,134,113]),([w165,w32,w0,w2,w1,w4,w3],[7,13,10,6,106,109,14,112,152,308]),([w43,w0,w2,w1,w4,w3,w70],[30,1,10,20,26,21,2,8,106,33,105,5,134,112]),([w19,w40,w0,w2,w1,w4],[106,109,27,4,2,1,6,3,36,107,12,110,105,0])]
noncomputable def stop_G6x6:=[([w7,w0,w1,w4,w78],[109,37,29,1,9,15,7,23,127,6,4,106,111,125,0]),([w129,w15,w0,w4,w3],[106,7,15,3,105,18,6,27,49,8,31,107,118]),([w11,w0,w2,w4,w3,w22],[105,11,2,10,6,111,32,12,140,14,4,26,23,112,108,120,0]),([w11,w20,w6,w0,w2,w3],[106,13,18,2,4,7,11,14,12,6,105,10,19,20,118,110,108,0]),([w48,w0,w13,w1,w4,w3],[106,116,8,21,2,30,9,19,17,111]),([w171,w56,w0,w2,w1,w4,w3],[4,16,3,8,26,21,10,142,112,105,1,12,175]),([w19,w131,w0,w2,w1,w4],[106,107,1,16,4,36,2,9,15,110,113])]
noncomputable def stop_G6x7:=[([w11,w0,w2,w18,w4,w3],[106,105,13,11,5,111,108,22,107,0]),([w12,w20,w6,w2,w1,w3],[105,5,3,1,110,7,4,9,24,107,20,14,28,92,46,45,121,118]),([w6,w0,w2,w36,w25,w3],[106,3,19,4,110,28,11,1,31,8,228,118,109,107,0]),([w43,w20,w2,w1,w4,w3],[105,2,21,11,33,110,16,8,30,3,5,24,19,14,18,107,114]),([w90,w32,w0,w2,w1,w4,w3],[5,1,36,6,16,27,13,14,142,112,10,220,105,226,0]),([w168,w5,w32,w0,w2,w1,w9],[10,35,7,38,26,14,119,13,6,31,117,0])]
noncomputable def stop_G6x8:=[([w7,w6,w0,w1,w4,w3,w50],[17,1,3,20,5,106,112,7,25,22,168,132,167,0]),([w17,w0,w2,w23,w1,w4,w3],[2,21,36,12,127,29,6,16,11,108,1,47,23,114]),([w100,w0,w2,w23,w1,w4,w3],[6,2,21,36,11,127,16,110,23,107,146,125]),([w7,w0,w84,w2,w1,w4,w3],[1,13,3,31,7,25,116,9,111,2,110,105,107]),([w65,w6,w0,w2,w1,w3],[106,107,13,4,2,3,11,105,20,23,108,110]),([w6,w2,w1,w75,w4,w3],[105,2,19,3,31,24,33,8,108,110,5,9,107,0]),([w10,w0,w1,w4,w3,w34],[106,4,1,2,6,8,12,14,199,134,9,17,15]),([w10,w94,w1,w4,w3],[106,111,8,6,5,15,34,105,9,108]),([w15,w180,w0,w2,w1,w4,w3],[7,3,2,10,1,109,27,16,155,23,22,107,132,106]),([w60,w6,w0,w2,w1,w4,w3],[2,14,3,4,11,7,6,108,140,27,24,23,20,105,0]),([w121,w6,w0,w2,w1,w3],[106,107,36,4,11,2,3,105,20,23,108,110])]
noncomputable def stop_G6x9:=[([w10,w0,w1,w29,w4,w3],[106,4,5,17,15,6,8,3,196,14,9,111,0]),([w19,w10,w0,w13,w1,w4,w3],[4,6,8,2,15,1,107,27,134,10,9,30,151,22,111,146]),([w7,w0,w1,w29,w4,w3],[109,9,17,25,15,3,4,5,108,1,6,0]),([w0,w2,w1,w74,w4,w3],[116,8,29,3,1,9,30,26,13,111,12,71,108,149,134,151,0]),([w160,w11,w0,w2,w4,w3],[106,105,13,11,2,3,4,6,19,10,18,1,22,110,116,111,0]),([w35,w6,w0,w2,w1,w4,w3],[2,1,3,4,36,26,107,110,23,108,105,0]),([w12,w48,w0,w1,w4,w3],[106,129,1,3,2,107,17,19,9,108,109]),([w88,w48,w0,w1,w4,w3],[106,109,17,1,33,2,24,3,105,8,23,108]),([w243,w41,w0,w2,w1,w4,w3],[2,12,7,13,33,27,30,109,4,113,3,23,22])]
noncomputable def stop_G6x10:=[([w12,w7,w0,w1,w4,w3,w50],[17,1,3,20,5,33,25,7,106,109,9,8,22,15,132,167,0]),([w12,w7,w0,w1,w4,w3,w37],[1,17,2,4,33,20,25,106,5,14,24,107]),([w51,w8,w6,w0,w2,w1,w3],[4,5,16,28,24,13,106,12,3,20,113,110,105,0]),([w12,w8,w0,w2,w3,w14],[154,108,4,25,10,7,27,12,14,28,2,1,23,105,113]),([w41,w0,w2,w13,w1,w4,w3],[2,13,27,30,33,109,113,4,110,108,23,22,36,105])]
noncomputable def stop_G6x11:=[([w6,w0,w2,w196,w4,w3],[112,105,5,1,4,3,6,24,14,106,110,134,107]),([w42,w0,w2,w29,w4,w3],[6,4,3,110,16,8,11,14,19,7,18,140,2,108,39,105,116,111,0]),([w15,w0,w2,w23,w1,w4,w3],[3,2,12,6,1,25,109,127,107,16,23,36,22,29,110,132]),([w35,w6,w0,w2,w1,w3],[106,112,3,4,1,2,26,36,28,50,23,105,0]),([w42,w0,w2,w4,w3,w16],[106,109,16,7,8,24,4,2,3,54,6,23,13,105,111,110,0]),([w19,w8,w0,w2,w4,w14],[109,154,6,2,4,11,106,113,26,1,16,110,0]),([w35,w6,w2,w1,w4,w3],[105,2,3,1,4,36,11,107,26,110,24,5,45,113,0]),([w43,w6,w2,w13,w1,w3],[105,30,21,5,8,11,10,1,19,3,31,20,28,24,55,16,7,110,108,118]),([w12,w35,w0,w2,w1,w3],[106,107,1,4,36,2,3,46,28,16,23,105,108,0])]
noncomputable def stop_G6x12:=[([w10,w0,w1,w4,w3,w37],[106,107,1,4,8,27,2,17,14,25,23,12,114]),([w170,w0,w2,w4,w3],[106,16,40,7,3,19,4,2,47,109,14,105,111]),([w8,w6,w0,w2,w18,w3],[106,3,2,4,19,11,7,105,12,18,26,22,118,125,318,107,0]),([w8,w0,w2,w36,w4,w3],[149,11,2,13,3,4,109,1,26,5,16,110,0]),([w65,w0,w2,w1,w208],[109,27,12,105,2,21,20,13,4,138,107]),([w43,w0,w2,w1,w87,w4,w3],[30,1,21,16,2,3,8,110,33,105,23,114]),([w26,w11,w0,w2,w4,w3],[106,105,13,11,2,111,3,1,4,10,26,23]),([w6,w0,w57,w1,w4,w3],[106,4,13,1,3,17,105,110,6,9,19,136,116,108,118]),([w133,w0,w2,w1,w4,w3],[129,1,3,7,6,4,5,24,14,19,16,27,21,20,105,108,107,151,0]),([w60,w0,w2,w1,w4,w3],[108,4,3,6,2,24,10,20,14,140,27,31,23,107,116,105,0]),([w20,w105,w0,w2,w1,w4,w3],[16,3,4,1,36,10,107,142,6,66,22,13,108,105,114]),([w8,w0,w2,w69,w4,w3],[154,11,2,8,13,1,31,110,108,16,113,17,23,0])]
noncomputable def stop_G6x13:=[([w10,w6,w0,w1,w4,w3,w34],[17,2,14,4,3,106,112,9,5,8,20,0]),([w10,w6,w1,w4,w3,w16],[106,4,5,17,3,32,1,167,6,9,27,20,112,107,108,0]),([w10,w0,w1,w4,w3,w21],[106,107,6,8,4,14,2,17,9,23,12]),([w7,w6,w0,w1,w4,w3,w34],[17,14,4,2,3,106,112,6,25,20,0]),([w6,w0,w2,w1,w116,w4,w3],[2,13,1,3,4,108,105,6,9,40,23,0]),([w93,w0,w2,w25,w4,w3],[106,112,21,14,30,18,110,8,6,9,23,0]),([w8,w6,w0,w2,w13,w3],[105,2,21,11,16,13,107,1,26,10,12,24,5,108,17,110,124,0]),([w169,w6,w0,w2,w1,w4,w3],[2,3,4,9,36,108,11,105,110,23,107]),([w8,w6,w0,w2,w1,w21],[2,105,21,11,4,13,16,28,10,107,106,20,22,109,0]),([w8,w6,w0,w2,w1,w76],[106,107,3,4,11,2,12,9,13,21,1,20,15,105]),([w8,w48,w0,w1,w4,w3],[109,106,11,5,8,116,105,1,108]),([w166,w0,w2,w4,w3],[105,152,6,1,13,10,32,14,4,3,18,111,112,109,223]),([w0,w2,w13,w1,w47,w3],[109,28,2,8,13,1,29,10,31,110,7,297,116,289,107,0]),([w64,w0,w2,w1,w47,w4,w3],[2,16,53,7,14,8,18,110,33,157,107,5,139,109,112]),([w8,w40,w0,w2,w4,w3],[106,26,3,4,2,6,18,12,31,9,27,10,8,58,52,23,107,105,110,0]),([w156,w0,w2,w1,w69,w4,w3],[30,1,21,5,8,10,26,110,33,108,4,16,105,109])]
noncomputable def stop_G6x14:=[([w15,w28,w0,w2,w4,w3],[112,105,2,12,7,3,26,16,4,89,40,5,11,17,14,1,0]),([w11,w28,w0,w2,w4,w3],[112,105,2,12,11,7,3,18,26,4,5,1,24,111,106,0]),([w35,w0,w2,w1,w4,w3],[106,107,1,26,4,13,2,3,36,28,23,0]),([w48,w6,w0,w1,w4,w3],[106,129,3,1,4,5,17,19,9,8,108,107,0]),([w6,w96,w2,w1,w4,w3],[106,105,13,2,11,8,4,3,1,19,18,116,107,108,114,118]),([w11,w6,w0,w2,w18,w4,w3],[2,13,3,7,4,11,1,105,108,22,129,112,110,0]),([w15,w56,w0,w2,w4,w3],[105,13,4,7,10,3,152,109,16,1,69,26,111]),([w51,w11,w0,w2,w1,w4,w3],[4,5,6,12,13,11,106,32,27,3,110,140,134,0]),([w20,w41,w2,w1,w4,w3],[106,113,36,1,2,18,19,33,27,8,9,22,110,107,114]),([w163,w0,w2,w13,w1,w4,w3],[32,2,3,33,30,21,10,108,4,24,23,16,12,107]),([w32,w0,w2,w13,w1,w4,w3],[5,13,6,14,12,109,1,106,112,27,31,16,110,107,0]),([w183,w0,w2,w13,w1,w4,w3],[5,21,13,6,4,106,11,30,8,1,27,16,10,105,112])]
noncomputable def stop_G6x15:=[([w7,w6,w0,w2,w13,w1,w3],[13,1,39,31,3,136,20,19,108,125,107,0]),([w6,w0,w2,w1,w36,w3],[106,110,3,4,28,11,19,1,31,107,105,109,136,118,0]),([w12,w0,w2,w1,w36,w3],[106,26,5,4,19,1,3,105,8,33,109,114,118,110,136]),([w6,w0,w2,w13,w25,w3],[108,13,4,110,28,24,20,102,1,31,5,101,19,7,61,16,105,118]),([w128,w6,w0,w1,w4,w3],[106,107,15,1,4,5,3,9,11,105,108]),([w6,w0,w2,w1,w69,w3],[106,110,21,19,4,28,11,10,1,114,31,118,105,187,107]),([w12,w0,w2,w1,w69,w3],[105,2,8,108,10,27,30,5,25,21,19,109,114,118,110,187]),([w32,w0,w2,w1,w4,w207,w3],[14,5,13,6,16,10,36,139,1,112,107,113,110,0])]
noncomputable def stop_G6x16:=[([w8,w0,w2,w36,w3],[28,2,13,109,1,4,3,106,26,8,11,5,136,19,105,107,110,0]),([w11,w0,w2,w25,w4,w3],[106,105,13,11,2,6,19,108,109,111,149,110,116,114,118,0]),([w11,w6,w0,w2,w33,w3],[112,105,2,18,26,12,10,28,5,7,20,108,50,110,118,0]),([w159,w6,w0,w2,w1,w3],[108,13,4,5,107,12,9,3,24,20,7,105,113,110]),([w30,w8,w0,w2,w13,w4,w3],[2,8,24,109,1,5,16,106,113,3]),([w278,w0,w2,w1,w4,w3],[108,13,4,5,27,24,3,1,20,39,18,19,110,14,113,107,105]),([w0,w2,w1,w47,w4,w340,w3],[2,18,53,14,13,8,7,139,16,110,33,4,107,112]),([w277,w0,w2,w1,w4,w3],[108,13,4,5,27,24,3,1,39,20,110,31,19,58,105,116,107,133])]
noncomputable def stop_G6x17:=[([w19,w10,w41,w0,w1,w4,w3],[1,2,17,4,15,20,106,134,27,34,33,22]),([w12,w7,w0,w2,w13,w1,w3],[13,1,31,39,12,10,3,20,25,19,107,9,2,33,121,105,0]),([w11,w6,w0,w2,w13,w3],[136,2,20,13,3,1,31,11,10,12,24,5,7,110,61,55,105,107,108,118,0]),([w6,w0,w2,w319,w4,w3],[106,112,21,1,4,18,110,8,6,9,23,14,105]),([w35,w0,w2,w1,w3],[106,45,26,3,4,2,1,50,36,129,107,23]),([w104,w0,w2,w1,w4,w3],[112,1,2,7,6,13,24,18,314,110,8,10,28,147,22,20,107,146,105,0]),([w6,w0,w2,w1,w4,w21],[105,2,13,22,3,4,11,107,16,106,9,20,109,113,0]),([w274,w0,w2,w1,w4,w3],[108,13,4,110,6,24,20,18,5,30,19,14,7,8,105,3,116,107,113,118]),([w280,w0,w2,w1,w4,w3],[112,105,4,21,24,7,26,20,147,107,113,108,134]),([w64,w0,w2,w1,w4,w3],[112,29,1,2,13,8,18,294,157,36,105,3,25,22,110,106,0]),([w156,w0,w2,w1,w4,w3],[106,112,1,21,4,30,2,16,3,8,25,23,14,20,110])]
noncomputable def stop_G6x18:=[([w8,w6,w0,w2,w18,w4,w3],[2,13,3,4,11,105,108,26,22,1,18,23,149,110]),([w0,w84,w2,w1,w4,w3,w24],[27,1,11,19,5,7,31,116,53,32,23,2,3,107,110,105]),([w6,w0,w2,w1,w4,w37],[112,105,2,21,4,24,20,1,16,12,189,109,107,150]),([w6,w0,w2,w306,w4,w3],[112,105,5,1,4,3,6,24,14,110,10,109,107,132]),([w11,w20,w0,w2,w4,w3],[106,105,19,18,36,6,14,9,110,3,111,116,114,0]),([w270,w0,w2,w1,w4,w3],[112,105,5,14,4,3,16,6,7,10,9,8,110,146,134,113]),([w0,w2,w1,w4,w339,w3],[106,107,25,18,12,6,1,5,7,14,10]),([w0,w2,w1,w4,w202,w3],[109,6,107,18,19,9,1,7,10,116,112,108,290,0]),([w276,w0,w2,w1,w4,w3],[112,105,5,1,29,4,3,14,9,20,24,107,134,133]),([w275,w0,w2,w1,w4,w3],[106,107,13,4,11,2,3,105,23,10,108])]
noncomputable def stop_G6x19:=[([w19,w12,w7,w0,w1,w4,w3],[1,17,4,5,15,25,33,106,20,9,22,107,109]),([w43,w6,w2,w1,w4,w3],[105,2,21,11,19,30,1,33,8,18,3,110,24,5,10,14,107]),([w56,w6,w2,w1,w4,w3],[112,105,4,24,8,26,16,9,7,20,147,3,106,107]),([w20,w0,w285,w2,w1,w4,w3],[16,36,31,3,142,107,1,110,105,114]),([w0,w2,w1,w47,w4,w16],[109,8,16,2,24,1,7,3,19,53,29,18,310,6,112,132])]
noncomputable def stop_G6x20:=[([w89,w0,w2,w1,w4,w3],[116,29,107,18,3,14,13,11,25,2,12,108,134,151,0]),([w12,w8,w0,w2,w18,w3],[106,3,5,105,19,12,14,8,33,18,11,10,26,118,107,0]),([w6,w2,w25,w4,w33,w3],[4,3,19,18,5,108,14,33,8,6,24,110,105,114,0]),([w0,w2,w196,w4,w3],[109,6,105,2,10,13,3,23,22,1,111,114]),([w41,w0,w2,w1,w4,w37],[112,113,2,1,12,7,27,33,4,8,106,57,13,105]),([w20,w35,w2,w1,w4,w3],[106,107,16,36,4,2,3,110,28,9,23,22,105,0]),([w32,w2,w1,w4,w16],[109,23,1,7,32,18,24,10,19,27,14,9,112,311,132,0]),([w32,w0,w2,w1,w4,w16],[106,7,10,1,18,112,3,19,109,36,130,143,0]),([w228,w0,w2,w1,w4,w3],[106,111,21,33,30,2,3,1,12,25,18,23,110,114]),([w8,w0,w2,w4,w3,w70],[109,6,113,5,1,10,26,2,16,111,108,0]),([w8,w28,w0,w2,w4,w3,w14],[2,21,4,11,12,16,106,26,105,24,23,10,109,111,0]),([w106,w0,w2,w1,w4,w21],[109,113,2,22,10,6,12,3,16,20,4,0]),([w106,w0,w2,w1,w4,w3],[106,113,14,13,2,6,33,18,19,8,57,107,116,114,118,120]),([w8,w0,w2,w4,w21,w14],[109,6,2,113,10,11,16,22,26,4,111,133,0])]
noncomputable def stop_G6x21:=[([w6,w0,w2,w23,w1,w3],[112,3,2,1,39,29,6,18,12,24,20,14,147,21,110,107,105]),([w12,w0,w2,w23,w1,w3],[112,1,2,21,39,36,25,29,12,16,33,157,20,14,107,10,105,110,139]),([w12,w6,w2,w25,w4,w3],[149,4,13,3,1,110,9,24,14,129,6,28,33,8,92,105,146]),([w6,w0,w2,w1,w4,w3,w70],[4,1,5,21,106,6,24,105,110,0]),([w8,w6,w28,w0,w2,w1,w3],[4,13,2,3,11,105,108,26,20,7,23,107]),([w0,w2,w1,w4,w351],[109,27,107,18,1,2,10,13,114,3,4]),([w283,w0,w2,w1,w4,w3],[106,111,33,13,3,30,2,1,23,22,105,114])]
noncomputable def stop_G6x22:=[([w19,w10,w6,w0,w1,w4,w3],[1,4,2,15,17,106,6,107,9,23,22,112,134,0]),([w19,w7,w6,w0,w1,w4,w3],[1,4,5,9,106,17,15,20,107,24,22,112,109,0]),([w6,w0,w2,w322,w4,w3],[106,110,3,18,19,30,1,6,9,8,114,116,149,105,118]),([w8,w125,w6,w0,w2,w1,w3],[3,18,2,13,11,28,20,107,56,7,4,23,21,125,118,110,108,105,109,0]),([w11,w6,w0,w2,w4,w3,w22],[2,11,7,4,6,140,105,24,5,106,20,0]),([w6,w2,w13,w1,w75,w3],[136,21,30,13,8,5,1,11,108,10,105,59,55,24,114,0]),([w12,w20,w0,w2,w1,w37],[106,107,1,16,4,2,46,7,20,45,24,118,0]),([w244,w0,w2,w1,w4,w3],[106,105,5,6,4,12,27,9,1,32,40,19,13,22,107,116,117]),([w35,w2,w1,w4,w3],[107,9,105,2,8,1,13,26,45,36,5,59,4,113,0]),([w245,w0,w2,w1,w4,w3],[106,110,16,3,30,6,19,105,9,21,1,22,116,107])]
noncomputable def stop_G6x23:=[([w10,w0,w1,w4,w31],[106,111,8,6,5,15,105,9,108,107]),([w7,w0,w1,w4,w31],[109,37,29,1,9,15,108,2,6,127,5,7,125,0]),([w52,w8,w7,w0,w4,w3],[106,5,37,11,12,25,111,3,15,14,21,125,105]),([w11,w0,w2,w4,w3,w24],[116,7,6,1,18,32,12,5,19,111,14,53,129,2,110,105]),([w11,w0,w2,w4,w3,w14],[108,105,11,2,111,10,14,6,32,5,12,1,4,151]),([w0,w294,w2,w1,w4,w3],[129,105,21,7,4,6,8,18,31,20,164,9,147,134,113]),([w8,w6,w0,w2,w1,w3,w24],[11,18,20,12,28,19,7,106,107,1,24,118,125,105,0]),([w19,w6,w0,w2,w1,w4,w14],[2,4,6,22,106,11,105,110,113,0]),([w0,w293,w2,w1,w4,w3],[106,110,8,3,4,9,18,19,105,108,116,107]),([w125,w11,w0,w2,w4,w3],[116,3,20,6,1,25,18,112,7,14,27,4,12,110,164,106,0])]
noncomputable def stop_G6x24:=[([w10,w6,w1,w18,w4,w3],[106,5,15,1,3,222,6,105,9,27,17,155,108,111,149,107,0]),([w10,w6,w0,w13,w1,w4,w3],[15,21,2,30,1,6,108,107,9,23,37,105,111,112]),([w7,w6,w0,w13,w1,w4,w3],[15,21,30,5,1,108,9,127,11,107,112,0]),([w7,w6,w0,w55,w1,w4,w3],[3,1,15,7,4,11,9,106,116,6,25,17,22,109,111,0]),([w7,w0,w1,w4,w147,w3],[106,107,1,15,5,17,3,7,9,14,116,0]),([w12,w7,w20,w1,w4,w3],[106,107,1,15,5,17,24,34,46,3,14,137,114,0]),([w7,w0,w13,w4,w63,w3],[109,9,127,15,17,108,30,5,37,49,107,115,0]),([w81,w6,w0,w1,w4,w3],[106,129,3,1,2,18,15,105,9,8,108,107,0]),([w12,w81,w0,w1,w4,w3],[106,127,8,5,18,15,1,7,3,9,109,161,108,118]),([w6,w0,w2,w25,w4,w3,w34],[4,1,3,6,2,24,106,18,14,8,110,5,225,114])]
noncomputable def stop_G6x25:=[([w10,w0,w1,w36,w4,w3],[106,5,1,15,6,8,188,3,105,9,149,14,0]),([w19,w10,w0,w1,w4,w14],[106,4,2,6,22,15,27,316,134,76,107,9,12,17,154]),([w10,w0,w1,w69,w4,w3],[106,5,1,30,15,21,6,8,187,9,154,10,105]),([w8,w7,w0,w23,w1,w4,w3],[15,11,17,21,127,2,109,1,34,12,107,132]),([w7,w0,w1,w36,w4,w3],[109,9,37,33,15,3,2,108,105,6,107,0]),([w8,w80,w7,w0,w4,w3],[127,15,2,9,3,1,37,108,62,60,5,25,107,115,0]),([w7,w0,w1,w69,w4,w3],[109,9,37,25,15,21,30,5,108,6,1,10,107,0]),([w6,w0,w2,w1,w4,w3,w50],[5,1,3,18,9,39,20,167,106,8,112,22,132,0]),([w12,w0,w2,w1,w4,w3,w50],[5,16,1,3,8,39,33,20,106,167,132,18,22,13,134]),([w0,w2,w1,w4,w348],[111,108,105,9,8,2,5,119,120]),([w6,w0,w2,w1,w4,w3,w37],[4,1,2,24,106,20,105,107,54,23,22,134,189]),([w0,w2,w1,w4,w22],[109,6,105,2,10,13,7,3,4,22,1,111]),([w11,w6,w0,w2,w4,w22],[2,105,13,11,4,3,6,22,7,31,19,1,10,39,140,111,116,109,0]),([w52,w8,w6,w0,w2,w3],[106,5,105,11,12,14,4,3,19,28,21,39,125])]
noncomputable def stop_G6x26:=[([w11,w10,w6,w0,w1,w4,w3],[15,2,108,3,112,105,9,23,27,6,136,106,0]),([w100,w7,w0,w23,w1,w4,w3],[21,15,11,12,2,127,29,34,109,1,6]),([w7,w0,w140,w1,w4,w3],[106,17,10,3,29,1,15,107,34,139,50,25,108,137,0]),([w6,w0,w2,w1,w4,w3,w210],[1,5,3,9,24,110,18,2,14,199,8,10,28,118,105,139,134,151,0]),([w11,w0,w2,w1,w4,w3,w34],[6,4,12,7,2,3,11,32,106,21,5,110,105,134]),([w6,w0,w2,w1,w4,w3,w150],[5,14,4,18,21,6,24,20,105,106,134,110,132]),([w6,w0,w2,w1,w4,w3,w21],[4,14,2,9,106,24,20,105,107,23,134,113]),([w41,w0,w2,w1,w4,w14],[106,4,2,27,22,13,33,7,31,21,36,6,3,19,12,116,113,117,134,0])]
noncomputable def stop_G6x27:=[([w26,w10,w6,w1,w4,w3],[106,112,3,2,6,17,37,105,15,107,1,23,111]),([w8,w0,w2,w113,w1,w3],[106,107,18,11,5,4,3,25,12,110,20,108]),([w8,w7,w0,w144,w4,w3],[116,11,12,108,30,5,25,10,1,14,15,34,37,8,105]),([w12,w7,w0,w23,w1,w3],[112,1,3,7,29,33,2,12,17,20,14,127,34,21,66,9,10,5,46,25,107,139,0]),([w7,w0,w23,w13,w1,w4,w3],[15,21,25,37,2,9,33,12,34,107,139,49,87,29,61,111,108,125,0]),([w8,w7,w6,w0,w1,w4,w3],[3,2,17,15,107,11,108,1,9,105,106,111,0]),([w11,w6,w0,w2,w4,w3,w34],[4,1,6,5,24,14,3,110,16,2,106,32,28,114,105]),([w6,w0,w2,w13,w1,w3,w34],[4,28,1,20,24,5,106,14,12,2,8,16,110,118]),([w0,w2,w29,w4,w342,w3],[109,6,4,8,3,110,18,14,108,23,105])]
noncomputable def stop_G6x28:=[([w93,w0,w2,w1,w4,w3,w34],[30,21,6,1,2,32,12,3,106,11,8,4,5,110,225,105]),([w11,w6,w0,w2,w4,w3,w16],[4,16,3,20,2,24,106,129,22,32,6,112,110,105,0]),([w6,w0,w2,w1,w145,w3],[106,110,3,18,30,28,1,19,20,12,9,22,105,116,118]),([w12,w0,w2,w1,w145,w3],[106,105,8,21,12,27,25,2,23,20,110,107]),([w8,w0,w2,w13,w4,w3,w16],[2,8,21,24,30,1,16,10,108,113,26,23,3,12,13,107,116,110,0]),([w28,w0,w2,w1,w4,w3,w151],[2,16,10,11,4,3,106,112,40,5,21,12,113,105,0])]
noncomputable def stop_G6x29:=[([w8,w10,w0,w4,w3,w14],[106,154,5,4,6,8,37,1,9,10,12,111]),([w223,w7,w0,w1,w4,w3],[109,107,1,11,2,106,5,116,105,108]),([w7,w6,w0,w23,w1,w3],[112,3,1,29,7,9,2,12,17,20,14,24,34,21,66,6,5,25,50,137,105,0]),([w12,w7,w0,w1,w4,w37],[127,112,1,2,17,3,15,106,24,4,46,25,33,20,107]),([w8,w7,w0,w4,w3,w14],[106,109,9,5,4,11,25,10,1,6,15,107,0]),([w121,w7,w0,w1,w4,w3],[109,107,2,11,17,10,34,108,1,15,5,9,105]),([w0,w57,w1,w4,w31],[111,108,105,9,2,32,5,1,40,119,117]),([w67,w11,w0,w2,w4,w3],[315,116,1,9,32,110,3,14,105,112,49]),([w119,w6,w0,w2,w1,w4,w3],[1,4,5,6,13,113,24,105,134,10,22,110]),([w8,w6,w0,w2,w1,w3,w21],[2,11,12,113,105,106,24,14,23,107,125,0])]
noncomputable def stop_G6x30:=[([w11,w10,w6,w0,w4,w3],[112,3,1,2,7,6,14,15,106,105,5,20,9,27,28,107,136,155,0]),([w65,w7,w0,w1,w4,w3],[109,107,1,11,2,15,17,108,5,106]),([w88,w7,w0,w1,w4,w3],[109,107,1,2,24,34,17,108,15,5,7])]
noncomputable def stop_G6x31:=[([w10,w0,w1,w4,w3,w70],[106,111,8,6,5,21,2,105,9,12,134]),([w7,w6,w0,w1,w4,w49,w3],[1,3,15,37,107,9,29,112,110,109,127,142,0]),([w7,w17,w0,w23,w1,w4,w3],[21,15,12,17,127,2,29,9,34,6,11,108,1,65,114]),([w7,w6,w1,w4,w33,w3],[127,15,17,2,3,106,50,6,9,11,107,108,114,0]),([w127,w6,w0,w25,w4,w3],[106,129,3,4,5,15,6,31,18,8,11,107,0]),([w11,w0,w95,w2,w4],[105,11,2,13,111,140,1,16,3,22,10,15,0]),([w12,w20,w58,w1,w4,w3],[1,3,17,2,107,34,110,9,24,14,33,25,5,21,6,105,121,118,0]),([w12,w0,w2,w1,w4,w205,w3],[2,1,3,4,106,8,25,20,113,6,23,108,105,110,0]),([w0,w2,w13,w1,w29,w3],[106,110,8,21,9,30,19,1,31,7,39,16,125,115]),([w179,w0,w1,w4,w3],[108,107,15,10,5,17,8,27,6,37,105,133,114,117]),([w8,w0,w94,w2,w4,w3],[106,105,13,11,26,111,2,18,23,108,0])]
noncomputable def stop_G6x32:=[([w0,w2,w113,w13,w1,w3],[116,108,4,33,13,12,28,10,20,5,3,7,25,30,107]),([w7,w89,w0,w1,w4,w3],[109,9,17,15,1,3,29,11,107,2,25,22,123,108,0]),([w12,w6,w2,w1,w4,w3,w34],[1,4,5,3,6,24,7,14,8,2,106,110,32,16,107]),([w10,w0,w25,w4,w3],[106,1,15,164,8,5,4,6,34,9,14,107,0]),([w51,w10,w0,w1,w4,w3],[106,112,1,4,2,15,17,34,27,3,9,23,8,6,22,111]),([w10,w41,w0,w1,w4,w3],[106,112,1,4,5,12,15,33,6,27,17,22,34,107,0]),([w11,w0,w2,w27,w4,w3],[112,108,13,4,5,3,1,14,7,12,111,9,166]),([w7,w0,w25,w4,w3],[109,17,29,1,15,108,4,5,9,33,6,34]),([w7,w41,w0,w1,w4,w3],[106,112,1,5,4,15,17,34,27,9,74,33,22,198]),([w12,w6,w2,w1,w4,w3,w16],[4,16,3,2,1,106,32,24,6,27,23,20,107,129,108,110])]
noncomputable def stop_G6x33:=[([w7,w0,w23,w1,w4,w33,w3],[17,15,1,3,37,107,34,2,137,29,10,112,0]),([w7,w11,w6,w0,w1,w4,w3],[15,2,3,108,11,9,105,6,17,25,106,111,114,0]),([w7,w172,w0,w1,w4,w3],[106,107,15,37,1,10,29,3,9]),([w6,w0,w58,w1,w4,w3],[106,110,3,17,9,1,34,107,105,118,137,108,112,0]),([w132,w6,w0,w2,w1,w4,w3],[2,1,3,4,24,7,108,112,113,23,20,0]),([w12,w0,w58,w1,w4,w3],[106,107,1,5,17,34,157,108,75,110,109,118]),([w42,w0,w2,w29,w4,w3,w16],[4,1,3,8,24,2,16,109,7,54,6,23,13,106,105,0]),([w10,w107,w1,w4,w3],[106,111,8,5,6,14,34,15,105,17]),([w7,w15,w0,w23,w1,w4,w3],[15,29,1,9,127,2,109,6,5,17,34,12,22,132,0]),([w19,w8,w6,w0,w2,w1,w3],[2,11,4,12,106,105,24,20,23,113,107,110,0])]
noncomputable def stop_G6x34:=[([w256,w0,w1,w4,w3],[106,107,6,15,10,8,2,17,105,108]),([w7,w20,w0,w23,w1,w4,w3],[17,15,1,34,3,107,29,2,66,9,22,112,137,0]),([w7,w0,w1,w74,w4,w3],[109,9,37,3,33,15,1,29,111,30,116,108,0]),([w0,w2,w1,w332,w4,w3],[105,5,6,108,30,8,10,19,9,21,110,116,107]),([w6,w2,w1,w4,w33,w3,w34],[4,1,3,2,6,24,55,14,8,110,32,12,27,5,28,114,105,0]),([w0,w2,w1,w4,w117,w3],[109,32,11,4,16,3,5,106,10,108,105,0]),([w8,w0,w2,w1,w4,w117,w3],[11,32,2,3,4,109,10,23,105,108,106,0]),([w8,w0,w2,w1,w29,w4,w3],[11,2,3,4,6,106,110,113,23,109,108,105]),([w182,w0,w2,w1,w4,w3],[106,110,3,4,6,11,19,105,1,22,116,107,0])]
noncomputable def stop_G6x35:=[([w10,w0,w84,w1,w4,w3],[106,155,5,15,1,6,111,37,9,32]),([w0,w2,w313,w1,w4,w3],[106,107,18,13,5,9,4,3,16,11,108,115]),([w7,w0,w139,w23,w1,w4,w3],[3,33,9,37,15,109,1,12,6,17,34,105,132,111,0]),([w7,w71,w0,w1,w4,w3],[106,116,3,1,29,15,9,152,127,40,22,146,114,0]),([w7,w0,w84,w1,w4,w3],[106,127,5,15,1,3,37,9,6,62,116,111,166,0]),([w7,w11,w6,w0,w4,w3],[112,3,1,2,7,11,17,15,14,106,127,20,6,5,50,24,105,0])]
noncomputable def stop_G6x36:=[([w10,w6,w0,w25,w4,w3],[106,112,3,5,1,4,15,9,149,111,107,0]),([w233,w0,w2,w113,w1,w4,w3],[11,2,3,4,106,6,109,116,1,108,105,114]),([w0,w55,w23,w1,w4,w3],[109,127,6,12,15,34,2,49,3,17,23,22,111,0]),([w7,w6,w0,w25,w4,w3],[106,112,3,1,4,5,15,17,6,33,166]),([w11,w10,w0,w4,w3],[111,10,1,6,32,15,2,106,12,14,5,34,112,9,105,108,107,166,155,0]),([w11,w0,w2,w4,w22],[105,11,2,111,7,6,10,13,3,4,22,26,1,140,0]),([w8,w0,w58,w1,w4,w3],[109,106,11,5,107,116,108,105,110]),([w8,w0,w2,w1,w29,w3],[109,28,106,4,2,3,11,110,23,108,113,115,0])]
noncomputable def stop_G6x37:=[([w10,w108,w0,w1,w4,w3],[106,107,14,17,5,15,3,2,105,9,114]),([w7,w93,w0,w1,w4,w3],[106,116,21,30,5,15,1,17,9,25,33,111,166]),([w7,w108,w0,w1,w4,w3],[106,17,5,14,15,3,2,107,12,9,114,116,123])]
noncomputable def stop_G6x38:=[([w10,w28,w0,w1,w4,w3],[106,111,15,3,5,17,105,107,11,108,114,0]),([w7,w17,w0,w55,w4,w3],[106,127,37,15,3,29,1,114,11,17,111,108]),([w7,w281,w0,w1,w4,w49,w3],[1,3,15,37,29,107,112,137]),([w7,w6,w0,w1,w4,w3,w59],[17,2,3,1,34,107,9,106,14,20,15,127]),([w7,w28,w0,w1,w4,w3],[106,112,3,2,17,37,15,105,11,40,107,166]),([w8,w7,w28,w0,w1,w4,w3],[3,2,17,15,107,11,108,111,37,106,0]),([w0,w2,w4,w63,w31],[106,6,105,5,1,31,9,8,7,18,111,117]),([w19,w11,w0,w2,w4,w3],[105,9,4,16,14,27,13,110,32,19,18,140,112,108,116,0]),([w0,w288,w2,w1,w4,w3],[106,111,11,32,4,2,3,110,1,23,108]),([w67,w0,w2,w1,w75,w4,w3],[3,1,8,13,2,56,116,105,107,16,22,110,108,115]),([w238,w0,w13,w1,w4,w3],[106,116,8,21,30,5,9,15,18,111])]
noncomputable def stop_G6x39:=[([w0,w140,w1,w4,w3],[106,25,1,6,17,15,2,34,137,10,108,139]),([w0,w23,w1,w4,w49,w3],[127,11,15,17,37,34,109,3,29,30,2,1,107,137,0]),([w7,w0,w194,w1,w4,w3],[109,127,21,15,30,29,33,107,9,116,108,173,0]),([w7,w0,w143,w1,w4,w3],[106,116,21,33,30,2,15,9,111,107]),([w73,w0,w85,w1,w4],[111,108,105,9,2,5,32,12,1,40,119])]
noncomputable def stop_G6x40:=[([w7,w0,w139,w1,w4,w3],[109,127,2,10,33,5,6,30,1,37,9,15,3,17,106,111,123,0]),([w7,w20,w0,w1,w4,w49,w3],[1,3,17,15,37,107,34,9,72,29,112,110]),([w12,w7,w0,w23,w1,w4,w3],[1,3,17,34,107,2,15,9,22,139,112,109,132,0]),([w43,w7,w0,w13,w1,w4,w3],[15,21,30,1,37,108,111,3,33,17,110,0]),([w0,w308,w1,w4,w3],[109,6,15,108,49,17,2,7,107,29,23]),([w73,w0,w1,w4,w31],[111,108,105,9,8,2,5,119,117]),([w6,w0,w2,w114,w13,w1,w3],[3,28,1,20,31,13,4,10,9,107,110,55,30,19,7,109,118]),([w11,w6,w0,w95,w2,w4],[2,105,13,11,3,1,140,18,4,6,19,106,22,7,39,111,116,0])]
noncomputable def stop_G6x41:=[([w10,w0,w1,w87,w4,w3],[106,5,1,30,15,6,8,17,34,175,9,14,105]),([w30,w10,w6,w1,w4,w3],[106,112,5,1,4,32,34,17,15,3,14]),([w7,w6,w0,w23,w1,w4,w3],[17,3,1,34,2,9,107,15,112,137,22,109,0]),([w7,w0,w1,w87,w4,w3],[106,17,5,14,30,15,3,9,33,10,12,34,6,116,175,107,137]),([w12,w8,w7,w0,w1,w3],[127,2,108,12,15,20,10,5,33,7,3,9,1,25,107,0]),([w118,w8,w0,w2,w4,w3],[106,109,5,11,8,4,3]),([w6,w0,w2,w1,w4,w31],[106,4,3,2,1,19,105,6,9,40,7,39,111,116,108,0]),([w8,w6,w0,w2,w114,w1,w3],[3,11,28,18,20,13,30,16,10,107,56,7,19,21,118,110,109]),([w6,w0,w2,w1,w4,w22],[105,2,13,22,3,4,11,6,7,106,31,19,109,39,1,111,140,0]),([w248,w0,w2,w1,w4,w21],[106,109,20,6,4,113,2,13,10,1,107,105])]
noncomputable def stop_G6x42:=[([w0,w192,w1,w4,w3],[106,111,11,32,5,1,15,34,105,108]),([w230,w0,w2,w1,w4,w3],[106,111,21,4,8,9,30,2,3,13,23]),([w7,w11,w0,w1,w4,w3],[106,116,11,5,25,105,34,15,6,17,108,109]),([w12,w7,w0,w1,w4,w204],[106,112,1,3,2,107,9,37,15,198]),([w8,w0,w2,w4,w31],[105,2,6,111,1,26,8,10,16,3,5,12,106,9,0])]
noncomputable def stop_G6x43:=[([w71,w0,w1,w4,w3],[106,9,8,10,3,7,1,15,2,127,161,108,116,0]),([w8,w10,w6,w0,w1,w3],[106,136,5,15,3,20,17,105,1,9,107,108,0]),([w7,w0,w1,w4,w146,w3],[106,127,15,5,11,17,10,3,12,1,107,108,116,137]),([w8,w7,w6,w0,w1,w3],[106,5,3,17,20,15,107,11,105,1,9,125,108,115,0]),([w51,w6,w0,w2,w1,w4,w14],[2,4,22,36,6,106,11,8,7,1,105,110,0]),([w7,w0,w1,w321,w4,w3],[106,116,33,5,30,3,37,15,1,9,6,107]),([w7,w235,w0,w23,w1,w4,w3],[17,3,1,34,29,112,107,22,15,137]),([w6,w137,w2,w1,w4,w3],[113,110,3,4,9,2,33,27,19,11,1,18,21,107,8,121]),([w42,w0,w2,w4,w3],[105,2,6,13,1,111,18,8,14,7,3,5,12,106,9,0]),([w0,w2,w1,w47,w4,w14],[109,6,2,8,26,13,53,21,7,29,292,22,31,1,105,154,0])]
noncomputable def stop_G6x44:=[([w65,w10,w0,w1,w3],[107,108,10,12,17,14,5,2,8,27,28,11,105]),([w65,w7,w0,w1,w3],[109,106,1,11,5,17,107,15,105,114,108]),([w0,w2,w1,w4,w78],[109,6,105,23,13,1,4,7,3,22,111,119]),([w0,w2,w1,w4,w353],[109,107,9,13,2,4,22,20,10,3,1,105])]
noncomputable def stop_G6x45:=[([w172,w0,w1,w4,w3],[107,108,15,9,10,8,12,2,5,17,14,105]),([w12,w0,w2,w1,w4,w3,w34],[4,16,14,2,3,106,8,20,25,57,5,110,134,105]),([w6,w0,w2,w1,w4,w3,w352],[4,1,5,21,106,6,24,105,16,110]),([w6,w0,w302,w25,w4,w3],[106,112,3,49,4,15,110,8,6,11,18,23,107,111]),([w12,w0,w2,w1,w4,w37,w16],[2,1,16,4,7,20,8,24,113,12,25,46,129,151,107,0]),([w12,w0,w2,w1,w29,w4,w3],[2,1,3,4,8,106,25,110,113,23,108,109,105]),([w0,w58,w13,w1,w4,w3],[106,116,21,33,30,5,6,34,111,110,107]),([w119,w20,w0,w2,w1,w4,w3],[1,5,16,6,10,12,113,24,134,105,22,107,139,118]),([w88,w0,w2,w1,w29,w4,w3],[24,2,1,3,32,4,109,113,23,7,110,108,105]),([w32,w0,w2,w1,w4,w14],[106,10,7,26,13,6,109,14,3,27,31,23,19,1,36,105,306,0])]
noncomputable def stop_G6x46:=[([w12,w10,w0,w13,w1,w3],[15,108,107,30,5,27,8,21,12,10,7,20,28,25,1,14,105]),([w7,w6,w0,w1,w49,w3],[112,3,1,37,29,7,11,30,12,15,21,20,72,107,10,9,50,24,105,110,142,0]),([w8,w7,w15,w0,w4,w3],[106,127,5,15,17,116,9,40,22,11,62,111,166,108,0]),([w7,w11,w0,w4,w3],[1,12,7,3,17,15,127,2,11,106,14,5,112,25,111,116,0]),([w12,w7,w0,w13,w1,w3],[127,108,2,12,15,20,10,5,33,3,7,9,107,30,25,0]),([w127,w6,w0,w1,w4,w3],[106,129,3,5,18,31,11,15,105,8,6,107,0]),([w8,w0,w2,w4,w24,w14],[109,6,154,26,14,23,10,1,16,106,111,116,0]),([w43,w0,w2,w1,w4,w3,w345],[30,16,10,1,8,2,33,3,106,32,112,4,23,22,12]),([w28,w0,w2,w1,w4,w3,w21],[4,16,20,10,11,2,26,113,24,134,105,23,107])]
noncomputable def stop_G6x47:=[([w10,w0,w1,w36,w3],[106,1,15,12,4,5,28,8,188,9,14,3,0]),([w7,w0,w1,w36,w3],[109,48,9,15,108,4,5,33,3,28,115,0]),([w12,w7,w6,w1,w4,w3],[127,2,112,1,33,7,11,24,5,25,14,20,50,46,107,156]),([w6,w0,w2,w1,w4,w24,w14],[23,21,19,14,6,7,11,39,106,8,116,31,107,1,111,105,0]),([w12,w0,w2,w1,w4,w24,w14],[23,14,19,8,7,27,154,39,106,6,25,31,116,111,105,113,0]),([w30,w8,w0,w2,w4,w14],[106,109,5,16,8,4,24,13,3,1,52,105,113,0])]
noncomputable def stop_G6x48:=[([w10,w109,w1,w4,w3],[108,107,15,10,6,5,8,2,12,9,17,14,105]),([w10,w28,w1,w4,w3],[107,111,2,6,8,10,37,15,5,17,3,105,112,12,106,0]),([w10,w0,w1,w4,w21],[107,111,6,8,10,22,2,4,17,20,15,3,9,106,233,134,0]),([w157,w7,w0,w1,w4,w3],[109,107,1,11,15,3,29,2,37,49,22,116,106,123,105,0]),([w120,w7,w0,w1,w4,w3],[106,116,33,5,107,15,11,108,1,105,109,114]),([w8,w7,w0,w13,w4,w3],[116,21,33,2,15,30,10,1,37,109,9,17,107,5,108,0]),([w7,w0,w1,w4,w21],[109,17,22,12,15,9,20,107,2,4,10,106,0]),([w8,w7,w0,w1,w4,w21],[109,9,107,2,15,21,11,4,116,106,22,0]),([w8,w7,w0,w1,w4,w76],[106,116,11,21,2,15,107,1,105,233]),([w11,w0,w2,w114,w4,w3],[116,112,6,18,14,3,25,7,20,110]),([w11,w0,w2,w4,w3,w34],[140,5,12,14,32,18,11,4,2,3,129,7,108,112,110,0]),([w8,w6,w0,w2,w1,w3,w34],[2,11,4,3,28,106,12,24,21,20,8,5,110,105]),([w40,w0,w2,w1,w4,w24],[106,109,7,1,6,31,19,13,27,23,10,3,107,208,0]),([w19,w43,w0,w2,w1,w4,w3],[4,16,33,1,5,8,110,113,30,105,7,22,134]),([w8,w234,w0,w1,w4,w3],[109,106,11,5,107,116,1,105,108])]
noncomputable def stop_G6x49:=[([w8,w10,w0,w18,w4,w3],[106,149,5,15,14,108,105,37,11,111,0]),([w10,w6,w0,w13,w1,w3],[106,136,5,30,15,3,1,48,20,9,107,105]),([w10,w0,w1,w4,w37],[107,1,15,17,2,4,27,8,106,12,25,112,155,198,114]),([w43,w10,w0,w1,w4,w3],[106,112,1,3,30,2,17,15,33,23,22,105,111]),([w8,w7,w0,w55,w4,w3],[109,127,1,11,12,15,3,17,111,112,108,0]),([w12,w7,w0,w1,w49,w3],[127,112,1,29,3,7,12,14,20,72,9,30,2,33,25,46,48,107,156,0]),([w100,w7,w0,w1,w4,w3],[109,127,21,2,11,15,111,1,29,108,173,0]),([w8,w7,w0,w18,w4,w3],[109,33,15,11,106,5,105,37,8,108,111,107,0]),([w7,w6,w0,w13,w1,w3],[108,15,21,30,5,48,7,1,10,12,9,20,28,25,24,17,136,127,0]),([w7,w0,w1,w4,w37],[109,17,1,12,15,7,107,2,24,4,9,106,112]),([w43,w7,w0,w1,w4,w3],[106,112,1,3,30,12,17,15,8,105,116,108,110]),([w0,w85,w57,w1,w4],[108,111,105,13,9,2,5,32,1,17,12,135]),([w11,w0,w2,w4,w3,w16],[106,16,7,3,4,2,32,24,129,22,54,6,23,111,12,105,110,0]),([w19,w6,w0,w2,w1,w4,w16],[4,1,3,16,2,19,24,106,113,20,107,112,0]),([w19,w12,w0,w2,w1,w4,w16],[2,1,16,4,19,8,106,113,24,25,20,144,107]),([w48,w0,w1,w29,w4,w3],[109,9,8,4,17,5,3,19,108,1,0]),([w19,w28,w0,w2,w1,w4,w3],[2,26,11,113,13,4,110,107,7,1,24,23,105,134])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BN (BN (BL stop_G6x8) (BN (BL stop_G6x9) (BL stop_G6x10))) (BL stop_G6x11))) (BN (BN (BN (BN (BL stop_G6x12) (BL stop_G6x13)) (BL stop_G6x14)) (BN (BN (BL stop_G6x15) (BL stop_G6x16)) (BN (BL stop_G6x17) (BL stop_G6x18)))) (BN (BN (BL stop_G6x19) (BN (BL stop_G6x20) (BL stop_G6x21))) (BN (BL stop_G6x22) (BL stop_G6x23))))) (BN (BN (BN (BN (BL stop_G6x24) (BN (BL stop_G6x25) (BL stop_G6x26))) (BN (BN (BL stop_G6x27) (BL stop_G6x28)) (BN (BL stop_G6x29) (BL stop_G6x30)))) (BN (BN (BL stop_G6x31) (BL stop_G6x32)) (BN (BL stop_G6x33) (BN (BL stop_G6x34) (BL stop_G6x35))))) (BN (BN (BN (BL stop_G6x36) (BN (BL stop_G6x37) (BL stop_G6x38))) (BN (BN (BL stop_G6x39) (BL stop_G6x40)) (BN (BL stop_G6x41) (BL stop_G6x42)))) (BN (BN (BL stop_G6x43) (BN (BL stop_G6x44) (BL stop_G6x45))) (BN (BN (BL stop_G6x46) (BL stop_G6x47)) (BN (BL stop_G6x48) (BL stop_G6x49)))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x30 : K true stop_T stop_t 5 stop_D5 stop_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x31 : K true stop_T stop_t 5 stop_D5 stop_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x32 : K true stop_T stop_t 5 stop_D5 stop_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x33 : K true stop_T stop_t 5 stop_D5 stop_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x34 : K true stop_T stop_t 5 stop_D5 stop_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x35 : K true stop_T stop_t 5 stop_D5 stop_G6x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x36 : K true stop_T stop_t 5 stop_D5 stop_G6x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x37 : K true stop_T stop_t 5 stop_D5 stop_G6x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x38 : K true stop_T stop_t 5 stop_D5 stop_G6x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x39 : K true stop_T stop_t 5 stop_D5 stop_G6x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x40 : K true stop_T stop_t 5 stop_D5 stop_G6x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x41 : K true stop_T stop_t 5 stop_D5 stop_G6x41 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x42 : K true stop_T stop_t 5 stop_D5 stop_G6x42 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x43 : K true stop_T stop_t 5 stop_D5 stop_G6x43 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x44 : K true stop_T stop_t 5 stop_D5 stop_G6x44 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x45 : K true stop_T stop_t 5 stop_D5 stop_G6x45 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x46 : K true stop_T stop_t 5 stop_D5 stop_G6x46 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x47 : K true stop_T stop_t 5 stop_D5 stop_G6x47 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x48 : K true stop_T stop_t 5 stop_D5 stop_G6x48 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x49 : K true stop_T stop_t 5 stop_D5 stop_G6x49 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)) (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LL stop_B stop_W stop_I5 stop_C6x7)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10))) (LL stop_B stop_W stop_I5 stop_C6x11))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x12) (LL stop_B stop_W stop_I5 stop_C6x13)) (LL stop_B stop_W stop_I5 stop_C6x14)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x15) (LL stop_B stop_W stop_I5 stop_C6x16)) (LN (LL stop_B stop_W stop_I5 stop_C6x17) (LL stop_B stop_W stop_I5 stop_C6x18)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x19) (LN (LL stop_B stop_W stop_I5 stop_C6x20) (LL stop_B stop_W stop_I5 stop_C6x21))) (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LN (LL stop_B stop_W stop_I5 stop_C6x25) (LL stop_B stop_W stop_I5 stop_C6x26))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x27) (LL stop_B stop_W stop_I5 stop_C6x28)) (LN (LL stop_B stop_W stop_I5 stop_C6x29) (LL stop_B stop_W stop_I5 stop_C6x30)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x31) (LL stop_B stop_W stop_I5 stop_C6x32)) (LN (LL stop_B stop_W stop_I5 stop_C6x33) (LN (LL stop_B stop_W stop_I5 stop_C6x34) (LL stop_B stop_W stop_I5 stop_C6x35))))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x36) (LN (LL stop_B stop_W stop_I5 stop_C6x37) (LL stop_B stop_W stop_I5 stop_C6x38))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x39) (LL stop_B stop_W stop_I5 stop_C6x40)) (LN (LL stop_B stop_W stop_I5 stop_C6x41) (LL stop_B stop_W stop_I5 stop_C6x42)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x43) (LN (LL stop_B stop_W stop_I5 stop_C6x44) (LL stop_B stop_W stop_I5 stop_C6x45))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x46) (LL stop_B stop_W stop_I5 stop_C6x47)) (LN (LL stop_B stop_W stop_I5 stop_C6x48) (LL stop_B stop_W stop_I5 stop_C6x49)))))))
noncomputable def stop_G7x0:=[([w51,w6,w0,w2,w1,w4,w3],[112,4,1,110,144,24,20,6,14,106,3,8,28,49,23,16,13,109,105,0]),([w6,w0,w2,w1,w33,w3],[106,3,1,19,10,26,4,2,107,50,112,28,6,18,118,114,0]),([w12,w0,w2,w1,w33,w3],[108,107,26,10,12,25,7,2,27,5,20,28,105,8,45,160,118]),([w0,w292,w2,w1,w4,w3],[106,105,13,1,7,26,27,25,10,19,6,123,122]),([w40,w5,w0,w2,w1,w9,w24],[119,117,7,38,1,6,286,237,31,10,51,107,114,0])]
noncomputable def stop_G7x1:=[([w7,w6,w0,w2,w1,w4,w3],[112,3,1,18,9,7,147,14,13,128,108,24,20,107,50,106,109,105,110,111,0]),([w0,w2,w1,w36,w3],[28,124,13,4,8,5,109,3,26,106,1,19,188,9,31,114,115,0]),([w0,w2,w1,w36,w4,w3],[124,6,13,4,8,5,3,109,26,106,188,1,19,9,105,31,110,128,107,0]),([w30,w6,w0,w2,w1,w4,w3],[106,112,1,5,4,36,24,16,13,109,6,3,8,52,14,0]),([w30,w12,w0,w2,w1,w4,w3],[106,112,1,5,4,36,8,16,13,109,3,24,25,99,14,113]),([w20,w0,w2,w1,w4,w149,w3],[107,1,13,6,24,105,142,36,16,3,14,129,66,29,10,78,113,109,106,128,110,0]),([w20,w0,w2,w1,w4,w3,w24],[106,1,142,19,16,6,53,29,5,107,128,45,24,14,137,110,0]),([w0,w2,w305,w1,w4,w3],[105,2,6,13,1,122,18,8,7,3,14,109,29,132,201,108,0]),([w0,w2,w1,w47,w4,w3],[293,9,18,8,53,1,295,109,2,110,7,29,122,107,13,22,108,105,0]),([w0,w2,w1,w69,w4,w3],[124,6,13,2,8,10,21,109,26,30,106,187,5,1,31,19,9,110,105,107,0])]
noncomputable def stop_G7x2:=[([w12,w7,w0,w2,w1,w4,w3],[112,1,3,107,39,157,14,108,25,33,20,128,46,109,143,105,111,106,0]),([w120,w0,w2,w1,w4,w3],[105,2,107,9,8,26,13,21,106,5,11,1,16,7,12,176,109,130,0]),([w17,w0,w2,w18,w4,w3],[106,3,19,4,1,47,16,2,109,18,26,111,65,114,105,108,0]),([w6,w0,w2,w1,w18,w4,w3],[106,13,4,2,3,1,11,105,222,129,47,23,109,108,114,128,110,0]),([w12,w0,w2,w1,w18,w4,w3],[106,105,19,3,2,1,8,33,11,16,109,114,107,108,111,157,118,0]),([w15,w0,w57,w1,w4,w3],[106,105,7,9,32,1,111,11,17,40,23,108,123,117,0]),([w220,w0,w2,w1,w4,w3],[106,107,9,8,12,105,11,26,7,23,108,122,123,130,125,0]),([w11,w6,w0,w2,w4,w3],[2,13,1,3,18,4,11,129,7,105,14,6,5,140,24,20,110,10,28,202,112,111,0]),([w6,w0,w2,w13,w1,w3],[4,3,106,28,26,12,20,24,19,5,21,136,1,30,10,31,105,110,124,55,16,118,158,0]),([w12,w0,w2,w13,w1,w3],[105,8,2,1,13,31,20,106,12,25,27,5,10,19,28,107,7,108,118,185,0]),([w0,w2,w1,w4,w334,w3],[106,107,24,14,5,13,27,105,1,120]),([w246,w0,w2,w1,w4,w3],[106,1,19,122,16,6,5,4,128,108,105,118,117]),([w0,w301,w2,w1,w4,w3],[109,105,2,10,21,11,13,1,23,107,118,130,0]),([w8,w0,w2,w13,w4,w3],[105,11,2,8,107,13,21,1,26,16,10,5,61,17,60,12,113,160,0]),([w0,w109,w2,w1,w4,w3],[106,1,13,18,11,12,107,4,2,19,108,85,128,122,125,124,0]),([w8,w0,w109,w2,w1,w4,w3],[106,107,11,13,2,105,108,1,23,124,176,158,115,0]),([w28,w0,w2,w1,w4,w3],[2,16,10,3,19,106,11,4,107,26,129,12,105,24,5,109,1,165,40,108,114,0]),([w8,w28,w0,w2,w1,w4,w3],[105,2,13,11,21,107,12,16,106,4,24,5,26,60,109,124,158,0]),([w0,w2,w1,w4,w21],[6,2,16,20,10,13,109,22,4,3,107,18,19,9,105,133,159,0]),([w8,w0,w2,w1,w4,w21],[105,11,2,107,13,21,10,16,6,4,109,22,60,159,113,0]),([w213,w0,w2,w1,w4,w3],[109,105,2,11,10,21,1,20,13,5,107,108,119,177,0]),([w8,w0,w2,w1,w4,w76],[105,11,2,107,159,13,21,106,1,16,15,60,177,115,0])]
noncomputable def stop_G7x3:=[([w93,w0,w2,w1,w4,w3],[105,30,21,11,111,13,1,10,16,106,32,5,8,14,12,178,165,109,114,0]),([w0,w2,w1,w4,w338,w3],[106,107,9,26,13,5,8,105,108,123,122,115]),([w8,w0,w2,w18,w4,w3],[2,3,19,109,8,11,18,1,4,111,106,124,5,26,22,105,107,0]),([w0,w2,w1,w4,w147,w3],[107,9,1,13,2,105,8,106,5,14,20,16,108,128,109,0]),([w15,w0,w2,w1,w4,w3,w24],[106,109,7,6,1,111,16,27,14,123,107,130,152,105,0]),([w6,w0,w2,w13,w1,w4,w3],[105,30,21,19,11,5,1,110,6,31,106,24,107,77,124,109,112,147,0]),([w0,w2,w1,w4,w37],[8,2,16,7,13,109,1,4,21,12,27,24,107,18,19,105,150,0]),([w212,w0,w2,w1,w4,w3],[109,105,2,1,13,12,14,27,6,3,5,114,144,107,119,182]),([w272,w0,w2,w1,w4,w3],[105,108,11,12,2,111,32,5,1,119]),([w39,w20,w0,w2,w1,w4,w3],[106,105,21,10,11,29,19,36,6,18,31,107,139,123,114,0]),([w20,w0,w2,w1,w4,w3,w59],[106,107,1,9,5,3,36,2,12,105,20,11,14,109,144,110]),([w30,w0,w2,w1,w4,w16],[106,1,7,16,109,5,8,4,19,36,54,24,52,160]),([w56,w0,w2,w1,w4,w3],[173,10,21,13,106,4,16,8,26,105,3,114,109,122,1,69,112,132,0]),([w0,w2,w1,w4,w203,w3],[107,9,31,13,4,105,8,7,122,16,3,109,29,2,113,108,151,0]),([w32,w0,w2,w1,w4,w3],[130,14,5,10,16,122,13,6,106,112,27,36,307,105,114,109,0]),([w43,w0,w2,w1,w4,w3],[30,1,10,3,129,8,5,106,18,111,33,21,13,14,12,105,109,114,124,0]),([w0,w2,w13,w4,w63,w3],[105,9,13,8,107,2,21,26,106,77,1,5,16,17,31,109,115,0]),([w184,w0,w2,w1,w4,w3],[106,16,13,4,14,21,10,6,2,9,27,19,112,109,18,107,0]),([w0,w2,w1,w4,w335,w3],[106,107,9,14,5,13,8,105,21,120]),([w108,w0,w2,w1,w4,w3],[2,1,12,3,109,19,6,4,18,14,106,107,112,5,21,105,9,114,128,0]),([w131,w0,w2,w1,w4,w3,w59],[109,106,6,14,5,20,1,105,2,12,3,36,107,144,0]),([w7,w5,w17,w0,w55,w9,w3],[127,119,35,37,117,29,114,44,43,121,115,0])]
noncomputable def stop_G7x4:=[([w6,w0,w2,w25,w4,w3],[2,13,3,1,106,18,6,4,24,129,20,5,164,14,109,8,28,165,110,0]),([w8,w20,w0,w2,w1,w4,w3],[106,107,11,16,2,36,12,105,108,23,110,124,158,0]),([w0,w96,w2,w1,w4,w3],[106,1,13,18,122,8,161,108,118,105,117,0]),([w8,w0,w2,w1,w4,w3,w24],[109,6,107,18,19,11,5,16,106,1,111,159,129,123,0]),([w0,w2,w1,w4,w3,w70],[109,6,2,26,1,20,5,180,105,106,28,4,115,0]),([w247,w0,w2,w1,w4,w3],[106,1,36,7,18,19,6,2,4,107,9,122,108,128,117]),([w129,w0,w1,w4,w3],[6,8,122,7,16,124,15,2,106,31,5,105,120,108,109,0]),([w8,w80,w0,w2,w4,w3],[105,11,2,13,107,1,26,8,106,16,3,5,58,60,124,115,0]),([w131,w0,w2,w1,w4,w3],[106,1,20,36,18,6,2,4,107,9,53,108,122,128,117,0]),([w102,w10,w0,w1,w9,w3],[107,119,12,17,43,8,27,35,15,10,28,105,121,117,120,0]),([w5,w73,w0,w1,w9,w31],[105,119,10,8,35,7,42,115,121,117,126,107,0]),([w5,w32,w0,w2,w1,w9,w14],[119,10,35,7,38,6,26,272,275,117,14,114,44,31,126,135,0])]
noncomputable def stop_G7x5:=[([w17,w0,w2,w1,w4,w3,w24],[106,109,7,111,6,18,26,1,27,123,130,105,0]),([w128,w0,w1,w4,w33,w3],[106,107,37,15,25,10,12,8,28,9,27,108,123,118]),([w0,w112,w1,w4,w3,w16],[106,17,109,31,7,5,8,25,24,54,4,3,15,151,143,107,0]),([w159,w0,w2,w1,w4,w3],[105,2,9,19,31,107,8,106,124,108,109,122,0]),([w0,w2,w13,w1,w75,w4,w3],[106,105,21,8,13,111,30,5,33,1,26,178,124,0]),([w5,w0,w2,w1,w9,w78],[105,117,42,35,7,115,119,38,120,138,160,114,0])]
noncomputable def stop_G7x6:=[([w39,w0,w2,w18,w4,w3],[109,7,3,8,4,13,1,11,18,31,108,16,22,161,105,15,129,0]),([w0,w57,w1,w4,w3],[6,2,17,14,7,13,109,105,108,5,111,32,123,139,106,115,117,0]),([w164,w0,w2,w1,w4,w3],[106,105,11,32,5,1,19,8,16,7,3,122,123,115,108,130,125,0]),([w11,w0,w2,w1,w4,w3],[105,11,2,111,7,21,13,106,32,5,1,12,176,109,130,140,0]),([w12,w0,w2,w1,w4,w204],[105,2,107,1,150,25,16,13,21,6,45,15,114,106,144,182,0]),([w167,w0,w2,w1,w4,w3],[106,1,19,18,3,122,7,6,27,2,4,118,108,130,105,0]),([w40,w0,w2,w1,w4,w3],[106,1,3,7,31,10,6,5,9,4,109,27,52,208,107,122,123,133,153,117,0]),([w6,w0,w2,w1,w4,w33,w3],[106,107,13,26,4,2,3,1,23,105,110,128,114,0]),([w0,w2,w1,w4,w3,w356],[106,107,25,5,8,27,10,105,28,6,7,13,108,123,122,124,120,0]),([w108,w0,w2,w1,w4,w3,w59],[109,105,2,12,36,20,3,14,1,5,106,9,83,13,107])]
noncomputable def stop_G7x7:=[([w10,w0,w1,w4,w3,w16],[108,7,17,130,1,5,168,4,3,8,25,12,15,143,107,0]),([w7,w0,w1,w4,w3,w16],[106,17,1,7,3,109,5,4,8,24,25,74,9,15,108,130,0]),([w71,w5,w0,w1,w9,w3],[119,304,44,305,9,43,7,10,41,8,35,34,172,121,125,120,0]),([w7,w102,w0,w1,w9,w3],[117,10,35,171,15,323,43,121,7,1,17,41,105,107,120,0]),([w7,w0,w2,w13,w1,w4,w3],[109,111,21,33,12,13,1,9,31,2,107,116,123,108,110,112,0]),([w20,w0,w2,w58,w1,w4,w3],[106,1,142,3,16,12,36,137,9,45,107,147,108,110]),([w0,w2,w195,w1,w4,w3],[106,111,8,9,5,105,14,120,21,22,1,153]),([w30,w0,w2,w13,w1,w4,w3],[106,109,5,32,1,14,30,8,24,6,3,13,52,4,16,10,0]),([w5,w0,w192,w1,w9,w3],[117,6,35,350,121,7,115,42,351,105,120,138,0]),([w0,w2,w23,w1,w4,w3],[137,16,14,25,13,109,2,21,6,36,132,122,12,107,110,105,0]),([w12,w6,w2,w1,w4,w3],[105,2,107,1,8,27,9,24,4,3,5,14,7,20,110,28,45,128,189,0])]
noncomputable def stop_G7x8:=[([w12,w6,w0,w2,w1,w4,w3],[112,105,2,1,3,7,4,5,14,20,106,107,144,189,0]),([w6,w2,w1,w4,w33,w3],[107,13,105,2,1,8,27,6,24,4,3,5,14,28,59,110,108,113,114,0]),([w7,w0,w2,w1,w4,w33,w3],[106,107,13,26,1,10,29,3,137,50,18,139,114]),([w80,w6,w0,w2,w1,w4,w3],[106,105,13,11,110,4,3,6,19,1,58,22,107,185,109]),([w160,w6,w0,w2,w1,w4,w3],[106,112,3,4,1,110,105,6,9,23,16,22,202,0]),([w180,w0,w2,w1,w4,w3],[107,1,2,10,27,8,3,109,14,122,112,21,114,130,105,132,117,0])]
noncomputable def stop_G7x9:=[([w7,w0,w1,w4,w3,w50],[109,17,9,1,29,7,3,5,25,143,8,22,106,132,168,122,0]),([w26,w15,w0,w2,w4,w3],[106,3,7,19,10,4,18,26,69,40,1,2,105,8,152,111,109,0]),([w0,w2,w25,w4,w3],[6,124,13,2,8,109,16,3,4,14,106,5,18,19,164,9,114,202,0]),([w0,w303,w1,w4,w33,w3],[106,107,37,15,25,5,8,28,6,27,105,108,122,114])]
noncomputable def stop_G7x10:=[([w7,w20,w0,w2,w1,w4,w3],[106,16,13,142,1,3,29,36,137,9,107,46,112,108]),([w65,w0,w2,w1,w3],[7,11,2,1,13,109,18,8,105,108,5,14,19,115,107,106,126,120,0]),([w0,w2,w1,w87,w4,w3],[6,2,16,109,13,14,21,8,30,106,105,18,5,175,19,10,9,178,110,0]),([w8,w15,w0,w2,w4,w3],[105,2,111,9,1,16,13,32,106,14,3,5,40,8,17,58,12,165,124,0]),([w6,w0,w2,w1,w25,w4,w3],[106,13,4,2,3,6,11,129,105,164,23,109,110,108,114,128,158,0]),([w11,w0,w2,w4,w3],[1,11,32,2,7,13,18,105,10,14,3,5,111,19,12,140,165,0]),([w20,w6,w0,w2,w1,w4,w3],[106,16,36,110,4,6,3,9,107,129,1,23,128,108,142,112,0]),([w8,w6,w0,w2,w1,w3],[2,13,11,16,106,4,28,21,20,12,107,5,10,24,18,19,105,1,7,118,185,124,0]),([w12,w20,w2,w1,w4,w3],[105,2,107,1,13,25,27,106,24,16,36,5,14,9,46,114,0]),([w48,w0,w1,w4,w3],[143,14,17,8,5,9,4,108,19,122,3,118,125,123,0])]
noncomputable def stop_G7x11:=[([w222,w0,w2,w1,w4,w3],[105,2,9,19,1,107,8,106,14,16,109,122,108,128,114]),([w7,w15,w0,w2,w1,w4,w3],[106,109,3,7,1,9,111,29,16,25,152,161,108,105,107,143,0]),([w15,w6,w0,w2,w1,w4,w3],[106,3,4,2,19,1,7,105,6,9,11,16,40,128,111,116,108,147,144,118,0]),([w11,w6,w0,w2,w1,w4,w3],[105,2,13,11,21,7,4,106,6,129,5,24,20,112,111,116,158,144,140,0]),([w6,w0,w2,w1,w4,w63,w3],[106,107,13,9,4,2,3,11,105,23,77,108,128,110,158,0]),([w0,w2,w314,w1,w4,w3],[111,108,8,105,9,2,5,12,119,107]),([w0,w2,w143,w1,w4,w3],[111,8,7,2,21,105,9,13,106,1,30,5,14,12,178,107,109,0]),([w0,w2,w315,w1,w4,w3],[109,105,21,10,6,4,122,13,1,111,108,118]),([w0,w2,w198,w1,w4,w3],[109,105,5,6,13,1,111,4,3,22,122,108,118,119,123]),([w0,w2,w317,w1,w4,w3],[109,105,5,10,21,6,2,20,13,111,107])]
noncomputable def stop_G7x12:=[([w0,w2,w55,w1,w4,w3],[109,105,6,13,1,111,122,3,22,146,114,121,130,0]),([w15,w17,w0,w2,w4,w3],[108,7,105,111,18,26,9,2,32,5,12,47,40,160]),([w252,w0,w2,w1,w4,w3],[106,105,6,19,1,16,3,9,2,29,56,108,115]),([w15,w73,w0,w1,w4,w3],[106,105,7,9,32,1,111,8,16,23,40,22,12,122,125,0]),([w39,w6,w0,w2,w1,w4,w3],[129,105,21,7,4,11,31,18,20,128,106,109,24,0]),([w20,w2,w1,w4,w33,w3],[107,108,13,25,2,6,10,24,8,27,5,12,28,105,45,160]),([w0,w2,w1,w75,w4,w3],[106,26,19,8,12,1,4,5,33,105,55,31,111,108,122,125,124,123,114,0]),([w43,w0,w2,w13,w1,w4,w3],[105,30,21,10,33,5,1,8,26,3,111,106,13,16,61,12,109,0]),([w19,w0,w137,w2,w1,w4,w3],[109,113,26,5,20,106,27,150,3,4,169])]
noncomputable def stop_G7x13:=[([w0,w2,w98,w1,w4,w3],[108,105,11,2,186,32,5,115,1,119,117]),([w7,w17,w0,w2,w1,w4,w3],[106,116,3,29,16,13,186,9,25,108,11,1,104,18,105,139,0]),([w0,w2,w1,w4,w146,w3],[107,11,105,2,13,124,10,8,106,5,1,12,108,176,109,0]),([w20,w6,w0,w2,w1,w3],[106,1,3,12,18,19,10,7,2,4,6,9,112,28,20,45,128,118,108,0]),([w6,w0,w2,w1,w4,w149,w3],[129,105,1,6,13,4,3,24,14,39,107,109,10,80,81,110,137,113,114,106,0]),([w20,w0,w2,w13,w1,w4,w3],[106,105,21,11,19,10,36,6,30,110,107,124,116,111,185,142,0]),([w0,w2,w1,w4,w49,w3],[107,9,13,26,4,105,8,1,29,122,3,109,229,123,108,0]),([w39,w15,w0,w2,w4,w3],[111,7,105,9,1,18,13,4,32,14,31,106,3,161,152,69,120,0]),([w128,w0,w1,w4,w3],[9,8,2,29,37,15,109,1,4,107,5,10,108,123,118,106,105,117,0]),([w30,w8,w0,w2,w1,w4,w3],[106,109,5,32,4,24,16,13,3,1,52,10,105,113,124,0]),([w5,w0,w85,w57,w1,w9],[105,135,12,121,35,42,115,1,17,3,126,117,0])]
noncomputable def stop_G7x14:=[([w65,w0,w2,w1,w4,w3],[105,11,2,107,1,13,106,8,5,14,16,108,109,128,130,0]),([w15,w0,w2,w4,w63,w3],[106,19,105,6,18,7,3,9,1,8,26,5,107,117,152,115,0]),([w8,w6,w0,w2,w1,w4,w3],[105,2,13,11,21,107,16,106,4,24,5,58,109,112,110,144,124,0]),([w0,w2,w1,w4,w16,w24],[109,16,7,23,1,3,8,24,19,18,106,168,6,129,130,107,0]),([w88,w0,w2,w1,w4,w3],[105,24,2,107,1,27,7,106,36,5,14,13,16,86,108,182,128,109,0]),([w282,w0,w2,w1,w4,w3],[106,16,13,6,4,2,107,26,9,19,114,108,1,18,122,124,128,118,120])]
noncomputable def stop_G7x15:=[([w17,w6,w0,w2,w1,w4,w3],[106,105,13,2,4,3,16,39,6,9,19,26,11,1,47,108,186,116,114]),([w26,w6,w0,w2,w1,w4,w3],[106,112,3,4,2,26,16,11,13,105,1,40,23,110,176,0]),([w93,w6,w0,w2,w1,w4,w3],[112,105,30,21,5,1,6,7,24,106,16,14,110,165,0]),([w12,w0,w2,w1,w4,w37],[105,2,107,1,13,25,16,27,20,3,4,150,24,12,45,112,0]),([w105,w0,w2,w1,w4,w3],[128,1,10,13,21,109,4,16,105,122,132,14,6,114,124,108,0]),([w224,w0,w2,w1,w4,w3],[105,9,107,19,14,8,16,7,122,3,109,2,29,113,108,133,0]),([w271,w0,w2,w1,w4,w3],[106,105,16,19,1,3,2,27,25,114,6,108,118]),([w121,w0,w2,w1,w4,w3],[105,11,2,107,14,8,16,106,36,5,10,63,108,177,133,109,0])]
noncomputable def stop_G7x16:=[([w5,w10,w107,w1,w9,w3],[119,115,10,35,8,338,6,321,14,12,17,34,105,120,0]),([w52,w10,w0,w1,w4,w3],[106,111,8,5,6,14,34,15,105,17,9,88,108,0]),([w52,w7,w0,w1,w4,w3],[106,109,11,5,14,25,105,17,21,15,88,111,115,0]),([w6,w0,w2,w1,w4,w3,w59],[105,2,11,36,1,107,3,106,4,24,5,14,20,109,16,83,110,112,0]),([w0,w2,w1,w4,w33,w3,w24],[106,107,26,25,12,27,18,139,19,8,28,6,29,123,105,114,0])]
noncomputable def stop_G7x17:=[([w19,w10,w0,w1,w4,w3],[1,130,8,169,17,106,4,6,2,27,20,15,12,107,134,9,23,22,111,143,0]),([w19,w7,w0,w1,w4,w3],[109,1,33,17,2,15,4,9,106,20,34,6,5,143,22,130,0]),([w8,w7,w0,w2,w1,w4,w3],[109,107,18,11,12,13,21,116,1,108,123,105,112,143,124,0]),([w0,w84,w2,w1,w4,w3],[105,2,11,13,1,32,106,31,20,5,19,111,39,58,108,165,109,107,0]),([w8,w0,w2,w4,w3,w14],[6,2,159,4,11,12,124,26,8,111,10,108,31,5,18,105,1,109,0])]
noncomputable def stop_G7x18:=[([w153,w0,w2,w1,w4,w3],[106,105,8,9,5,19,14,16,11,1,21,115,3,125]),([w12,w26,w0,w2,w1,w4,w3],[106,105,112,3,2,4,8,26,16,11,1,33,23,20,178,109,0]),([w51,w0,w2,w1,w4,w3],[109,2,1,6,4,8,16,144,106,5,14,27,3,112,150,124,0]),([w6,w0,w2,w1,w4,w3,w24],[129,1,7,11,5,19,144,6,16,109,107,128,106,28,24,14,20,111,105,110,0]),([w6,w0,w2,w1,w4,w3,w14],[106,4,21,2,14,6,24,20,39,105,109,31,23,22,1,111,110,107,147,0]),([w12,w0,w2,w1,w4,w3,w24],[129,1,107,7,27,8,19,5,14,150,109,6,45,106,128,111,157,105,0]),([w12,w8,w0,w2,w1,w3],[105,2,107,20,8,21,12,27,106,16,13,5,28,10,85,1,7,25,124,158,0]),([w12,w0,w2,w1,w4,w3,w14],[106,105,8,5,27,20,26,25,21,4,6,14,39,109,111,107,157,113,0]),([w0,w2,w1,w331,w4,w3],[106,6,1,19,18,36,8,4,2,109,29,9,309,22,122,123]),([w181,w0,w2,w1,w4,w3],[106,111,16,6,32,122,13,3,1,108,47,123]),([w107,w0,w2,w1,w4,w3],[106,16,3,19,4,14,10,11,2,111,105,18,109,114,0]),([w41,w0,w2,w1,w4,w3],[150,4,16,12,1,109,2,13,27,112,18,19,106,33,57,22,36,107,105,113,114,182,0]),([w5,w0,w57,w1,w9,w31],[105,117,42,35,119,115,7,121,126,0])]
noncomputable def stop_G7x19:=[([w0,w2,w1,w4,w3,w31],[106,109,6,1,5,31,8,4,115,111,0]),([w12,w20,w0,w2,w1,w4,w3],[106,107,1,13,2,16,36,105,108,23,110,114,0]),([w0,w2,w1,w29,w4,w3,w16],[106,1,109,18,5,8,24,4,3,54,6,7,13,108,105,0]),([w0,w2,w13,w1,w4,w3,w24],[109,6,111,8,1,19,31,106,180,5,107,129,123,110,105,0]),([w0,w2,w13,w1,w4,w3,w70],[109,6,105,2,5,180,8,106,30,14,111,0]),([w19,w0,w2,w1,w4,w14],[109,27,4,2,21,12,13,6,22,20,106,76,26,63,105,133,177,0]),([w0,w2,w1,w4,w3,w349],[106,109,6,1,5,18,8,4,14,3]),([w19,w0,w2,w1,w4,w59],[109,6,4,2,1,27,107,36,21,133,20,12,13,105,0]),([w7,w71,w5,w0,w1,w9,w3],[119,125,51,29,44,9,1,255,337,162,7,41,117,115,121,0]),([w5,w73,w0,w85,w1,w9],[105,119,12,42,35,115,1,10,23,8,40,121,135,107,0]),([w125,w6,w0,w2,w1,w4,w3],[112,3,1,2,7,9,18,110,14,24,21,147,107,4,109,10,28,20,106,128,105,116,132,0]),([w12,w20,w0,w2,w1,w3],[106,1,19,18,12,10,7,45,46,5,4,107,6,20,118,108,0])]
noncomputable def stop_G7x20:=[([w19,w0,w2,w13,w1,w4,w3],[109,27,105,30,12,13,8,110,180,23,22,106,107,124,0]),([w15,w5,w56,w0,w2,w9,w3],[119,105,114,7,38,12,35,162,26,14,3,117,121,115,135,0]),([w10,w0,w1,w4,w63,w3],[106,107,6,15,5,8,9,105,48,1,17,108,123,115,0]),([w7,w0,w1,w4,w63,w3],[109,9,15,108,17,2,7,107,5,48,1,105,193,122,0]),([w67,w20,w0,w2,w1,w4,w3],[107,1,110,36,9,24,2,21,16,142,14,29,72,105,109,128,132]),([w0,w2,w1,w145,w4,w3],[111,8,21,2,9,1,18,13,106,122,109,14,105,110,0]),([w5,w10,w0,w1,w9,w31],[115,121,10,35,8,348,349,42,2,7,117,105,120,107,0])]
noncomputable def stop_G7x21:=[([w7,w0,w23,w1,w4,w3],[17,14,15,109,21,9,25,2,29,34,122,132,12,137,5,108,105,123,0]),([w0,w2,w1,w4,w31],[6,2,26,7,13,109,1,105,108,31,5,8,19,111,106,9,117,115,119,0]),([w67,w15,w0,w2,w1,w4,w3],[109,105,10,2,27,3,39,13,1,16,22,107,108,111,116,132,0]),([w12,w0,w2,w1,w4,w3,w37],[113,2,1,25,20,105,107,16,150,24,12,45,23,22,112,106,0]),([w30,w0,w2,w1,w4,w14],[106,109,14,13,5,32,4,21,24,10,6,22,52,1,36,153,0]),([w170,w5,w0,w2,w9,w3],[119,141,145,13,7,38,14,47,10,40,12,68,118,23,3,121,126,138,0])]
noncomputable def stop_G7x22:=[([w10,w6,w0,w1,w4,w3],[17,15,106,4,5,3,14,128,6,20,107,9,28,111,112,108,191,0]),([w80,w10,w0,w1,w4,w3],[106,34,6,201,27,1,15,2,105,9,23,62,107,146,111,108]),([w7,w6,w0,w1,w4,w3],[1,3,15,106,17,4,5,9,20,112,24,14,128,109,25,50,108,123,190,0]),([w80,w7,w0,w1,w4,w3],[109,34,108,25,2,1,7,105,17,6,5,9,62,15,192,0]),([w0,w2,w1,w4,w3,w211],[109,6,106,14,18,7,4,5,8,105,0]),([w67,w17,w0,w2,w1,w4,w3],[109,105,21,2,56,27,116,108,112,6,1,186]),([w0,w2,w1,w4,w3,w34],[109,6,2,16,14,4,144,8,5,106,13,114,0]),([w119,w0,w2,w1,w4,w3],[109,6,5,10,4,1,132,8,16,14,105,118,169,0]),([w219,w0,w2,w1,w4,w3],[106,6,12,16,5,14,27,4,107,19,9,8,18,117,139,133])]
noncomputable def stop_G7x23:=[([w52,w6,w0,w2,w1,w4,w3],[106,105,11,5,13,4,20,3,6,14,1,21,39,19,100,111,116,0]),([w218,w0,w2,w1,w4,w3],[106,8,14,18,5,27,24,4,107,19,29,117,139,130]),([w8,w0,w2,w1,w4,w3,w16],[106,109,32,4,24,2,3,105,1,54,23,10,13,108,124,113,107,0]),([w5,w32,w2,w1,w9,w16],[120,7,32,35,210,209,18,14,24,10,42,114,163,57,135,51,119,126,0]),([w5,w32,w0,w2,w1,w9,w16],[119,114,10,35,1,209,16,210,44,7,135,38,118,163,117,0])]
noncomputable def stop_G7x24:=[([w154,w0,w2,w1,w4,w3],[106,109,9,14,5,1,8,4,16,139]),([w118,w0,w2,w1,w4,w3],[106,109,14,11,5,1,8,4,3,47,10,0]),([w15,w0,w2,w1,w4,w31],[106,7,111,9,105,1,32,8,26,40,23,108,130,125,0]),([w19,w6,w0,w2,w1,w4,w3],[110,4,16,6,24,13,20,144,18,106,1,19,105,109,59,81,22,112,147,107,0]),([w19,w12,w0,w2,w1,w4,w3],[113,2,1,8,13,105,107,20,106,25,16,46,23,22,110,112,109,130,0]),([w12,w10,w0,w1,w4,w3],[107,1,15,2,27,8,106,20,14,5,17,105,108,6,25,45,128,111,130,190,0]),([w12,w7,w0,w1,w4,w3],[17,14,15,106,3,5,127,20,33,112,25,109,105,107,9,46,123,108,191,143,0]),([w155,w0,w2,w1,w4,w3],[106,111,9,8,5,14,18,30,3,13,108]),([w217,w0,w2,w1,w4,w3],[109,105,30,6,10,33,20,13,16,21,3,23,22,1,108,111,119,0])]
noncomputable def stop_G7x25:=[([w19,w0,w2,w1,w4,w33,w3],[106,107,26,25,113,2,8,150,59,23,109,105,110,169]),([w0,w137,w2,w1,w4,w3],[106,13,26,18,27,3,4,2,33,29,109,19,28,288,133,123,122,114,105,0]),([w30,w10,w0,w1,w4,w3],[106,17,5,1,232,15,4,8,34,6,114,3,25,91,14,107,0]),([w30,w7,w0,w1,w4,w3],[106,17,109,5,1,4,24,25,15,9,3,8,52,14]),([w6,w0,w2,w114,w1,w4,w3],[112,3,1,30,9,7,147,19,16,14,24,21,20,128,109,10,28,107,110,116,142,132,0]),([w0,w94,w2,w1,w4,w3],[106,1,20,13,31,11,4,2,105,19,109,111,108,123,122,115,0]),([w10,w0,w1,w4,w3,w14],[106,4,6,8,10,194,21,5,14,9,22,12,15,151,107,0]),([w7,w0,w1,w4,w3,w14],[109,9,10,4,5,106,37,25,6,22,17,15,108,0]),([w10,w0,w1,w4,w3,w59],[107,6,1,2,130,8,20,5,34,21,106,17,9,105,12,15,143,111,0]),([w7,w0,w1,w4,w3,w59],[109,17,9,2,1,34,12,5,20,107,143,14,15,106,0])]
noncomputable def stop_G7x26:=[([w0,w2,w27,w13,w1,w4,w3],[106,111,21,33,4,13,5,9,30,1,26,107,192,110,105,0]),([w7,w5,w0,w1,w9,w31],[117,9,10,35,2,121,251,43,1,250,7,41,120,105,115,114,0]),([w7,w0,w1,w144,w4,w3],[106,15,1,122,9,5,11,25,30,34,8,108,125,105,0]),([w0,w2,w197,w1,w4,w3],[111,108,8,105,9,2,5,1,119,120]),([w0,w2,w1,w29,w4,w3],[6,2,16,109,13,4,3,14,8,106,7,5,196,18,19,110,9,105,108,128,124,0]),([w0,w295,w2,w1,w4,w3],[106,107,18,13,10,27,8,122,118,2,4,108,123]),([w8,w0,w2,w27,w1,w4,w3],[109,107,18,11,13,108,4,2,16,1,9,23,106,193,115,0]),([w0,w2,w1,w4,w24,w14],[109,6,23,21,10,7,26,19,8,194,14,106,31,22,133,107,0]),([w19,w41,w0,w2,w1,w4,w3],[109,113,5,14,12,20,27,13,7,36,16,4,63,108,133,0])]
noncomputable def stop_G7x27:=[([w52,w0,w2,w4,w63,w3],[106,105,11,19,6,5,14,31,3,16,1,7,117,108,115]),([w10,w17,w0,w1,w4,w3],[106,111,4,6,32,5,17,15,34,9,8,1,108,47]),([w7,w17,w0,w1,w4,w3],[106,3,17,15,2,29,9,37,105,114,127,11,1,65,111,108,139,123,116,0]),([w152,w0,w2,w1,w4,w3],[108,105,111,7,8,9,2,5,11,16,153,120,122,123]),([w6,w0,w2,w1,w38,w4,w3],[106,129,3,2,30,6,11,18,31,13,105,111,49,107,110,0]),([w12,w0,w2,w1,w38,w4,w3],[106,107,25,31,2,27,3,20,105,6,108,8,23,111,109,0]),([w101,w0,w2,w1,w4,w3],[106,111,19,1,18,3,122,6,27,22,118,107,123,0]),([w67,w0,w2,w13,w1,w4,w3],[109,105,21,2,8,13,107,9,110,115,116,129,0]),([w122,w7,w5,w0,w1,w3],[117,35,10,171,4,15,200,121,7,41,65,1,115,107,120,0]),([w0,w58,w1,w4,w3],[6,122,1,13,106,17,25,34,5,14,11,108,109,123,118,125,105,0]),([w214,w0,w2,w1,w4,w3],[106,1,109,6,18,5,8,4,27,7,36,3,108,122,123,144])]
noncomputable def stop_G7x28:=[([w10,w0,w13,w1,w4,w3],[111,8,21,30,10,6,5,1,15,106,37,12,107,9,48,192,105,0]),([w7,w20,w0,w1,w4,w3],[106,17,3,1,34,4,5,10,29,9,15,6,25,46,142,191,108,137,0]),([w7,w0,w13,w1,w4,w3],[3,30,9,109,37,5,1,15,33,106,21,12,111,17,48,127,116,193,0]),([w15,w0,w2,w38,w4,w3],[106,111,9,18,32,31,5,13,8,105,16,108,123,118,120]),([w20,w0,w58,w1,w4,w3],[106,1,34,17,3,12,9,10,137,2,25,45,110,108,118,105,142,0]),([w7,w5,w0,w1,w9,w78],[117,9,10,35,23,326,43,325,37,1,7,41,115,105,114,121,0]),([w10,w0,w1,w18,w4,w3],[106,15,161,10,8,1,4,5,34,108,11,47,6,7,17,107,0]),([w0,w2,w113,w1,w4,w3],[128,18,14,13,106,25,3,11,2,122,109,107,105,108,112,110,0]),([w7,w0,w55,w1,w4,w3],[109,29,3,9,1,15,25,108,6,49,22,105,114,111,139,123,127,143,115,0]),([w7,w0,w1,w18,w4,w3],[109,15,108,4,5,1,7,8,65,9,11,33,17,10,34,0]),([w5,w10,w94,w1,w9,w3],[115,121,10,35,8,339,340,2,6,12,117,34,105,107,120,0])]
noncomputable def stop_G7x29:=[([w0,w2,w1,w329,w4,w3],[106,105,6,19,1,5,9,8,7,56,3,58,22,133,107,120]),([w6,w0,w2,w27,w1,w4,w3],[106,112,3,1,4,2,16,13,107,103,9,23,108,191,0]),([w12,w0,w2,w27,w1,w4,w3],[106,107,1,13,4,2,16,25,108,9,23,114,128,109,190]),([w7,w15,w0,w1,w4,w3],[106,3,7,1,15,29,2,9,127,6,11,17,40,152,108,111,105,125,143,0]),([w52,w8,w0,w2,w4,w3],[105,11,2,111,14,13,16,8,106,3,5,58,21,26,12,133,124,0])]
noncomputable def stop_G7x30:=[([w10,w0,w1,w4,w33,w3],[106,107,37,15,5,1,25,105,8,28,6,27,114,0]),([w20,w10,w0,w1,w4,w3],[106,1,34,17,137,15,4,6,2,9,23,45,108,107,128,0]),([w7,w0,w1,w4,w33,w3],[106,17,3,15,1,10,29,37,107,2,50,25,9,190,139,0]),([w81,w0,w1,w4,w3],[9,8,2,1,7,15,122,124,106,18,34,5,109,14,108,123,105,0]),([w19,w15,w0,w2,w1,w4,w3],[106,109,27,4,5,1,20,105,16,12,22,169,130,0]),([w7,w0,w1,w4,w49,w3],[17,3,15,109,1,11,25,37,30,29,127,122,229,12,21,2,107,123,108,0]),([w122,w5,w10,w0,w1,w3],[107,119,1,7,44,4,15,35,8,10,47,131,121,117,120,0])]
noncomputable def stop_G7x31:=[([w6,w0,w2,w1,w4,w3,w16],[106,1,4,2,3,18,7,24,129,167,8,109,54,6,23,20,108,150,128,110,105,0]),([w12,w0,w2,w1,w4,w3,w16],[106,16,4,2,1,3,7,8,25,129,24,109,57,23,107,20,167,108,144,113,0]),([w88,w0,w2,w1,w4,w3,w16],[106,109,16,1,8,4,24,2,3,54,23,7,36,108,144,113,107,0]),([w165,w5,w32,w0,w2,w1,w9,w3],[7,38,10,35,120,6,119,14,125,118,267,0]),([w15,w10,w0,w1,w4,w3],[106,34,7,111,1,10,6,32,15,8,17,9,2,23,70,22,105,107,130,0]),([w6,w0,w2,w1,w4,w3,w34],[2,1,144,4,24,20,18,3,6,14,106,129,199,109,8,28,5,21,105,110,0]),([w19,w20,w0,w2,w1,w4,w3],[106,110,16,4,6,24,19,78,107,109,20,46,18,12,5,22,130,142,169,0])]
noncomputable def stop_G7x32:=[([w15,w0,w85,w2,w1,w4],[106,111,9,105,7,32,1,11,16,40,23,12,108,153,125,0]),([w67,w6,w0,w2,w1,w4,w3],[107,1,13,9,21,147,24,110,16,14,109,10,128,105,132,0]),([w0,w2,w1,w4,w3,w150],[109,6,4,18,14,8,132,194,106,122,118,105,0]),([w0,w2,w1,w4,w3,w21],[109,6,2,16,14,4,159,20,5,107,106,28,0]),([w8,w0,w2,w1,w4,w3,w21],[109,113,2,105,11,159,107,14,23,106,115,0]),([w0,w2,w316,w1,w4,w3],[109,105,2,10,6,13,20,3,23,1,76,16,111,177,133]),([w5,w0,w186,w2,w1,w9,w3],[119,125,7,6,285,1,284,120,14,42,93,115,107,0])]
noncomputable def stop_G7x33:=[([w0,w2,w1,w4,w3,w50],[109,9,5,16,8,1,3,132,106,168,22,13,143,114,0]),([w0,w2,w1,w4,w3,w209],[106,109,14,18,11,5,8,4,21]),([w0,w2,w1,w4,w3,w37],[109,27,2,16,7,14,4,24,150,5,106,107,0]),([w20,w269,w0,w1,w4,w3],[106,1,34,137,17,9,4,108,10,23,45,12,107,128,110,122]),([w0,w2,w13,w1,w4,w3,w16],[106,109,25,4,5,1,8,24,30,3,105,54,6,16,10,13,108,111,124,110,0]),([w19,w0,w2,w1,w4,w16],[109,4,16,1,8,3,2,13,24,106,20,57,6,19,86,182,130,105,0]),([w5,w56,w0,w2,w18,w9,w3],[119,114,10,35,26,117,16,236,105,8,73,118,234,121,0])]
noncomputable def stop_G7x34:=[([w8,w10,w0,w1,w4,w3],[107,111,2,8,6,15,21,106,5,17,105,1,9,62,12,130,193,0]),([w8,w7,w0,w1,w4,w3],[15,21,106,9,5,17,109,12,11,107,105,116,1,25,62,192,143,0]),([w19,w17,w0,w2,w1,w4,w3],[106,109,105,12,6,5,4,27,1,26,16,130]),([w0,w2,w1,w4,w3,w347],[109,107,9,1,2,10,5,36,132,16,12,14,122,118]),([w0,w2,w1,w4,w3,w346],[106,105,6,12,8,5,1,14,9,53,3,21,117]),([w26,w10,w0,w1,w4,w3],[106,3,4,10,15,7,17,173,8,37,2,6,1,11,23,70,107,0]),([w26,w7,w0,w1,w4,w3],[106,3,4,10,109,17,11,2,33,37,9,1,8,23,40,108,0]),([w48,w0,w1,w4,w3,w16],[106,17,109,1,5,7,8,4,3,24,54,9,19,108,123,0]),([w19,w8,w0,w2,w1,w4,w3],[109,113,2,6,13,105,11,12,106,23,107,124,110,133,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BL stop_G7x6))) (BN (BL stop_G7x7) (BL stop_G7x8))) (BN (BN (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BN (BL stop_G7x11) (BL stop_G7x12))) (BN (BL stop_G7x13) (BN (BL stop_G7x14) (BL stop_G7x15)))) (BN (BN (BL stop_G7x16) (BN (BL stop_G7x17) (BL stop_G7x18))) (BL stop_G7x19)))) (BN (BN (BN (BN (BL stop_G7x20) (BL stop_G7x21)) (BN (BN (BL stop_G7x22) (BL stop_G7x23)) (BL stop_G7x24))) (BN (BL stop_G7x25) (BL stop_G7x26))) (BN (BN (BL stop_G7x27) (BN (BL stop_G7x28) (BL stop_G7x29))) (BN (BN (BL stop_G7x30) (BL stop_G7x31)) (BN (BN (BL stop_G7x32) (BL stop_G7x33)) (BL stop_G7x34))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x24 : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x25 : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x26 : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x27 : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x28 : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x29 : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x30 : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x31 : K true stop_T stop_t 6 stop_D6 stop_G7x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x32 : K true stop_T stop_t 6 stop_D6 stop_G7x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x33 : K true stop_T stop_t 6 stop_D6 stop_G7x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x34 : K true stop_T stop_t 6 stop_D6 stop_G7x34 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)) (LL stop_B stop_W stop_I6 stop_C7x6))) (LN (LL stop_B stop_W stop_I6 stop_C7x7) (LL stop_B stop_W stop_I6 stop_C7x8))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10)) (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12))) (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15)))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18))) (LL stop_B stop_W stop_I6 stop_C7x19)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x22) (LL stop_B stop_W stop_I6 stop_C7x23)) (LL stop_B stop_W stop_I6 stop_C7x24))) (LN (LL stop_B stop_W stop_I6 stop_C7x25) (LL stop_B stop_W stop_I6 stop_C7x26))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x27) (LN (LL stop_B stop_W stop_I6 stop_C7x28) (LL stop_B stop_W stop_I6 stop_C7x29))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x30) (LL stop_B stop_W stop_I6 stop_C7x31)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x32) (LL stop_B stop_W stop_I6 stop_C7x33)) (LL stop_B stop_W stop_I6 stop_C7x34))))))
noncomputable def stop_G8x0:=[([w26,w5,w10,w0,w1,w9,w3],[119,10,44,4,35,320,352,15,197,17,8,1,70,41,34,121,115,117,120,0]),([w5,w0,w2,w1,w9,w24,w14],[117,6,133,283,26,7,10,35,38,183,31,14,126,22,119,118,148,0]),([w8,w0,w2,w1,w4,w3],[6,4,3,5,11,10,107,18,19,124,12,8,159,105,1,60,21,123,122,204,133,0]),([w154,w5,w0,w2,w1,w9,w3],[119,135,14,7,8,38,120,332,16,331,35,126,0]),([w7,w5,w17,w0,w1,w9,w3],[119,51,7,44,43,205,218,17,15,29,41,121,1,65,9,115,117,131,0]),([w118,w5,w0,w2,w1,w9,w3],[119,117,1,11,7,38,141,4,14,120,145,10,8,47,35,0]),([w17,w0,w2,w1,w4,w3],[4,3,7,5,106,6,16,19,21,32,26,111,9,18,124,105,1,47,123,122,121,130,125,120,179,0]),([w26,w0,w2,w1,w4,w3],[124,4,10,3,19,8,11,16,7,109,5,106,26,173,6,1,40,18,174,122,130,0]),([w0,w2,w1,w4,w63,w3],[124,6,13,4,7,109,5,16,8,107,108,19,9,18,61,1,106,123,206,122,120,133,0]),([w155,w5,w0,w2,w1,w9,w3],[119,115,141,135,120,7,42,145,49,138,0])]
noncomputable def stop_G8x1:=[([w20,w0,w2,w1,w4,w3],[2,1,3,18,106,19,6,12,24,4,36,14,137,10,5,8,7,45,108,122,124,130,230,123,231,0]),([w0,w2,w1,w4,w3,w24],[122,6,16,7,8,170,14,5,19,53,123,109,119,115,124,0]),([w0,w2,w1,w4,w3,w14],[124,6,4,10,133,7,21,26,9,8,5,194,109,14,31,3,108,122,120,0]),([w15,w5,w10,w0,w1,w9,w3],[119,115,7,41,15,319,347,1,8,121,17,10,12,9,68,23,70,34,163,105,0]),([w7,w15,w5,w0,w1,w9,w3],[119,51,44,7,219,214,1,41,15,29,43,17,10,9,40,115,121,171,162,184,0]),([w15,w0,w2,w1,w4,w3],[2,7,3,106,6,1,19,4,32,111,9,14,124,5,105,123,16,115,170,40,122,125,120,174,0]),([w0,w2,w1,w4,w3,w59],[6,2,16,109,1,3,12,5,8,133,105,18,20,53,21,107,9,13,123,122,124,117,0]),([w5,w10,w0,w1,w9,w3,w14],[119,10,4,6,35,183,8,341,342,12,14,42,22,17,21,115,117,121,120,0]),([w7,w5,w0,w55,w1,w9,w3],[117,29,9,35,44,328,327,43,1,7,41,15,10,22,126,115,121,131,184,0]),([w7,w5,w0,w1,w18,w9,w3],[117,121,15,324,4,322,7,41,8,43,10,1,65,9,17,35,120,0]),([w39,w0,w2,w1,w4,w3],[122,8,7,21,6,13,18,31,105,123,109,2,132,121,115,130,0]),([w0,w2,w1,w4,w149,w3],[122,6,1,13,8,21,10,109,4,16,123,105,14,132,2,118,124,130,0])]
noncomputable def stop_G8x2:=[([w81,w5,w0,w1,w9,w3],[141,145,43,126,12,9,35,8,15,7,5,18,38,14,121,34,120,131,135,0]),([w7,w5,w0,w1,w9,w3,w14],[117,9,10,35,4,171,121,200,6,43,7,14,41,22,15,120,135,0]),([w5,w10,w0,w1,w18,w9,w3],[119,302,15,303,12,1,8,41,35,10,121,172,4,47,17,34,115,117,120,0]),([w5,w10,w17,w0,w1,w9,w3],[119,115,300,42,301,17,105,121,7,35,12,9,23,8,1,47,15,34,0]),([w26,w7,w5,w0,w1,w9,w3],[119,117,171,4,10,44,35,200,15,9,1,8,43,7,17,40,41,0]),([w5,w0,w2,w1,w9,w3,w211],[117,6,7,35,2,14,121,16,43,241,240,42,120,105,0]),([w15,w5,w0,w2,w38,w9,w3],[119,115,141,145,9,32,38,31,7,16,10,12,35,23,3,131,135,105,0]),([w48,w5,w0,w1,w9,w3,w16],[117,121,7,1,41,4,207,17,203,8,43,35,54,14,19,120,131,135,0])]
noncomputable def stop_G8x3:=[([w0,w2,w13,w1,w4,w3],[6,2,13,8,21,111,26,10,30,1,124,9,31,5,180,105,19,12,16,61,123,122,206,0]),([w7,w5,w0,w1,w144,w9,w3],[117,9,10,35,15,121,330,30,329,8,1,51,7,41,126,105,120,0]),([w5,w0,w2,w1,w9,w3,w50],[120,135,14,7,8,38,216,35,217,16,181,10,126,0]),([w122,w5,w0,w2,w1,w3],[145,13,141,4,8,10,11,73,14,117,19,7,119,12,79,195,115,120,121,131,126,107,0]),([w5,w0,w2,w1,w9,w3,w209],[119,117,14,7,38,16,11,4,145,8,35,141,120,0]),([w0,w2,w1,w18,w4,w3],[124,13,4,10,8,11,5,1,3,109,7,106,19,161,47,6,16,14,179,123,122,130,0]),([w5,w0,w2,w1,w9,w3,w150],[120,135,6,14,7,38,259,35,256,10,183,126,18,0])]
noncomputable def stop_G8x4:=[([w0,w2,w1,w4,w33,w3],[2,16,13,106,3,26,8,12,25,107,18,10,5,1,27,105,19,28,6,123,7,108,122,124,130,224,227,0]),([w80,w0,w2,w1,w4,w3],[124,27,4,3,19,7,109,26,5,9,106,1,201,16,31,60,204,122,133,105,0]),([w30,w5,w10,w0,w1,w9,w3],[119,12,17,41,344,343,1,15,35,212,4,8,6,98,14,34,120,121,117,0]),([w15,w5,w0,w85,w2,w1,w9],[119,105,7,38,115,9,32,1,11,16,10,40,23,3,68,153,121,0]),([w6,w0,w2,w1,w4,w3],[2,1,13,21,4,6,7,24,18,128,144,5,19,14,20,8,28,122,124,224,118,227,0]),([w12,w0,w2,w1,w4,w3],[4,16,3,14,5,8,7,105,19,150,25,107,18,21,20,6,45,123,122,124,230,118,231,170,0])]
noncomputable def stop_G8x5:=[([w30,w7,w5,w0,w1,w9,w3],[119,117,17,246,1,247,15,120,4,8,43,7,35,41,52,14,135,121,0]),([w15,w5,w0,w2,w1,w9,w31],[119,105,7,38,115,9,1,32,26,10,40,68,23,120,138,148,0]),([w30,w5,w0,w2,w1,w9,w14],[119,117,133,14,13,7,38,4,32,10,35,270,22,52,141,120,153,0]),([w7,w0,w2,w1,w4,w3],[122,1,29,3,9,16,109,13,123,25,14,21,143,2,114,115,124,0]),([w30,w0,w2,w1,w4,w3],[5,14,7,170,10,8,4,109,18,1,19,25,36,106,24,232,3,122,124,0]),([w5,w0,w2,w197,w1,w9,w3],[105,117,35,7,42,121,115,1,120,119,0]),([w5,w0,w2,w1,w9,w31],[153,8,211,26,119,9,38,7,35,10,1,31,115,121,126,120,138,105,131,117,0]),([w5,w0,w94,w2,w1,w9,w3],[121,13,20,94,1,253,4,35,252,31,10,11,19,117,115,120,131,126,138,0]),([w152,w5,w0,w2,w1,w9,w3],[119,105,7,38,117,6,115,11,16,121,120,126,131,153,0]),([w101,w5,w0,w2,w1,w9,w3],[121,115,19,141,38,7,145,126,1,12,16,120,3,135,131,0])]
noncomputable def stop_G8x6:=[([w15,w5,w17,w0,w2,w9,w3],[119,105,7,38,9,32,16,115,148,17,26,10,12,68,23,3,121,0]),([w5,w0,w2,w55,w1,w9,w3],[105,117,35,42,7,115,1,126,121,38,13,22,138,0]),([w26,w15,w5,w0,w2,w9,w3],[121,7,38,4,13,141,145,14,16,35,12,40,120,1,118,115,17,26,70,23,3,162,0]),([w15,w5,w73,w0,w1,w9,w3],[119,105,7,41,115,9,1,32,8,16,12,68,23,40,3,126,121,141,0]),([w5,w0,w2,w198,w1,w9,w3],[105,120,35,42,7,126,115,38,13,44,22,1,119,131,138,0])]
noncomputable def stop_G8x7:=[([w19,w0,w2,w1,w4,w3],[6,2,1,109,18,13,4,27,12,133,169,20,19,3,9,8,22,122,124,0]),([w0,w2,w1,w4,w3,w16],[2,16,7,109,1,3,10,170,8,4,25,168,24,18,108,23,22,13,122,124,123,120,0]),([w0,w2,w1,w38,w4,w3],[122,6,13,124,8,3,106,18,31,123,109,4,118,115,130,0]),([w5,w0,w2,w98,w1,w9,w3],[105,117,35,7,42,121,115,126,0]),([w153,w5,w0,w2,w1,w9,w3],[119,105,35,7,42,117,14,16,11,1,120,121,115,0]),([w39,w15,w5,w0,w2,w9,w3],[105,115,7,38,9,1,31,32,12,35,162,14,121,118,69,3,117,131,135,0]),([w52,w0,w2,w1,w4,w3],[6,4,7,109,2,3,26,19,11,106,133,8,111,14,31,21,115,123,122,124,105,0]),([w5,w10,w0,w1,w9,w3,w16],[121,7,41,4,17,346,345,14,181,163,35,12,8,3,15,184,120,0])]
noncomputable def stop_G8x8:=[([w7,w5,w17,w0,w2,w1,w9,w3],[119,114,51,44,117,115,218,205,121,1,118,105,131,0]),([w5,w17,w0,w2,w1,w9,w3,w24],[119,118,115,7,38,120,6,26,239,213,1,16,131,126,138,125,0]),([w7,w15,w5,w0,w2,w1,w9,w3],[119,117,51,7,1,9,115,219,214,38,44,162,172,114,105,121,135,0]),([w5,w0,w112,w1,w9,w3,w16],[117,7,41,1,121,274,17,4,257,8,35,54,6,14,15,120,126,0]),([w15,w5,w0,w2,w1,w9,w3,w24],[119,125,7,38,6,120,282,1,281,14,162,115,213,131,133,0]),([w0,w2,w27,w1,w4,w3],[122,16,13,7,14,9,106,25,3,123,11,109,108,115,156,124,130,0]),([w7,w5,w0,w1,w9,w3,w16],[117,7,1,41,121,4,235,17,249,8,43,35,54,14,15,120,163,135,0]),([w5,w181,w0,w2,w1,w9,w3],[119,115,141,32,42,126,12,16,145,1,3,121,131,0]),([w5,w107,w0,w2,w1,w9,w3],[119,12,14,5,11,35,13,243,16,254,38,10,7,115,54,4,3,118,126,138,148,0])]
noncomputable def stop_G8x9:=[([w52,w5,w10,w0,w1,w9,w3],[119,115,8,335,42,10,336,14,120,17,35,12,84,34,121,105,117,0]),([w52,w7,w5,w0,w1,w9,w3],[119,117,11,43,10,14,245,25,15,244,41,35,84,120,115,135,121,105,0]),([w5,w0,w2,w1,w9,w16,w24],[117,7,38,1,18,133,278,23,35,10,181,121,126,0]),([w5,w0,w2,w1,w9,w3,w31],[119,117,6,1,7,153,14,4,42,43,120,10,35,211,105,0]),([w7,w5,w0,w1,w9,w3,w50],[117,10,9,1,41,216,51,17,217,44,7,126,29,8,135,22,181,138,0]),([w5,w0,w2,w195,w1,w9,w3],[119,105,117,42,35,7,1,120,14,22,115,153,138,0])]
noncomputable def stop_G8x10:=[([w102,w0,w2,w1,w9,w3],[141,13,4,8,35,145,11,12,16,38,117,19,14,119,18,3,121,120,160,107,0]),([w39,w5,w0,w2,w18,w9,w3],[117,7,38,141,8,145,31,1,4,14,18,35,11,16,172,15,79,121,115,118,0]),([w5,w0,w96,w2,w1,w9,w3],[119,266,1,13,39,126,18,97,265,12,121,35,82,43,3,131,0]),([w167,w5,w0,w2,w1,w9,w3],[119,20,1,126,19,82,18,276,6,277,121,43,5,35,3,131,0]),([w40,w5,w0,w2,w1,w9,w3],[119,141,44,38,1,145,7,6,10,31,35,9,52,23,3,126,131,153,138,0]),([w67,w0,w2,w1,w4,w3],[122,8,16,3,6,14,10,109,13,123,21,107,4,132,118,124,130,0]),([w5,w0,w57,w1,w9,w3],[238,43,273,17,126,42,13,12,14,119,32,35,7,41,171,3,121,131,120,117,0])]
noncomputable def stop_G8x11:=[([w48,w5,w0,w1,w9,w3],[207,4,17,203,14,126,8,9,35,121,19,7,12,41,5,120,43,3,131,135,0]),([w5,w56,w0,w2,w1,w9,w3],[197,10,35,44,263,264,117,13,16,38,126,7,26,135,105,8,69,3,121,148,0]),([w5,w32,w0,w2,w1,w9,w3],[163,12,14,261,260,126,16,38,35,13,7,119,6,269,36,105,120,114,0]),([w5,w184,w0,w2,w1,w9,w3],[119,141,13,4,35,6,10,145,7,16,9,121,12,1,42,43,23,21,118,131,126,114,0]),([w10,w0,w1,w4,w3],[17,7,15,14,2,21,12,123,6,8,4,5,130,9,156,0]),([w7,w0,w1,w4,w3],[17,14,29,3,15,7,4,5,9,25,143,11,10,21,122,123,117,0]),([w15,w5,w0,w57,w1,w9,w3],[119,105,7,41,115,9,1,32,17,12,40,23,3,117,131,121,0]),([w5,w17,w0,w2,w18,w9,w3],[121,13,7,38,4,141,145,26,117,18,47,1,12,35,65,23,73,3,120,118,115,0]),([w30,w5,w0,w2,w1,w9,w16],[119,117,14,7,38,133,16,279,1,8,4,15,19,35,120,0])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL stop_G8x2)) (BN (BN (BL stop_G8x3) (BL stop_G8x4)) (BL stop_G8x5))) (BN (BN (BN (BL stop_G8x6) (BL stop_G8x7)) (BL stop_G8x8)) (BN (BL stop_G8x9) (BN (BL stop_G8x10) (BL stop_G8x11)))))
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
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LL stop_B stop_W stop_I7 stop_C8x2)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4)) (LL stop_B stop_W stop_I7 stop_C8x5))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7)) (LL stop_B stop_W stop_I7 stop_C8x8)) (LN (LL stop_B stop_W stop_I7 stop_C8x9) (LN (LL stop_B stop_W stop_I7 stop_C8x10) (LL stop_B stop_W stop_I7 stop_C8x11)))))
noncomputable def stop_G9x0:=[([w5,w0,w2,w1,w38,w9,w3],[141,6,13,51,126,12,145,7,38,8,131,18,121,4,31,135,120,138,0]),([w7,w5,w0,w1,w9,w3],[29,1,51,44,156,41,215,17,15,4,25,5,11,14,184,7,12,67,131,126,0]),([w0,w2,w1,w4,w3],[6,2,16,7,13,8,10,21,14,4,9,5,123,170,18,19,12,0]),([w5,w0,w2,w1,w9,w3,w16],[133,280,16,4,35,14,8,38,117,12,5,7,44,32,18,121,24,181,3,13,126,148,131,0]),([w5,w10,w0,w1,w9,w3],[10,17,35,15,298,299,67,131,8,42,4,5,14,41,7,51,163,12,9,156,0]),([w52,w5,w0,w2,w1,w9,w3],[133,248,8,4,38,2,35,11,12,26,115,7,19,14,44,31,119,10,148,3,131,126,117,0]),([w5,w0,w2,w27,w1,w9,w3],[126,7,16,38,13,9,334,333,14,121,12,35,25,131,117,3,135,156,148,138,0])]
noncomputable def stop_G9x1:=[([w15,w5,w0,w2,w1,w9,w3],[7,2,38,13,105,10,35,1,6,287,119,179,9,32,5,14,148,12,19,51,115,131,16,138,40,4,121,126,174,0]),([w7,w5,w0,w2,w1,w9,w3],[126,29,1,51,44,156,38,215,9,117,16,131,13,14,7,67,2,10,135,148,138,0]),([w30,w5,w0,w2,w1,w9,w3],[133,271,5,14,35,12,8,38,4,117,18,1,25,19,10,212,7,51,44,126,119,148,0]),([w5,w17,w0,w2,w1,w9,w3],[29,2,96,67,105,16,42,19,10,35,119,242,174,4,9,32,18,5,26,51,148,7,12,1,47,38,115,131,126,138,179,0]),([w26,w5,w0,w2,w1,w9,w3],[141,4,44,35,145,10,8,11,19,16,38,117,7,6,1,197,40,18,26,3,120,119,174,126,138,0]),([w5,w0,w2,w1,w18,w9,w3],[141,13,4,145,8,35,10,11,1,38,117,19,7,121,12,47,6,16,14,3,172,179,120,119,131,126,195,138,0]),([w39,w5,w0,w2,w1,w9,w3],[126,7,8,38,67,268,18,262,6,13,35,131,117,10,31,3,115,135,148,138,0]),([w5,w0,w2,w1,w9,w3,w24],[133,126,42,7,16,38,8,258,19,12,35,14,131,53,120,148,0]),([w5,w0,w2,w1,w9,w3,w14],[141,133,42,12,4,35,7,10,9,26,38,8,5,183,14,31,21,13,121,117,126,145,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BL stop_G9x1))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1))
noncomputable def stop_G10x0:=[([w5,w0,w2,w1,w9,w3],[7,6,2,16,35,13,160,195,8,38,67,10,14,9,4,5,131,18,19,51,138,12,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (3689400784044976716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 68057432048621047493376185297565149772
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨2, by omega⟩ ⟨10, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨10, by omega⟩ ⟨14, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨14, by omega⟩ ⟨15, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨2, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨10, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨14, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨15, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127741__k13

theorem PEqualNP.Outside.V_meta_127741__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689400784044976716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689400784044976716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127741__k13.Main.upper, PEqualNP.Outside.V_meta_127741__k13.LB.lower⟩
