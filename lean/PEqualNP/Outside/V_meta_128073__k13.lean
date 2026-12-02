import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128073__k13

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
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xffffffff00000000ffffffff00000000
def w4:=0xcccccccccccccccccccccccccccccccc
def w5:=0xffff0000ffff0000ffff0000ffff0000
def w6:=0xffffff00ffffff00ffffff00ffffff00
def w7:=0xaaaaaaaa00000000aaaaaaaa00000000
def w8:=0xcccccccc00000000cccccccc00000000
def w9:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w10:=0x33ff33ff0000000033ff33ff00000000
def w11:=0x33333333000000003333333300000000
def w12:=0x44444444444444444444444444444444
def w13:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w14:=0x50505050f0f0f0f050505050f0f0f0f0
def w15:=0x55555555000000005555555500000000
def w16:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w17:=0xf000f000f000f000f000f000f000f000
def w18:=0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
def w19:=0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w20:=0xff00ff0000000000ff00ff00000000
def w21:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w22:=0xaaaaaaaa00000000aaaaaaaa
def w23:=0xeeeeeeee00000000eeeeeeee00000000
def w24:=0xff00ff0000000000ff00ff0000000000
def w25:=0xff33ff3300000000ff33ff3300000000
def w26:=0x44444444cccccccc44444444cccccccc
def w27:=0xff000000ff000000ff000000ff000000
def w28:=0x22222222222222222222222222222222
def w29:=0xf0f0f0f000000000f0f0f0f0
def w30:=0xf0f0f0f000000000f0f0f0f000000000
def w31:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w32:=0x88888888888888888888888888888888
def w33:=0xbbbbbbbb00000000bbbbbbbb00000000
def w34:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w35:=0xa0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa
def w36:=0x30303030303030303030303030303030
def w37:=0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w38:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w39:=0xf000f000f000f000f000f000f000f0
def w40:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w41:=0xffccffccffccffccffccffccffccffcc
def w42:=0x30303030f0f0f0f030303030f0f0f0f0
def w43:=0xcc00cc0000000000cc00cc0000000000
def w44:=0xcc00cc00cccccccccc00cc00cccccccc
def w45:=0xeeeeeeeecccccccceeeeeeeecccccccc
def w46:=0x33003300330033003300330033003300
def w47:=0x50505050505050505050505050505050
def w48:=0xcc00cc00ff00ff00cc00cc00ff00ff00
def w49:=0x10101010f0f0f0f010101010f0f0f0f0
def w50:=0x55005500550055005500550055005500
def w51:=0xbbbbbb00aaaaaa00bbbbbb00aaaaaa00
def w52:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w53:=0xecececececececececececececececec
def w54:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w55:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w56:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w57:=0xcc00cccccccccc00cc00cccccccccc
def w58:=0x22222222aaaaaaaa22222222aaaaaaaa
def w59:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w60:=0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a
def w61:=0xbbbbbb00bbbbbb00bbbbbb00bbbbbb00
def w62:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w63:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w64:=0xcc00cc0000000000cc00cc00000000
def w65:=0x22ee22ee0000000022ee22ee00000000
def w66:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w67:=0x33003300ff00ff0033003300ff00ff00
def w68:=0x44444444eeeeeeee44444444eeeeeeee
def w69:=0x44444444f4f4f4f444444444f4f4f4f4
def w70:=0xaaffaaff00000000aaffaaff00000000
def w71:=0xcc00cc00eeaaeeaacc00cc00eeaaeeaa
def w72:=0xeeeeeeee44444444eeeeeeee44444444
def w73:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w74:=0xfafafa00f0f0f000fafafa00f0f0f000
def w75:=0xffff4444ffff4444ffff4444ffff4444
def w76:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w77:=0xcccccccc44444444cccccccc44444444
def w78:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w79:=0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w80:=0xff33ff33ff00ff00ff33ff33ff00ff00
def w81:=0xff000000ff000000ff000000ff00
def w82:=0x880088aaaaaaaa00880088aaaaaaaa
def w83:=0xee00ee0000000000ee00ee00000000
def w84:=0xf000f000f000f000f000f000f000f00
def w85:=0x11551155000000001155115500000000
def w86:=0x22aa22aa0000000022aa22aa00000000
def w87:=0x88888888aaaaaaaa88888888aaaaaaaa
def w88:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w89:=0xcc00cc00fcf0fcf0cc00cc00fcf0fcf0
def w90:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w91:=0xcccc0000cccc0000cccc0000cccc0000
def w92:=0xcccccccc00cc00cccccccccc00cc00cc
def w93:=0xcccccccc0c0c0c0ccccccccc0c0c0c0c
def w94:=0xcccccccccc00cc00cccccccccc00cc00
def w95:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w96:=0xf0f00000f0f00000f0f00000f0f00000
def w97:=0xf300f300f300f300f300f300f300f300
def w98:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w99:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w100:=0xffbbffbbaaaaaaaaffbbffbbaaaaaaaa
def w101:=0xffffff00aaaaaa00ffffff00aaaaaa00
def w102:=0xc000c000c000c000c000c000c000c00
def w103:=0x33bb33bb0000000033bb33bb00000000
def w104:=0x33bb33bb00aa00aa33bb33bb00aa00aa
def w105:=0x55005500ff00ff0055005500ff00ff00
def w106:=0x77777777000000007777777700000000
def w107:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w108:=0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa
def w109:=0xcc88cc88cc00cc00cc88cc88cc00cc00
def w110:=0xcccccccc88888888cccccccc88888888
def w111:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w112:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w113:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w114:=0xfafafafafafafafafafafafafafafafa
def w115:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w116:=0xffaaffaa00000000ffaaffaa00000000
def w117:=0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w118:=0xffaaffaaff00ff00ffaaffaaff00ff00
def w119:=0xffccffccff00ff00ffccffccff00ff00
def w120:=0xcccccccc00000000cccccccc
def w121:=0xff00ff0000000000ff00ff00
def w122:=0xaa00aaaaaaaaaa00aa00aaaaaaaaaa
def w123:=0xcc00ccaaeeaaee00cc00ccaaeeaaee
def w124:=0xcc00ccf0fcf0fc00cc00ccf0fcf0fc
def w125:=0xee00eeeeeeeeee00ee00eeeeeeeeee
def w126:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w127:=0x20202020202020202020202020202020
def w128:=0x22ee22eeaaaaaaaa22ee22eeaaaaaaaa
def w129:=0x22ff22ff2222222222ff22ff22222222
def w130:=0x32323232323232323232323232323232
def w131:=0x3300ff003300ff003300ff003300ff00
def w132:=0x33333333222222223333333322222222
def w133:=0x33ff33ff22aa22aa33ff33ff22aa22aa
def w134:=0x44444444000000004444444400000000
def w135:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w136:=0x50005000500050005000500050005000
def w137:=0x54545454545454545454545454545454
def w138:=0x55555555444444445555555544444444
def w139:=0x55555555aaaaaaaa55555555aaaaaaaa
def w140:=0x66666666666666666666666666666666
def w141:=0x88888888000000008888888800000000
def w142:=0x88cc88cc00cc00cc88cc88cc00cc00cc
def w143:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w144:=0xaaaaaaaa22222222aaaaaaaa22222222
def w145:=0xaaaaaaaa88888888aaaaaaaa88888888
def w146:=0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
def w147:=0xaaaaaaaafafafafaaaaaaaaafafafafa
def w148:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w149:=0xbabababababababababababababababa
def w150:=0xbb33bb33aa00aa00bb33bb33aa00aa00
def w151:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w152:=0xcccccccceeeeeeeecccccccceeeeeeee
def w153:=0xccccccccfcfcfcfcccccccccfcfcfcfc
def w154:=0xccffccff00000000ccffccff00000000
def w155:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w156:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w157:=0xdddddddd00000000dddddddd00000000
def w158:=0xee00ee0000000000ee00ee0000000000
def w159:=0xee00ee00eeeeeeeeee00ee00eeeeeeee
def w160:=0xeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaa
def w161:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w162:=0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w163:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w164:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w165:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w166:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w167:=0xff22ff2222222222ff22ff2222222222
def w168:=0xff33ff33aa22aa22ff33ff33aa22aa22
def w169:=0xffccffcc00000000ffccffcc00000000
def w170:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w171:=0xffffffff44444444ffffffff44444444
def w172:=0xffffffffccccccccffffffffcccccccc
def w173:=0xffffffffff00ff00ffffffffff00ff00
def w174:=0xcccc0000cccc0000cccc0000cccc
def w175:=0xbb00bbaaaaaaaa00bb00bbaaaaaaaa
def w176:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w177:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w178:=0xff00ff00aa00aa00ff00ff00aa00aa
def w179:=0xc0c0c0ccccccccc0c0c0c0ccccccccc
def w180:=0xf0f00000f0f00000f0f00000f0f0000
def w181:=0xf0f0f000a0a0a000f0f0f000a0a0a00
def w182:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w183:=0x22aa22aaaaaaaaaa22aa22aaaaaaaaaa
def w184:=0x30003000300030003000300030003000
def w185:=0x30b030b030b030b030b030b030b030b0
def w186:=0x30ba30ba30ba30ba30ba30ba30ba30ba
def w187:=0x32223222322232223222322232223222
def w188:=0x33333333330033003333333333003300
def w189:=0x55005500f5f0f5f055005500f5f0f5f0
def w190:=0x55005500ffaaffaa55005500ffaaffaa
def w191:=0x55445544554455445544554455445544
def w192:=0x55555555550055005555555555005500
def w193:=0x55aa55aa55aa55aa55aa55aa55aa55aa
def w194:=0x55ff55ff0000000055ff55ff00000000
def w195:=0x88888888cccccccc88888888cccccccc
def w196:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w197:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w198:=0xa000a000a000a000a000a000a000a000
def w199:=0xa0eca0eca0eca0eca0eca0eca0eca0ec
def w200:=0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa
def w201:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w202:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w203:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w204:=0xaaaaaaaa00aa00aaaaaaaaaa00aa00aa
def w205:=0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w206:=0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa
def w207:=0xaabbaabb00000000aabbaabb00000000
def w208:=0xaaeeaaee00000000aaeeaaee00000000
def w209:=0xaaeeaaee00cc00ccaaeeaaee00cc00cc
def w210:=0xaaeeaaeeaaaaaaaaaaeeaaeeaaaaaaaa
def w211:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w212:=0xba30ba30ba30ba30ba30ba30ba30ba30
def w213:=0xbababa00bababa00bababa00bababa00
def w214:=0xbb33bb3300000000bb33bb3300000000
def w215:=0xbbaabbaa00000000bbaabbaa00000000
def w216:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w217:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w218:=0xcc44cc4400000000cc44cc4400000000
def w219:=0xcc44cc4444444444cc44cc4444444444
def w220:=0xcccccc00cccccc00cccccc00cccccc00
def w221:=0xccccccccffccffccccccccccffccffcc
def w222:=0xcceeccee00000000cceeccee00000000
def w223:=0xcceeccee00aa00aacceeccee00aa00aa
def w224:=0xcceecceecceecceecceecceecceeccee
def w225:=0xcececececececececececececececece
def w226:=0xeca0eca0eca0eca0eca0eca0eca0eca0
def w227:=0xeccceccceccceccceccceccceccceccc
def w228:=0xeeaaeeaa00000000eeaaeeaa00000000
def w229:=0xeeaaeeaacc00cc00eeaaeeaacc00cc00
def w230:=0xeeeeeeee00ee00eeeeeeeeee00ee00ee
def w231:=0xeeeeeeee22222222eeeeeeee22222222
def w232:=0xeeeeeeeeaaeeaaeeeeeeeeeeaaeeaaee
def w233:=0xeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeae
def w234:=0xeeeeeeeeee00ee00eeeeeeeeee00ee00
def w235:=0xeeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaa
def w236:=0xf000ff00f000ff00f000ff00f000ff00
def w237:=0xfafafa00aaaaaa00fafafa00aaaaaa00
def w238:=0xfc00f000fc00f000fc00f000fc00f000
def w239:=0xfcccf000fcccf000fcccf000fcccf000
def w240:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w241:=0xfcfcfcfcf4f4f4f4fcfcfcfcf4f4f4f4
def w242:=0xff00ff00aa00aa00ff00ff00aa00aa00
def w243:=0xff0a0a0aff0a0a0aff0a0a0aff0a0a0a
def w244:=0xff0c0c0cff0c0c0cff0c0c0cff0c0c0c
def w245:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w246:=0xff55ff5500000000ff55ff5500000000
def w247:=0xffaaffaa0f0a0f0affaaffaa0f0a0f0a
def w248:=0xffaaffaa55005500ffaaffaa55005500
def w249:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w250:=0xffff00ccffff00ccffff00ccffff00cc
def s1_T : Nat := 0x18181818181818181818181818181818
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (4,5)) (RL (4,2))) (RL (4,0))) (RN (RL (4,6)) (RL (3,0)))) (RN (RN (RL (3,2)) (RL (3,7))) (RN (RL (3,1)) (RL (4,1))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w0,w53,w1],[3,2,6,5,1]),([w143,w4,w1],[1,2,5,6]),([w0,w4,w161],[1,2,4,3,6]),([w0,w4,w155],[3,4,2,1,5])]
noncomputable def s1_G2x1:=[([w31,w36,w0],[1,2,9]),([w0,w56,w4],[2,1,3,4,5]),([w0,w151,w1],[1,4,3,5,6]),([w4,w111,w1],[1,2,4,6,5]),([w55,w0,w1],[1,2,4,3]),([w66,w4,w1],[1,2,4,3]),([w0,w4,w98],[1,4,3,2,6]),([w130,w0,w1],[3,4,1,2]),([w137,w4,w1],[1,2,3,4]),([w32,w13,w1],[6,5,7]),([w38,w47,w4],[3,4,8])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BL s1_G2x1))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LL s1_B s1_W s1_I1 s1_C2x1))
noncomputable def s1_G3x0:=[([w21,w0,w4,w1],[3,4,1,6,2,8,5,0]),([w38,w0,w4,w1],[3,4,2,6,5,1,0]),([w47,w0,w4,w1],[4,3,1,5,2,6,0]),([w0,w4,w1,w114],[4,3,1,8,6,2,5,0]),([w36,w0,w4,w1],[2,1,3,5,4,6,0]),([w0,w4,w1,w164],[1,2,9,3,6,4,5,0]),([w0,w52,w4,w1],[1,2,3,6,9,5,4,0]),([w31,w0,w4,w1],[1,2,4,6,5,3,0]),([w32,w0,w4,w1],[5,6,2,4,3,1,0]),([w0,w4,w13,w1],[6,5,2,4,1,3,0]),([w28,w0,w4,w1],[5,6,1,4,3,2,7,0]),([w12,w0,w4,w1],[5,6,2,3,1,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
noncomputable def s1_G4x0:=[([w0,w4,w1],[1,2,3,4,5,6,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x28282828282828282828282828282828
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w32,w21],[1,4,2]),([w38,w28],[1,3])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w21,w0,w4],[3,4,1,2,0]),([w38,w0,w4],[4,3,2,1,0]),([w32,w0,w1],[3,4,1,2,5,0]),([w28,w0,w1],[3,4,2,1,6,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w0,w4,w1],[1,2,3,7,4,8,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,8,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w111,w1],[1,2]),([w0,w56],[1,3,2])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w0,w52,w1],[1,2,3,4,6,0]),([w36,w0,w1],[1,5,3]),([w0,w13,w1],[3,4,1]),([w12,w0,w1],[3,4,7,2,0])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w0,w4,w1],[1,2,4,6,8,5,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,4,s4_C.map (mkCut true s4_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w0,w4,w1],[1,2,4,3])]
noncomputable def s4_D2:=(BL s4_G2x0)
theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 63 (rfl)
def s5_T : Nat := 0x18a818a818a818a818a818a818a818a8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2]),(0x33333333333333333333333333333333,4,[2,0,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s5_B s1_B s1_L rfl,mkSlice (w:=0) s5_B s2_B s2_L rfl,mkSlice (w:=4) s5_B s3_B s3_L rfl,mkSlice (w:=1) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,1,2)]))) (RL (0,[(0,0,2)]))) (RN (RL (0,[])) (RL (0,[(1,0,1)])))) (RN (RN (RL (2,[(1,0,1)])) (RL (0,[(2,0,1),(3,3,2)]))) (RN (RL (1,[(0,0,1)])) (RL (1,[(2,0,1)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (2,[(3,1,2)]))) (RL (0,[(3,0,2)]))) (RN (RL (1,[(0,0,1),(0,0,2)])) (RL (0,[(0,0,2),(1,3,1)])))) (RN (RN (RL (1,[])) (RL (0,[(2,0,1)]))) (RN (RL (1,[(0,0,2)])) (RL (0,[(3,1,2)]))))))
def s5_t : Tabs := (18,23,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (11,9))) (RL (7,15))) (RN (RN (RL (12,8)) (RL (3,0))) (RL (11,13)))) (RN (RN (RN (RL (3,2)) (RL (12,10))) (RL (7,6))) (RN (RN (RL (5,4)) (RL (5,15))) (RL (7,13))))) (RN (RN (RN (RN (RL (12,14)) (RL (3,6))) (RL (5,13))) (RN (RN (RL (5,1)) (RL (11,10))) (RL (5,6)))) (RN (RN (RN (RL (12,4)) (RL (3,9))) (RL (12,13))) (RN (RL (11,15)) (RL (7,14)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w53,w17,w99],[1,2,7,5,29]),([w76,w53,w17],[2,1,13])]
noncomputable def s5_D2:=(BL s5_G2x0)
theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w21,w0,w53,w17],[5,10,3,11,6,1,25])]
noncomputable def s5_G3x1:=[([w28,w36,w0,w17],[2,6,10,4,7]),([w55,w21,w0,w17],[5,10,1,2,7,26]),([w0,w4,w78,w17],[3,1,5,11,14,24,19,26]),([w76,w21,w4,w17],[2,6,1,12,24,0])]
noncomputable def s5_G3x2:=[([w127,w0,w4,w17],[5,10,2,1,7,26]),([w88,w0,w4,w17],[2,1,8,5,3]),([w36,w0,w17,w163],[2,6,7,12,27]),([w0,w53,w17],[3,5,13,1,2,26,29,0]),([w0,w4,w53,w17],[3,10,5,8,29,2]),([w21,w4,w17,w99],[2,6,1,8,7,3,5,24,29,0]),([w0,w227,w17,w1],[7,1,3,15,4,13,25]),([w187,w0,w17,w1],[2,1,3,12,8]),([w76,w136,w4,w1],[1,2,7,3,16,5])]
noncomputable def s5_D3:=(BN (BL s5_G3x0) (BN (BL s5_G3x1) (BL s5_G3x2)))
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x1 : K true s5_T s5_t 2 s5_D2 s5_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x2 : K true s5_T s5_t 2 s5_D2 s5_G3x2 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LN (LL s5_B s5_W s5_I2 s5_C3x0) (LN (LL s5_B s5_W s5_I2 s5_C3x1) (LL s5_B s5_W s5_I2 s5_C3x2)))
noncomputable def s5_G4x0:=[([w36,w21,w0,w4,w2],[9,4,5,8,3,30,25,24]),([w0,w53,w1,w2],[3,5,4,1,13,10,26,22,37,30,0]),([w0,w4,w53,w1,w2],[3,8,9,4,30,11,2,0]),([w28,w36,w0,w1,w2],[9,2,8,1,4,3,17,11,25,27,24,0]),([w55,w21,w0,w1,w2],[4,1,2,10,5,7,6,18,3,26,0]),([w127,w0,w4,w1,w2],[4,2,1,10,5,7,6,3,11,26,0]),([w88,w0,w4,w1,w2],[4,1,2,5,9,8,3,0]),([w0,w4,w78,w1,w2],[3,1,4,11,10,5,14,26,20,24,0])]
noncomputable def s5_G4x1:=[([w21,w0,w53,w1,w2],[4,10,5,3,11,13,18,25,24,27,0]),([w0,w4,w156,w1,w2],[3,8,4,6,9,10,2,24,11,27]),([w0,w4,w17,w1,w99],[2,1,6,12,16,7,8,4,24,31,28,25,0]),([w0,w4,w17,w1,w163],[7,3,6,9,2,12,15,1,8,27,25,28,0])]
noncomputable def s5_G4x2:=[([w36,w0,w4,w17],[3,12,8,4,6,1,31,25,28,0]),([w0,w4,w155,w1,w2],[2,1,3,10,11,4,5,6,34]),([w21,w0,w4,w17],[2,5,9,1,6,3,25,28,29,0]),([w0,w4,w13,w17,w1],[4,6,3,1,14,7,24,11,2,15,5,26,0]),([w28,w0,w4,w17,w1],[4,6,10,2,3,7,1,21,11,9,5,25,0]),([w198,w0,w4,w17,w1],[2,1,3,7,12,16,4,5,33,31,0]),([w76,w0,w4,w17,w1],[2,1,6,12,7,4,5,24,28,25,0]),([w136,w0,w4,w17,w1],[1,2,7,3,12,4,8,32,24,0]),([w184,w0,w4,w17,w1],[7,12,3,1,2,9,23,8,40,41])]
noncomputable def s5_D4:=(BN (BL s5_G4x0) (BN (BL s5_G4x1) (BL s5_G4x2)))
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x1 : K true s5_T s5_t 3 s5_D3 s5_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x2 : K true s5_T s5_t 3 s5_D3 s5_G4x2 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN (LL s5_B s5_W s5_I3 s5_C4x0) (LN (LL s5_B s5_W s5_I3 s5_C4x1) (LL s5_B s5_W s5_I3 s5_C4x2)))
noncomputable def s5_G5x0:=[([w0,w4,w13,w1,w2],[5,4,6,24,1,3,27,17,36,11,2,13,26,0]),([w28,w0,w4,w1,w2],[5,4,6,10,2,3,27,35,11,24,8,9,25,0]),([w47,w0,w4,w1,w2],[2,1,4,9,8,3,6,24,25,5,33,38,0]),([w21,w0,w4,w1,w2],[2,4,1,9,3,25,32,30,24,27,0]),([w36,w0,w4,w1,w2],[3,9,7,4,8,1,25,39,27,24,0]),([w0,w4,w17,w1],[7,2,1,3,4,9,25,12,6,31,28,0])]
noncomputable def s5_D5:=(BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
noncomputable def s5_G6x0:=[([w0,w4,w1,w2],[7,28,1,6,2,3,4,5,8,9,27,25,0])]
noncomputable def s5_D6:=(BL s5_G6x0)
theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 5 (rfl)
def s6_T : Nat := 0x3800380038003800380038003800380
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s6_B s1_B s1_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D4 : BTree StP := BL []
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := levelEmpty
noncomputable def s6_G5x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,6,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,1)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w0,w4,w1],[1,3,2,4,5,6])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 63 (rfl)
def s8_T : Nat := 0x8e808e808e808e808e808e808e808e8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s8_B s4_B s4_L rfl,mkSlice (w:=2) s8_B s4_B s4_L rfl,mkSlice (w:=0) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s8_t : Tabs := (3,10,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (5,4)) (RL (11,15))) (RL (5,1))) (RN (RL (3,2)) (RL (6,2)))) (RN (RN (RN (RL (6,4)) (RL (7,15))) (RL (5,13))) (RN (RL (3,1)) (RL (6,14))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D1 : BTree StP := BL []
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := levelEmpty
noncomputable def s8_G2x0:=[([w39,w55,w0],[2,4,3,1]),([w39,w66,w4],[1,3,4,2])]
noncomputable def s8_D2:=(BL s8_G2x0)
theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w0,w4,w1,w165],[1,4,2,7,9,3,11]),([w0,w4,w1,w166],[1,3,5,9,2,4,13]),([w39,w21,w0,w4],[7,4,2,9,11,1,0]),([w39,w38,w0,w4],[4,2,7,5,3,11]),([w55,w0,w1,w2],[1,2,8,3,6,5,11,0]),([w66,w4,w1,w2],[1,6,4,2,10,5,12,0]),([w39,w0,w52,w4],[3,5,1,9,12,2,0]),([w39,w31,w0,w4],[3,1,5,7,4,12])]
noncomputable def s8_D3:=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
noncomputable def s8_G4x0:=[([w0,w52,w4,w1,w2],[1,6,8,3,5,12,2,11,0]),([w32,w0,w4,w1,w2],[5,6,9,10,1,3,4,2,7,8,11]),([w31,w0,w4,w1,w2],[1,6,3,8,5,4,12,13,0]),([w39,w0,w4,w1],[3,1,4,2,8,6,9,13,0]),([w21,w0,w4,w1,w2],[2,8,6,4,7,1,11,12,0]),([w38,w0,w4,w1,w2],[2,6,4,8,7,3,11,13,0])]
noncomputable def s8_D4:=(BL s8_G4x0)
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0:=[([w0,w4,w1,w2],[1,2,7,6,13,3,4,8,5,11,12,9,0])]
noncomputable def s8_D5:=(BL s8_G5x0)
theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 5 (rfl)
def s9_T : Nat := 0x2800280028002800280028002800280
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s9_B s1_B s1_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,8,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D0 : BTree StP := BL []
theorem s10_I0 : LevelNT true s10_T 0 s10_D0 := levelEmpty
noncomputable def s10_G1x0:=[([w156,w1],[1,2]),([w4,w78],[1,6])]
noncomputable def s10_D1:=(BL s10_G1x0)
theorem s10_C1x0 : K true s10_T s10_t 0 s10_D0 s10_G1x0 = true := rfl
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := (LL s10_B s10_W s10_I0 s10_C1x0)
noncomputable def s10_G2x0:=[([w21,w4,w1],[1,4,3]),([w47,w4,w1],[1,4,2,7,0]),([w4,w13,w1],[3,5,1,6,2,0]),([w28,w4,w1],[7,3,1])]
noncomputable def s10_D2:=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
noncomputable def s10_G3x0:=[([w0,w4,w1],[2,5,4,8,3,0])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 63 (rfl)
def s11_T : Nat := 0x8a008a008a008a008a008a008a008a0
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0x8a808a808a808a808a808a808a808a8
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,6,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (5,4)) (RL (11,9))) (RL (3,1))) (RN (RN (RL (11,10)) (RL (11,15))) (RL (5,1)))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w0,w4,w1,w2],[1,2,3,4,6,5])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 5 (rfl)
def s13_T : Nat := 0x380c8800380c8800380c8800380c880
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,8,24)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4]),(0x55005500550055005500550055005500,5,[1,2,4]),(0x55555555555555555555555555555555,6,[3,1,2,4]),(0xcccc0000cccc0000cccc0000cccc,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[3,0,4,1]),(0xf000f000f000f000f000f000f000f00,4,[0,4,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[1,0,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s13_B s5_B s5_L rfl,mkSlice (w:=16) s13_B s6_B s6_L rfl,mkSlice (w:=2) s13_B s8_B s8_L rfl,mkSlice (w:=8) s13_B s1_B s1_L rfl,mkSlice (w:=0) s13_B s9_B s9_L rfl,mkSlice (w:=2) s13_B s7_B s7_L rfl,mkSlice (w:=0) s13_B s11_B s11_L rfl,mkSlice (w:=8) s13_B s10_B s10_L rfl,mkSlice (w:=4) s13_B s12_B s12_L rfl,mkSlice (w:=6) s13_B s4_B s4_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (4,[(0,1,3),(3,4,0)]))) (RL (1,[(2,1,2)]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,1),(3,4,2)]))) (RL (1,[(3,2,3)])))) (RN (RN (RN (RL (9,[])) (RL (0,[(0,0,3),(1,4,1)]))) (RL (0,[(2,2,3)]))) (RN (RL (3,[(0,0,2)])) (RL (0,[(0,1,2),(3,4,0)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,1,2)]))) (RL (2,[(3,1,2)]))) (RN (RN (RL (2,[])) (RL (0,[(2,0,1),(2,2,3)]))) (RL (1,[(0,2,3)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,1,3)]))) (RL (0,[(0,2,3)]))) (RN (RL (0,[(0,0,3)])) (RL (1,[(3,1,3)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (2,[(2,2,3)]))) (RL (1,[(2,1,2),(3,4,3)]))) (RN (RN (RL (4,[])) (RL (2,[(1,1,2)]))) (RL (0,[(3,1,2)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(0,0,1)]))) (RL (0,[(2,0,1),(3,4,2),(2,2,3)]))) (RN (RL (0,[(0,0,2),(0,2,3)])) (RL (0,[(0,1,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (3,[(0,0,2),(1,3,1)]))) (RL (0,[(2,0,1)]))) (RN (RN (RL (2,[(0,1,2)])) (RL (2,[(2,1,2)]))) (RL (1,[(0,2,3),(3,4,1)])))) (RN (RN (RN (RL (3,[(2,0,1)])) (RL (0,[(0,0,2)]))) (RL (0,[(3,1,3)]))) (RN (RL (3,[(1,0,1)])) (RL (1,[(0,0,1)])))))))
def s13_t : Tabs := (44,31,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (7,5)) (RL (14,12))) (RN (RL (24,16)) (RL (24,17)))) (RN (RN (RL (7,3)) (RL (25,17))) (RN (RL (14,10)) (RL (25,26))))) (RN (RN (RN (RL (7,6)) (RL (14,13))) (RN (RL (11,9)) (RL (25,28)))) (RN (RN (RL (11,3)) (RL (24,9))) (RN (RL (24,26)) (RL (14,2)))))) (RN (RN (RN (RN (RL (11,10)) (RL (23,21))) (RN (RL (23,22)) (RL (25,29)))) (RN (RN (RL (14,30)) (RL (15,31))) (RN (RL (24,28)) (RL (7,21))))) (RN (RN (RN (RL (24,8)) (RL (23,19))) (RN (RL (23,31)) (RL (7,22)))) (RN (RN (RL (14,6)) (RL (25,9))) (RL (11,27)))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D4 : BTree StP := BL []
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := levelEmpty
noncomputable def s13_G5x0:=[([w0,w4,w1,w239,w2,w5],[2,1,10,6,5,12,4,7,11,19,37,38,35]),([w102,w0,w9,w4,w1,w27],[2,16,4,3,1,33,13,8,36,39]),([w131,w0,w4,w17,w1,w5],[2,1,12,10,5,17,18,20,36,11,13,32,34,37,64]),([w81,w0,w4,w1,w97],[39,7,5,1,6,3,49,33,4,53]),([w81,w31,w0,w4,w1,w97],[7,3,4,9,2,1,33,5,19,25,35,32]),([w0,w4,w1,w238,w2,w5],[1,2,4,5,10,11,36,7,19,15,9,37,40,41,32]),([w0,w9,w4,w1,w115,w27],[3,4,1,2,33,36,23,8,5,47,45])]
noncomputable def s13_D5:=(BL s13_G5x0)
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
noncomputable def s13_G6x0:=[([w84,w0,w9,w4,w1,w5],[36,4,2,33,1,10,8,12,6,34,18]),([w102,w0,w4,w1,w2,w5],[33,3,6,1,35,21,24,8,17,2,10,18,13,7,38,32,50,41,40]),([w0,w91,w4,w17,w1,w2,w5],[10,2,1,4,20,7,17,5,44,15,32,11,30,9,36,46,37,38,0]),([w31,w0,w4,w1,w97,w2,w5],[2,16,1,3,4,7,39,35,33,5,51,0]),([w0,w4,w1,w27,w2,w170],[32,33,1,3,8,7,15,2,22,6,11,26,14,12,34,45]),([w131,w0,w4,w1,w2,w5],[44,5,14,1,3,32,2,4,12,11,62,37,35,0]),([w102,w0,w9,w4,w1,w2,w5],[2,16,3,4,5,1,9,33,36,13,43,39,0]),([w126,w0,w4,w1,w2,w5],[39,5,16,7,9,4,2,37,17,59,60,6,32]),([w0,w4,w236,w1,w2,w5],[33,1,3,32,5,13,15,2,22,9,6,11,21,41,40]),([w0,w4,w1,w97,w2,w5],[39,5,16,1,3,4,14,7,33,18,72,49,35,32,43,0]),([w84,w0,w91,w4,w1,w2,w5],[2,10,1,4,11,8,5,12,36,33,13,7,19,15,31])]
noncomputable def s13_G6x1:=[([w31,w0,w4,w17,w2,w5],[33,3,6,5,17,18,16,7,9,26,2,20,14,10,4,13,43,34,35,75,32]),([w0,w9,w4,w1,w115,w2,w5],[3,4,6,9,1,2,33,36,28,5,47,71,0]),([w81,w31,w0,w4,w1,w2],[39,16,2,6,1,3,9,33,48,4,12,32,74,0]),([w31,w0,w4,w1,w27,w2],[39,32,16,3,2,8,7,4,1,33,9,35]),([w31,w84,w0,w4,w2,w5],[33,3,6,5,1,16,8,35,17,12,4,10,18,20,50,34,37]),([w0,w4,w1,w115,w2,w5],[33,3,6,24,1,8,21,35,17,10,18,5,73,41,40,32,38]),([w0,w9,w4,w1,w27],[32,14,34,4,2,3,13,1,8,33,23,42,36,0]),([w0,w4,w1,w240,w2,w5],[36,4,9,2,17,10,11,7,20,32,68,1,67,66,0]),([w0,w4,w1,w2,w170,w5],[33,1,3,32,12,15,7,22,35,6,8,11,41,40])]
noncomputable def s13_D6:=(BN (BL s13_G6x0) (BL s13_G6x1))
set_option maxHeartbeats 0 in theorem s13_C6x0 : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x1 : K true s13_T s13_t 5 s13_D5 s13_G6x1 = true := rfl
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LN (LL s13_B s13_W s13_I5 s13_C6x0) (LL s13_B s13_W s13_I5 s13_C6x1))
noncomputable def s13_G7x0:=[([w81,w0,w4,w1,w2],[34,1,5,11,38,2,4,6,3,14,9,12,7,33,52,65,0]),([w84,w0,w4,w1,w2,w5],[33,1,3,6,34,5,4,8,56,12,32,57,37,36,0]),([w180,w0,w4,w1,w2,w5],[32,9,55,15,1,13,38,5,2,3,35,37,34,0]),([w0,w9,w4,w1,w2,w5],[34,5,4,6,2,1,10,42,13,70,32,9,33,14,0]),([w31,w0,w4,w1,w2,w5],[3,8,6,51,42,9,16,33,14,7,1,32,48,2,19,4,35,0]),([w0,w4,w1,w27,w2,w5],[32,34,1,15,3,2,14,5,38,7,8,40,37,0]),([w0,w4,w96,w1,w2,w5],[32,33,18,12,3,15,1,5,13,38,8,6,40,41]),([w32,w4,w1,w2,w5],[34,5,27,42,25,2,10,23,8,29,19,6,1,32,63]),([w0,w4,w17,w1,w2,w5],[34,37,1,6,3,9,7,5,4,58,17,61,8,43,32,0]),([w0,w52,w4,w1,w2,w5],[33,3,6,8,9,69,42,15,14,11,10,1,32,38]),([w0,w91,w4,w1,w2,w5],[32,20,12,46,17,13,2,3,38,1,11,7,44,41,37,42,0]),([w0,w4,w1,w27,w2],[34,1,5,14,3,15,4,6,32,2,54,7,8,33,38,0])]
noncomputable def s13_D7:=(BL s13_G7x0)
set_option maxHeartbeats 0 in theorem s13_C7x0 : K true s13_T s13_t 6 s13_D6 s13_G7x0 = true := rfl
theorem s13_I7 : LevelNT true s13_T 7 s13_D7 := (LL s13_B s13_W s13_I6 s13_C7x0)
noncomputable def s13_G8x0:=[([w0,w4,w1,w2,w5],[40,13,9,4,8,11,14,2,6,1,10,38,5,42,34,19,0])]
noncomputable def s13_D8:=(BL s13_G8x0)
theorem s13_C8x0 : K true s13_T s13_t 7 s13_D7 s13_G8x0 = true := rfl
theorem s13_I8 : LevelNT true s13_T 8 s13_D8 := (LL s13_B s13_W s13_I7 s13_C8x0)
theorem s13_L : LowN true s13_R s13_T 9 := lowSearchT s13_B s13_I8 48 (rfl)
def s14_T : Nat := 0xefe0efe0efe0efe0efe0efe0efe0efe
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s4_B s4_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s14_D3:=(BL s14_G3x0)
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 5 (rfl)
def s15_T : Nat := 0x8f808f808f808f808f808f808f808f8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s15_B s4_B s4_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s15_D3:=(BL s15_G3x0)
theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearchT s15_B s15_I3 5 (rfl)
def s16_T : Nat := 0x2eee2eee2eee2eee2eee2eee2eee2eee
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s16_B s4_B s4_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D2 : BTree StP := BL []
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := levelEmpty
noncomputable def s16_G3x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s16_D3:=(BL s16_G3x0)
theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchT s16_B s16_I3 5 (rfl)
def s17_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s7_B s7_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 5 (rfl)
def s18_T : Nat := 0x8e8f8e808e8f8e808e8f8e808e8f8e8
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,12,28)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0x55555555555555555555555555555555,4,[2,1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0x50505050505050505050505050505050,3,[1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2,4]),(0xff000000ff000000ff000000ff0000,4,[0,1,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,3,[1,2,4]),(0x33333333333333333333333333333333,4,[2,0,3,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,3,[0,2,4]),(0x30303030303030303030303030303030,3,[0,3,4]),(0xffff0000ffff0000ffff0000ffff,5,[2,0,1,3]),(0xff000000ff000000ff000000ff,4,[0,1,2])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s18_B s8_B s8_L rfl,mkSlice (w:=0) s18_B s12_B s12_L rfl,mkSlice (w:=4) s18_B s14_B s14_L rfl,mkSlice (w:=4) s18_B s4_B s4_L rfl,mkSlice (w:=8) s18_B s15_B s15_L rfl,mkSlice (w:=16) s18_B s7_B s7_L rfl,mkSlice (w:=1) s18_B s16_B s16_L rfl,mkSlice (w:=9) s18_B s4_B s4_L rfl,mkSlice (w:=0) s18_B s12_B s12_L rfl,mkSlice (w:=10) s18_B s4_B s4_L rfl,mkSlice (w:=4) s18_B s4_B s4_L rfl,mkSlice (w:=0) s18_B s17_B s17_L rfl,mkSlice (w:=0) s18_B s7_B s7_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,1,2)]))) (RN (RL (11,[])) (RL (0,[(0,0,1)])))) (RN (RN (RL (10,[])) (RL (0,[(1,0,1)]))) (RL (2,[])))) (RN (RN (RN (RL (7,[])) (RL (0,[(2,0,2)]))) (RL (0,[(2,2,3)]))) (RN (RN (RL (6,[])) (RL (0,[(2,0,1)]))) (RL (0,[(0,0,2),(3,4,1)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,1,2),(3,4,0)]))) (RL (12,[]))) (RN (RN (RL (1,[])) (RL (0,[(1,0,1),(0,4,2)]))) (RL (4,[])))) (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,2)]))) (RL (0,[]))) (RN (RN (RL (8,[])) (RL (0,[(3,0,1)]))) (RL (0,[(2,1,2)]))))))
def s18_t : Tabs := (25,33,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RL (12,4)) (RL (22,20))) (RL (21,29))) (RN (RL (6,2)) (RL (14,30)))) (RN (RN (RL (6,4)) (RL (11,9))) (RN (RL (12,8)) (RL (19,26))))) (RN (RN (RN (RL (23,31)) (RL (19,17))) (RN (RL (11,10)) (RL (5,0)))) (RN (RN (RL (5,1)) (RL (3,0))) (RN (RL (12,10)) (RL (19,25)))))) (RN (RN (RN (RN (RL (3,1)) (RL (22,30))) (RN (RL (15,31)) (RL (12,9)))) (RN (RN (RL (27,31)) (RL (21,20))) (RN (RL (3,9)) (RL (6,0))))) (RN (RN (RN (RL (3,2)) (RL (21,17))) (RN (RL (12,28)) (RL (22,18)))) (RN (RN (RL (5,4)) (RL (13,29))) (RN (RL (19,18)) (RL (5,2))))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0:=[([w40,w38,w4,w34],[2,5,9,7,4,40]),([w40,w0,w4,w113],[4,6,1,8,38,34]),([w40,w31,w0,w41],[4,8,7,15,2,38]),([w40,w0,w4,w112],[2,6,1,5,4,37,40]),([w40,w55,w0,w2],[5,6,8,11,3,1,37]),([w40,w66,w4,w2],[8,6,5,1,2,3,14,37])]
noncomputable def s18_D3:=(BL s18_G3x0)
set_option maxHeartbeats 0 in theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
noncomputable def s18_G4x0:=[([w40,w21,w0,w4,w2],[5,1,2,6,11,3,8,35,4,14,39,40,38,0]),([w40,w38,w0,w4,w2],[5,1,2,8,7,3,4,6,14,39,40,38,35,0]),([w0,w4,w78,w17,w5],[7,1,3,37,36,38,34,35]),([w38,w4,w1,w27,w34],[5,2,3,9,36,29,4,12,18,35,0]),([w40,w0,w4,w1,w41],[4,8,1,14,6,17,34,35,41,0]),([w40,w0,w4,w1,w34],[2,5,1,11,6,18,40,35,39,0]),([w0,w4,w1,w2,w243],[8,2,9,6,5,1,29,14,39,42,45]),([w0,w4,w112,w1,w27],[5,4,12,9,1,2,36,18,34,0])]
noncomputable def s18_G4x1:=[([w55,w0,w1,w27,w2],[8,5,7,11,25,10,1,13,3,36,0]),([w66,w4,w1,w27,w2],[8,2,7,24,1,5,10,13,14,3,36,0]),([w31,w0,w1,w27,w41],[8,4,3,7,34,31,2,12,17,35,0]),([w0,w4,w113,w1,w27],[8,12,2,1,4,7,34,17,36,0]),([w40,w0,w52,w4,w2],[8,1,11,6,2,34,3,5,14,41,35,0]),([w40,w31,w0,w4,w2],[8,11,1,5,9,3,2,6,34,41,35,0]),([w0,w4,w1,w2,w244],[8,11,7,6,5,1,31,41,42,45])]
noncomputable def s18_D4:=(BN (BL s18_G4x0) (BL s18_G4x1))
set_option maxHeartbeats 0 in theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x1 : K true s18_T s18_t 3 s18_D3 s18_G4x1 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LN (LL s18_B s18_W s18_I3 s18_C4x0) (LL s18_B s18_W s18_I3 s18_C4x1))
noncomputable def s18_G5x0:=[([w55,w0,w1,w2,w5],[38,4,5,3,1,7,10,48,11,13,39,47,40,0]),([w66,w4,w1,w2,w5],[37,2,3,7,1,10,13,51,21,41,34,35,42,0]),([w31,w0,w1,w2,w41,w5],[4,10,8,3,7,34,2,16,20,5,33,35,41,43,0]),([w21,w0,w4,w1,w27,w2],[5,10,9,4,36,11,8,39,2,3,35,34,38,0]),([w38,w0,w4,w1,w27,w2],[5,1,10,2,9,8,36,4,3,35,39,38,0]),([w176,w0,w4,w1,w5],[38,11,34,7,1,40,6,5,35,37,47]),([w130,w0,w1,w2,w5],[37,34,7,3,1,4,38,6,40]),([w137,w4,w1,w2,w5],[37,2,34,7,3,1,6,40,38,39]),([w32,w13,w1,w2,w5],[37,36,3,32,6,1,11,16,8,22,23,15])]
noncomputable def s18_G5x1:=[([w0,w4,w13,w17,w1,w5],[12,1,3,7,4,2,34,38,20,37,36,0]),([w0,w4,w13,w96,w1,w2],[3,1,13,12,7,2,4,37,40,6,38,34]),([w0,w4,w113,w1,w2,w5],[4,2,3,7,38,34,16,20,42,45,36,39,0]),([w0,w151,w1,w2,w5],[37,36,15,5,3,6,1,41,7,35]),([w4,w111,w1,w2,w5],[38,36,2,7,1,3,6,19,34,35,42]),([w0,w4,w1,w166,w5],[36,37,7,34,6,41,4,35,42,46,40]),([w39,w0,w4,w1,w245],[8,5,4,2,6,43,36,34,44,37,38]),([w39,w0,w4,w1,w27],[8,5,4,2,6,35,36,34,3,37,38,44]),([w40,w0,w4,w1,w2],[4,2,1,8,5,35,6,34,11,14,39,40,41,44,0])]
noncomputable def s18_G5x2:=[([w38,w4,w1,w2,w34,w5],[2,10,5,3,9,11,8,36,4,19,28,22,35,39,0]),([w31,w0,w4,w1,w27,w2],[8,10,1,4,7,5,34,2,3,35,37,41,0]),([w39,w0,w4,w96,w1],[8,5,4,2,43,37,38,44,36,34]),([w0,w4,w78,w1,w2,w5],[4,2,12,1,10,13,37,36,55,40,35,0]),([w143,w4,w1,w2,w5],[34,38,3,9,6,1,39,15,35,42,46]),([w0,w52,w4,w1,w27,w2],[8,10,1,4,7,2,34,5,41,14,3,36,37,35,0])]
noncomputable def s18_G5x3:=[([w177,w0,w4,w1,w5],[38,36,5,4,9,6,34,15,35,42,37]),([w0,w4,w112,w1,w2,w5],[4,2,3,9,37,19,40,34,28,42,45,41,47,0]),([w0,w4,w1,w27,w41],[8,7,6,4,12,14,36,35,34,1,17,0]),([w0,w4,w1,w27,w34],[5,9,6,2,12,11,34,35,36,1,18,0]),([w0,w53,w1,w2,w5],[34,37,4,5,9,6,1,3,16,40,35]),([w32,w0,w4,w1,w27,w2],[7,6,10,8,5,34,36,39,9,3,35,41]),([w0,w4,w1,w165,w5],[36,38,5,9,39,6,35,2,34,42])]
noncomputable def s18_D5:=(BN (BN (BL s18_G5x0) (BL s18_G5x1)) (BN (BL s18_G5x2) (BL s18_G5x3)))
set_option maxHeartbeats 0 in theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x1 : K true s18_T s18_t 4 s18_D4 s18_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x2 : K true s18_T s18_t 4 s18_D4 s18_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x3 : K true s18_T s18_t 4 s18_D4 s18_G5x3 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LN (LN (LL s18_B s18_W s18_I4 s18_C5x0) (LL s18_B s18_W s18_I4 s18_C5x1)) (LN (LL s18_B s18_W s18_I4 s18_C5x2) (LL s18_B s18_W s18_I4 s18_C5x3)))
noncomputable def s18_G6x0:=[([w54,w0,w4,w1,w2,w5],[34,7,37,2,35,1,18,39,43,40]),([w0,w4,w1,w114,w2,w5],[37,2,36,3,38,7,19,6,1,26,4,35,42,39,0]),([w16,w0,w4,w1,w2,w5],[38,4,35,9,36,1,17,3,41,43]),([w32,w0,w4,w1,w2,w5],[37,3,10,6,7,1,8,5,58,36,4,41,39,35,34,0]),([w0,w4,w13,w1,w2,w5],[34,7,12,1,4,2,13,54,40,38,37,36,0]),([w28,w0,w4,w1,w2,w5],[37,34,7,17,24,56,3,23,1,39,41,40]),([w12,w0,w4,w1,w2,w5],[38,36,9,18,25,57,23,1,40,41,34,39])]
noncomputable def s18_G6x1:=[([w0,w4,w17,w1,w5],[35,8,2,9,4,3,1,7,37,38,43,6,44,0]),([w0,w4,w96,w1,w2],[43,22,11,13,3,2,1,37,10,9,7,12,38,45,0]),([w0,w4,w1,w2,w34,w5],[34,9,35,5,2,11,40,3,43,47,46,39,0]),([w31,w0,w4,w1,w2,w5],[37,4,3,10,7,1,5,41,13,49,2,34,30,35,42,0]),([w47,w0,w4,w1,w2,w5],[37,2,36,3,7,19,6,1,10,4,27,38,39]),([w0,w52,w4,w1,w2,w5],[38,4,3,10,13,1,20,2,16,11,37,50,15,21,34,40,35,0]),([w0,w4,w1,w2,w41,w5],[34,8,7,35,21,4,36,43,3,46,41,0])]
noncomputable def s18_G6x2:=[([w0,w4,w1,w164,w2,w5],[38,4,34,3,37,9,16,6,1,15,2,35,42,41,0]),([w39,w0,w4,w1,w2,w5],[34,8,35,5,36,4,2,43,46,44,0]),([w21,w0,w4,w1,w2,w5],[37,3,10,2,13,1,4,53,9,38,36,26,11,34,35,0]),([w38,w0,w4,w1,w2,w5],[38,2,3,10,9,1,8,39,13,52,4,27,36,35,42,0]),([w0,w4,w1,w2,w249,w5],[37,2,35,4,3,38,1,43,36,44]),([w39,w0,w4,w1,w5],[4,44,2,8,5,13,36,3,38,34,35,37,42,0]),([w0,w4,w1,w27,w2],[35,6,11,8,5,10,2,12,1,9,7,36,34,14,45,0]),([w36,w0,w4,w1,w2,w5],[38,4,34,3,9,16,6,1,10,37,2,30,41])]
noncomputable def s18_D6:=(BN (BN (BL s18_G6x0) (BL s18_G6x1)) (BL s18_G6x2))
set_option maxHeartbeats 0 in theorem s18_C6x0 : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x1 : K true s18_T s18_t 5 s18_D5 s18_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x2 : K true s18_T s18_t 5 s18_D5 s18_G6x2 = true := rfl
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LN (LN (LL s18_B s18_W s18_I5 s18_C6x0) (LL s18_B s18_W s18_I5 s18_C6x1)) (LL s18_B s18_W s18_I5 s18_C6x2))
noncomputable def s18_G7x0:=[([w0,w4,w1,w2,w5],[8,45,5,9,1,11,21,6,3,12,35,10,7,0])]
noncomputable def s18_D7:=(BL s18_G7x0)
theorem s18_C7x0 : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LL s18_B s18_W s18_I6 s18_C7x0)
theorem s18_L : LowN true s18_R s18_T 8 := lowSearchT s18_B s18_I7 48 (rfl)
def s19_T : Nat := 0xad8fac80ad8fac80ad8fac80ad8fac8
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,4,20)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x33333333333333333333333333333333,7,[3,0,2,4])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s5_B s5_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D6 : BTree StP := BL []
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := levelEmpty
noncomputable def s19_G7x0:=[([w0,w4,w1,w2,w5],[1])]
noncomputable def s19_D7:=(BL s19_G7x0)
theorem s19_C7x0 : K true s19_T s19_t 6 s19_D6 s19_G7x0 = true := rfl
theorem s19_I7 : LevelNT true s19_T 7 s19_D7 := (LL s19_B s19_W s19_I6 s19_C7x0)
theorem s19_L : LowN true s19_R s19_T 8 := lowSearchT s19_B s19_I7 48 (rfl)
def s20_T : Nat := 0xad80ad80ad80ad80ad80ad80ad80ad8
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,3,2])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s1_B s1_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s20_D5:=(BL s20_G5x0)
theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 5 (rfl)
def s21_T : Nat := 0x88a088a088a088a088a088a088a088a0
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := []
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  intro s hs; cases hs
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s21_t : Tabs := (0,8,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RL (5,4)) (RL (7,13))) (RN (RL (5,3)) (RL (11,3)))) (RN (RN (RL (11,10)) (RL (11,9))) (RN (RL (5,1)) (RL (5,9))))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0:=[([w0,w4,w1,w2],[1,2,4,6,7,3,5,8])]
noncomputable def s21_D3:=(BL s21_G3x0)
theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchT s21_B s21_I3 5 (rfl)
def s22_T : Nat := 0xaaecaaecaaecaaecaaecaaecaaecaaec
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  intro s hs; cases hs
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s22_t : Tabs := (0,9,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RL (2,1)) (RL (6,10))) (RL (2,4))) (RN (RL (9,8)) (RL (2,8)))) (RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (5,4)) (RL (9,1))))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D2 : BTree StP := BL []
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := levelEmpty
noncomputable def s22_G3x0:=[([w0,w4,w1,w2],[2,3,4,6,8,1,5,7,9])]
noncomputable def s22_D3:=(BL s22_G3x0)
theorem s22_C3x0 : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_C3x0)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearchT s22_B s22_I3 5 (rfl)
def s23_T : Nat := 0xaac8aac8aac8aac8aac8aac8aac8aac8
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := []
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  intro s hs; cases hs
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s23_t : Tabs := (0,9,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (9,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RL (3,1)) (RL (6,4))) (RN (RL (6,2)) (RL (9,1))))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D2 : BTree StP := BL []
theorem s23_I2 : LevelNT true s23_T 2 s23_D2 := levelEmpty
noncomputable def s23_G3x0:=[([w0,w4,w1,w2],[1,2,4,5,8,3,6,7,9])]
noncomputable def s23_D3:=(BL s23_G3x0)
theorem s23_C3x0 : K true s23_T s23_t 2 s23_D2 s23_G3x0 = true := rfl
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := (LL s23_B s23_W s23_I2 s23_C3x0)
theorem s23_L : LowN true s23_R s23_T 4 := lowSearchT s23_B s23_I3 5 (rfl)
def s24_T : Nat := 0xa880a880a880a880a880a880a880a880
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s24_B s7_B s7_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D3 : BTree StP := BL []
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := levelEmpty
noncomputable def s24_G4x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s24_D4:=(BL s24_G4x0)
theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchT s24_B s24_I4 5 (rfl)
def s25_T : Nat := 0xa8cca8cca8cca8cca8cca8cca8cca8cc
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := []
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  intro s hs; cases hs
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s25_t : Tabs := (0,6,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RL (2,0)) (RL (6,4))) (RL (13,12))) (RN (RN (RL (11,10)) (RL (2,10))) (RL (13,5)))),RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D2 : BTree StP := BL []
theorem s25_I2 : LevelNT true s25_T 2 s25_D2 := levelEmpty
noncomputable def s25_G3x0:=[([w0,w4,w1,w2],[1,2,4,6,3,5])]
noncomputable def s25_D3:=(BL s25_G3x0)
theorem s25_C3x0 : K true s25_T s25_t 2 s25_D2 s25_G3x0 = true := rfl
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := (LL s25_B s25_W s25_I2 s25_C3x0)
theorem s25_L : LowN true s25_R s25_T 4 := lowSearchT s25_B s25_I3 5 (rfl)
def s26_T : Nat := 0xa8a8cc80a8a8cc80a8a8cc80a8a8cc80
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,4,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[1,0,3,4]),(0xcccccccccccccccccccccccccccccccc,4,[0,3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2,4])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s26_B s17_B s17_L rfl,mkSlice (w:=0) s26_B s21_B s21_L rfl,mkSlice (w:=2) s26_B s22_B s22_L rfl,mkSlice (w:=4) s26_B s23_B s23_L rfl,mkSlice (w:=0) s26_B s24_B s24_L rfl,mkSlice (w:=8) s26_B s25_B s25_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (3,[])) (RL (2,[]))) (RN (RL (5,[])) (RL (0,[(2,0,3)])))) (RN (RN (RL (4,[])) (RL (0,[]))) (RN (RL (1,[])) (RL (0,[(1,2,3)])))))
def s26_t : Tabs := (8,17,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RN (RL (21,20)) (RL (14,12))) (RL (19,17))) (RN (RL (10,8)) (RL (7,5)))) (RN (RN (RL (7,3)) (RL (10,6))) (RN (RL (10,2)) (RL (27,25))))) (RN (RN (RN (RL (21,13)) (RL (21,5))) (RN (RL (7,6)) (RL (19,3)))) (RN (RN (RL (21,17)) (RL (27,26))) (RN (RL (19,18)) (RL (10,18)))))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D3 : BTree StP := BL []
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := levelEmpty
noncomputable def s26_G4x0:=[([w0,w220,w4,w1,w5],[1,4,16,2,8,3,20,21,18]),([w0,w4,w1,w5,w250],[5,1,3,9,4,6,7,8,2,23,18])]
noncomputable def s26_D4:=(BL s26_G4x0)
theorem s26_C4x0 : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_C4x0)
noncomputable def s26_G5x0:=[([w174,w0,w4,w1,w2,w5],[1,4,7,6,3,12,9,10,5,15,11,2,22,19,20]),([w16,w0,w4,w1,w5],[1,4,2,6,3,14,7,5,15,8,24,17,19,18,20,0]),([w0,w91,w4,w1,w2,w5],[1,4,7,12,10,5,13,6,9,11,3,2,22,21,18,19,20]),([w0,w4,w1,w5,w6],[1,5,4,6,3,13,2,16,8,20,9,25,19,22,21,18,0])]
noncomputable def s26_D5:=(BL s26_G5x0)
set_option maxHeartbeats 0 in theorem s26_C5x0 : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_C5x0)
noncomputable def s26_G6x0:=[([w0,w4,w1,w2,w5],[1,5,7,4,10,23,19,3,14,6,18,8,9,21,11,2,22,0])]
noncomputable def s26_D6:=(BL s26_G6x0)
theorem s26_C6x0 : K true s26_T s26_t 5 s26_D5 s26_G6x0 = true := rfl
theorem s26_I6 : LevelNT true s26_T 6 s26_D6 := (LL s26_B s26_W s26_I5 s26_C6x0)
theorem s26_L : LowN true s26_R s26_T 7 := lowSearchT s26_B s26_I6 48 (rfl)
def s27_T : Nat := 0x88f3800088f3800088f3800088f380
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,3,19)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s27_B s20_B s20_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D5 : BTree StP := BL []
theorem s27_I5 : LevelNT true s27_T 5 s27_D5 := levelEmpty
noncomputable def s27_G6x0:=[([w0,w4,w1,w2,w5],[1])]
noncomputable def s27_D6:=(BL s27_G6x0)
theorem s27_C6x0 : K true s27_T s27_t 5 s27_D5 s27_G6x0 = true := rfl
theorem s27_I6 : LevelNT true s27_T 6 s27_D6 := (LL s27_B s27_W s27_I5 s27_C6x0)
theorem s27_L : LowN true s27_R s27_T 7 := lowSearchT s27_B s27_I6 48 (rfl)
def s28_T : Nat := 0x88a2800088a2800088a2800088a280
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,3,19)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,4,3])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s28_B s9_B s9_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s28_t : Tabs := (1,0,s28_C.map (mkCut true s28_Z),RE,RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D5 : BTree StP := BL []
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := levelEmpty
noncomputable def s28_G6x0:=[([w0,w4,w1,w2,w5],[1])]
noncomputable def s28_D6:=(BL s28_G6x0)
theorem s28_C6x0 : K true s28_T s28_t 5 s28_D5 s28_G6x0 = true := rfl
theorem s28_I6 : LevelNT true s28_T 6 s28_D6 := (LL s28_B s28_W s28_I5 s28_C6x0)
theorem s28_L : LowN true s28_R s28_T 7 := lowSearchT s28_B s28_I6 48 (rfl)
def s29_T : Nat := 0xac80ac80ac80ac80ac80ac80ac80ac8
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,3,2]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s29_B s4_B s4_L rfl,mkSlice (w:=2) s29_B s4_B s4_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s29_t : Tabs := (2,11,s29_C.map (mkCut true s29_Z),(RN (RN (RN (RN (RL (9,8)) (RL (7,12))) (RL (9,1))) (RN (RN (RL (6,2)) (RL (6,14))) (RL (6,5)))) (RN (RN (RN (RL (3,2)) (RL (7,10))) (RL (9,13))) (RN (RL (3,1)) (RL (6,4))))),RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D2 : BTree StP := BL []
theorem s29_I2 : LevelNT true s29_T 2 s29_D2 := levelEmpty
noncomputable def s29_G3x0:=[([w16,w0,w1,w2],[1,3,6,2,13]),([w38,w4,w1,w2],[7,5,4,2,1,9,10,3,12])]
noncomputable def s29_D3:=(BL s29_G3x0)
theorem s29_C3x0 : K true s29_T s29_t 2 s29_D2 s29_G3x0 = true := rfl
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := (LL s29_B s29_W s29_I2 s29_C3x0)
noncomputable def s29_G4x0:=[([w0,w4,w1,w2],[1,8,3,6,5,11,2,4,12,13,0])]
noncomputable def s29_D4:=(BL s29_G4x0)
theorem s29_C4x0 : K true s29_T s29_t 3 s29_D3 s29_G4x0 = true := rfl
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := (LL s29_B s29_W s29_I3 s29_C4x0)
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchT s29_B s29_I4 5 (rfl)
def s30_T : Nat := 0x3c803c803c803c803c803c803c803c8
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3])]
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s30_B s1_B s1_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s30_t : Tabs := (1,0,s30_C.map (mkCut true s30_Z),RE,RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D4 : BTree StP := BL []
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := levelEmpty
noncomputable def s30_G5x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s30_D5:=(BL s30_G5x0)
theorem s30_C5x0 : K true s30_T s30_t 4 s30_D4 s30_G5x0 = true := rfl
theorem s30_I5 : LevelNT true s30_T 5 s30_D5 := (LL s30_B s30_W s30_I4 s30_C5x0)
theorem s30_L : LowN true s30_R s30_T 6 := lowSearchT s30_B s30_I5 5 (rfl)
def s31_T : Nat := 0xaffca800affca800affca800affca8
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,0,16)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1,3,2,4])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s31_B s30_B s30_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s31_t : Tabs := (1,0,s31_C.map (mkCut true s31_Z),RE,RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D5 : BTree StP := BL []
theorem s31_I5 : LevelNT true s31_T 5 s31_D5 := levelEmpty
noncomputable def s31_G6x0:=[([w0,w4,w1,w2,w5],[1])]
noncomputable def s31_D6:=(BL s31_G6x0)
theorem s31_C6x0 : K true s31_T s31_t 5 s31_D5 s31_G6x0 = true := rfl
theorem s31_I6 : LevelNT true s31_T 6 s31_D6 := (LL s31_B s31_W s31_I5 s31_C6x0)
theorem s31_L : LowN true s31_R s31_T 7 := lowSearchT s31_B s31_I6 48 (rfl)
def s32_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s32_R : List Nat := [0,1,2]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := []
theorem s32_Y : ∀ s ∈ s32_Z, SliceN true s32_R s32_T s := by
  intro s hs; cases hs
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s32_t : Tabs := (0,7,s32_C.map (mkCut true s32_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s32_D0 : BTree StP := BL []
theorem s32_I0 : LevelNT true s32_T 0 s32_D0 := levelEmpty
noncomputable def s32_G1x0:=[([w225,w1],[1,3]),([w4,w161],[1,3,2])]
noncomputable def s32_D1:=(BL s32_G1x0)
theorem s32_C1x0 : K true s32_T s32_t 0 s32_D0 s32_G1x0 = true := rfl
theorem s32_I1 : LevelNT true s32_T 1 s32_D1 := (LL s32_B s32_W s32_I0 s32_C1x0)
noncomputable def s32_G2x0:=[([w38,w4,w1],[2,3,1,5,0]),([w4,w1,w114],[2,3,4]),([w4,w13,w1],[4,5,2]),([w28,w4,w1],[4,5,3,1,0])]
noncomputable def s32_D2:=(BL s32_G2x0)
set_option maxHeartbeats 0 in theorem s32_C2x0 : K true s32_T s32_t 1 s32_D1 s32_G2x0 = true := rfl
theorem s32_I2 : LevelNT true s32_T 2 s32_D2 := (LL s32_B s32_W s32_I1 s32_C2x0)
noncomputable def s32_G3x0:=[([w0,w4,w1],[1,2,6,4,7,0])]
noncomputable def s32_D3:=(BL s32_G3x0)
theorem s32_C3x0 : K true s32_T s32_t 2 s32_D2 s32_G3x0 = true := rfl
theorem s32_I3 : LevelNT true s32_T 3 s32_D3 := (LL s32_B s32_W s32_I2 s32_C3x0)
theorem s32_L : LowN true s32_R s32_T 4 := lowSearchT s32_B s32_I3 63 (rfl)
def s33_T : Nat := 0xaf80af80af80af80af80af80af80af8
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s33_Y : ∀ s ∈ s33_Z, SliceN true s33_R s33_T s := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s33_B s32_B s32_L rfl,by simp⟩
def s33_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s33_t : Tabs := (1,0,s33_C.map (mkCut true s33_Z),RE,RE)
theorem s33_W : TabsP true s33_R s33_T s33_t := ⟨cutsGoodT s33_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s33_D3 : BTree StP := BL []
theorem s33_I3 : LevelNT true s33_T 3 s33_D3 := levelEmpty
noncomputable def s33_G4x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s33_D4:=(BL s33_G4x0)
theorem s33_C4x0 : K true s33_T s33_t 3 s33_D3 s33_G4x0 = true := rfl
theorem s33_I4 : LevelNT true s33_T 4 s33_D4 := (LL s33_B s33_W s33_I3 s33_C4x0)
theorem s33_L : LowN true s33_R s33_T 5 := lowSearchT s33_B s33_I4 5 (rfl)
def s34_T : Nat := 0xac8fac80ac8fac80ac8fac80ac8fac8
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,12,28)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
def s34_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s34_Y : ∀ s ∈ s34_Z, SliceN true s34_R s34_T s := by
  unfold s34_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s34_B s29_B s29_L rfl,by simp⟩
def s34_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s34_t : Tabs := (1,0,s34_C.map (mkCut true s34_Z),RE,RE)
theorem s34_W : TabsP true s34_R s34_T s34_t := ⟨cutsGoodT s34_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s34_D4 : BTree StP := BL []
theorem s34_I4 : LevelNT true s34_T 4 s34_D4 := levelEmpty
noncomputable def s34_G5x0:=[([w0,w4,w1,w2,w5],[1])]
noncomputable def s34_D5:=(BL s34_G5x0)
theorem s34_C5x0 : K true s34_T s34_t 4 s34_D4 s34_G5x0 = true := rfl
theorem s34_I5 : LevelNT true s34_T 5 s34_D5 := (LL s34_B s34_W s34_I4 s34_C5x0)
theorem s34_L : LowN true s34_R s34_T 6 := lowSearchT s34_B s34_I5 48 (rfl)
def s35_T : Nat := 0xacacacacacacacacacacacacacacacac
def s35_R : List Nat := [0,1,2]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
def s35_Z : List SliceD := []
theorem s35_Y : ∀ s ∈ s35_Z, SliceN true s35_R s35_T s := by
  intro s hs; cases hs
def s35_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s35_t : Tabs := (0,6,s35_C.map (mkCut true s35_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s35_W : TabsP true s35_R s35_T s35_t := ⟨cutsGoodT s35_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s35_D1 : BTree StP := BL []
theorem s35_I1 : LevelNT true s35_T 1 s35_D1 := levelEmpty
noncomputable def s35_G2x0:=[([w0,w4,w1],[2,4,5,1,3,6])]
noncomputable def s35_D2:=(BL s35_G2x0)
theorem s35_C2x0 : K true s35_T s35_t 1 s35_D1 s35_G2x0 = true := rfl
theorem s35_I2 : LevelNT true s35_T 2 s35_D2 := (LL s35_B s35_W s35_I1 s35_C2x0)
theorem s35_L : LowN true s35_R s35_T 3 := lowSearchT s35_B s35_I2 63 (rfl)
def stop_T : Nat := 0x32fe3244a0a0a00032fe3244a0a0a000
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,32,34),(2,9,13),(3,5,13),(4,5,21),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,9,[2,3,0,5,1]),(0xffff0000ffff0000ffff0000ffff0000,8,[0,2,5,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8,[0,4,5,3,1]),(0xff000000ff000000ff000000ff000000,6,[0,2,5,1]),(0xf0f0f0f000000000f0f0f0f00000000,6,[0,4,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[4,5,2,1,0]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,6,[0,4,5,3]),(0xcccccccccccccccccccccccccccccccc,7,[2,0,4,5,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[5,0,4,1,3]),(0x88888888888888888888888888888888,5,[2,4,5,3]),(0xffffffff00000000ffffffff00000000,7,[4,2,0,3,1]),(0x55555555000000005555555500000000,5,[2,4,1,3]),(0x50505050000000005050505000000000,4,[4,1,3]),(0xffff000000000000ffff00000000,6,[2,3,0,1]),(0x330033003300330033003300330033,5,[4,0,2,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[2,4,5,3,1]),(0x3300000033000000330000003300,4,[0,2,5]),(0xf000f000f000f000f000f000f000f,4,[5,4,1,0]),(0xa0a0a0a000000000a0a0a0a000000000,3,[4,3,1]),(0xc000c000c000c000c000c000c000c0,3,[4,5,0]),(0xff00ff0000000000ff00ff00000000,4,[4,1,2,0]),(0xaa000000aa000000aa000000aa000000,3,[2,5,1]),(0x88880000888800008888000088880000,3,[2,5,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[5,4,3,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s13_B s13_L rfl,mkSlice (w:=16) stop_B s18_B s18_L rfl,mkSlice (w:=4) stop_B s19_B s19_L rfl,mkSlice (w:=24) stop_B s8_B s8_L rfl,mkSlice (w:=32) stop_B s20_B s20_L rfl,mkSlice (w:=0) stop_B s26_B s26_L rfl,mkSlice (w:=6) stop_B s20_B s20_L rfl,mkSlice (w:=2) stop_B s27_B s27_L rfl,mkSlice (w:=0) stop_B s28_B s28_L rfl,mkSlice (w:=3) stop_B s29_B s29_L rfl,mkSlice (w:=32) stop_B s31_B s31_L rfl,mkSlice (w:=32) stop_B s33_B s33_L rfl,mkSlice (w:=36) stop_B s32_B s32_L rfl,mkSlice (w:=32) stop_B s30_B s30_L rfl,mkSlice (w:=0) stop_B s24_B s24_L rfl,mkSlice (w:=1) stop_B s34_B s34_L rfl,mkSlice (w:=8) stop_B s7_B s7_L rfl,mkSlice (w:=0) stop_B s21_B s21_L rfl,mkSlice (w:=37) stop_B s4_B s4_L rfl,mkSlice (w:=6) stop_B s35_B s35_L rfl,mkSlice (w:=32) stop_B s22_B s22_L rfl,mkSlice (w:=25) stop_B s4_B s4_L rfl,mkSlice (w:=19) stop_B s4_B s4_L rfl,mkSlice (w:=1) stop_B s12_B s12_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(1,2,4),(0,2,3),(3,6,0)]))) (RL (1,[(0,3,4),(3,5,2),(0,0,2)]))) (RN (RL (10,[(1,0,3)])) (RL (0,[(0,3,4),(2,2,5)])))) (RN (RN (RL (4,[(2,2,3)])) (RL (2,[(0,2,4),(3,3,5)]))) (RN (RL (5,[(3,1,4)])) (RL (0,[(3,1,2),(3,5,4)]))))) (RN (RN (RN (RL (15,[])) (RL (1,[(0,3,4),(3,5,2),(2,0,2)]))) (RN (RL (1,[(3,0,2),(0,2,3)])) (RL (0,[(0,2,4),(3,5,3)])))) (RN (RN (RL (7,[(2,3,4)])) (RL (1,[(2,0,3),(0,2,4),(1,5,6)]))) (RN (RL (0,[(3,2,4),(2,0,3)])) (RL (0,[(3,2,4),(1,5,3)])))))) (RN (RN (RN (RN (RN (RL (18,[])) (RL (0,[(0,2,3),(2,4,5)]))) (RL (1,[(0,3,4),(0,0,2),(3,6,1)]))) (RN (RL (0,[(0,2,3),(2,3,4)])) (RL (0,[(2,0,3),(3,5,2)])))) (RN (RN (RL (3,[(0,0,2),(2,2,3)])) (RL (4,[(2,0,2)]))) (RN (RL (0,[(2,0,2)])) (RL (1,[(2,0,3),(3,5,2)]))))) (RN (RN (RN (RL (10,[])) (RL (2,[(0,2,4),(0,3,5)]))) (RN (RL (0,[(2,3,4)])) (RL (0,[(0,3,4),(1,0,5)])))) (RN (RN (RL (1,[(0,0,2)])) (RL (0,[(3,1,2),(2,3,4),(1,5,6)]))) (RN (RL (2,[(0,2,4),(0,3,5),(1,1,3)])) (RL (1,[(0,0,3),(1,0,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,2,3),(1,2,3)]))) (RL (3,[(2,2,3),(0,1,2)]))) (RN (RL (9,[(2,0,2)])) (RL (0,[(2,2,3),(3,2,3)])))) (RN (RN (RL (23,[])) (RL (0,[(0,1,2),(3,5,3)]))) (RN (RL (0,[(2,0,4)])) (RL (0,[(1,2,4),(0,5,3),(2,0,6)]))))) (RN (RN (RN (RL (6,[(1,1,3)])) (RL (1,[(1,0,2),(0,3,4),(2,5,6)]))) (RN (RL (0,[(0,3,4),(0,5,2)])) (RL (0,[(0,2,4),(3,2,4)])))) (RN (RN (RL (5,[(1,3,4)])) (RL (1,[(2,2,3),(0,2,4)]))) (RN (RL (0,[(0,2,4)])) (RL (0,[(3,2,4),(2,2,3)])))))) (RN (RN (RN (RN (RN (RL (19,[])) (RL (1,[(1,0,3),(0,3,4)]))) (RL (2,[(0,2,3)]))) (RN (RL (0,[(1,2,4),(2,2,3)])) (RL (1,[(0,0,3),(1,0,3),(3,5,6)])))) (RN (RN (RL (1,[(0,2,3)])) (RL (1,[(0,2,4),(1,0,3)]))) (RN (RL (0,[(0,0,3)])) (RL (0,[(0,3,4),(2,2,4)]))))) (RN (RN (RN (RL (9,[(1,1,3)])) (RL (5,[(0,1,4),(3,5,2)]))) (RN (RL (0,[(0,2,3),(1,5,0)])) (RL (0,[(3,2,4),(2,0,3),(1,5,6)])))) (RN (RN (RL (0,[(3,2,3)])) (RL (1,[(2,1,2),(3,5,0)]))) (RN (RL (0,[(3,2,3),(2,3,4)])) (RL (0,[(0,2,4),(2,3,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(1,2,4),(2,2,3),(2,5,6)]))) (RL (0,[(2,0,4),(3,5,2)]))) (RN (RL (3,[(0,1,2)])) (RL (0,[(0,0,3),(1,5,2)])))) (RN (RN (RL (4,[(0,2,3),(1,1,3)])) (RL (2,[(3,0,4),(1,1,3),(3,5,6)]))) (RN (RL (2,[(1,0,3)])) (RL (0,[(0,1,2),(2,3,4)]))))) (RN (RN (RN (RL (13,[])) (RL (1,[(0,3,4),(1,0,2),(0,6,1)]))) (RN (RL (0,[(0,0,2)])) (RL (1,[(0,0,3),(3,5,2)])))) (RN (RN (RL (2,[(0,2,4)])) (RL (0,[(2,3,4),(1,2,5)]))) (RN (RL (1,[(1,0,3),(0,5,2)])) (RL (0,[(3,2,4),(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,2,3),(3,5,4),(1,0,5)]))) (RL (1,[(0,3,4),(3,5,2),(0,0,2),(3,7,1)]))) (RN (RL (1,[(0,0,2),(0,2,3)])) (RL (0,[(0,1,3),(3,5,2)])))) (RN (RN (RL (2,[(1,1,3)])) (RL (0,[(0,3,4),(2,0,5)]))) (RN (RL (0,[(0,2,3)])) (RL (0,[(2,2,4),(3,2,4)]))))) (RN (RN (RN (RL (5,[(0,1,4)])) (RL (1,[(0,2,4),(0,0,2)]))) (RN (RL (1,[(2,1,2)])) (RL (0,[(0,0,4)])))) (RN (RN (RL (7,[(0,1,3),(3,5,0)])) (RL (0,[(2,1,2),(3,5,3)]))) (RN (RL (0,[(0,2,3),(0,3,4),(1,2,6)])) (RL (1,[(1,0,2),(0,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(3,0,2),(0,0,2)]))) (RL (1,[(0,3,4),(3,5,2),(1,0,3),(0,7,2)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,3),(3,5,2)])))) (RN (RN (RL (3,[(0,0,2),(3,4,1)])) (RL (6,[(1,1,3),(0,2,3)]))) (RN (RL (3,[(3,0,1)])) (RL (0,[(1,2,4),(0,5,3)]))))) (RN (RN (RN (RL (0,[])) (RL (2,[(2,2,3)]))) (RN (RL (3,[(0,1,2),(3,4,0)])) (RL (2,[(0,0,4),(3,5,2)])))) (RN (RN (RL (1,[(0,0,2),(3,5,1)])) (RL (1,[(0,2,4)]))) (RN (RL (0,[(3,2,4),(3,5,0)])) (RL (0,[(1,2,4),(0,1,4)])))))) (RN (RN (RN (RN (RN (RL (22,[])) (RL (0,[(0,2,3),(1,5,4),(2,0,5)]))) (RL (0,[(1,2,3),(2,5,4)]))) (RN (RL (4,[(3,2,3)])) (RL (1,[(0,2,3),(0,2,4)])))) (RN (RN (RL (3,[(2,0,2)])) (RL (6,[(2,0,2)]))) (RN (RL (2,[(3,0,3)])) (RL (0,[(3,2,4),(2,3,4)]))))) (RN (RN (RN (RL (6,[(2,2,3),(1,1,3)])) (RL (2,[(0,2,4),(2,3,5)]))) (RN (RL (0,[(2,2,4)])) (RL (3,[(2,1,3)])))) (RN (RN (RL (0,[(0,2,3),(0,3,4)])) (RL (1,[(0,3,4)]))) (RN (RL (1,[(0,3,4),(3,5,2)])) (RL (0,[(0,3,4),(2,3,4),(0,2,3)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(1,2,4),(0,2,3)]))) (RL (1,[(0,3,4),(3,5,2),(2,1,2)]))) (RN (RL (6,[(0,0,2)])) (RL (1,[(2,1,3)])))) (RN (RN (RL (3,[(0,0,2)])) (RL (2,[(0,2,4),(1,3,5)]))) (RN (RL (0,[(1,2,3),(0,5,0)])) (RL (2,[(1,0,3),(0,5,4)]))))) (RN (RN (RN (RL (7,[])) (RL (1,[(0,3,4),(2,0,2)]))) (RN (RL (1,[(0,0,1)])) (RL (0,[(0,3,4),(2,3,4)])))) (RN (RN (RL (1,[(2,2,3)])) (RL (1,[(0,2,4),(2,0,3)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(3,2,4),(3,5,3),(2,3,4)])))))) (RN (RN (RN (RN (RN (RL (20,[])) (RL (0,[(0,2,3),(3,5,4),(2,0,5)]))) (RL (1,[(1,0,3),(0,3,4),(3,6,2)]))) (RN (RL (0,[(0,2,3),(2,3,4),(1,2,6)])) (RL (0,[(0,1,3),(1,5,2)])))) (RN (RN (RL (5,[(1,3,4),(0,5,1)])) (RL (1,[(0,3,4),(0,0,1)]))) (RN (RL (2,[(0,2,4),(1,1,3)])) (RL (0,[(0,3,4),(1,2,4)]))))) (RN (RN (RN (RL (3,[(2,2,3)])) (RL (2,[(1,1,3),(2,2,3)]))) (RN (RL (1,[(0,0,2),(1,5,1)])) (RL (0,[(2,0,4),(1,5,2)])))) (RN (RN (RL (5,[(2,1,4)])) (RL (1,[(0,3,4),(2,1,2)]))) (RN (RL (4,[(1,1,3),(0,4,0)])) (RL (0,[(1,2,3),(0,5,1),(3,4,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,0,2),(0,0,2)]))) (RL (0,[(0,2,3),(3,2,3)]))) (RN (RL (7,[(1,2,4),(0,3,4)])) (RL (4,[(0,0,2)])))) (RN (RN (RL (4,[(0,2,3)])) (RL (1,[(0,3,4),(3,0,1)]))) (RN (RL (0,[(0,2,3),(1,2,3),(3,5,6)])) (RL (8,[(1,2,4),(2,0,4)]))))) (RN (RN (RN (RL (11,[(1,1,3)])) (RL (1,[(1,0,2)]))) (RN (RL (1,[(0,1,2)])) (RL (1,[(2,3,4),(3,5,2),(0,2,3)])))) (RN (RN (RL (3,[(2,1,2)])) (RL (0,[(0,0,1),(3,5,2)]))) (RN (RL (0,[(3,2,4)])) (RL (0,[(3,2,4),(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (17,[])) (RL (0,[(0,2,3),(1,4,5)]))) (RL (0,[(2,2,3),(1,5,4)]))) (RN (RL (0,[(0,2,4),(1,2,4)])) (RL (1,[(1,2,3)])))) (RN (RN (RL (4,[(1,0,2)])) (RL (1,[(0,3,4),(2,2,3)]))) (RN (RL (1,[(0,1,2),(3,5,0)])) (RL (0,[(3,2,4),(1,5,0)]))))) (RN (RN (RN (RL (1,[])) (RL (4,[(3,0,2)]))) (RN (RL (3,[(0,0,2),(1,4,1)])) (RL (2,[(3,0,3),(3,5,4)])))) (RN (RN (RL (3,[(0,0,1)])) (RL (1,[(0,3,4),(0,1,2)]))) (RN (RL (2,[(1,0,4),(0,3,4),(1,1,3)])) (RL (0,[(1,2,4),(0,2,3),(2,5,6)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(2,2,3),(3,5,4)]))) (RL (5,[(1,3,4),(3,5,1)]))) (RN (RL (0,[(3,2,3),(0,3,4)])) (RL (0,[(2,2,3)])))) (RN (RN (RL (5,[(2,1,3)])) (RL (0,[(2,2,4),(3,5,3)]))) (RN (RL (0,[(2,1,2),(3,5,3),(2,3,4)])) (RL (0,[(0,3,4),(1,2,4),(0,6,3)]))))) (RN (RN (RN (RL (2,[])) (RL (1,[(1,0,2),(0,5,1)]))) (RN (RL (0,[(0,3,4),(1,2,5)])) (RL (0,[(3,2,3),(0,3,4),(1,2,6)])))) (RN (RN (RL (8,[(1,2,4)])) (RL (1,[(2,2,3),(2,4,5)]))) (RN (RL (6,[(0,2,3)])) (RL (0,[(3,2,4),(0,2,3),(3,6,0)])))))) (RN (RN (RN (RN (RN (RL (21,[])) (RL (5,[(0,1,4),(1,5,2)]))) (RL (3,[(0,0,2),(3,4,1),(2,2,3)]))) (RN (RL (1,[(0,0,3),(2,2,3)])) (RL (1,[(3,0,2),(0,2,4)])))) (RN (RN (RL (0,[(0,2,3),(3,5,0)])) (RL (1,[(1,0,3),(0,2,4),(2,5,6)]))) (RN (RL (1,[(0,0,2),(2,2,3)])) (RL (0,[(3,2,4),(0,0,3)]))))) (RN (RN (RN (RL (12,[(1,0,2)])) (RL (2,[(1,1,3),(0,2,3)]))) (RN (RL (7,[(0,3,4)])) (RL (0,[(3,2,3),(0,1,3)])))) (RN (RN (RL (0,[(3,2,4),(3,5,3)])) (RL (1,[(0,3,4),(2,1,2),(1,5,6)]))) (RN (RL (1,[(0,3,4),(0,0,2)])) (RL (0,[(0,3,4),(0,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,2,4),(2,3,4),(3,6,1)]))) (RL (1,[(0,3,4),(3,5,2),(0,1,2)]))) (RN (RL (0,[(0,3,4)])) (RL (0,[(0,2,4),(1,2,4),(3,5,6)])))) (RN (RN (RL (6,[(2,2,3)])) (RL (1,[(3,0,1)]))) (RN (RL (1,[(3,0,2)])) (RL (0,[(1,2,4)]))))) (RN (RN (RN (RL (4,[(1,1,3)])) (RL (2,[(0,2,3),(1,5,0)]))) (RN (RL (1,[(1,0,3)])) (RL (0,[(0,2,4),(3,5,3),(0,3,4)])))) (RN (RN (RL (4,[(1,2,3)])) (RL (13,[(3,1,3)]))) (RN (RL (0,[(1,2,4),(0,5,3),(2,1,4)])) (RL (0,[(1,2,3),(0,5,4)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(2,1,2),(0,3,4)]))) (RL (1,[(2,0,2),(0,3,4),(1,5,6)]))) (RN (RL (0,[(2,3,4),(3,5,2)])) (RL (0,[(0,3,4),(2,3,4),(1,6,2)])))) (RN (RN (RL (5,[(2,1,3),(1,5,4)])) (RL (1,[(2,0,3)]))) (RN (RL (0,[(3,2,4),(0,0,3),(3,6,2)])) (RL (2,[(3,0,4),(1,5,1)]))))) (RN (RN (RN (RL (4,[(1,1,3),(2,2,3)])) (RL (2,[(0,2,4),(3,3,5),(1,1,3)]))) (RN (RL (8,[(0,0,3),(1,2,4)])) (RL (0,[(3,1,2),(3,5,4),(2,3,6)])))) (RN (RN (RL (0,[(2,3,4),(0,5,2)])) (RL (1,[(0,3,4),(1,0,3),(0,6,2)]))) (RN (RL (2,[(1,0,4),(1,1,3)])) (RL (0,[(0,2,3),(0,3,4),(2,3,4),(1,7,2)]))))))))))
def stop_t : Tabs := (272,85,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (15,7)) (RL (15,46))) (RL (34,48))) (RN (RN (RL (15,14)) (RL (41,18))) (RL (52,48)))) (RN (RN (RN (RL (49,33)) (RL (13,14))) (RL (38,39))) (RN (RL (44,14)) (RL (41,24))))) (RN (RN (RN (RN (RL (13,12)) (RL (51,48))) (RL (45,47))) (RN (RN (RL (44,46)) (RL (23,63))) (RL (34,42)))) (RN (RN (RN (RL (21,17)) (RL (51,18))) (RL (52,22))) (RN (RL (38,36)) (RL (49,59)))))) (RN (RN (RN (RN (RN (RL (13,9)) (RL (38,2))) (RL (54,46))) (RN (RN (RL (44,36)) (RL (60,28))) (RL (57,56)))) (RN (RN (RN (RL (15,47)) (RL (44,7))) (RL (51,59))) (RN (RL (34,36)) (RL (41,8))))) (RN (RN (RN (RN (RL (41,33)) (RL (13,4))) (RL (50,48))) (RN (RL (52,36)) (RL (49,25)))) (RN (RN (RN (RL (21,5)) (RL (55,63))) (RL (23,22))) (RN (RL (15,11)) (RL (13,43))))))) (RN (RN (RN (RN (RN (RN (RL (34,2)) (RL (23,19))) (RL (57,59))) (RN (RN (RL (21,7)) (RL (60,30))) (RL (49,17)))) (RN (RN (RN (RL (34,35)) (RL (13,8))) (RL (13,11))) (RN (RL (50,58)) (RL (52,28))))) (RN (RN (RN (RN (RL (34,32)) (RL (21,28))) (RL (51,35))) (RN (RL (44,12)) (RL (13,5)))) (RN (RN (RN (RL (41,40)) (RL (31,30))) (RL (52,20))) (RN (RL (23,7)) (RL (52,30)))))) (RN (RN (RN (RN (RN (RL (41,43)) (RL (34,6))) (RL (38,6))) (RN (RN (RL (21,20)) (RL (38,7))) (RL (13,7)))) (RN (RN (RN (RL (50,42)) (RL (41,1))) (RL (38,35))) (RN (RL (51,43)) (RL (34,0))))) (RN (RN (RN (RN (RL (44,40)) (RL (49,48))) (RL (34,3))) (RN (RL (51,19)) (RL (15,12)))) (RN (RN (RN (RL (41,9)) (RL (55,47))) (RL (15,5))) (RN (RL (34,40)) (RL (34,33)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w10,w14,w0,w45,w6],[4,6,36,10,5,3,7,21,27,1,39]),([w10,w0,w72,w1,w6],[5,10,4,6,3,7,1,21,37,27]),([w49,w10,w0,w23,w6],[4,10,5,7,1,25,27]),([w49,w65,w0,w6,w3],[5,10,7,1,21,3,27,2]),([w10,w7,w18,w1,w6],[2,37,3,1,7,6,5,10,14,98]),([w20,w11,w7,w51,w1],[4,29,2,10,11,5,36,93,95]),([w10,w68,w0,w1,w6],[6,17,4,3,2,19,14,1,37,29,7]),([w26,w0,w9,w74,w3],[5,6,12,2,4,8,3,17,18,11,40,63]),([w10,w69,w0,w1,w6],[6,11,5,4,19,14,7,37,2])]
noncomputable def stop_G4x1:=[([w10,w12,w14,w0,w6],[4,36,7,19,6,14,5,27,17,32,86]),([w7,w51,w8,w1,w2],[6,3,4,10,14,5,13,44,27,94,93]),([w35,w10,w12,w1,w6],[4,19,3,2,7,6,5,17,14,37,27,32]),([w10,w26,w14,w0,w6],[4,36,6,17,7,14,1,27,19,86]),([w10,w14,w0,w13,w6],[4,3,7,36,6,10,17,21,29,1,5,39]),([w10,w7,w0,w4,w74],[2,6,28,3,11,17,4,10,63,5,8,42,99])]
noncomputable def stop_D4:=(BN (BL stop_G4x0) (BL stop_G4x1))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1))
noncomputable def stop_G5x0:=[([w10,w7,w0,w13,w1,w6],[2,3,1,37,8,19,7,21,6,10,11,5,0]),([w22,w10,w0,w13,w1,w6],[8,7,3,1,2,19,4,24,17,21,6,14,0]),([w10,w0,w23,w1,w6],[5,10,12,11,6,3,1,7,25,8,4,19,220,116,0]),([w22,w10,w12,w0,w1,w6],[8,7,3,1,4,2,6,19,24,5,10,27,32,0]),([w7,w0,w8,w1,w25,w6],[3,1,4,28,2,35,7,5,117,21,19,98]),([w82,w0,w8,w1,w25,w6],[24,8,7,21,3,1,14,98,19,2,100]),([w26,w0,w9,w37,w6,w3],[5,6,2,8,12,19,4,3,15,17,27,32,11,40,1,63,0]),([w10,w0,w19,w1,w6,w3],[1,3,8,12,11,7,10,6,87,21,37,65,116]),([w10,w60,w0,w4,w1,w6],[2,1,29,7,5,99,36,98,4,17,19,95,97,86]),([w0,w71,w13,w1,w6,w3],[3,7,22,12,10,17,2,1,6,14,21,37,29,39,86])]
noncomputable def stop_G5x1:=[([w10,w0,w72,w1,w2,w5],[4,5,6,18,10,3,1,13,21,34,20,27,33,90,89,87,0]),([w49,w10,w0,w23,w2,w5],[25,10,18,5,1,34,13,3,6,27,20,32,33,92,0]),([w0,w51,w4,w1,w24,w3],[6,10,8,12,2,4,55,3,97,27,94,91,93]),([w49,w0,w9,w23,w6,w3],[10,17,4,7,18,3,8,42,27,6,1,25,2,0]),([w7,w9,w19,w1,w6,w3],[3,4,7,17,6,18,12,65,14,44,10,11,42,1,25,8]),([w26,w0,w4,w74,w2,w3],[5,31,28,22,2,17,12,4,6,86,40,88,0]),([w20,w11,w7,w18,w1,w6],[2,1,9,4,11,5,14,36,37,6,10,109,98,95,0]),([w0,w44,w23,w1,w6,w3],[5,4,10,3,1,7,6,116,17,25,8]),([w10,w14,w7,w0,w4,w6],[36,6,28,7,19,3,8,4,27,1,10,17,5,98,0])]
noncomputable def stop_G5x2:=[([w69,w0,w9,w1,w6,w3],[5,6,2,12,19,14,37,18,7,36,86,1,0]),([w0,w9,w72,w1,w6,w3],[5,6,3,2,10,4,22,7,18,12,21,42,1,27,0]),([w7,w51,w4,w1,w2,w3],[6,3,5,12,4,2,10,14,44,11,27,13,36,94,93,97,0]),([w68,w0,w9,w1,w6,w3],[6,3,14,2,17,19,12,18,4,29,42,1,7,36,86,0]),([w10,w14,w0,w45,w2,w5],[6,2,10,3,9,5,19,34,13,21,27,20,32,39,90,0]),([w10,w26,w7,w0,w1,w6],[4,3,2,1,7,17,6,8,11,5,27,14,63,19,0]),([w10,w7,w0,w8,w1,w6],[12,3,1,6,28,7,5,4,120,65,19,27,32,116,86,95]),([w7,w18,w9,w1,w6,w3],[3,4,18,7,6,5,12,2,10,14,11,42,1,36,98,0])]
noncomputable def stop_G5x3:=[([w49,w65,w0,w2,w5,w3],[5,18,10,1,7,9,21,3,27,2,20,0]),([w10,w7,w18,w1,w2,w5],[4,3,9,1,14,6,18,5,10,33,13,90,98,89,0]),([w14,w0,w9,w45,w6,w3],[10,31,2,5,22,3,7,15,4,17,21,1,0]),([w7,w43,w19,w1,w6,w3],[3,7,1,6,5,4,12,8,14,44,10,24,21,37,53,65]),([w10,w0,w18,w1,w6,w3],[1,3,12,11,37,19,8,6,7,14,27,98,87,0])]
noncomputable def stop_G5x4:=[([w12,w0,w71,w1,w6,w3],[12,3,11,2,19,6,14,8,1,17,27,32,7,86]),([w10,w69,w0,w1,w2,w5],[4,5,11,39,7,9,14,1,18,20,94,0]),([w29,w10,w12,w0,w1,w6],[7,14,6,5,1,4,37,29,36,3,2,17,32,19,86,0]),([w10,w0,w33,w1,w6],[5,2,37,3,1,6,11,14,7,8,19,87]),([w20,w11,w0,w51,w1,w3],[10,3,6,12,8,11,97,94,35,2,16,87,100,93,0]),([w10,w68,w0,w1,w2,w5],[4,6,3,14,19,18,17,1,23,13,29,90,0]),([w10,w12,w7,w0,w1,w6],[4,3,2,1,7,8,6,19,17,27,32,14,11,0]),([w12,w0,w89,w1,w6,w3],[12,11,2,19,29,5,39,14,7,17,86,1]),([w86,w10,w0,w8,w1,w6],[3,1,11,6,7,8,5,95,19,116,100,86,120])]
noncomputable def stop_G5x5:=[([w83,w49,w0,w4,w6,w3],[5,10,4,1,3,16,94,116,6,18,252]),([w12,w14,w0,w9,w6,w3],[24,3,12,2,7,4,19,6,27,17,32,14,5,42,11,1,0]),([w10,w26,w14,w0,w2,w5],[2,5,7,6,13,34,9,20,27,17,32,33,14,87,90,0]),([w35,w10,w12,w1,w2,w5],[4,18,3,1,2,14,20,6,13,17,34,27,32,33,90,0]),([w7,w0,w9,w4,w74,w3],[3,28,6,12,7,17,2,10,11,5,8,40,4,22,98,89,0]),([w10,w15,w0,w8,w1,w6],[12,3,1,6,11,8,19,100,7,95]),([w10,w7,w0,w45,w1,w6],[2,3,1,37,6,7,17,19,21,10,11,5,8,27,86,0]),([w0,w8,w1,w25,w100,w6],[21,19,3,2,14,1,8,98,4,7,12,117,269,87]),([w14,w0,w61,w4,w2,w3],[10,5,6,3,2,28,15,16,4,27,11,1,101,86]),([w35,w12,w9,w1,w6,w3],[3,24,36,4,19,12,7,6,17,37,14,5,27,32,1,0]),([w85,w10,w0,w8,w1,w6],[6,11,3,1,8,19,12,95,5,7]),([w7,w18,w8,w1,w2,w6],[2,37,3,14,5,9,13,10,98,1,95,88,94,109,0])]
noncomputable def stop_G5x6:=[([w15,w0,w8,w1,w25,w6],[3,1,21,12,8,19,4,38,100,95]),([w7,w18,w48,w1,w6,w3],[3,4,18,7,6,5,12,2,10,14,11,37,1,36,98,0]),([w10,w0,w33,w1,w6,w3],[5,1,7,14,3,8,4,12,19,86]),([w11,w0,w51,w1,w24,w3],[10,3,8,6,12,2,24,97,55,94,11,100,88,93]),([w10,w12,w14,w0,w2,w5],[2,1,18,13,34,6,14,20,27,17,32,33,87,90,0]),([w11,w7,w51,w1,w2,w3],[3,5,12,6,4,10,36,14,29,44,11,13,2,94,93,0]),([w10,w12,w0,w30,w1,w6],[4,19,6,5,7,37,29,2,14,17,32,11,8,0]),([w26,w14,w0,w9,w6,w3],[5,6,2,31,12,7,17,14,15,4,32,24,36,19,1,86,0])]
noncomputable def stop_G5x7:=[([w15,w43,w19,w1,w6,w3],[3,1,8,10,6,5,7,12,37,25,21,53,11,87]),([w0,w51,w8,w1,w2,w3],[10,8,12,6,16,13,100,27,55,88,92,97,93,87,0]),([w10,w14,w0,w13,w2,w5],[4,3,18,19,23,6,2,10,17,13,21,29,5,32,90,0]),([w10,w14,w0,w4,w6],[120,5,10,1,3,19,16,6,2,8,225,27,98,224,0]),([w11,w10,w7,w0,w1,w6],[3,1,7,5,11,6,2,95,4,29,19,120,86,0]),([w35,w10,w0,w4,w1,w6],[19,2,6,3,1,24,41,99,4,36,27,98,86,0])]
noncomputable def stop_G5x8:=[([w10,w7,w0,w4,w37,w6],[2,6,28,1,17,7,8,11,4,44,63,5,3,19,27,99,0]),([w128,w0,w19,w1,w6,w3],[3,19,1,8,24,25,86,7]),([w65,w0,w23,w1,w6,w3],[5,10,1,7,3,8,4,37,21,11,155,0]),([w10,w0,w23,w1,w6,w3],[5,10,1,7,3,8,6,4,21,25,27,11]),([w65,w10,w0,w1,w6,w3],[5,10,3,1,7,8,4,6,27,25,217]),([w14,w0,w9,w13,w6,w3],[3,2,10,17,22,6,4,7,42,29,18,5,21,1,39,0]),([w16,w7,w0,w4,w74,w3],[3,12,21,28,22,4,2,7,8,6,10,11,40,5,89])]
noncomputable def stop_D5:=(BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BN (BL stop_G5x3) (BL stop_G5x4)))) (BN (BN (BL stop_G5x5) (BL stop_G5x6)) (BN (BL stop_G5x7) (BL stop_G5x8))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LL stop_B stop_W stop_I4 stop_C5x4)))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x5) (LL stop_B stop_W stop_I4 stop_C5x6)) (LN (LL stop_B stop_W stop_I4 stop_C5x7) (LL stop_B stop_W stop_I4 stop_C5x8))))
noncomputable def stop_G6x0:=[([w10,w7,w0,w4,w1,w6],[2,3,1,6,7,5,11,28,22,8,214,17,29,95,19,31,120,86,126,0]),([w16,w7,w0,w8,w1,w6,w3],[28,3,15,38,4,35,21,8,25,5,117,16,19,2,95,106,0]),([w67,w7,w19,w1,w2,w5,w3],[3,9,4,53,6,18,5,10,25,40,13,1,34,14,44,24,39,12,87]),([w20,w11,w7,w0,w4,w1,w6],[28,3,1,9,5,22,36,8,17,98,109,87,60,42,97,112,126,88]),([w49,w0,w4,w23,w2,w6,w3],[10,5,4,3,15,12,22,106,94,13,1,58,181,99,0]),([w21,w0,w61,w4,w1,w2,w3],[37,2,6,11,28,35,8,10,14,5,101,92,3,44,16,86,87]),([w7,w0,w61,w4,w1,w2,w3],[4,3,12,15,6,2,28,22,5,10,11,8,40,27,13,94,88,248,93,0]),([w22,w0,w61,w4,w1,w2,w3],[15,8,6,12,13,4,2,22,114,88,5,87,86,93]),([w7,w4,w19,w1,w2,w6,w3],[4,3,12,23,40,22,9,10,5,14,44,11,6,42,8,13,1,87,95,89,0]),([w64,w7,w0,w8,w1,w6,w3],[1,3,38,5,28,35,4,21,8,117,16,19,95,245,126,0]),([w49,w0,w9,w23,w2,w5,w3],[10,18,17,3,34,19,9,6,52,92,42,13,20,4,25,32,0]),([w7,w9,w19,w1,w2,w5,w3],[3,9,17,39,10,65,40,18,4,7,14,44,34,13,89,94,88,87,0])]
noncomputable def stop_G6x1:=[([w22,w10,w0,w4,w1,w6],[3,1,6,19,2,14,8,11,41,95,29,7,230,31,24,5,97,36,86,112,99,100,0]),([w0,w89,w4,w1,w6,w3],[116,95,5,1,6,10,16,12,19,99,2,29,273,100,91,0]),([w181,w0,w4,w2,w101,w3],[113,97,2,6,16,10,14,100,4,12,1,101]),([w0,w44,w23,w1,w2,w5,w3],[5,9,4,3,1,10,7,15,6,8,20,21,18,25,27,134,88,92,0]),([w0,w109,w4,w37,w2,w5,w3],[5,8,11,9,7,31,22,38,6,20,94,2,32,28,15,88,92,86,91]),([w10,w26,w7,w0,w1,w2,w5],[4,3,7,9,5,1,6,15,8,20,88,11,17,27,33,14,63,0]),([w10,w7,w0,w8,w1,w2,w5],[18,3,6,1,5,9,95,123,4,65,20,27,32,33,125,87,88,89,0]),([w11,w7,w0,w8,w1,w2,w6],[3,5,25,2,12,9,8,98,87,45,109,40,20,36,13,90,1,126,89,0]),([w0,w71,w4,w1,w6,w3],[95,17,3,1,6,12,14,19,2,11,29,7,229,8,31,22,91,96,98,0])]
noncomputable def stop_G6x2:=[([w125,w0,w4,w1,w6,w3],[12,4,8,19,22,17,2,1,3,10,86,21,9,35,24,257,155,91]),([w7,w0,w8,w1,w2,w25,w5],[3,9,4,1,2,18,5,118,20,98,87,21,34,90,89,0]),([w11,w7,w0,w48,w1,w6,w3],[3,18,5,7,28,6,12,2,95,4,29,45,11,19,1,98,120,86,0]),([w82,w0,w8,w1,w2,w25,w5],[24,21,8,13,18,1,23,7,14,98,89,0]),([w10,w12,w7,w0,w1,w2,w5],[4,3,1,9,6,11,20,18,8,5,88,17,27,32,33,14,13,89,86,0]),([w86,w10,w0,w8,w1,w2,w5],[3,9,1,11,6,18,7,5,8,20,95,33,125,89,86,123,0]),([w29,w10,w12,w0,w1,w2,w5],[18,1,14,29,20,9,7,4,36,3,17,27,32,33,94,86,99,88,0]),([w10,w0,w33,w1,w2,w5],[87,20,14,3,8,9,1,18,6,4,11,86,90,23,0]),([w11,w0,w61,w1,w2,w3],[87,5,14,6,2,3,8,28,18,11,4,29,86,88,1,93]),([w57,w7,w0,w4,w1,w6,w3],[3,7,1,5,2,12,22,17,31,98,117,86,24,19,95]),([w124,w0,w4,w1,w6,w3],[98,16,19,117,5,21,1,12,139,4,2,100,96]),([w11,w0,w51,w1,w2,w3],[100,8,12,2,18,6,13,10,11,14,35,97,29,16,41,93,104,0])]
noncomputable def stop_G6x3:=[([w7,w0,w9,w13,w1,w6,w3],[3,18,4,8,19,12,2,7,22,10,11,5,40,17,21,42,1,211,0]),([w22,w0,w9,w13,w1,w6,w3],[8,7,3,4,18,19,2,12,22,17,11,14,10,81,21,42,1,86,0]),([w0,w9,w23,w1,w6,w3],[5,8,10,12,19,6,22,7,37,3,127,106,18,277,114,21,1,0]),([w22,w12,w0,w9,w1,w6,w3],[8,4,7,3,18,6,12,22,19,5,11,10,27,32,2,14,57,42,1,86,0]),([w26,w0,w4,w37,w2,w6,w3],[5,31,22,2,28,30,8,17,12,9,6,40,4,1,88,0])]
noncomputable def stop_G6x4:=[([w83,w0,w4,w23,w1,w6,w3],[5,10,4,1,9,3,116,12,42,25,8,155,87,0]),([w20,w0,w4,w23,w1,w6,w3],[5,10,4,1,9,3,12,116,58,42,25,8,86,315,0]),([w0,w33,w9,w1,w6,w3],[87,17,14,8,3,19,12,18,37,6,2,29,7,36,114,1,0]),([w26,w0,w9,w37,w2,w5,w3],[5,6,2,8,9,7,31,4,20,13,22,32,33,40,1,34,63,15,88,92,0]),([w7,w0,w43,w8,w1,w6,w3],[3,1,5,7,6,28,35,95,16,19,4,53,27,32,2,120,86,127,206,0]),([w20,w11,w7,w0,w1,w6],[107,4,3,29,28,1,9,126,11,109,36,5,8,87,0]),([w7,w0,w44,w4,w1,w6,w3],[3,1,7,28,5,22,12,31,17,120,116,19,60,86,97,95,112]),([w10,w0,w19,w1,w2,w5,w3],[3,18,1,8,23,4,11,10,86,21,65,13,95,87,88,134,0]),([w0,w18,w4,w1,w24,w6,w3],[4,3,14,2,55,12,9,98,42,35,7,97,88,86,99,91,133,0])]
noncomputable def stop_G6x5:=[([w60,w0,w9,w4,w1,w6,w3],[16,36,15,28,29,35,7,5,99,100,17,19,4,1,32,86,0]),([w0,w71,w13,w1,w2,w5,w3],[18,3,19,22,23,10,17,2,4,6,13,14,21,29,32,92,86,0]),([w10,w0,w8,w1,w6,w3],[120,5,1,10,3,87,8,29,12,19,32,11,100,0])]
noncomputable def stop_G6x6:=[([w68,w0,w9,w1,w2,w5,w3],[6,14,23,2,13,4,19,17,22,18,3,34,89,90,92,91,0]),([w22,w10,w0,w13,w1,w2,w5],[8,13,18,1,19,23,21,10,24,17,6,14,88,102,0]),([w10,w0,w23,w1,w2,w5],[125,10,9,7,6,5,4,18,3,25,11,19,23,220,8,13,127,0]),([w22,w10,w12,w0,w1,w2,w5],[8,18,1,13,19,23,6,14,24,5,10,27,32,33,102,88,0]),([w69,w0,w4,w1,w2,w6,w3],[5,2,4,16,15,12,14,9,37,35,36,99,86,17,20,30,1,91,88,0]),([w68,w0,w4,w1,w2,w6,w3],[8,17,4,22,2,9,28,14,15,13,107,42,1,86,91,89,0]),([w29,w0,w61,w4,w1,w2,w3],[10,5,15,28,6,16,8,2,4,35,101,3,11,27,67,87,114,86]),([w69,w0,w9,w1,w2,w5,w3],[14,2,8,18,20,4,7,9,16,99,1,34,19,36,88,87,94,0])]
noncomputable def stop_G6x7:=[([w7,w18,w4,w1,w2,w6,w3],[4,3,5,12,9,2,14,97,10,98,42,13,36,1,95,88,94,109,89,0]),([w10,w7,w0,w13,w1,w2,w5],[4,3,9,19,23,8,1,11,88,21,6,34,10,5,13,86,0]),([w0,w8,w23,w1,w2,w6,w3],[5,10,3,18,38,4,25,13,113,8,1,62,127,114,86,87,181]),([w12,w21,w0,w9,w1,w6,w3],[11,2,12,37,7,18,6,8,19,211,32,5,3,1,114]),([w12,w7,w0,w9,w1,w6,w3],[3,12,18,4,22,2,7,6,8,19,17,27,32,14,11,42,1,114,106,0]),([w29,w12,w0,w9,w1,w6,w3],[14,29,4,7,5,18,24,8,12,3,11,17,32,2,19,37,1,67,86,99,0]),([w14,w7,w0,w9,w4,w6,w3],[8,7,31,6,28,15,5,12,2,10,24,17,19,40,4,1,32,22,98,0]),([w7,w18,w9,w1,w2,w5,w3],[3,9,6,4,7,18,52,5,14,2,10,33,34,36,88,89,94,92,0]),([w123,w0,w4,w1,w6,w3],[98,7,117,132,2,21,35,4,19,47,25,96,97])]
noncomputable def stop_G6x8:=[([w0,w9,w72,w1,w2,w5,w3],[5,6,2,13,18,10,4,7,22,9,20,21,34,3,90,89,92,91,0]),([w10,w60,w0,w4,w1,w2,w5],[2,15,29,7,5,1,9,99,94,4,98,17,20,33,86,0]),([w0,w8,w1,w25,w6,w3],[87,10,117,1,8,3,14,21,19,5,12,4,38,100,98,0]),([w16,w60,w0,w4,w1,w6,w3],[16,36,15,8,5,28,21,35,4,7,30,3,74,19,95,124]),([w0,w4,w72,w1,w2,w6,w3],[5,10,4,3,22,2,12,15,9,6,42,13,1,86,89,128,137,91,0]),([w16,w14,w7,w0,w4,w6,w3],[30,7,3,35,21,28,4,22,2,5,6,8,10,24,19,40,98])]
noncomputable def stop_G6x9:=[([w85,w10,w0,w4,w1,w6,w3],[6,3,1,19,8,5,11,95,12,24,17,27,7,86,116,112,97,100,0]),([w14,w0,w9,w45,w2,w5,w3],[10,3,9,2,5,19,34,6,22,15,13,20,21,1,4,32,90,92,0]),([w7,w43,w19,w1,w2,w5,w3],[3,9,1,10,6,18,5,7,4,8,14,44,24,21,26,34,65,39,90,0]),([w7,w8,w19,w1,w2,w6,w3],[3,12,18,38,5,4,10,8,25,14,44,16,6,37,40,23,13,1,62,87,95,0]),([w20,w11,w7,w18,w1,w2,w5],[3,9,4,2,1,18,5,14,20,90,75,10,98,13,89,93,0]),([w10,w0,w18,w1,w2,w5,w3],[3,19,18,4,11,14,8,1,23,13,87,27,33,95,98,88,99,0]),([w10,w15,w0,w4,w1,w6,w3],[3,1,6,19,8,12,17,11,97,24,5,27,7,95,86,116,112,0]),([w20,w11,w0,w18,w1,w6,w3],[1,3,12,14,9,8,11,4,113,100,16,98,87,109,0]),([w14,w0,w4,w45,w2,w6,w3],[10,5,31,2,22,13,9,12,30,15,4,6,1,99,124,0]),([w0,w18,w48,w1,w6,w3],[100,2,12,8,19,3,6,11,14,7,37,133,98,27,32,1,18,86,0]),([w20,w0,w18,w48,w1,w5,w3],[3,18,14,11,4,19,8,23,7,87,95,26,75,27,33,1,13,98,97,88,99])]
noncomputable def stop_G6x10:=[([w12,w0,w89,w1,w2,w5,w3],[1,11,4,18,2,42,29,14,20,9,39,7,17,32,88,92,0]),([w10,w14,w7,w0,w4,w2,w5],[6,2,9,7,8,5,1,15,3,20,94,4,27,10,17,33,98,0]),([w7,w0,w9,w8,w1,w6,w3],[3,28,18,6,7,5,12,95,16,19,4,42,1,25,27,32,2,106,120,86,0]),([w29,w10,w0,w4,w1,w6],[116,95,5,1,6,10,16,215,29,11,3,99,2,19,98,86,0]),([w0,w4,w1,w25,w100,w6,w3],[21,19,3,1,2,8,14,97,98,4,7,12,133,100,86,117,269,91,0]),([w12,w0,w71,w1,w2,w5,w3],[3,1,11,18,2,6,14,23,8,19,13,17,27,32,33,88,102,0]),([w26,w7,w0,w9,w1,w6,w3],[3,6,12,15,37,2,5,7,8,114,17,27,32,14,19,40,1,0]),([w57,w11,w0,w1,w6,w3],[98,7,87,10,2,4,21,5,8,3,24,42,12,19,1,95]),([w15,w0,w4,w1,w25,w6,w3],[8,1,19,21,3,12,4,97,2,5,77,24,7,95,0]),([w10,w0,w13,w1,w6,w3],[116,10,7,17,6,1,3,8,12,11,19,4,87,223,21,0]),([w10,w12,w0,w1,w6,w3],[87,5,14,3,8,1,6,7,12,37,11,29,19,17,111,138,0]),([w11,w0,w44,w1,w6,w3],[87,116,14,7,17,8,3,1,12,19,60,11,6,4,97,100])]
noncomputable def stop_G6x11:=[([w14,w0,w9,w13,w2,w5,w3],[18,13,2,10,17,6,19,4,23,22,29,5,21,1,34,32,87,90,0]),([w16,w14,w0,w4,w6,w3],[117,5,30,10,19,2,8,16,35,21,124,3,4,28,99,98]),([w14,w0,w109,w4,w2,w5,w3],[14,3,2,9,7,6,20,38,16,15,94,27,11,24,32,28,88,92,86,99]),([w15,w0,w9,w8,w1,w6,w3],[8,12,19,6,3,18,100,22,5,42,1,16,27,7,95,97,0]),([w10,w0,w8,w1,w6],[87,10,12,5,1,11,3,6,8,7,35,95,120,116,19,100,0]),([w14,w0,w4,w13,w2,w6,w3],[8,16,9,12,2,3,23,4,10,22,17,42,73,5,6,30,1,86,242,124,0]),([w65,w0,w23,w1,w2,w5,w3],[5,18,10,3,1,7,9,8,4,20,21,11,177,92,0]),([w7,w0,w4,w1,w25,w6,w3],[3,1,21,7,5,28,35,2,117,24,17,19,36,22,98,95,86,0]),([w133,w0,w4,w1,w6,w3],[114,8,16,95,17,19,11,6,7,12,234,14,31,1,29,15,97,98]),([w82,w0,w4,w1,w25,w6,w3],[8,7,21,3,1,2,14,24,4,12,98,19,6,97,86,0])]
noncomputable def stop_G6x12:=[([w0,w4,w1,w168,w6,w3],[100,98,14,7,16,117,2,35,21,10,96]),([w0,w18,w9,w1,w6,w3],[97,2,12,8,19,11,6,14,37,7,133,3,98,27,1,18,91,86,0]),([w65,w10,w0,w1,w2,w5,w3],[5,3,1,9,10,7,18,8,6,27,25,20,217,0]),([w12,w0,w9,w30,w1,w6,w3],[12,19,29,5,37,39,24,7,2,14,17,1,8,11,68,3,114,0]),([w7,w18,w8,w1,w2,w5],[94,2,26,3,18,1,20,34,14,5,38,243,10,88,92,341,0]),([w57,w15,w0,w4,w1,w6,w3],[3,7,5,1,24,17,31,8,16,19,98,86,2,57,95]),([w0,w18,w8,w1,w2,w6,w3],[8,14,12,18,4,16,113,38,3,100,1,55,87,98,181,133,0])]
noncomputable def stop_G6x13:=[([w10,w0,w23,w1,w2,w5,w3],[5,18,10,3,1,7,9,8,6,21,4,25,20,27,11,0]),([w35,w0,w9,w4,w1,w6,w3],[2,31,19,6,28,16,7,12,41,3,99,4,1,32,36,100,86,0]),([w0,w43,w19,w1,w6,w3],[8,87,3,25,24,19,1,12,10,37,41,7,21,53,11,98,99,95,127,0]),([w10,w12,w0,w30,w1,w2,w5],[4,1,23,29,5,39,11,13,18,14,3,92,17,32,20,8,88,86,0]),([w20,w11,w7,w0,w48,w1,w5],[3,18,7,5,6,9,1,95,126,26,75,29,98,123,87,94]),([w16,w35,w0,w4,w1,w6,w3],[30,16,3,2,19,12,21,4,8,28,35,7,99]),([w0,w44,w13,w1,w6,w3],[87,116,10,17,19,8,3,1,22,4,11,12,21,6,7,0]),([w0,w4,w159,w1,w6,w3],[87,116,9,10,8,3,22,1,17,11,4,19,27,96]),([w129,w0,w4,w1,w6,w3],[87,107,31,1,11,12,7,3,16,17,6,21,35,10]),([w7,w0,w9,w4,w37,w6,w3],[6,15,28,8,12,2,17,7,3,44,11,5,19,40,4,1,27,32,22,98,99,0]),([w128,w0,w19,w1,w2,w5,w3],[24,25,3,18,1,8,23,86,87,13,0])]
noncomputable def stop_G6x14:=[([w14,w142,w0,w4,w2,w5,w3],[5,13,7,9,16,30,2,21,99,1,17,20,28,98,87,94,88]),([w11,w7,w0,w1,w80,w6,w3],[7,3,18,5,12,4,21,36,117,25,11,20,19,13,2,98,126,95]),([w64,w15,w0,w8,w1,w6,w3],[1,3,38,5,8,12,21,4,19,100,35,25,16,81,11,95,0]),([w0,w213,w4,w1,w2,w3],[97,207,29,2,5,15,100,13,10,16,11,108]),([w10,w15,w0,w8,w1,w2,w5],[18,6,3,11,1,8,23,5,95,33,13,89,88,87,0]),([w15,w43,w19,w1,w2,w5,w3],[3,23,5,1,8,18,4,7,95,25,21,90,26,11,13,86,87,97,0]),([w15,w8,w19,w1,w2,w6,w3],[8,10,12,18,5,38,13,37,23,16,87,25,6,4,1,55,95,100,0]),([w10,w7,w0,w45,w1,w2,w5],[4,3,1,9,6,15,17,7,20,11,8,21,10,27,19,88,86,0]),([w16,w15,w0,w8,w1,w6,w3],[12,8,19,38,21,3,4,16,5,100,35,25,57,15,95,0]),([w46,w26,w14,w0,w2,w5,w3],[2,5,13,9,16,1,17,43,4,6,20,15,21,7,34,33,14,36,87,89]),([w85,w10,w0,w8,w1,w2,w5],[6,3,23,11,1,8,18,95,5,33,13,88,87,89,94,0]),([w10,w0,w4,w30,w1,w6],[116,5,16,19,1,41,99,29,2,11,218,95,221,0])]
noncomputable def stop_G6x15:=[([w11,w0,w18,w1,w24,w6,w3],[9,14,12,2,98,24,4,37,35,6,55,7,11,109,100,133,88,111,0]),([w139,w0,w4,w1,w2,w6],[113,4,114,2,11,6,3,13,57,84,1,109,187]),([w67,w15,w19,w1,w2,w5,w3],[3,23,5,4,53,8,18,13,24,16,95,1,25,12,88,97,86,87]),([w175,w11,w0,w1,w2,w5,w3],[1,14,23,13,21,2,24,98,3,4,32,25,94,12,88,93,104,100]),([w0,w4,w1,w167,w6,w3],[107,3,4,29,1,2,7,16,31,17,12,10,35,86,262,36]),([w11,w7,w18,w1,w2,w6,w3],[3,12,9,18,5,4,14,36,98,6,37,10,11,13,2,1,109,95,0]),([w0,w51,w4,w1,w2,w3],[97,6,2,10,13,12,100,8,11,41,29,16,35,101,105,87,103,110,0])]
noncomputable def stop_G6x16:=[([w15,w0,w8,w1,w2,w25,w5],[3,23,21,24,1,8,18,5,13,89,88,20,95,86,87,0]),([w0,w9,w19,w1,w6,w3],[97,8,22,12,7,87,18,10,6,3,37,24,41,21,1,11,98,127,0]),([w0,w4,w158,w23,w1,w6,w3],[5,4,3,10,1,9,28,35,8,155,25,7,116,86,127,252,99]),([w26,w14,w0,w4,w2,w6,w3],[31,5,16,36,12,30,9,17,28,4,86,6,14,1,88,0]),([w11,w0,w33,w1,w2,w6,w3],[5,3,9,14,18,8,86,4,87,1,88]),([w10,w0,w33,w1,w2,w5,w3],[5,18,13,8,1,14,9,86,4,20,87,0]),([w10,w14,w0,w4,w2,w5],[99,5,16,15,6,3,1,10,23,19,8,30,225,90,27,123,98,224,0]),([w11,w10,w7,w0,w1,w2,w5],[7,18,3,5,9,6,2,95,4,29,32,123,20,98,87,89,0]),([w26,w14,w0,w9,w2,w5,w3],[5,6,2,13,9,7,4,16,17,20,15,32,33,14,36,1,34,90,89,87,0]),([w15,w0,w43,w8,w1,w6,w3],[3,1,5,6,8,19,12,95,25,35,53,27,32,24,7,100,86,98,97,0])]
noncomputable def stop_G6x17:=[([w35,w10,w0,w4,w1,w2,w5],[9,6,2,1,3,19,23,41,98,99,4,15,27,33,13,94,95,86,0]),([w16,w11,w7,w0,w1,w6,w3],[7,3,28,15,5,35,4,21,2,117,25,11,19,36,95,98,89,126]),([w86,w10,w0,w4,w1,w6,w3],[3,1,6,7,5,8,12,11,95,21,2,17,19,27,116,143,86,120,0]),([w0,w8,w1,w2,w25,w100,w5],[21,18,13,1,2,14,16,98,23,3,4,94,87,97,118,88,299,0]),([w7,w18,w48,w1,w2,w5,w3],[3,9,6,5,14,2,13,4,7,18,10,33,34,36,75,98,89,88,0]),([w0,w4,w23,w1,w24,w6,w3],[5,4,3,10,1,9,28,8,155,12,62,7,22,113,127,99,91])]
noncomputable def stop_G6x18:=[([w0,w9,w4,w73,w6,w3],[14,3,2,11,6,19,99,10,28,95,31,232,12,16,97,1,98,89]),([w16,w0,w4,w73,w6,w3],[97,2,117,15,10,14,100,11,35,21,16,89,95,98]),([w11,w10,w0,w1,w6,w3],[5,1,8,14,19,3,116,111,95,6,12,11,7,86,100,0]),([w83,w49,w0,w4,w2,w5,w3],[4,15,10,5,9,1,3,16,19,125,6,20,201,94,0]),([w12,w14,w0,w9,w2,w5,w3],[24,18,13,7,34,6,14,20,2,27,17,32,33,90,1,4,16,87,92,0]),([w7,w0,w9,w45,w1,w6,w3],[3,15,12,7,5,2,37,6,8,10,11,17,19,40,21,1,27,22,86,116,0]),([w16,w7,w0,w4,w37,w6,w3],[30,12,21,8,7,28,31,4,22,2,5,6,44,11,19,40,124,0]),([w10,w7,w0,w4,w37,w2,w5],[6,2,9,7,3,17,11,20,15,8,13,94,4,44,63,27,32,33,98,99,0]),([w12,w14,w0,w4,w2,w6,w3],[24,3,12,30,2,4,28,14,113,16,17,5,11,18,1,99,94,124,0]),([w7,w0,w4,w74,w2,w3],[113,4,3,28,2,6,22,17,20,207,11,40,12,98,175,89,179,0]),([w0,w8,w1,w25,w6],[87,10,12,19,8,3,4,98,14,7,21,35,1,2,117,100,0])]
noncomputable def stop_G6x19:=[([w11,w0,w1,w25,w6,w3],[98,7,10,8,3,5,2,24,4,12,111,21,86,19,1,100]),([w140,w0,w1,w2,w6,w3],[107,31,6,11,2,28,9,35,73,3,64,290,86,29,1,92,89])]
noncomputable def stop_G6x20:=[([w35,w12,w9,w1,w2,w5,w3],[18,3,24,4,7,36,14,6,20,13,17,27,32,33,90,1,34,16,0]),([w0,w61,w4,w30,w1,w2,w3],[5,4,28,15,41,29,2,3,16,10,1,8,11,13,68,87,101,90,86]),([w35,w90,w4,w1,w2,w5,w3],[14,9,2,7,30,6,94,5,16,36,99,24,32,28,89,88]),([w11,w7,w0,w9,w1,w6,w3],[3,18,5,7,28,6,12,2,120,4,29,22,11,19,42,1,98,86,95,0]),([w0,w9,w4,w1,w101,w3],[100,120,41,2,14,8,11,6,31,95,12,1,16,92,97,86]),([w16,w0,w4,w1,w101,w3],[97,2,117,35,21,100,8,89,91,16,3,95,86,92]),([w15,w0,w44,w4,w1,w6,w3],[8,1,19,31,12,6,97,11,16,22,5,7,95]),([w35,w12,w4,w1,w2,w6,w3],[24,3,4,14,9,12,36,41,37,28,30,16,17,5,6,13,1,88,99,172,0]),([w14,w0,w9,w4,w6,w3],[120,5,15,8,17,31,24,6,222,28,12,19,16,99,4,1,30,124,0]),([w10,w7,w0,w4,w1,w6,w3],[3,1,7,12,5,95,17,28,4,2,116,120,11,19,27,86,0]),([w0,w4,w1,w237,w2,w3],[113,97,2,6,100,10,12,11,41,16,101])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BN (BN (BL stop_G6x3) (BL stop_G6x4)) (BL stop_G6x5)))) (BN (BN (BL stop_G6x6) (BN (BL stop_G6x7) (BL stop_G6x8))) (BN (BL stop_G6x9) (BL stop_G6x10)))) (BN (BN (BN (BN (BL stop_G6x11) (BL stop_G6x12)) (BL stop_G6x13)) (BN (BL stop_G6x14) (BL stop_G6x15))) (BN (BN (BL stop_G6x16) (BL stop_G6x17)) (BN (BL stop_G6x18) (BN (BL stop_G6x19) (BL stop_G6x20))))))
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
theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x3) (LL stop_B stop_W stop_I5 stop_C6x4)) (LL stop_B stop_W stop_I5 stop_C6x5)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8))) (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x11) (LL stop_B stop_W stop_I5 stop_C6x12)) (LL stop_B stop_W stop_I5 stop_C6x13)) (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LL stop_B stop_W stop_I5 stop_C6x17)) (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LN (LL stop_B stop_W stop_I5 stop_C6x19) (LL stop_B stop_W stop_I5 stop_C6x20))))))
noncomputable def stop_G7x0:=[([w7,w0,w8,w1,w2,w41,w5,w3],[3,9,26,5,1,15,21,34,25,20,89,8,141,86,7,45,95,92,87,90]),([w125,w0,w4,w1,w2,w5,w3],[201,9,86,22,24,23,8,19,13,17,10,47,1,15,4,91,21,108,257,0]),([w7,w0,w8,w1,w2,w119,w5,w3],[3,9,5,26,4,25,21,18,20,13,45,38,8,86,141,87,16,32,1,53,95,247,126]),([w11,w7,w0,w48,w1,w2,w5,w3],[3,18,5,7,9,6,2,95,89,4,29,45,123,19,20,86,94,88,92,193,158,0])]
noncomputable def stop_G7x1:=[([w49,w0,w4,w23,w2,w5,w3],[94,1,15,10,5,92,314,3,4,22,13,20,7,12,46,131,99,0]),([w0,w209,w4,w1,w2,w5,w3],[94,98,5,3,22,4,7,15,43,24,20,13,10,34,96,103,101,105,108,115]),([w7,w4,w19,w1,w2,w5,w3],[94,13,1,15,20,89,22,5,3,10,4,26,40,88,14,44,7,34,208,93,0]),([w57,w7,w0,w4,w1,w2,w5,w3],[9,3,7,30,1,5,2,21,22,17,118,20,98,86,24,95,90,0]),([w15,w0,w4,w1,w2,w25,w5,w3],[8,21,7,9,3,5,1,15,4,97,20,88,2,77,24,95,91,86,87,0]),([w124,w0,w4,w1,w2,w5,w3],[98,139,118,5,21,16,1,23,4,19,9,2,88,102,96,0]),([w20,w11,w0,w1,w6,w3],[109,111,29,10,3,8,1,35,4,14,5,2,107,9,11,87,100,116,0]),([w0,w207,w4,w1,w2,w5,w3],[94,86,17,8,1,2,4,13,15,20,89,32,12,100,110,105,101,108]),([w0,w208,w4,w1,w2,w5,w3],[94,119,10,3,1,89,15,8,7,5,25,28,86,101,105]),([w16,w11,w0,w1,w6,w3],[106,111,10,2,7,4,21,12,5,100,8,6,19,3,15,86,117,0])]
noncomputable def stop_G7x2:=[([w7,w0,w9,w13,w1,w2,w5,w3],[3,9,19,4,23,2,8,17,22,89,90,10,18,5,21,34,13,86,92,87,0]),([w22,w0,w9,w13,w1,w2,w5,w3],[8,18,13,19,23,4,2,10,22,89,17,14,21,34,86,90,87,0]),([w0,w9,w23,w1,w2,w5,w3],[127,17,8,23,10,22,9,4,6,19,13,92,18,7,277,89,21,34,52,88,0]),([w0,w33,w4,w1,w2,w6,w3],[87,17,2,14,4,3,8,15,12,9,86,37,36,107,114,1,99,128,88,149,89,0]),([w22,w12,w0,w9,w1,w2,w5,w3],[8,18,19,4,13,6,23,2,14,22,89,5,10,27,32,33,90,34,86,87,0]),([w0,w214,w4,w1,w2,w5,w3],[90,87,9,17,7,14,1,3,8,15,4,18,2,12]),([w7,w0,w109,w4,w1,w2,w5,w3],[3,9,7,6,20,2,94,38,22,15,5,88,14,11,8,40,32,28,89,86,91,93,0]),([w0,w215,w4,w1,w2,w5,w3],[94,87,20,6,13,14,1,15,36,4,39,2,12,101,105])]
noncomputable def stop_G7x3:=[([w7,w0,w4,w13,w1,w2,w6,w3],[3,9,28,4,2,23,22,17,8,107,10,11,5,40,42,13,1,213,89,112,119,0]),([w22,w0,w4,w13,w1,w2,w6,w3],[8,15,12,13,4,23,2,22,10,114,17,64,14,6,9,1,86,87,182,132,0]),([w83,w0,w4,w23,w1,w2,w5,w3],[4,3,15,5,10,9,19,125,94,20,1,25,13,8,177,131,87,0]),([w0,w4,w23,w1,w2,w6,w3],[106,5,10,9,28,4,22,3,15,200,8,107,86,127,42,91,1,58,114,137,205,0]),([w20,w0,w4,w23,w1,w2,w5,w3],[4,3,15,5,10,49,9,1,134,90,46,52,25,96,91,93,0]),([w0,w33,w9,w1,w2,w5,w3],[87,20,13,14,8,18,4,7,6,23,2,36,89,86,88,34,9,94,92,0]),([w22,w12,w0,w4,w1,w2,w6,w3],[8,15,12,2,4,22,114,113,3,5,10,9,1,86,87,109,132,0]),([w7,w0,w43,w8,w1,w2,w5,w3],[3,9,5,1,6,18,95,123,94,16,20,4,26,27,32,33,2,88,87,127,238,160,148,0]),([w7,w0,w44,w4,w1,w2,w5,w3],[3,9,7,30,1,5,22,17,123,20,86,125,27,60,97,90,95,89,112,0]),([w0,w4,w228,w1,w2,w5,w3],[94,6,5,1,8,15,13,89,20,2,112,4,39,25,28,100,110,105,101,108]),([w0,w18,w4,w1,w24,w2,w5,w3],[4,3,2,1,50,98,94,88,97,133,132,93,104,122,159,0])]
noncomputable def stop_G7x4:=[([w60,w0,w9,w4,w1,w2,w5,w3],[9,16,8,5,36,29,7,15,17,99,20,4,90,1,32,33,122,92,87,95,274,286,0]),([w0,w4,w230,w1,w2,w5,w3],[94,86,3,2,5,4,13,22,10,7,26,34,24,88,108,115,103]),([w11,w7,w0,w8,w1,w2,w5],[90,7,9,89,2,26,93,38,340,5,25,45,86,92,126,87,0]),([w10,w0,w8,w1,w2,w5,w3],[87,95,20,13,18,10,6,1,123,8,23,27,32,33,11,88,89,0]),([w11,w0,w8,w1,w2,w6,w3],[87,10,106,9,12,3,8,5,14,38,18,86,107,100,104,109,121,111,0])]
noncomputable def stop_G7x5:=[([w0,w212,w4,w1,w2,w5,w3],[90,99,5,11,26,15,19,4,86,89,2,24,91,108]),([w0,w4,w1,w2,w248,w5,w3],[94,6,2,13,1,15,89,88,3,43,4,46,39,112,90,101,108,115]),([w104,w0,w1,w2,w5,w3],[90,111,14,5,7,3,26,2,13,270,87,88]),([w64,w7,w0,w8,w1,w2,w5,w3],[18,3,38,5,1,4,21,118,20,8,94,88,26,16,61,86,95,246,87,126,0]),([w7,w0,w8,w1,w2,w6,w3],[113,4,3,6,5,38,45,12,18,109,20,25,160,86,16,2,1,87,107,191,148,0]),([w16,w7,w0,w8,w1,w2,w5,w3],[9,3,4,7,30,5,25,21,118,20,94,88,89,61,34,13,8,62,86,95,92,87,0]),([w29,w10,w0,w4,w1,w2,w5],[95,125,5,15,7,16,6,23,99,11,20,29,215,3,1,19,98,86,88,0])]
noncomputable def stop_G7x6:=[([w0,w4,w13,w1,w24,w6,w3],[3,155,17,23,8,58,86,10,2,9,28,12,24,1,258,113,37,7,87,138,99,0]),([w28,w0,w4,w1,w24,w6,w3],[113,86,2,3,55,9,6,21,17,28,263,107,4,7,87,0]),([w0,w4,w1,w25,w6,w3],[91,10,21,8,31,98,7,12,5,2,4,1,14,86,117,24,35,19,100,121,0]),([w0,w56,w33,w4,w2,w5,w3],[94,87,20,13,15,2,7,89,88,56,12,93,86]),([w0,w8,w1,w2,w116,w5,w3],[94,87,13,6,5,14,1,18,88,28,91,90,89,93]),([w103,w0,w1,w2,w5,w3],[90,111,14,5,1,3,8,18,7,9,12,86]),([w0,w8,w1,w2,w25,w5,w3],[87,118,20,18,21,8,3,1,14,23,4,61,88,89,86,91,98,0]),([w11,w0,w1,w80,w6,w3],[106,111,10,2,7,21,4,5,12,100,8,19,3,18,87,96,117,0])]
noncomputable def stop_G7x7:=[([w21,w0,w9,w4,w1,w6,w3],[120,15,106,16,14,80,11,29,12,10,2,99,19,255,3,4,1,86,0]),([w11,w0,w70,w1,w2,w5],[89,49,121,185,5,3,9,7,10,1,18,6,2,94,4,20,28,86,92]),([w26,w0,w4,w37,w2,w5,w3],[94,26,2,30,5,13,7,22,4,151,352,88,40,34,89,179,353,87,0]),([w0,w4,w37,w2,w118,w5,w3],[94,179,6,2,20,13,30,22,31,7,43,88,11,9,92,0]),([w7,w0,w9,w4,w1,w6,w3],[3,6,15,12,5,2,7,22,28,31,17,8,209,112,120,114,19,29,106,86,40,4,35,1,119,0]),([w46,w7,w0,w8,w1,w2,w5,w3],[3,9,26,5,1,18,6,89,20,95,87,4,7,25,164,27,33,160,148,92]),([w22,w0,w9,w4,w1,w6,w3],[95,31,15,6,14,41,2,12,8,231,22,28,29,7,5,106,86,19,57,4,35,1,100,112,99,132,89,0]),([w22,w16,w0,w4,w1,w6,w3],[117,15,132,8,10,3,2,21,35,14,22,100,5,89,19,57,95,86,97,119,106,0]),([w11,w15,w0,w1,w2,w6,w3],[100,107,18,13,6,3,24,11,97,29,12,35,16,2,5,77,1,93,95,210]),([w0,w89,w4,w1,w2,w5,w3],[95,125,5,15,7,2,6,23,99,20,29,16,273,19,88,102,91,101,108,0]),([w0,w4,w1,w2,w25,w100,w5,w3],[21,9,7,2,14,98,1,97,4,23,94,87,122,133,118,91,88,0]),([w7,w8,w4,w19,w1,w2,w5,w3],[3,1,9,90,7,38,20,10,26,5,15,89,14,44,88,131,86])]
noncomputable def stop_G7x8:=[([w106,w0,w4,w1,w2,w6,w3],[107,114,3,86,15,17,14,9,11,296,6,21,35,12,24,1,149]),([w46,w26,w7,w0,w1,w2,w5,w3],[3,9,1,4,43,5,22,6,15,20,89,8,21,7,34,27,33,14,87,151,0]),([w0,w71,w4,w1,w2,w5,w3],[95,17,3,30,1,51,6,2,19,9,11,29,229,8,23,31,22,88,7,91,96,105,101,108,0])]
noncomputable def stop_G7x9:=[([w12,w21,w0,w9,w1,w2,w5,w3],[2,18,11,19,4,6,9,14,92,7,32,33,23,34,88,94,89,86,87,0]),([w12,w7,w0,w9,w1,w2,w5,w3],[3,9,4,7,2,6,20,18,22,5,88,17,89,27,32,33,14,8,34,13,94,92,86,87,0]),([w29,w12,w0,w9,w1,w2,w5,w3],[18,14,6,7,4,20,9,24,92,86,3,32,33,2,34,16,88,87,0]),([w21,w4,w95,w1,w2,w5,w3],[94,99,11,7,6,23,51,43,39,89,24,5,16,10,2,105]),([w29,w0,w90,w4,w1,w2,w5,w3],[14,9,7,30,6,20,2,8,94,16,86,3,11,24,32,67,28,89,99,88,91]),([w29,w107,w0,w4,w1,w2,w5,w3],[5,15,7,21,16,8,99,2,30,94,86,3,11,20,67,28,89,92,87]),([w14,w7,w0,w9,w4,w2,w5,w3],[15,8,6,7,17,2,20,13,9,19,22,90,10,94,24,40,4,1,32,33,92,89,140,129,0]),([w22,w4,w95,w1,w2,w5,w3],[94,3,15,1,6,10,22,89,95,51,13,5,17,97,4,28,86,90,100]),([w123,w0,w4,w1,w2,w5,w3],[98,132,118,21,2,1,14,23,4,8,19,9,47,25,96,105,97,0])]
noncomputable def stop_G7x10:=[([w68,w0,w4,w1,w2,w5,w3],[90,7,9,2,26,89,8,15,13,4,22,339,96,91,0]),([w122,w4,w13,w1,w2,w5,w3],[90,86,3,1,2,9,14,47,4,8,23,24,19,34,51,22,26,13,87]),([w0,w56,w4,w1,w2,w75,w3],[94,87,2,33,11,12,14,5,4,1,101,90]),([w0,w33,w4,w1,w2,w75,w3],[94,87,47,13,14,12,8,7,2,89,86,91]),([w12,w21,w0,w4,w1,w2,w6,w3],[11,2,12,9,37,8,28,4,14,213,6,5,3,94,69,16,35,1,114,99,147,86,87,88,0]),([w12,w7,w0,w4,w1,w2,w6,w3],[3,28,9,22,2,12,4,113,8,114,17,14,1,109,119,106,0]),([w29,w12,w0,w4,w1,w2,w6,w3],[15,12,14,4,24,8,5,9,28,2,16,86,3,11,17,6,56,37,35,67,1,99,114,87,88,128,139,92,0]),([w0,w4,w1,w2,w247,w5,w3],[94,139,6,36,5,14,7,9,16,49,43,88,154,86,108]),([w7,w108,w4,w1,w2,w5,w3],[90,89,3,15,4,43,22,10,1,5,39,13,20,95,14,44,17,91,93,97])]
noncomputable def stop_G7x11:=[([w69,w0,w4,w1,w2,w5,w3],[94,26,151,16,14,15,4,8,7,49,306,2,88,101,91,96,0]),([w11,w26,w0,w1,w2,w5,w3],[94,87,13,1,30,5,2,88,34,89,12,86,92,93]),([w16,w14,w7,w0,w4,w2,w5,w3],[9,8,30,19,21,5,22,2,4,7,90,94,6,1,13,10,24,20,40,48,92,0]),([w7,w4,w1,w2,w117,w5,w3],[94,6,13,1,15,5,2,89,3,20,14,43,4,112,39,45,88,237,95,93,97]),([w22,w10,w0,w4,w1,w2,w5],[95,3,15,14,1,6,2,41,19,11,23,29,39,9,230,8,31,30,24,5,97,7,86,112,99,102,90,0]),([w60,w0,w4,w1,w2,w6,w3],[113,4,2,8,16,6,9,17,20,12,137,30,274,86,3,36,104,91,100,0]),([w0,w33,w4,w98,w2,w5,w3],[94,87,13,15,5,2,7,89,90,88,12,86]),([w14,w7,w0,w4,w2,w6,w3],[113,4,3,6,22,5,2,28,9,109,30,140,24,17,20,1,128,124,99,129,0]),([w16,w60,w0,w4,w1,w2,w5,w3],[30,16,8,36,9,5,7,21,4,19,122,90,1,3,74,20,48,95,124,0])]
noncomputable def stop_G7x12:=[([w190,w0,w4,w1,w2,w5,w3],[94,119,13,2,6,89,1,88,9,25,28,86,101,105,108]),([w14,w7,w0,w4,w2,w41,w5,w3],[15,8,13,21,1,20,2,34,43,5,46,9,30,10,24,40,32,6,7,88,94,92]),([w7,w18,w4,w1,w2,w5,w3],[94,26,13,15,20,4,2,7,14,89,5,3,88,10,34,1,159,92,93,97,0]),([w20,w7,w0,w4,w1,w6,w3],[107,119,109,1,31,28,4,9,5,3,22,6,35,2,17,116,86,239,97,0])]
noncomputable def stop_G7x13:=[([w0,w8,w23,w1,w2,w5,w3],[131,18,1,5,26,3,38,88,313,92,4,10,45,25,127,86,87,0]),([w46,w0,w33,w1,w2,w5,w3],[87,20,89,8,3,9,1,18,14,6,2,36,86,7,34,4,12,92]),([w16,w21,w0,w4,w1,w6,w3],[117,15,147,2,37,11,10,80,21,8,14,16,114,12,5,44,19,99,92,116,86]),([w185,w0,w63,w1,w2,w5,w3],[90,87,18,2,7,17,22,9,14,5,4,33,12,86,99]),([w10,w7,w0,w4,w1,w2,w5],[22,3,1,15,6,11,5,7,9,112,8,126,123,17,23,29,30,89,31,86,19,95,214,0]),([w16,w7,w0,w4,w1,w6,w3],[119,66,21,7,2,4,47,8,12,19,22,28,117,114,5,6,35,106,15,40,89,86,112,0]),([w20,w11,w7,w0,w4,w1,w2,w5],[9,2,1,17,30,90,93,126,98,60,5,52,112,97,89,86,0]),([w29,w0,w9,w4,w1,w6,w3],[95,106,5,15,12,10,16,6,271,28,29,3,99,19,2,4,1,86,100,0]),([w29,w16,w0,w4,w1,w6,w3],[117,5,15,106,139,10,2,21,16,3,28,12,4,19,97,86,95,0])]
noncomputable def stop_G7x14:=[([w0,w4,w226,w1,w2,w5,w3],[94,99,17,11,7,6,23,30,79,51,39,16,24,101,105]),([w29,w0,w70,w4,w1,w2,w5],[94,99,5,21,15,1,43,83,10,39,16,24,30,11,3,22,7,88,89,92]),([w14,w105,w0,w4,w2,w5,w3],[94,21,22,24,3,5,39,30,10,43,7,90,9,99,140,129,101,144,0]),([w46,w14,w7,w0,w4,w2,w5,w3],[9,8,2,5,22,13,6,43,20,1,15,144,4,7,10,24,40,48,90,94,140,129,92,0]),([w0,w8,w1,w24,w6,w3],[86,10,8,292,104,6,5,3,28,1,113,4,62,55,14,27,2,93,87]),([w0,w4,w72,w1,w2,w5,w3],[90,7,15,89,22,3,1,9,4,344,2,131,5,12,96,91,0]),([w189,w0,w4,w1,w2,w5,w3],[94,99,5,22,30,1,4,39,43,24,9,86,88,7,101,103,115,108])]
noncomputable def stop_G7x15:=[([w0,w4,w1,w2,w75,w3,w171],[94,87,36,33,14,5,12,4,3,8,1,88,89,93,115]),([w0,w70,w8,w1,w2,w5,w3],[94,86,5,3,10,1,18,6,43,39,13,25,88,82,92,87,93,130,89]),([w88,w0,w4,w1,w2,w6,w3],[100,107,4,2,29,8,49,11,12,35,89,25,1,99,92,101,216]),([w145,w0,w4,w1,w2,w6,w3],[100,107,4,2,3,29,13,11,12,35,89,104,25,93,92]),([w87,w0,w4,w1,w2,w6,w3],[100,107,2,13,9,8,6,21,11,12,35,64,14,25,1,98,89,86,104,92,165]),([w199,w0,w4,w1,w2,w5,w3],[94,147,2,10,4,7,16,8,66,79,14,9,30,96,101]),([w11,w0,w150,w1,w2,w5,w3],[90,89,9,2,7,11,4,18,13,3,26,34,121,24,88,87,161,86]),([w0,w18,w48,w1,w2,w5,w3],[89,133,2,3,23,11,14,6,92,4,7,18,39,13,100,51,32,8,88,86,97,0])]
noncomputable def stop_G7x16:=[([w7,w8,w19,w1,w2,w5,w3],[94,3,1,18,26,20,4,10,38,5,45,88,34,25,131,14,44,89,208,0]),([w10,w15,w0,w4,w1,w2,w5,w3],[15,6,3,7,8,23,1,17,95,24,5,27,33,11,13,88,97,87,134,112,0]),([w11,w0,w18,w1,w2,w6,w3],[100,2,8,12,9,106,14,11,37,133,6,16,3,1,18,109,88,87,161,159,0]),([w20,w11,w0,w18,w1,w2,w5,w3],[3,18,49,1,14,9,11,90,89,87,97,16,95,98,93,111,0]),([w14,w0,w4,w45,w2,w5,w3],[94,19,15,17,22,2,26,90,4,10,34,356,5,144,101,99,124,0]),([w85,w10,w0,w4,w1,w2,w5,w3],[6,3,23,7,8,15,1,5,95,9,24,17,27,33,11,87,112,134,97,89,0])]
noncomputable def stop_G7x17:=[([w11,w32,w0,w1,w2,w6,w3],[114,107,3,2,29,11,21,12,35,9,6,86,161,4,5,14,17,1,92]),([w10,w0,w13,w1,w2,w5,w3],[125,10,9,7,17,6,4,3,18,8,11,138,23,223,19,21,88,86,0]),([w10,w12,w0,w1,w2,w5,w3],[87,20,14,9,3,8,1,6,18,4,11,86,29,111,17,23,88,92,138,0]),([w11,w12,w0,w1,w2,w6,w3],[87,114,2,106,12,14,8,9,6,5,3,1,18,86,109,161,88,0]),([w11,w135,w0,w1,w2,w5,w3],[90,87,30,13,7,2,34,89,88,18,12,86,93]),([w103,w0,w63,w1,w2,w5,w3],[90,87,9,17,7,14,31,26,8,18,86,111,309]),([w103,w0,w4,w1,w2,w5,w3],[90,87,9,17,7,14,31,1,30,8,2,12]),([w36,w0,w63,w1,w2,w5,w3],[90,87,2,9,7,17,22,14,6,15,5,33,12,89,86]),([w11,w0,w63,w1,w2,w5,w3],[90,87,13,18,8,7,14,5,89,2,12,91,93,161,149]),([w26,w7,w0,w4,w1,w2,w6,w3],[3,28,30,9,5,22,2,12,17,31,4,107,14,40,13,1,114,0]),([w67,w7,w0,w8,w1,w2,w5,w3],[3,9,5,26,25,6,95,18,45,87,4,1,16,20,27,61,33,2,53,164,160,148,127,244,0]),([w11,w0,w44,w1,w2,w5,w3],[87,20,14,9,8,3,1,11,15,6,60,134,86,4,29,88,23,18,89,92,93,97,104,0])]
noncomputable def stop_G7x18:=[([w26,w7,w0,w9,w1,w2,w5,w3],[3,9,6,7,4,5,2,15,22,17,20,88,27,32,33,89,14,8,40,34,13,94,86,87,0]),([w142,w7,w0,w4,w1,w2,w5,w3],[9,3,7,30,5,2,21,22,43,94,20,88,10,24,8,40,31,98,93,87,0]),([w15,w0,w4,w1,w24,w6,w3],[113,4,3,1,8,6,17,24,9,143,289,55,12,2,5,77,31,7,100,95,86,97,98,0]),([w57,w11,w0,w1,w2,w5,w3],[98,87,9,24,10,1,4,21,20,8,3,2,23,15,86,92,93,95,0]),([w0,w153,w1,w2,w6,w3],[106,14,104,10,6,2,8,11,100,12,107,91,27,137,89,97,86])]
noncomputable def stop_G7x19:=[([w0,w33,w8,w1,w2,w5,w3],[94,87,13,18,5,14,1,26,4,88,34,92,93,89]),([w0,w4,w229,w1,w2,w5,w3],[94,6,11,5,30,8,46,7,43,31,20,9,17,112,39,91,13,103,108]),([w7,w0,w9,w8,w1,w2,w5,w3],[3,9,6,7,5,18,52,123,20,95,89,94,4,25,27,32,33,88,92,160,148,0]),([w11,w0,w9,w1,w6,w3],[106,14,2,11,7,12,8,259,121,3,17,19,6,100,4,1,18,86,95,0]),([w104,w0,w4,w1,w2,w5,w3],[90,87,13,9,17,7,2,89,3,111,12,88]),([w7,w0,w4,w154,w1,w2,w5,w3],[3,9,1,5,15,95,89,164,17,87,20,48,25,12,92]),([w7,w0,w8,w4,w1,w2,w6,w3],[3,12,9,5,113,38,22,109,86,106,16,17,20,2,1,58,15,87,107,112,119,0]),([w20,w11,w7,w0,w1,w2,w5],[90,126,9,4,6,93,18,5,1,11,89,85,87,0]),([w0,w152,w1,w2,w6,w3],[106,109,14,10,2,29,11,100,107,91,227,89,86]),([w10,w0,w4,w1,w6,w3],[5,10,3,1,6,7,212,8,116,12,86,11,29,120,31,19,100,95,111,0]),([w20,w11,w0,w4,w1,w6,w3],[87,116,9,14,31,8,12,5,1,11,104,100,107,96,111,86,97,88,0])]
noncomputable def stop_G7x20:=[([w0,w56,w4,w2,w75,w3],[87,89,2,15,20,11,12,1,14,33,3,8,4,94,101]),([w14,w0,w9,w4,w2,w5,w3],[99,17,23,16,8,6,7,20,2,123,124,19,9,144,89,24,32,33,90,129,94,140,222,0]),([w10,w7,w0,w4,w1,w2,w5,w3],[15,3,7,6,1,9,5,95,4,2,123,11,17,20,27,33,125,88,102,86,0]),([w11,w7,w0,w4,w1,w2,w6,w3],[3,12,9,5,15,8,107,2,98,109,22,87,11,17,20,42,13,1,89,119,112,0]),([w0,w77,w241,w2,w5,w3],[90,87,18,13,1,5,27,93,21,38,12,92,88]),([w11,w87,w0,w1,w2,w6,w3],[100,107,2,6,21,13,3,9,11,12,35,14,64,25,1,98,89,97,92,165]),([w0,w4,w1,w162,w2,w6,w3],[113,97,2,6,12,100,41,11,44,16,8,1,99,102,104,101,115,0])]
noncomputable def stop_G7x21:=[([w14,w0,w4,w13,w2,w5,w3],[90,1,9,8,144,13,16,4,342,19,10,5,17,23,22,12,2,15,242,124,0]),([w0,w4,w157,w1,w2,w6,w3],[107,106,5,10,3,15,6,21,16,13,50,318,86,9,1,91,249]),([w11,w7,w0,w9,w1,w2,w5,w3],[3,9,7,5,18,52,6,2,95,89,123,4,29,22,20,94,88,86,92,193,158,0]),([w7,w0,w4,w1,w24,w6,w3],[107,4,3,28,9,1,109,6,17,58,2,112,31,240,24,5,35,7,22,86,98,241,0]),([w0,w9,w4,w1,w6,w3,w62],[120,114,8,14,16,10,15,31,336,95,12,40,5,1,11,2,86,106,97,0]),([w16,w0,w4,w1,w6,w3,w62],[97,117,15,100,8,35,24,21,10,14,40,5,16,3,2,89,91,106,95,86,0]),([w15,w0,w44,w4,w1,w2,w5,w3],[8,9,1,6,97,11,5,16,7,20,95,22,90,30,27,91,87,93,0])]
noncomputable def stop_G7x22:=[([w193,w0,w4,w1,w5,w3],[90,89,9,2,91,3,6,21,13,23,24,88,25,102]),([w11,w0,w1,w24,w80,w5,w3],[98,14,111,13,8,23,20,19,18,2,24,4,21,26,87,96,89]),([w35,w4,w1,w2,w34,w5,w3],[94,172,2,6,5,7,3,23,16,41,43,88,31,4,30,89,99,101,0]),([w105,w0,w4,w37,w2,w5,w3],[98,94,5,3,22,21,39,13,20,43,7,46,88,40,175,178]),([w15,w7,w0,w4,w1,w2,w6],[107,114,4,3,11,29,24,13,348,12,35,40,57,94,1,93,219]),([w0,w9,w4,w30,w1,w6,w3],[120,17,106,41,29,16,19,35,2,99,7,275,28,5,4,1,100,95,0]),([w16,w0,w4,w30,w1,w6,w3],[117,152,41,106,2,21,19,16,35,4,28,7,8,99,97,0]),([w0,w18,w8,w1,w2,w5,w3],[243,1,18,26,89,3,293,88,4,38,92,50,16,86,133,87,130,0]),([w0,w8,w1,w2,w117,w5,w3],[90,86,89,45,6,16,3,1,13,23,97,28,88,93,100,104,130])]
noncomputable def stop_G7x23:=[([w14,w0,w4,w2,w34,w5,w3],[94,124,2,6,23,154,1,88,25,28,90,101,99]),([w0,w4,w73,w2,w6,w3],[6,14,8,2,41,11,137,4,150,100,9,107,16,233,27,1,96,99,97,89,90,183,0]),([w67,w15,w0,w8,w1,w2,w5,w3],[3,23,5,26,6,50,95,18,8,16,87,1,25,27,61,33,24,13,53,97,166,153,98,0]),([w0,w223,w1,w2,w5,w3],[87,90,13,18,10,24,19,5,12,96,88,102,108,115]),([w0,w9,w4,w73,w2,w5,w3],[95,89,2,23,14,11,7,99,6,232,10,16,87,15,90,183,92,97,101,233,0]),([w16,w0,w4,w73,w2,w5,w3],[97,2,118,30,10,14,23,89,7,11,21,16,95,90,92,96,0]),([w0,w4,w1,w2,w101,w3],[109,41,14,6,4,2,100,8,16,13,107,335,27,102,86,103,95,97,105,0]),([w11,w10,w0,w1,w2,w5,w3],[95,125,111,3,5,6,18,8,7,14,23,11,1,86,88,89,0]),([w10,w0,w4,w30,w1,w2,w5],[99,125,5,23,16,7,15,29,41,11,218,19,90,95,221,0]),([w58,w11,w0,w8,w1,w2,w5],[87,90,9,1,16,89,26,2,88,38,86,92,93])]
noncomputable def stop_G7x24:=[([w0,w9,w13,w1,w6,w3],[106,10,2,17,11,8,19,138,354,3,12,22,7,4,21,1,6,18,86,114,0]),([w28,w0,w8,w1,w2,w6,w3],[113,87,10,3,6,25,16,21,9,86,4,107,2,1,15]),([w12,w0,w9,w1,w6,w3],[87,2,11,29,4,14,5,19,8,3,7,12,106,6,114,42,1,18,91,0]),([w0,w222,w1,w2,w5,w3],[87,88,1,18,13,10,92,5,12,91,101,96,108]),([w0,w218,w1,w2,w5,w3],[90,87,18,13,1,5,14,2,12,102,88,96,101,115,108]),([w14,w50,w0,w4,w2,w5,w3],[94,21,22,24,1,15,90,39,154,43,99,5,140,129,101,88]),([w7,w0,w4,w45,w1,w2,w6,w3],[3,28,9,4,107,2,22,31,15,17,10,11,5,40,13,1,86,116,89,112,119,0]),([w7,w0,w4,w37,w2,w6,w3],[113,4,3,6,2,17,22,28,9,175,20,13,44,11,40,31,30,1,98,107,137,179,178,0]),([w14,w0,w4,w2,w118,w5,w3],[94,124,2,6,3,30,5,16,90,7,43,14,9,88,101,99,144,0]),([w7,w0,w4,w1,w2,w169,w5,w3],[3,4,1,9,5,8,15,89,141,20,38,17,32,45,12,86,92,91,88]),([w7,w0,w4,w1,w2,w25,w5,w3],[3,21,7,9,1,5,15,34,2,118,20,90,24,102,36,22,95,98,0]),([w82,w0,w4,w1,w2,w25,w5,w3],[8,21,1,9,3,7,2,14,24,98,4,23,6,87,97,91,88,0]),([w0,w8,w1,w2,w25,w5],[87,10,13,4,18,8,1,98,14,23,2,118,21,88,89,92,86,91,0]),([w58,w42,w0,w8,w2,w5,w3],[87,90,18,1,3,16,25,254,6,10,32,33,2,12,122]),([w0,w210,w8,w1,w2,w5,w3],[94,87,13,21,8,23,25,1,10,43,89,18,86,122,91]),([w0,w108,w8,w1,w2,w5,w3],[90,87,13,18,25,21,1,89,88,28,93,130,122,95,91]),([w0,w146,w4,w1,w2,w6,w3],[97,107,15,86,6,24,17,11,104,2,100,93])]
noncomputable def stop_G7x25:=[([w20,w0,w4,w13,w1,w6,w3],[87,116,10,23,1,8,3,22,17,28,4,11,12,6,42,9,86,107,0]),([w20,w28,w0,w4,w1,w6,w3],[113,87,10,11,6,21,3,16,1,9,17,12,4,107,86,0]),([w11,w104,w0,w1,w2,w5,w3],[90,111,14,5,7,8,3,9,89,2,87,12,270]),([w7,w0,w9,w45,w1,w2,w5,w3],[3,15,19,5,2,7,9,4,22,17,89,10,8,20,21,34,88,94,86,92,0]),([w16,w7,w0,w4,w37,w2,w5,w3],[9,3,22,5,66,30,2,7,21,4,19,88,94,6,1,44,11,8,20,40,48,124,0]),([w14,w0,w4,w2,w41,w5,w3],[124,141,20,15,144,46,8,1,26,23,24,21,4,32,7,90,92,99,94]),([w0,w148,w8,w1,w2,w5,w3],[94,87,13,21,8,23,25,1,10,43,89,18,86,122,91]),([w11,w0,w48,w1,w6,w3],[106,14,2,11,7,12,8,265,5,3,121,19,6,100,1,18,86,91,95,0]),([w20,w11,w0,w48,w1,w5,w3],[95,125,111,3,5,18,6,8,26,14,23,11,86,94,88,104,87,0]),([w0,w147,w4,w1,w2,w6,w3],[97,6,2,8,12,5,100,104,13,90,99,102,29,16,35,11,98,101]),([w0,w93,w1,w2,w6,w3],[87,10,2,137,4,104,6,5,3,86,8,24,27,88,122,92]),([w0,w44,w4,w1,w6,w3],[86,17,1,11,31,10,91,8,120,19,22,29,16,12,116,7,100,96,0])]
noncomputable def stop_G7x26:=[([w0,w4,w23,w1,w24,w2,w5,w3],[5,3,4,15,10,1,94,8,177,13,90,45,22,127,93,91,200,205,0]),([w28,w42,w0,w8,w2,w5,w3],[90,87,13,15,1,16,10,17,6,92,4,9,32,33,12,86,93,136]),([w11,w7,w0,w1,w2,w6,w3],[107,4,3,29,9,28,2,5,109,193,13,8,25,11,1,98,126,89,95,106,90,158,0]),([w42,w0,w8,w19,w2,w5,w3],[87,131,18,1,25,16,26,23,90,88,10,4,34,24,89,86]),([w42,w11,w0,w8,w2,w5],[87,10,18,93,1,25,92,26,20,16,24,2,23,89,88,86]),([w42,w0,w8,w2,w6,w3],[87,109,10,18,8,3,4,6,5,86,27,25,16,2,1,90]),([w11,w0,w4,w1,w24,w6,w3],[98,14,9,3,8,2,24,86,266,5,31,107,100,104,91,88,121,87,0]),([w15,w8,w19,w1,w2,w5,w3],[90,1,18,3,20,4,26,89,38,5,50,16,131,25,297,88,0]),([w183,w8,w1,w2,w5,w3],[87,90,18,13,1,5,6,88,32,33,2,12,93,102]),([w16,w11,w7,w0,w1,w2,w5,w3],[9,3,7,30,5,2,4,21,126,89,118,25,20,13,36,94,88,95,86,92,0]),([w86,w10,w0,w4,w1,w2,w5,w3],[3,9,1,6,7,15,5,8,95,21,2,17,20,27,33,11,125,143,86,123,88,0])]
noncomputable def stop_G7x27:=[([w0,w110,w1,w2,w6,w3],[87,10,24,4,150,29,5,15,25,86,8,3,107,1,97,93]),([w0,w4,w19,w1,w2,w6,w3],[97,86,8,23,22,15,24,10,100,3,41,6,1,87,106,122,89,99,104,0]),([w15,w0,w8,w1,w2,w119,w5,w3],[3,23,20,26,38,16,21,8,4,50,5,13,86,87,25,59,32,11,1,53,95]),([w10,w0,w8,w1,w2,w5],[87,10,9,20,11,6,3,8,1,18,123,125,86,23,33,88,89,95,0]),([w0,w9,w19,w1,w2,w5,w3],[97,8,22,86,23,4,10,3,7,24,87,89,41,21,90,11,92,99,95,0]),([w58,w0,w8,w1,w2,w6,w3],[113,87,10,3,6,25,16,21,18,86,107,2,9,1,97]),([w11,w0,w8,w1,w2,w6],[87,106,10,2,11,25,16,9,86,8,104,100,88])]
noncomputable def stop_G7x28:=[([w0,w8,w13,w1,w2,w6,w3],[87,106,10,4,3,22,38,8,86,17,16,23,18,107,1,138,0]),([w139,w0,w4,w1,w2,w5],[90,89,9,4,187,93,6,12,86,88,91,105,0]),([w15,w0,w43,w8,w1,w2,w5,w3],[3,23,5,1,6,8,18,7,95,25,90,26,27,32,33,24,13,89,87,98,97,93,166,153,0]),([w0,w43,w8,w1,w6,w3],[87,10,5,19,8,3,28,6,25,16,35,120,1,206,53,27,32,2,7,91,121,0]),([w0,w4,w158,w23,w1,w2,w5,w3],[5,4,15,3,10,1,94,201,13,20,25,8,127,134,88,86,131,200,205,99,0]),([w0,w92,w13,w1,w2,w5,w3],[94,87,2,13,23,10,4,17,26,7,88,18,25,15,86,90,93]),([w0,w61,w4,w1,w2,w3],[87,10,2,4,5,15,8,3,6,248,86,114,27,101,108,115,110,0]),([w11,w7,w18,w1,w2,w5,w3],[94,26,13,18,4,7,20,14,2,89,5,3,34,88,10,1,159,92,93,0]),([w0,w8,w95,w1,w2,w5,w3],[94,87,13,6,8,23,22,1,89,28,18,86,97]),([w0,w8,w19,w79,w2,w5,w3],[94,87,13,23,25,16,1,26,10,38,88,11,18,86,90,122])]
noncomputable def stop_G7x29:=[([w11,w7,w0,w1,w2,w80,w5,w3],[3,9,5,18,7,4,36,21,20,13,126,89,98,25,118,2,95,0]),([w64,w15,w0,w8,w1,w2,w5,w3],[18,3,20,1,38,21,8,4,23,7,90,89,26,25,5,16,59,61,11,95,86,93,87,0]),([w15,w0,w8,w1,w2,w6,w3],[113,3,18,6,5,16,12,38,97,109,20,50,166,86,25,1,107,87,100,106,153,0]),([w58,w42,w0,w4,w2,w5,w3],[90,87,13,15,2,7,16,254,6,10,32,33,12,92]),([w26,w14,w0,w4,w2,w5,w3],[94,1,30,17,2,14,4,90,16,7,9,26,34,351,101,89,124,99,88,0]),([w67,w0,w19,w1,w2,w5,w3],[87,24,13,8,18,25,86,23,10,41,1,4,98,9,12,53,99,95,97,127,0]),([w11,w0,w33,w1,w2,w5,w3],[94,26,5,18,3,4,7,2,89,13,88,34,87,1,327,86,90,93,0]),([w11,w0,w1,w2,w116,w5,w3],[94,111,6,5,13,1,18,89,2,88,3,28,90,87,93]),([w16,w15,w0,w8,w1,w2,w5,w3],[9,8,21,7,13,5,16,4,30,23,90,89,25,20,59,61,55,95,86,97,93,87,0]),([w11,w0,w1,w2,w25,w5,w3],[98,111,13,8,10,23,5,1,18,4,21,7,2,24,86,89,88,0]),([w0,w8,w79,w2,w6,w3],[87,14,5,18,8,113,3,37,27,25,16,86,9,6,11,1,90,109,106]),([w0,w77,w13,w1,w2,w5,w3],[90,87,2,18,13,1,4,22,26,23,89,34,88,86,93])]
noncomputable def stop_G7x30:=[([w42,w0,w8,w13,w2,w5,w3],[87,131,18,1,22,16,26,23,92,17,10,90,4,34,88,89,86]),([w0,w33,w8,w1,w2,w5],[87,20,2,14,18,37,3,8,1,94,9,88,92,86,34,12,93]),([w58,w0,w4,w1,w2,w6,w3],[87,107,2,9,3,29,16,10,21,6,86,41,36,1,90,97,98,99]),([w144,w0,w4,w1,w2,w6,w3],[113,87,2,4,31,6,8,3,104,86,17,94,97,93]),([w0,w4,w1,w2,w167,w5,w3],[90,86,31,30,2,4,9,39,16,17,13,1,262,10,108,88,0]),([w0,w77,w1,w2,w6,w3],[87,10,2,6,5,113,8,3,18,16,36,86,27,91,1,93,97,149]),([w11,w0,w18,w1,w24,w2,w5,w3],[3,14,1,4,2,98,24,8,94,13,133,50,11,88,111,97,93,104,100,159,0]),([w0,w219,w1,w2,w5,w3],[90,87,18,2,13,1,5,14,12,102,96,88,101,115,108])]
noncomputable def stop_G7x31:=[([w11,w0,w70,w1,w2,w5,w3],[94,6,5,18,13,1,10,121,185,89,43,88,4,39,86,90,93]),([w20,w15,w0,w4,w1,w6,w3],[97,107,1,6,3,12,29,9,16,11,5,35,31,100,24,22,57,95,0]),([w0,w8,w231,w1,w2,w5,w3],[94,87,13,1,10,4,92,26,17,34,18,15,88,93]),([w16,w47,w0,w4,w1,w6,w3],[114,117,188,36,21,19,35,2,4,5,8,74,25,99]),([w16,w15,w0,w4,w1,w6,w3],[97,21,19,8,12,24,5,100,7,3,35,11,15,117,6,2,57,16,89,98,119,0]),([w15,w0,w8,w4,w1,w2,w6,w3],[3,9,107,100,38,17,15,109,22,5,1,55,16,97,113,143,86,106,0])]
noncomputable def stop_G7x32:=[([w12,w0,w9,w30,w1,w2,w5,w3],[23,29,5,7,4,24,3,39,18,92,2,32,14,20,34,8,13,16,88,94,89,86,87,0]),([w0,w90,w4,w30,w1,w2,w5,w3],[5,9,7,6,94,2,30,14,20,16,3,99,24,32,8,11,68,28,88,102,0]),([w186,w0,w4,w1,w2,w5,w3],[90,87,24,9,17,19,11,89,14,13,12,308]),([w107,w0,w4,w30,w1,w2,w5,w3],[9,5,1,21,41,30,13,16,2,99,94,20,8,11,3,68,28,92]),([w0,w70,w4,w30,w1,w2,w5],[94,99,21,5,7,16,15,39,43,90,24,30,22,102,88]),([w132,w0,w1,w2,w6,w3],[106,109,14,10,2,29,11,4,97,12,1,100,88,102,228,86]),([w57,w15,w0,w4,w1,w2,w5,w3],[9,3,7,21,5,24,30,1,8,4,23,16,17,90,2,20,59,102,95,93,86,87,0]),([w0,w149,w4,w1,w2,w6,w3],[97,109,5,6,2,100,12,13,102,8,16,11,1,90,115,0]),([w0,w18,w4,w1,w2,w6,w3],[97,2,14,13,15,12,100,8,4,98,69,37,16,35,1,88,86,104,137,122,128,115,103,0])]
noncomputable def stop_G7x33:=[([w0,w56,w4,w2,w6,w3],[87,109,2,10,4,6,11,8,3,15,86,27,1,90]),([w12,w0,w4,w30,w1,w2,w6,w3],[12,9,24,3,4,5,113,28,2,16,17,99,14,8,11,68,1,152,114,92,0]),([w0,w18,w9,w1,w2,w5,w3],[97,2,133,14,92,23,4,3,7,18,87,11,8,88,99,91,95,0]),([w42,w0,w4,w2,w6,w3],[87,109,2,10,4,6,8,3,15,24,27,86,1,90]),([w57,w0,w4,w1,w6,w3],[87,10,2,31,19,17,1,8,117,35,21,24,98,4,7,100,96,91,0])]
noncomputable def stop_G7x34:=[([w16,w14,w0,w4,w2,w5,w3],[124,118,10,30,24,5,21,19,23,8,4,16,1,89,7,48,90,99,94,144,0]),([w15,w0,w9,w8,w1,w2,w5,w3],[8,23,6,13,7,5,16,18,89,90,95,22,97,27,52,87,93,166,153,0]),([w0,w9,w8,w1,w6,w3],[87,10,17,28,19,8,3,6,22,16,120,18,106,12,42,1,27,7,91,0]),([w16,w0,w8,w1,w6,w3],[87,10,28,5,19,8,3,38,21,25,16,35,117,4,15,106,96,0])]
noncomputable def stop_G7x35:=[([w106,w0,w8,w1,w2,w5],[88,86,3,1,18,29,301,39,89,9,32,7,12,103,110]),([w12,w14,w0,w4,w2,w5,w3],[94,26,24,90,7,4,16,9,2,154,329,17,88,101,124,99,140,0]),([w0,w150,w4,w1,w2,w5,w3],[90,86,3,15,89,9,2,7,13,26,11,4,24,91,88,108]),([w14,w0,w4,w2,w6,w3],[109,5,10,6,4,8,24,30,140,31,28,16,107,99,124,9,1,96,129,0]),([w7,w0,w4,w1,w2,w6,w62],[107,4,3,29,114,2,22,11,24,13,347,12,35,10,94,5,1,93,187,0]),([w133,w0,w4,w1,w2,w5,w3],[95,89,3,17,16,23,51,7,9,11,24,6,97,29,19,101,105,108,91,234,0]),([w64,w0,w8,w1,w6,w3],[87,10,19,5,38,8,3,25,16,117,35,21,28,1,4,11,245,96,111,0]),([w20,w0,w8,w1,w6,w3],[87,10,104,6,5,1,28,3,35,8,113,25,16,27,11,91,93,86,97]),([w42,w0,w4,w19,w2,w5,w3],[87,122,23,131,1,22,10,7,24,89,4,18,12,88,86,92]),([w138,w0,w4,w1,w2,w6,w3],[97,107,2,6,13,100,102,98,29,25,12,35,93,104,92])]
noncomputable def stop_G7x36:=[([w0,w94,w13,w1,w2,w5,w3],[94,87,13,11,4,10,18,22,7,88,34,12,86,90,103,93,91]),([w0,w4,w98,w2,w75,w3],[87,89,2,47,7,9,24,14,12,15,3,8,94,86]),([w46,w14,w0,w4,w2,w5,w3],[154,164,5,15,1,20,8,16,6,26,99,4,7,48,39,24,140,129,144,91]),([w0,w4,w1,w2,w168,w5,w3],[97,98,14,23,13,118,2,7,89,16,96,105,0]),([w0,w4,w19,w79,w2,w5,w3],[94,87,11,23,22,7,1,89,88,90,37,18,12,15,86,97]),([w11,w0,w1,w24,w6,w3],[5,3,14,8,9,113,4,266,121,2,104,12,98,6,24,86,90,100,111,0])]
noncomputable def stop_G7x37:=[([w140,w0,w1,w2,w5,w3],[89,88,13,15,7,2,92,285,11,3,12,91,96,0]),([w32,w0,w13,w1,w2,w6,w3],[114,107,2,3,6,21,11,35,12,9,86,334,17,25,1,92,0]),([w0,w63,w13,w1,w2,w5,w3],[90,87,2,7,18,13,8,4,89,34,22,12,86,91]),([w0,w44,w13,w1,w2,w5,w3],[87,11,9,8,3,1,22,4,23,10,17,6,86,29,16,15,134,21,18,92,88,0]),([w0,w4,w159,w1,w2,w5,w3],[87,125,9,10,19,13,8,22,15,17,1,23,11,6,27,96,0]),([w28,w12,w0,w1,w2,w6,w3],[87,107,2,29,3,9,16,21,86,6,37,4,17,56,69,11,1,92,0]),([w129,w0,w4,w1,w2,w5,w3],[87,90,9,31,11,6,21,30,10,16,13,17,1,0]),([w7,w0,w9,w4,w37,w2,w5,w3],[15,8,6,7,17,2,20,31,9,19,22,13,44,88,11,40,4,1,32,33,94,92,99,175,178,0]),([w0,w94,w235,w1,w2,w5,w3],[97,90,7,22,87,4,86,88,3,12,94,89,93,91])]
noncomputable def stop_G7x38:=[([w0,w4,w234,w1,w2,w5,w3],[94,87,13,11,15,10,4,17,3,7,26,88,18,58,102]),([w22,w15,w0,w4,w1,w2,w6],[97,107,15,13,6,100,16,5,11,24,29,12,35,1,93,95,0]),([w16,w35,w0,w4,w1,w2,w5,w3],[9,16,3,2,21,19,30,4,8,7,23,122,90,1,48,99,0])]
noncomputable def stop_G7x39:=[([w35,w12,w4,w1,w2,w5,w3],[94,3,9,24,26,4,7,2,260,41,16,20,13,197,17,88,87,101,172,195,0]),([w47,w0,w9,w4,w1,w6,w3],[120,114,36,19,35,29,16,99,251,5,8,10,14,74,4,1,11]),([w15,w0,w9,w4,w1,w6,w3],[100,8,12,19,6,31,17,16,11,7,143,15,120,2,5,57,35,1,29,106,97,86,89,112,0]),([w35,w0,w9,w4,w1,w2,w5,w3],[9,2,3,41,6,7,16,19,23,99,90,122,24,4,1,27,32,33,36,92,86,195,197,0]),([w0,w43,w19,w1,w2,w5,w3],[87,24,13,8,18,25,1,10,23,4,41,86,90,21,26,11,98,9,99,95,97,127,0]),([w0,w8,w19,w1,w2,w6,w3],[87,10,3,8,25,16,12,38,23,37,113,86,41,4,18,1,100,181,106,0]),([w8,w160,w1,w2,w5,w3],[87,20,13,6,8,18,94,25,16,1,4,23,93,86,27,33,9,28,89]),([w0,w8,w160,w1,w2,w5,w3],[94,87,13,6,8,23,25,1,89,28,18,86,97]),([w35,w0,w4,w1,w2,w6,w3],[107,3,4,30,28,24,29,36,9,41,16,13,195,31,35,99,1,100,172,86,197,0]),([w0,w93,w233,w1,w2,w5,w3],[87,122,23,88,3,1,2,26,4,18,92,86,89,97,101]),([w0,w92,w232,w1,w2,w5,w3],[98,90,7,87,24,10,26,23,25,13,86,94,122,93])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BN (BL stop_G7x2) (BL stop_G7x3)) (BL stop_G7x4))) (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BN (BL stop_G7x7) (BL stop_G7x8)))) (BN (BN (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BL stop_G7x11)) (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BL stop_G7x14))) (BN (BN (BL stop_G7x15) (BL stop_G7x16)) (BN (BN (BL stop_G7x17) (BL stop_G7x18)) (BL stop_G7x19))))) (BN (BN (BN (BN (BN (BL stop_G7x20) (BL stop_G7x21)) (BL stop_G7x22)) (BN (BL stop_G7x23) (BN (BL stop_G7x24) (BL stop_G7x25)))) (BN (BL stop_G7x26) (BN (BL stop_G7x27) (BL stop_G7x28)))) (BN (BN (BL stop_G7x29) (BN (BL stop_G7x30) (BL stop_G7x31))) (BN (BN (BN (BL stop_G7x32) (BL stop_G7x33)) (BN (BL stop_G7x34) (BL stop_G7x35))) (BN (BN (BL stop_G7x36) (BL stop_G7x37)) (BN (BL stop_G7x38) (BL stop_G7x39)))))))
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
set_option maxHeartbeats 0 in theorem stop_C7x35 : K true stop_T stop_t 6 stop_D6 stop_G7x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x36 : K true stop_T stop_t 6 stop_D6 stop_G7x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x37 : K true stop_T stop_t 6 stop_D6 stop_G7x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x38 : K true stop_T stop_t 6 stop_D6 stop_G7x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x39 : K true stop_T stop_t 6 stop_D6 stop_G7x39 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3)) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6)) (LN (LL stop_B stop_W stop_I6 stop_C7x7) (LL stop_B stop_W stop_I6 stop_C7x8)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10)) (LL stop_B stop_W stop_I6 stop_C7x11)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)) (LL stop_B stop_W stop_I6 stop_C7x14))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LL stop_B stop_W stop_I6 stop_C7x16)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18)) (LL stop_B stop_W stop_I6 stop_C7x19))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21)) (LL stop_B stop_W stop_I6 stop_C7x22)) (LN (LL stop_B stop_W stop_I6 stop_C7x23) (LN (LL stop_B stop_W stop_I6 stop_C7x24) (LL stop_B stop_W stop_I6 stop_C7x25)))) (LN (LL stop_B stop_W stop_I6 stop_C7x26) (LN (LL stop_B stop_W stop_I6 stop_C7x27) (LL stop_B stop_W stop_I6 stop_C7x28)))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x29) (LN (LL stop_B stop_W stop_I6 stop_C7x30) (LL stop_B stop_W stop_I6 stop_C7x31))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x32) (LL stop_B stop_W stop_I6 stop_C7x33)) (LN (LL stop_B stop_W stop_I6 stop_C7x34) (LL stop_B stop_W stop_I6 stop_C7x35))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x36) (LL stop_B stop_W stop_I6 stop_C7x37)) (LN (LL stop_B stop_W stop_I6 stop_C7x38) (LL stop_B stop_W stop_I6 stop_C7x39)))))))
noncomputable def stop_G8x0:=[([w11,w0,w1,w2,w34,w5,w3],[111,89,2,23,6,13,5,14,90,11,7,9,29,70,10,28,1,18,88,87,93,92,0]),([w22,w50,w0,w4,w1,w2,w5,w3],[90,89,15,3,22,1,21,39,13,43,46,88,182,20,14,102,156,162,86,91,87,93,0]),([w12,w0,w4,w1,w2,w5,w3,w171],[90,87,15,13,2,7,26,5,14,89,10,88,102,93,86,326,145,0]),([w22,w46,w0,w4,w1,w2,w5,w3],[95,89,3,14,22,15,1,26,41,9,51,6,87,100,5,4,7,29,48,39,2,156,162,92,99,90,93]),([w11,w0,w1,w2,w80,w5,w3],[111,92,10,2,23,7,8,3,18,5,4,21,89,19,87,88,96,118,93,0]),([w0,w4,w13,w1,w24,w2,w5,w3],[86,8,2,13,9,17,177,23,46,1,10,90,47,24,4,15,87,131,258,58,102,138,91,173,163,0]),([w28,w0,w4,w1,w24,w2,w5,w3],[90,86,8,2,6,13,50,1,9,21,17,39,263,4,87,91,89,261,180,0]),([w0,w70,w4,w1,w2,w5,w3],[96,5,21,3,94,22,49,10,15,272,89,6,9,1,7,86,88,20,33,28,101,105,0]),([w29,w0,w4,w1,w2,w6,w3],[104,5,137,15,6,4,176,12,2,16,128,28,106,95,139,3,86,107,91,96,88,0])]
noncomputable def stop_G8x1:=[([w12,w0,w56,w4,w1,w2,w5,w3],[94,87,2,26,20,14,9,11,7,92,15,90,204,89,0]),([w0,w33,w4,w1,w2,w5,w3],[145,13,17,94,8,2,1,14,4,15,7,86,89,88,9,87,20,36,42,18,12,101,105,110,0]),([w12,w0,w33,w4,w1,w2,w5,w3],[94,87,26,2,20,14,15,13,8,7,89,17,56,88,145,0]),([w21,w0,w9,w4,w1,w2,w5,w3],[99,11,92,14,15,123,19,29,23,255,2,87,89,4,16,88,168,96,167,0]),([w7,w0,w9,w4,w1,w2,w5,w3],[112,3,6,15,17,22,9,7,8,20,89,19,123,119,2,29,23,90,87,92,40,32,33,54,129,94,93,142,209,0]),([w22,w0,w9,w4,w1,w2,w5,w3],[95,3,15,14,19,6,2,41,22,89,132,23,9,29,90,8,87,5,59,32,33,7,112,92,93,162,99,156,231,0]),([w22,w16,w0,w4,w1,w2,w5,w3],[118,132,30,66,10,8,2,23,14,19,89,21,22,5,86,59,48,95,97,119,103,88,0]),([w7,w0,w4,w13,w1,w2,w5,w3],[90,89,7,9,22,13,4,343,2,19,10,5,23,3,12,15,88,86,92,87,93,112,119,0]),([w22,w0,w4,w13,w1,w2,w5,w3],[90,89,15,3,1,22,4,13,162,19,2,88,17,14,23,12,86,87,93,182,132,0]),([w0,w4,w23,w1,w2,w5,w3],[92,9,7,5,10,316,4,1,3,88,46,15,102,22,20,13,8,12,96,91,94,103,110,101,0]),([w22,w12,w0,w4,w1,w2,w5,w3],[90,89,15,3,26,2,7,22,330,4,13,88,5,86,10,87,93,132,182,156,0]),([w11,w0,w8,w1,w2,w5,w3],[93,20,1,18,104,92,26,14,10,87,88,7,38,3,89,8,9,86,121,111,0])]
noncomputable def stop_G8x2:=[([w7,w0,w8,w1,w2,w5,w3],[90,4,7,9,3,148,45,5,26,93,6,38,25,16,20,2,86,110,136,87,0]),([w16,w11,w0,w1,w2,w5,w3],[111,92,10,2,9,13,8,19,5,89,4,21,6,18,23,48,15,88,86,93,104,118,0]),([w0,w4,w1,w2,w6,w3,w172],[106,109,5,15,10,2,29,4,11,291,8,13,107,100,25,86,104,91,135,96,0]),([w0,w4,w1,w24,w6,w3],[5,6,8,10,31,268,2,96,109,1,4,241,28,86,12,24,62,91,88,93,104,0]),([w29,w0,w4,w1,w2,w34,w5,w3],[94,139,6,2,14,49,23,5,7,16,43,88,87,3,11,8,154,67,89,96,99,92,0]),([w54,w11,w0,w1,w2,w5,w3],[90,111,13,18,8,24,4,19,2,10,89,14,5,9,71,12,87,103,96,0]),([w54,w0,w4,w1,w24,w5,w3],[90,9,91,4,17,14,96,2,1,3,26,19,52,7,31,30,62,86,93,88]),([w11,w0,w1,w2,w6,w3],[5,3,10,6,2,11,4,135,12,8,106,9,109,13,14,29,28,18,111,121,25,104,130,88,0]),([w20,w11,w0,w1,w2,w5,w3],[111,93,29,10,18,8,3,1,9,4,14,5,88,2,11,87,89,92,134,0])]
noncomputable def stop_G8x3:=[([w11,w15,w0,w1,w2,w5,w3],[90,89,4,210,24,11,93,39,5,18,16,2,12,88,0]),([w36,w59,w0,w4,w1,w2,w5,w3],[90,89,22,86,31,19,15,20,4,11,26,24,99,87,279,91,186,0]),([w11,w59,w0,w4,w1,w2,w5,w3],[90,89,8,86,11,19,10,9,24,26,72,87,2,13,135,91,92,93,149,0]),([w106,w0,w4,w1,w2,w5,w3],[88,89,3,7,294,13,17,14,1,39,24,21,26,11,86,300,283,103,102,0])]
noncomputable def stop_G8x4:=[([w16,w21,w0,w4,w1,w2,w5,w3],[147,118,92,2,9,10,11,21,30,19,4,89,23,25,86,88,99,0]),([w16,w7,w0,w4,w1,w2,w5,w3],[119,66,21,2,47,9,4,8,19,30,22,118,89,5,7,90,6,92,23,40,48,54,86,94,112,0]),([w29,w0,w9,w4,w1,w2,w5,w3],[95,92,5,7,16,9,6,23,24,271,87,17,29,99,3,88,19,2,4,198,89,101,96,91,122,176,0]),([w29,w16,w0,w4,w1,w2,w5,w3],[118,139,5,92,30,10,2,21,19,23,16,3,4,7,86,89,88,122,95,0])]
noncomputable def stop_G8x5:=[([w121,w0,w4,w13,w1,w2,w5,w3],[94,86,3,17,2,4,46,7,26,23,10,34,13,1,87,90,76,103,173,91,163,93,0]),([w12,w21,w0,w4,w1,w2,w5,w3],[94,26,2,4,11,9,92,328,88,49,7,16,8,15,102,101,147,99,167,0]),([w12,w7,w0,w4,w1,w2,w5,w3],[94,26,13,15,2,88,4,7,22,331,89,17,14,3,90,93,119,112,142,92,0]),([w29,w12,w0,w4,w1,w2,w5,w3],[94,26,14,15,92,16,198,2,4,49,5,86,88,3,7,8,87,101,139,99,176,0]),([w21,w0,w4,w1,w2,w6,w3],[109,37,15,6,11,14,2,167,12,128,28,106,16,99,147,3,1,86,107,91,96,88,168,0]),([w7,w0,w4,w1,w2,w6,w3],[6,3,113,4,2,5,22,28,9,142,8,109,112,12,31,15,119,17,106,11,40,13,1,86,128,88,146,89,129,0]),([w20,w7,w0,w4,w1,w2,w5,w3],[90,119,9,3,4,1,22,5,6,30,93,2,17,54,96,88,89,134,86,236,97,0]),([w22,w0,w4,w1,w2,w6,w3],[109,15,41,14,3,6,4,2,22,156,28,107,31,13,132,5,11,95,57,1,150,86,142,106,91,96,89,162,0]),([w201,w0,w4,w1,w2,w5,w3],[90,91,2,4,3,7,11,9,26,88,87,25,98,101,103]),([w122,w0,w4,w1,w2,w5,w3],[90,1,9,3,2,4,96,24,288,51,30,88,31,19,25,12,103,86,0])]
noncomputable def stop_G8x6:=[([w60,w0,w4,w1,w2,w5,w3],[90,4,7,2,9,104,16,17,39,101,1,20,151,36,12,15,86,105,91,0]),([w204,w0,w4,w1,w2,w5,w3],[90,4,9,2,7,104,3,96,17,30,22,26,93,86,103,105,102]),([w0,w4,w1,w2,w116,w5,w3],[91,6,5,3,94,2,14,8,1,15,89,7,17,87,90,4,9,36,20,27,45,28,101,0]),([w0,w4,w1,w2,w246,w5,w3],[90,91,17,3,1,14,30,6,50,24,88,31,19,9,13,12,103,86,0]),([w14,w7,w0,w4,w2,w5,w3],[90,4,7,9,22,129,2,5,3,6,30,1,93,24,17,20,12,105,0]),([w0,w4,w1,w2,w169,w5,w3],[86,92,91,10,8,5,23,3,15,46,1,89,88,32,12,103,141,110,108,0]),([w0,w4,w1,w2,w25,w5,w3],[91,10,21,8,31,2,19,98,14,9,1,118,5,86,4,24,15,23,13,88,102,121,110,105,0]),([w0,w8,w1,w24,w2,w5,w3],[86,93,5,4,104,6,18,3,14,1,8,88,20,45,50,27,2,91,130,87,0])]
noncomputable def stop_G8x7:=[([w21,w0,w4,w1,w2,w34,w5,w3],[90,147,2,89,6,11,23,49,4,5,25,7,8,28,87,196,96]),([w7,w0,w4,w1,w2,w34,w5,w3],[90,119,89,2,6,13,9,4,43,23,14,88,20,25,1,184,93,0]),([w22,w0,w4,w1,w2,w34,w5,w3],[90,132,89,3,2,23,6,4,1,43,88,5,10,25,87,93,0]),([w29,w50,w0,w4,w1,w2,w5,w3],[94,99,20,21,15,1,10,43,39,16,24,88,30,89,3,11,5,92,7,67,101,86,176,198,91,87,0]),([w7,w0,w4,w1,w2,w118,w5,w3],[94,119,6,13,2,20,30,22,88,31,7,43,14,11,40,9,96,89,0]),([w46,w7,w0,w4,w1,w2,w5,w3],[151,9,43,5,22,3,1,6,89,15,112,8,20,46,87,4,7,95,48,39,13,88,142,129,91,94,0]),([w50,w21,w0,w4,w1,w2,w5,w3],[94,99,22,21,7,89,88,11,39,43,24,184,20,167,168,101]),([w50,w7,w0,w4,w1,w2,w5,w3],[94,21,13,1,15,88,39,22,89,3,43,46,5,10,142,129,112,90,93,196,0]),([w7,w0,w4,w1,w2,w41,w5,w3],[151,119,9,13,20,46,89,1,43,15,21,8,4,141,5,32,7,86,88,94,112,0]),([w22,w0,w4,w1,w2,w41,w5,w3],[141,132,89,8,13,72,9,46,10,1,5,2,32,7,12,86,87,95])]
noncomputable def stop_G8x8:=[([w88,w0,w4,w1,w2,w5,w3],[90,89,2,4,9,216,11,101,6,5,25,12,15,88,0]),([w145,w0,w4,w1,w2,w5,w3],[90,89,2,4,9,104,11,93,6,5,25,12,15,88,0]),([w87,w0,w4,w1,w2,w5,w3],[90,89,2,9,13,165,11,14,6,21,3,103,88,25,12,15,102,0]),([w11,w50,w0,w1,w2,w5,w3],[89,121,3,21,2,9,10,18,20,7,90,11,111,6,43,93,71,185,1,86,88,102,92,135,149,0]),([w11,w0,w18,w1,w2,w5,w3],[89,26,92,2,264,72,9,37,1,13,18,11,88,14,4,7,16,3,93,121,111,135,0])]
noncomputable def stop_G8x9:=[([w11,w32,w0,w1,w2,w5,w3],[89,88,92,2,338,39,26,21,13,11,15,4,14,3,86,0]),([w11,w12,w0,w1,w2,w5,w3],[89,26,92,2,324,14,9,37,20,1,87,13,18,88,4,7,86,93,111,121,135,0]),([w26,w7,w0,w4,w1,w2,w5,w3],[94,26,30,3,88,2,4,7,22,9,350,17,89,5,14,40,13,93,90,119,112,0]),([w36,w0,w4,w1,w2,w6,w3],[106,109,5,15,22,10,2,6,4,279,12,100,29,86,1,128,91,96,87,90,186,0]),([w10,w0,w4,w1,w2,w5,w3],[96,5,3,15,6,10,11,123,1,8,23,111,87,125,19,29,33,13,88,102,95,134,110,212,0]),([w11,w0,w4,w1,w2,w6,w3],[106,14,9,2,11,3,10,135,12,8,104,86,5,31,111,100,60,15,91,96,88,121,0]),([w20,w11,w0,w4,w1,w2,w5,w3],[87,93,15,10,1,134,8,3,9,14,5,88,111,11,52,96,89,92,86,97,0]),([w11,w0,w9,w1,w2,w5,w3],[92,121,14,11,8,23,13,18,17,19,259,87,2,52,6,4,89,88,149,95,93,135,0]),([w0,w153,w1,w2,w5,w3],[92,104,20,6,2,4,5,18,101,1,11,88,25,12,89,105,115,110,0]),([w0,w221,w1,w2,w5,w3],[93,92,20,15,1,104,96,4,2,6,5,25,12,88,105,89])]
noncomputable def stop_G8x10:=[([w54,w36,w0,w4,w1,w2,w5,w3],[87,90,24,9,89,22,19,17,26,5,14,101,91,86,105,0]),([w54,w11,w0,w4,w1,w2,w5,w3],[87,90,9,13,89,24,8,19,17,14,12,86,0]),([w11,w59,w0,w1,w2,w5,w3],[90,4,121,3,11,312,72,8,9,18,10,89,19,2,70,12,86,111,135,0]),([w7,w0,w8,w4,w1,w2,w5,w3],[90,9,7,3,26,5,38,46,148,93,89,17,22,92,86,20,112,119,110,87,0]),([w0,w152,w1,w2,w5,w3],[93,92,17,18,1,227,6,47,2,11,88,5,91,25,12,89,105,102,0]),([w15,w0,w4,w1,w24,w2,w5,w3],[90,4,9,143,3,1,50,305,17,93,30,24,2,5,89,54,88,86,98,97,189,0])]
noncomputable def stop_G8x11:=[([w47,w0,w9,w4,w1,w2,w5,w3],[99,89,23,36,123,14,3,7,92,11,251,87,8,6,4,16,15,90,190,96,253,0]),([w50,w0,w8,w1,w2,w5,w3],[86,8,25,357,13,21,20,90,10,6,16,1,9,18,89,71,7,28,87,93,130,91,0]),([w11,w7,w0,w4,w1,w2,w5,w3],[90,89,7,9,3,2,158,5,93,22,17,12,1,15,88,145,119,112,92,87,86,0]),([w0,w4,w1,w242,w5,w3],[93,20,1,15,96,4,10,3,2,39,89,88,16,27,7,13,24,86,91,110,115]),([w15,w0,w9,w4,w1,w2,w5,w3],[89,8,143,11,17,29,13,19,15,9,20,16,123,97,87,2,59,90,54,92,91,146,112,93,189,100,0]),([w11,w87,w0,w1,w2,w5,w3],[90,89,2,165,39,13,18,11,14,21,3,92,25,12,102,88,0]),([w0,w4,w1,w162,w2,w5,w3],[90,89,2,9,6,280,4,11,101,41,16,91,12,15,96,105,0]),([w0,w4,w157,w1,w2,w5,w3],[90,9,1,13,103,5,10,249,50,6,21,3,88,16,12,110,96,91,0])]
noncomputable def stop_G8x12:=[([w11,w0,w1,w24,w2,w5,w3],[93,121,5,4,18,104,3,14,8,1,88,9,20,2,24,11,86,89,98,135,0]),([w54,w50,w0,w4,w1,w5,w3],[90,89,22,7,9,26,19,3,91,1,88,102,96,0]),([w15,w7,w0,w4,w1,w2,w5],[90,89,4,9,219,11,24,6,13,3,88,12,110,0]),([w46,w0,w8,w1,w2,w5,w3],[87,92,10,18,13,1,20,6,8,23,22,89,4,7,86,12,91,130,104,95,0]),([w0,w211,w4,w1,w2,w5,w3],[89,91,93,6,2,23,20,3,1,102,25,11,12,105,96,108])]
noncomputable def stop_G8x13:=[([w12,w0,w4,w1,w2,w75,w3],[87,2,89,12,13,9,8,20,7,325,14,47,33,56,15,94,102,86,108,0]),([w20,w59,w0,w4,w1,w5,w3],[90,91,3,11,4,10,26,1,20,15,7,96,6,9,31,30,25,86,88,87]),([w0,w4,w73,w2,w5,w3],[183,101,110,51,10,3,15,6,4,2,16,89,88,7,33,12,96,105,103,0]),([w178,w0,w4,w1,w5,w3],[91,93,17,1,6,22,3,5,89,9,7,88,27,11,102,96,115,110]),([w120,w0,w4,w1,w2,w6,w3],[87,10,104,31,30,17,4,6,113,8,22,16,86,2,60,93,130,128,137,91,96,0]),([w0,w4,w1,w99,w2,w5,w3],[89,93,23,2,6,96,4,3,5,1,78,97,25,11,12,15,91,105,108,100]),([w57,w0,w4,w1,w2,w5,w3],[87,24,10,9,1,20,4,8,3,118,21,23,2,96,98,91,34,15,105,102,88,101,108,0]),([w12,w0,w4,w98,w2,w5,w3],[87,92,7,24,15,2,26,14,20,13,90,103,88,101,86,323,0]),([w59,w0,w8,w1,w2,w5,w3],[90,86,3,4,16,45,20,10,26,19,13,1,70,2,87,130,91,170]),([w54,w0,w8,w1,w2,w5,w3],[87,90,13,18,50,4,5,14,19,1,71,2,12,86,91,88,96,0])]
noncomputable def stop_G8x14:=[([w32,w0,w8,w1,w2,w5,w3],[88,86,1,3,337,15,5,14,6,9,92,93,42,18,64,27,32,33,7,16,12,102,0]),([w28,w0,w8,w1,w2,w5,w3],[88,3,15,7,92,322,16,26,10,17,6,38,86,21,4,1,87,0]),([w12,w0,w8,w1,w2,w5,w3],[87,1,26,18,20,14,37,13,90,22,16,34,9,103,88,93,69,136,130,170,0]),([w0,w4,w30,w1,w2,w34,w5,w3],[94,152,6,2,5,7,3,23,16,30,43,90,14,31,11,68,89,101,99,87,92,88,0]),([w7,w0,w4,w45,w1,w2,w5,w3],[94,19,13,15,89,22,17,88,3,26,2,4,355,10,5,86,92,112,119,0]),([w7,w0,w4,w37,w2,w5,w3],[90,4,7,9,3,2,178,22,17,6,13,20,1,151,11,40,33,12,15,93,88,89,0]),([w0,w110,w4,w1,w2,w5,w3],[87,93,15,89,10,7,20,13,12,110,86]),([w0,w9,w4,w1,w6,w3],[17,8,2,10,6,11,31,276,96,106,7,28,5,16,19,29,86,12,1,15,91,0]),([w16,w0,w4,w1,w6,w3],[91,10,2,5,21,8,19,31,106,28,4,7,35,86,11,25,15,96,103,0]),([w0,w4,w154,w1,w2,w5,w3],[87,92,9,10,1,20,15,8,3,96,22,89,88,23,48,12,103,95,110,101,0]),([w64,w0,w8,w1,w2,w5,w3],[87,10,38,20,18,1,8,3,21,118,25,16,4,86,26,246,23,61,11,88,96,136,93,111,0]),([w0,w8,w1,w2,w6,w3],[5,10,8,130,12,6,13,25,18,86,4,38,16,109,191,28,87,27,2,62,104,88,135,0]),([w20,w0,w8,w1,w2,w5,w3],[87,93,18,1,20,10,49,3,9,88,91,96,25,16,27,11,104,86,97,0]),([w0,w146,w4,w1,w2,w5,w3],[90,89,4,104,16,9,3,17,6,93,2,12,1,15,88,86,0])]
noncomputable def stop_G8x15:=[([w0,w9,w8,w1,w2,w5,w3],[87,10,18,17,13,6,8,7,123,22,16,23,92,91,86,42,27,93,88,130,170,0]),([w16,w0,w8,w1,w2,w5,w3],[87,10,66,9,21,20,8,7,92,16,118,25,4,15,86,96,18,23,104,88,91,0]),([w58,w0,w8,w4,w1,w2,w5,w3],[87,90,9,1,31,10,22,16,26,38,7,88,15,89,103,0]),([w0,w147,w4,w1,w2,w5,w3],[90,89,2,4,9,104,16,3,6,101,5,12,15,88,0]),([w0,w93,w1,w2,w5,w3],[104,20,101,1,26,18,4,3,2,87,10,38,88,136,24,96,86,0]),([w20,w0,w4,w1,w6,w3],[91,10,6,5,8,31,1,22,9,11,109,35,28,4,239,16,87,96,88,0]),([w0,w206,w4,w1,w2,w5,w3],[90,89,2,4,96,3,104,16,15,88,12,93]),([w0,w92,w1,w2,w5,w3],[93,5,30,96,104,3,4,25,10,24,26,88,7,9,66,20,86,0])]
noncomputable def stop_G8x16:=[([w16,w47,w0,w4,w1,w2,w5,w3],[188,118,89,36,21,30,10,9,2,7,92,8,4,25,90,99,86,87,0]),([w11,w7,w0,w1,w2,w5,w3],[90,4,7,9,3,158,1,5,39,2,93,18,89,25,20,12,88,92,111,121,0]),([w16,w15,w0,w4,w1,w2,w5,w3],[97,9,8,21,7,24,5,89,30,19,13,118,11,90,6,2,20,59,16,54,119,93,92,87,0]),([w42,w0,w8,w2,w5,w3],[93,5,1,18,26,256,10,3,6,4,86,25,23,16,38,2,136,87,88,0]),([w47,w0,w4,w1,w2,w6,w3],[109,29,36,4,16,14,10,114,128,253,12,8,113,9,1,86,91,99,106,96,90,188,190,0]),([w194,w0,w4,w1,w2,w5,w3],[90,4,1,30,3,96,17,11,250,10,9,16,20,31,19,12,88,86,103]),([w15,w0,w4,w1,w2,w6,w3],[4,3,113,5,11,9,29,100,8,12,189,16,109,143,15,17,106,91,2,20,57,13,1,24,86,97,88,96,142,89,146,0]),([w20,w15,w0,w4,w1,w2,w5,w3],[97,90,15,1,6,16,11,93,5,9,89,24,22,54,30,88,0]),([w0,w4,w13,w1,w2,w5,w3,w173],[94,87,13,47,15,11,4,22,7,26,88,18,58,1,103,90,93,96,91,86,0])]
noncomputable def stop_G8x17:=[([w105,w7,w0,w4,w1,w2,w5,w3],[94,21,3,30,88,39,22,7,43,2,13,5,9,20,10,24,40,31,46,142,129,112,91,89,0]),([w0,w110,w1,w2,w5,w3],[93,5,1,15,333,10,25,4,3,89,7,26,88,86,20,96,105,115,103,110,0]),([w0,w4,w19,w1,w2,w5,w3],[89,8,23,22,26,169,13,90,10,1,86,7,15,122,64,41,87,102,110,103,97,101,96,91,0]),([w141,w0,w8,w1,w2,w5,w3],[90,87,43,38,5,14,1,18,3,10,64,6,2,88,102,136,93,0]),([w58,w0,w8,w1,w2,w5,w3],[90,1,18,3,278,16,26,10,25,86,6,38,21,88,69,2,169,87,0]),([w11,w0,w8,w1,w2,w5],[92,14,7,9,2,26,295,11,8,86,16,25,10,23,38,89,87,0])]
noncomputable def stop_G8x18:=[([w0,w8,w13,w1,w2,w5,w3],[92,10,26,38,1,87,4,47,18,88,3,22,319,8,86,19,89,23,138,0]),([w134,w0,w4,w1,w2,w5,w3],[87,89,7,13,17,9,24,14,11,90,20,10,2,12,15,88,101,91,145,105,96,86]),([w197,w0,w4,w1,w2,w5,w3],[87,90,1,89,15,92,101,5,29,21,12,93]),([w195,w0,w4,w1,w2,w5,w3],[87,90,1,17,13,15,89,14,6,21,12,88,102]),([w0,w52,w4,w1,w2,w6,w3],[87,109,106,2,10,11,6,4,29,31,27,1,86,90,89]),([w0,w8,w4,w1,w2,w6,w3],[87,10,38,31,12,15,8,5,109,22,16,106,86,25,88,128,96,91,191,104,0]),([w0,w217,w4,w1,w2,w5,w3],[87,93,17,7,2,92,91,29,86,11,12,102,88,108]),([w0,w93,w4,w1,w2,w5,w3],[87,92,9,10,7,24,20,88,2,101,12,110,91,102,96,108,136]),([w0,w92,w4,w1,w2,w5,w3],[87,93,30,20,2,26,7,10,9,3,88,24,42,86,102,105,110,0])]
noncomputable def stop_G8x19:=[([w15,w0,w8,w1,w2,w5,w3],[90,1,18,3,4,26,153,5,38,50,93,6,25,20,16,86,88,89,103,87,0]),([w11,w0,w4,w1,w24,w2,w5,w3],[98,14,104,3,1,9,8,20,86,2,24,88,89,42,48,91,121,93,135,87,0]),([w0,w8,w79,w2,w5,w3],[5,1,18,302,26,13,10,90,25,16,37,86,14,3,38,93,27,7,92,87,20,9,88,0]),([w0,w77,w4,w1,w2,w5,w3],[87,93,1,30,20,2,10,9,7,3,88,42,12,89,91,105,96,108,110,0])]
noncomputable def stop_G8x20:=[([w141,w0,w4,w1,w2,w5,w3],[88,86,3,170,17,39,21,15,14,9,2,1,10,4,7,36,12,105,101,91,96,89]),([w55,w0,w4,w1,w2,w5,w3],[87,93,15,92,7,2,20,37,12,91,88,96,108,89]),([w26,w0,w4,w1,w2,w5,w3],[87,2,9,17,7,13,88,14,1,37,34,36,15,20,89,12,105,101,145,94,91,0]),([w58,w0,w4,w1,w2,w5,w3],[90,1,9,3,2,278,10,7,16,86,6,21,88,69,89,33,12,15,87,110,103,0]),([w42,w0,w8,w4,w2,w5,w3],[87,93,1,15,20,10,26,38,13,22,16,7,23,92,88,103,0]),([w144,w0,w4,w1,w2,w5,w3],[90,4,9,2,7,104,3,17,1,86,6,89,88,33,25,12,15,87,0]),([w0,w8,w4,w19,w1,w2,w5,w3],[87,89,23,7,10,8,22,1,38,26,3,90,16,15,41,103,86,122,93,0]),([w0,w77,w1,w2,w5,w3],[93,5,1,18,26,345,10,3,2,16,86,88,38,20,102,96,91,87,105,110,0]),([w15,w0,w8,w4,w1,w2,w5,w3],[90,89,9,7,26,3,50,38,16,17,93,153,22,5,88,143,97,86,103,0]),([w134,w0,w8,w1,w2,w5,w3],[87,1,26,18,20,14,13,90,25,4,16,9,88,10,69,37,34,169,93,89,136,130,0]),([w0,w43,w8,w1,w2,w5,w3],[87,10,18,13,20,8,1,6,123,25,16,23,238,26,27,32,33,2,86,88,91,136,93,130,104,121,0])]
noncomputable def stop_G8x21:=[([w46,w12,w0,w1,w2,w5,w3],[87,92,2,9,89,6,20,14,13,1,18,21,7,34,4,8,12,91,86,0]),([w0,w9,w4,w1,w2,w5,w3,w62],[95,89,8,16,23,19,6,11,10,24,9,51,97,87,41,40,5,90,29,7,92,2,93,199,91,235,96,99,100,0]),([w16,w0,w4,w1,w2,w5,w3,w62],[97,118,30,10,24,14,23,8,89,7,13,87,40,5,16,2,92,95,90,91,86,0]),([w132,w0,w1,w2,w5,w3],[93,92,15,17,1,47,228,4,2,88,11,5,25,12,105,96,102,0]),([w0,w149,w4,w1,w2,w5,w3],[93,102,92,2,303,39,20,16,15,5,4,91,3,12,96,103,0]),([w0,w9,w4,w30,w1,w2,w5,w3],[99,17,92,23,7,16,29,123,20,19,41,9,24,275,2,4,90,194,94,89,171,95,87,0]),([w16,w0,w4,w30,w1,w2,w5,w3],[118,152,41,92,23,2,21,19,30,16,4,7,8,90,122,99,89,0]),([w0,w216,w4,w1,w2,w5,w3],[87,92,23,2,102,13,14,4,1,15,96,5,88,8,12,103,101,0]),([w0,w18,w4,w1,w2,w5,w3],[92,102,26,2,9,264,4,72,16,3,1,15,88,14,7,13,91,103,101,96,145,97,0])]
noncomputable def stop_G8x22:=[([w0,w56,w4,w2,w5,w3],[93,5,15,204,10,26,2,3,7,16,6,4,86,23,92,33,87,105,96,110,0]),([w12,w0,w56,w4,w2,w5,w3],[87,89,2,26,9,13,20,14,11,7,15,94,92,6,56,88,86,102,204,93,0]),([w12,w0,w4,w30,w1,w2,w5,w3],[94,26,24,4,5,9,92,2,321,16,13,90,101,14,7,3,88,102,152,99,171,86,87,0]),([w0,w4,w1,w2,w6,w3,w62],[109,41,14,8,6,4,11,100,15,16,235,13,24,107,40,5,27,1,2,86,91,146,95,97,89,106,128,199,96,0]),([w42,w0,w4,w2,w5,w3],[93,5,1,23,256,10,24,6,4,87,26,9,7,92,86,2,33,103,102,88,110,0]),([w0,w4,w30,w1,w2,w6,w3],[109,5,29,41,4,2,171,3,16,28,113,128,9,106,152,104,99,86,91,96,90,0])]
noncomputable def stop_G8x23:=[([w67,w0,w8,w1,w2,w5,w3],[87,10,13,18,20,8,26,6,86,25,16,164,23,1,244,27,61,33,2,53,91,130,104,121,0]),([w192,w0,w4,w1,w2,w5,w3],[90,91,89,3,20,9,1,11,93,102,2,6,25,12,88]),([w14,w0,w4,w2,w5,w3],[93,5,1,30,129,10,3,4,24,6,16,88,9,7,20,12,103,105,96,0]),([w7,w0,w4,w1,w2,w5,w62],[90,89,7,9,4,2,346,22,11,24,93,5,6,12,46,88,0]),([w7,w0,w4,w1,w24,w2,w5,w3],[90,4,9,112,46,17,2,93,1,39,20,30,91,24,54,22,226,87,142,129,98,89,240,0]),([w191,w0,w4,w1,w2,w5,w3],[86,91,92,2,102,8,23,88,20,72,32,3,12,1,15,103,108,0]),([w138,w0,w4,w1,w2,w5,w3],[90,4,9,2,1,92,104,102,93,6,25,12,15,97,0]),([w188,w0,w1,w2,w5,w3],[91,93,92,5,2,18,10,88,25,12,105,89,104,102,96])]
noncomputable def stop_G8x24:=[([w0,w9,w13,w1,w2,w5,w3],[92,138,17,11,332,8,13,23,22,18,34,19,10,52,21,6,86,89,88,0]),([w12,w0,w9,w1,w2,w5,w3],[87,2,18,20,4,13,6,11,14,7,8,92,23,91,27,56,89,42,34,9,86,88,0]),([w0,w90,w4,w1,w2,w5,w3],[87,89,17,2,1,91,11,14,86,3,8,6,28,311,103,0]),([w107,w0,w4,w1,w2,w5,w3],[87,89,15,10,13,2,20,9,11,1,8,96,21,28,307,103,0]),([w0,w4,w95,w1,w2,w5,w3],[89,8,23,2,96,4,17,7,11,94,6,9,15,97,3,78,16,87,28,1,91,101,105,110,100,0]),([w0,w148,w4,w1,w2,w5,w3],[89,91,8,22,21,7,10,2,1,9,47,3,15,102,122,28,98,101,105,96,108,110,0]),([w0,w8,w1,w2,w119,w5,w3],[87,20,13,18,10,38,8,26,86,4,25,16,21,141,23,32,11,1,53,247,96,111,0]),([w179,w0,w4,w1,w2,w5,w3],[87,90,1,17,9,93,92,29,21,12,15,101,91,108]),([w0,w4,w1,w2,w117,w5,w3],[89,23,8,2,96,4,287,6,13,14,16,237,15,122,28,1,88,101,105,91,0]),([w0,w94,w1,w2,w5,w3],[93,91,5,52,3,26,22,17,11,104,31,88,102,86,0]),([w0,w94,w4,w1,w2,w5,w3],[86,93,17,91,11,31,7,26,104,88,22,102,0])]
noncomputable def stop_G8x25:=[([w12,w32,w0,w1,w2,w5,w3],[88,86,3,1,298,11,39,2,15,21,34,37,9,7,12,103,102]),([w32,w0,w13,w1,w2,w5,w3],[89,88,92,2,163,39,26,21,13,11,15,25,3,86,0]),([w32,w0,w4,w1,w2,w6,w3],[87,2,31,11,9,6,8,113,14,5,21,86,15,17,4,91,73,1,96,180,128,137,89,150,88,0]),([w0,w4,w13,w1,w2,w6,w3],[106,16,10,17,8,2,4,23,173,12,3,86,28,22,9,87,73,6,42,1,15,114,138,96,91,150,163,0]),([w20,w0,w4,w13,w1,w2,w5,w3],[87,49,134,23,10,22,15,17,3,1,16,90,4,131,52,76,86,102,96,0]),([w28,w12,w0,w1,w2,w5,w3],[88,102,3,15,92,7,2,6,16,26,320,13,4,21,33,86,0]),([w28,w0,w4,w1,w2,w6,w3],[106,16,9,10,17,31,2,107,6,21,261,28,86,3,4,56,87,1,15,91,96,150,180,0]),([w20,w28,w0,w4,w1,w2,w5,w3],[87,90,49,15,6,3,11,21,10,9,16,1,4,17,33,86,96,0]),([w12,w0,w4,w1,w2,w6,w3],[87,2,4,23,12,14,5,8,3,9,106,114,37,86,6,56,1,15,91,128,137,96,150,103,0]),([w135,w0,w4,w1,w2,w5,w3],[87,2,10,9,13,90,20,7,4,11,15,88,96,42,34,12,91,101,103,105,108,0]),([w59,w0,w4,w1,w34,w5,w3],[90,89,2,4,3,91,1,26,11,88,6,25,12,96,0]),([w0,w63,w1,w2,w5,w3],[91,2,17,3,14,90,7,24,18,31,26,11,52,88,86,310,102,101,0]),([w0,w63,w4,w1,w2,w5,w3],[87,2,30,17,31,7,90,14,26,11,91,88,86,103,101,108,0]),([w50,w0,w4,w30,w1,w2,w5,w3],[94,99,21,41,7,16,20,39,24,3,43,90,9,30,5,101,11,68,171,194,92,88,0]),([w182,w0,w4,w1,w2,w5,w3],[90,9,7,2,3,96,24,17,6,26,39,89,11,86,88,56,78,25,13,91,103,108]),([w0,w8,w1,w2,w41,w5,w3],[87,20,92,9,10,1,86,4,8,3,25,15,89,21,23,6,7,12,141,96,91,0]),([w202,w0,w4,w1,w2,w5,w3],[90,91,2,4,3,7,11,9,88,89,86,6,25,12,98]),([w11,w0,w48,w1,w2,w5,w3],[92,121,14,11,8,23,13,18,7,5,111,6,2,349,89,19,86,88,95,93,135,104,265,0]),([w76,w0,w4,w1,w2,w5,w3],[90,4,9,2,7,96,24,267,17,11,101,26,30,86,25,105,103]),([w126,w0,w4,w1,w2,w5,w3],[87,93,15,2,7,92,10,20,23,11,21,12,86,102,88,115,108]),([w0,w108,w4,w1,w2,w5,w3],[89,91,8,22,6,1,10,13,90,21,9,7,41,28,15,122,102,101,96,108,0]),([w200,w0,w4,w1,w2,w5,w3],[90,91,2,4,3,1,11,30,10,19,88,87,31,9,25,13,12,103]),([w0,w44,w4,w1,w2,w5,w3],[87,17,1,11,10,6,91,8,3,123,22,29,16,86,125,96,102,88,105,101,108,0])]
noncomputable def stop_G8x26:=[([w59,w0,w4,w13,w1,w2,w5,w3],[90,89,8,22,19,23,86,3,11,13,26,24,87,4,173,163,91]),([w54,w0,w4,w13,w1,w2,w5,w3],[90,87,24,9,13,89,19,8,22,12,86,91,0]),([w0,w8,w1,w2,w34,w5,w3],[87,49,45,6,18,90,13,16,1,14,5,23,102,70,27,7,9,28,89,86,91,93,0]),([w22,w15,w0,w4,w1,w2,w5],[90,89,4,16,9,282,3,24,6,93,5,88,12,0]),([w0,w8,w4,w79,w2,w5,w3],[87,92,9,7,10,20,16,26,90,14,22,1,38,15,103,88,89,101,0]),([w0,w224,w1,w2,w5,w3],[92,91,10,2,5,13,88,1,3,18,25,12,89,96,102,108,110,0]),([w203,w0,w4,w1,w2,w5,w3],[88,91,92,2,3,1,6,89,86,12,102]),([w196,w0,w4,w1,w2,w5,w3],[87,88,13,1,15,92,89,2,21,39,12,102]),([w0,w8,w19,w1,w2,w5,w3],[3,1,18,26,169,90,25,16,8,86,34,10,23,19,87,38,41,89,131,64,37,94,103,0]),([w35,w0,w4,w1,w2,w5,w3],[90,4,1,9,2,3,16,284,7,41,6,101,260,24,33,12,88,86,91,0]),([w205,w0,w4,w1,w2,w5,w3],[90,91,2,4,7,3,26,47,104,88,87,25,103,102,93])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BN (BN (BN (BL stop_G8x4) (BL stop_G8x5)) (BL stop_G8x6)) (BL stop_G8x7)) (BN (BL stop_G8x8) (BN (BL stop_G8x9) (BL stop_G8x10))))) (BN (BN (BN (BN (BL stop_G8x11) (BL stop_G8x12)) (BN (BL stop_G8x13) (BN (BL stop_G8x14) (BL stop_G8x15)))) (BN (BL stop_G8x16) (BN (BL stop_G8x17) (BL stop_G8x18)))) (BN (BN (BL stop_G8x19) (BL stop_G8x20)) (BN (BN (BN (BL stop_G8x21) (BL stop_G8x22)) (BL stop_G8x23)) (BN (BN (BL stop_G8x24) (BL stop_G8x25)) (BL stop_G8x26))))))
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
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x21 : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x22 : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x23 : K true stop_T stop_t 7 stop_D7 stop_G8x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x24 : K true stop_T stop_t 7 stop_D7 stop_G8x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x25 : K true stop_T stop_t 7 stop_D7 stop_G8x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x26 : K true stop_T stop_t 7 stop_D7 stop_G8x26 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LN (LL stop_B stop_W stop_I7 stop_C8x2) (LL stop_B stop_W stop_I7 stop_C8x3))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5)) (LL stop_B stop_W stop_I7 stop_C8x6)) (LL stop_B stop_W stop_I7 stop_C8x7)) (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LN (LL stop_B stop_W stop_I7 stop_C8x9) (LL stop_B stop_W stop_I7 stop_C8x10))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x11) (LL stop_B stop_W stop_I7 stop_C8x12)) (LN (LL stop_B stop_W stop_I7 stop_C8x13) (LN (LL stop_B stop_W stop_I7 stop_C8x14) (LL stop_B stop_W stop_I7 stop_C8x15)))) (LN (LL stop_B stop_W stop_I7 stop_C8x16) (LN (LL stop_B stop_W stop_I7 stop_C8x17) (LL stop_B stop_W stop_I7 stop_C8x18)))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x19) (LL stop_B stop_W stop_I7 stop_C8x20)) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x21) (LL stop_B stop_W stop_I7 stop_C8x22)) (LL stop_B stop_W stop_I7 stop_C8x23)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x24) (LL stop_B stop_W stop_I7 stop_C8x25)) (LL stop_B stop_W stop_I7 stop_C8x26))))))
noncomputable def stop_G9x0:=[([w36,w0,w4,w1,w2,w5,w3],[93,5,15,19,103,22,186,2,10,105,6,4,23,89,3,12,91,96,0]),([w11,w0,w4,w1,w2,w5,w3],[92,14,7,9,2,20,174,8,13,11,26,110,1,15,16,89,23,60,103,91,96,157,0]),([w0,w4,w1,w2,w5,w3,w172],[93,92,5,54,15,104,20,3,88,4,2,11,6,25,12,16,89,103,174,96,91,0]),([w21,w0,w4,w1,w2,w5,w3],[93,1,15,37,11,168,6,2,51,10,105,88,7,16,92,3,33,12,91,96,0]),([w7,w0,w4,w1,w2,w5,w3],[6,3,1,9,90,5,2,192,7,4,22,30,8,93,20,31,17,13,105,11,40,12,103,96,91,146,0]),([w22,w0,w4,w1,w2,w5,w3],[93,1,30,281,3,51,10,8,6,4,2,22,88,9,31,7,5,11,59,13,12,192,103,91,96,0]),([w39,w0,w4,w1,w2,w5,w3],[93,91,20,29,36,23,17,26,7,105,4,92,87,9,11,25,101,96,0]),([w29,w0,w4,w1,w2,w5,w3],[104,20,1,101,17,9,4,2,6,16,105,88,7,92,3,24,33,12,91,96,115,108,0]),([w0,w4,w1,w24,w2,w5,w3],[96,4,8,14,23,2,17,30,31,93,1,91,226,6,86,24,104,9,54,45,58,103,115,108,268,0]),([w121,w0,w4,w1,w2,w5,w3],[93,5,30,96,104,3,4,17,2,26,88,7,9,31,1,20,24,45,76,86,103,115,108,91,0]),([w11,w0,w1,w2,w5,w3],[5,8,13,7,9,174,14,1,6,92,2,4,26,11,93,18,10,23,25,105,157,0])]
noncomputable def stop_G9x1:=[([w120,w0,w4,w1,w2,w5,w3],[93,17,1,15,104,31,20,4,6,86,22,88,7,103,157,16,3,33,60,12,91,96,115,87,0]),([w0,w4,w1,w2,w41,w5,w3],[92,91,10,2,21,20,23,13,8,26,1,46,4,15,89,32,7,96,110,0]),([w0,w8,w1,w2,w5,w3],[5,8,26,1,23,10,157,13,6,45,16,93,4,38,136,18,2,105,174,0]),([w0,w52,w4,w1,w2,w5,w3],[92,93,5,15,16,1,26,20,304,6,4,2,23,105,86,87,103,0]),([w0,w8,w4,w1,w2,w5,w3],[5,8,26,23,10,157,1,31,86,38,93,22,92,16,7,15,87,25,96,91,136,105,0]),([w0,w4,w1,w2,w34,w5,w3],[91,6,2,49,5,23,89,14,7,9,184,17,3,87,70,1,27,25,26,28,15,102,96,103,101,110,0]),([w47,w0,w4,w1,w2,w5,w3],[93,29,19,15,36,190,16,4,51,89,10,105,8,90,33,12,103,91,96,115,0]),([w15,w0,w4,w1,w2,w5,w3],[4,3,1,9,90,5,11,146,8,26,6,89,16,93,20,13,24,17,7,2,59,27,33,15,103,105,96,91,115,192,0]),([w0,w4,w1,w2,w5,w3,w173],[93,91,20,13,6,17,22,7,26,11,31,4,104,88,58,1,87,103,108,115,96,0])]
noncomputable def stop_G9x2:=[([w46,w0,w4,w1,w2,w5,w3],[92,16,5,9,96,3,91,6,10,26,1,23,15,8,2,87,7,48,108,89,115,110,103,0]),([w50,w0,w4,w1,w2,w5,w3],[96,21,8,22,10,20,23,89,7,91,4,2,9,15,196,3,272,43,26,86,1,71,33,103,101,115,108,110,0]),([w0,w4,w1,w2,w5,w3,w62],[93,1,199,13,51,10,24,6,4,9,8,89,16,7,88,40,5,27,33,12,2,146,103,105,96,91,115,0]),([w0,w4,w30,w1,w2,w5,w3],[93,5,1,29,194,41,19,9,24,4,105,16,92,90,20,2,33,12,104,91,96,115,0])]
noncomputable def stop_G9x3:=[([w0,w9,w4,w1,w2,w5,w3],[96,17,11,31,6,23,8,92,7,9,91,10,16,87,15,2,29,5,19,32,33,54,108,101,115,110,276,0]),([w16,w0,w4,w1,w2,w5,w3],[91,10,2,66,8,21,5,23,92,7,4,86,9,11,19,48,25,54,15,96,101,108,115,110,0]),([w32,w0,w4,w1,w2,w5,w3],[3,7,30,2,90,11,202,1,20,31,14,39,86,9,103,21,88,4,73,25,87,12,101,105,96,91,110,203,0]),([w0,w4,w13,w1,w2,w5,w3],[92,23,7,16,10,317,13,17,4,8,2,19,15,22,1,102,73,5,26,6,103,203,96,91,110,0]),([w28,w0,w4,w1,w2,w5,w3],[92,7,16,9,10,180,3,17,6,2,88,21,1,15,5,4,56,47,13,12,103,89,202,91,96,110,0]),([w12,w0,w4,w1,w2,w5,w3],[3,1,11,9,26,87,4,2,20,92,203,14,8,37,7,15,86,6,56,102,23,18,16,103,101,96,91,110,202,105,115,0]),([w0,w4,w17,w1,w2,w5,w3],[93,5,21,15,96,11,7,26,91,17,23,2,92,4,105,86,267,33,25,115,108,0]),([w0,w4,w1,w2,w6,w3],[5,10,6,8,2,11,115,12,31,4,23,128,96,9,16,91,28,13,15,108,103,0]),([w20,w0,w4,w1,w2,w5,w3],[91,10,6,49,31,22,5,23,1,93,11,30,236,4,16,87,54,76,96,103,0]),([w59,w0,w4,w1,w2,w5,w3],[96,4,3,11,10,20,90,9,30,26,2,91,31,19,86,250,88,1,70,25,103,105,101,115,108,110,0]),([w54,w0,w4,w1,w2,w5,w3],[91,13,24,6,5,9,90,14,26,31,11,17,4,2,19,30,87,88,1,71,25,96,103,105,101,108,115,110,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BN (BL stop_G9x1) (BN (BL []) (BN (BL stop_G9x2) (BL stop_G9x3)))))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x3 : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LN (LL stop_B stop_W stop_I8 stop_C9x1) (LN levelEmpty (LN (LL stop_B stop_W stop_I8 stop_C9x2) (LL stop_B stop_W stop_I8 stop_C9x3)))))
noncomputable def stop_G10x0:=[([w0,w4,w1,w2,w5,w3],[5,6,8,26,9,2,10,108,13,16,1,4,30,105,31,23,7,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (14772314457394601983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 272501104171917804762176114203109056511
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨34, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨34, by omega⟩ ⟨35, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨35, by omega⟩ ⟨51, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨34, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨35, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨51, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_128073__k13

theorem PEqualNP.Outside.V_meta_128073__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14772314457394601983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14772314457394601983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128073__k13.Main.upper, PEqualNP.Outside.V_meta_128073__k13.LB.lower⟩
