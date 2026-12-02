import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126078__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xff55ff55aa00aa00ff55ff55aa00aa00ff55ff55aa00aa00ff55ff55aa00aa00
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0f0f0ff0f000000f0f0f0ff0f000000f0f0f0ff0f000000f0f0f0ff0f00000
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xbb11bb11aa00aa00bb11bb11aa00aa00bb11bb11aa00aa00bb11bb11aa00aa00
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0f0505f0f000000f0f0505f0f000000f0f0505f0f000000f0f0505f0f00000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffffff55aa00aa00ffffff55aa00aa00ffffff55aa00aa00ffffff55aa00aa00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xaf05af05aa00aa00af05af05aa00aa00af05af05aa00aa00af05af05aa00aa00
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaf0faf05faf0aa00af0faf05faf0aa00af0faf05faf0aa00af0faf05faf0aa00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaf0fab01fefcaa00af0fab01fefcaa00af0fab01fefcaa00af0fab01fefcaa00
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_41
def pairsG : List (Nat × Nat) := [(0, 32), (1, 9), (8, 9), (8, 40), (33, 32), (33, 41)]
def r1sG : List Nat := [0, 1, 8, 8, 33, 33]
def r2sG : List Nat := [32, 9, 9, 40, 32, 41]
def mpG : Nat := 0x3f
def pool6G : List Nat := [36426173390880]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0000000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ba6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 4 := S_41.noCircuit

namespace S_52
def pairsG : List (Nat × Nat) := [(0, 32), (4, 20), (16, 20), (16, 48), (52, 20), (36, 32), (52, 48)]
def r1sG : List Nat := [0, 4, 16, 16, 52, 36, 52]
def r2sG : List Nat := [32, 20, 20, 48, 20, 32, 48]
def mpG : Nat := 0x7f
def pool6G : List Nat := [57398817464352]
def xsM : List Nat := roots_52.map (· &&& dom_52)
def goalM : Nat := goal_52 &&& dom_52
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8746a82e
  | 3, 0 => 0xd507ba8b8dc8e6ba62972e651b5e8d6316cdb54b01e72fcb
  | 4, 0 => 0x62972e65
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88008800044000000460002000200021000000010000088000000880000400040004000620022000000010001000100000
  | 0, 1 => 0x11001100110000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x815335731353156315431323
  | 4, 0, 0 => 0x1353
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 53 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e8f950b837870
  | 0, 1 => 0x7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2c84b16bda7496
  | 0, 1 => 0x7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_52 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_52 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_52 goalM u ys) : RunD dom_52 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_52 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_52 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_52 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_52 roots_52 goal_52 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_52 goal_52 := by
    have h0 : isConstB dom_52 goal_52 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_52

theorem low_52 : Lower dom_52 roots_52 goal_52 5 := S_52.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c, 32, 34)] (by decide +kernel) (by decide +kernel) low_41

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 32), (4, 20), (5, 21), (16, 20), (16, 48), (17, 21), (17, 49), (52, 20), (53, 21), (33, 32), (36, 32), (33, 49), (52, 48), (53, 49)]
def r1sG : List Nat := [0, 4, 5, 16, 16, 17, 17, 52, 53, 33, 36, 33, 52, 53]
def r2sG : List Nat := [32, 20, 21, 20, 48, 21, 49, 20, 21, 32, 32, 49, 48, 49]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [58502640836640]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 2
  | 4 => 27
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdfcf3c2f21e0c5f6
  | 4, 0 => 0xfbba17ddea0d9de9cf1e7bb9cc73faabcc341d23cb260c72be962982a0563dbd9c778d23910124df701ec6ec6d7445de6c2657a567ffccd0666f695865d27675600260f0585c042a468de907447c45c440d8a9ba3f8abb813f58217f3ddc1e4c360edae134b04f6f2f79f196
  | 5, 0 => 0xd6ebbf24c718bdfca9f456be9c09c6a777ec0a576f7e33ba4e565e094b506e3348a5ed254757feec42547b2634e74be6327f83aa218c6610
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0000000c000033003300330000cc0000000000022002200220022cc000400cc00073003300000000c000c000c000c00003200000032
  | 0, 1 => 0xcc00c800cc00cb3003000330030cc008800cc0088100010001000188008800cc00cc0000000330033cc000000cc00032003200320032
  | 0, 2 => 0xcc00c000cc00000003300000033cc000000c000033002200000000c8008800c8008b3003300300030c000c0000000032003200220022
  | 0, 3 => 0xc000c000c0000000011000000110c000c000c000f2000000320000cc00880088008b2003200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x430988203
  | 4, 0, 0 => 0x13436412036415424415121412661492624412601413d214138e446a42a44a02a41242c41242b44856a4125074314244
  | 4, 0, 1 => 0x113764127a444936a41353b41243c41251b412341416521412701415c244092ca4
  | 5, 0, 0 => 0x249368249424512431228921391402092c86124245909212281212290026a428012501412424b289212294490936a2724245
  | 6, 0, 0 => 0x124244
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc603ff8c602b64c7e7f80d618e06
  | 0, 1 => 0xfffb5feeff0019adfc07fc7e3fe6
  | 0, 2 => 0xd7e0e07c603b80ef93f86d603fe4
  | 0, 3 => 0xd60040329e71e0ef93f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6bbfffe142964ffffe5106b8000
  | 0, 1 => 0xe7fb9fee7f9611a7b81aee7fa9ee
  | 0, 2 => 0xe7f8601e7fb850a7bbfff0002964
  | 0, 3 => 0x6b8601f9469eee5d2840
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 13
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd352ff6d0f2582fc3d1acaea456bc0b9736108a920bac4b81033d7c6d3d5392531db19e50a540c030c22fcb2ff20cfc22d1617b
  | 5, 0 => 0xefae9e0ce28df28bac23ff76a7355e989f0353f58c308bbb8ae29d82531db19e43ca2f9115d5e500
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa100610000002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1af8550
  | 5, 0 => 0x55555
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 27 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030000, 33, 49)] (by decide +kernel) (by decide +kernel) low_41

def isoMv_45 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_iso isoMv_45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 32), (1, 9), (4, 20), (5, 13), (5, 21), (8, 9), (8, 40), (12, 13), (12, 28), (16, 20), (16, 48), (17, 21), (17, 25), (17, 49), (52, 20), (53, 21), (24, 25), (24, 28), (24, 56), (60, 28), (33, 32), (36, 32), (33, 41), (33, 49), (37, 45), (44, 40), (44, 45), (52, 48), (53, 49), (53, 61), (60, 56), (60, 61)]
def r1sG : List Nat := [0, 1, 4, 5, 5, 8, 8, 12, 12, 16, 16, 17, 17, 17, 52, 53, 24, 24, 24, 60, 33, 36, 33, 33, 37, 44, 44, 52, 53, 53, 60, 60]
def r2sG : List Nat := [32, 9, 20, 13, 21, 9, 40, 13, 28, 20, 48, 21, 25, 49, 20, 21, 25, 28, 56, 28, 32, 32, 41, 49, 45, 40, 45, 48, 49, 61, 56, 61]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [36357100806193]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 4
  | 4 => 84
  | 5 => 954
  | 6 => 1744
  | 7 => 460
  | 8 => 27
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda1dc307c16836d0848e35a342c17e37
  | 4, 0 => 0xc2808ec7c0b24e6dc0853e3fbd500166ba22ba22b91bd2e2b8fde60bb8033200b71e1a82b4c844eeb484aef7b15d557aae194fdbadac414dad5bb3c0a87bb3ec99f00bb598e52c0497dc673a8d100c328cd8f0cd8a8a6e1f852e229b7873d2f67792842a7733d37275578c927538e9b470e630c47026ff316fea250c6e0ff0f06786c39f64999d935c40117e4fc550194f1b481c4b4354c64b0620044a87c14d4949526d4934bf894620cd56432807003d50e3e13c235e2736fd4206330462632e125f6426cc788a23e59b1a22a784fe1fd9410a1f7462fb17709b5e16e487ff13a12c1b11f82b100af953b20a9aa2fa0a3b23fa0a22b7e504e2b30601f14723
  | 4, 1 => 0xfc7f5199fc43e23cfb425210f8923855f6cc1d38f1eac911f1975030ed1cf9a9e66e0496e29f9996e1c7a1fcd9b15b86d9a37655d42a88accd157127ccdbdb29cbf5d000ca160477c9ea0d5fc82d805c
  | 5, 0 => 0x12bcfa891248a9a010fa5e2d10db46b110871bf7107ece26103ed5071034660a0fe533b60fccc18d0fade42b0f8cd0a30f6e10d50ea3027e0e62ec030e4944db0e3091c50e1f84460deb92760d6489950c6ce1560c599a090c55b0240c0b4b5f0b9d99050b8c13510b33c2ff0b0632a30a8827650a105bd409844875097b9c2208bb2bbb0887377e0875545c085b54580792b4b3076d1c940714562206f8938406f0e5a506b5a56a06376bb705f1f97505bff7d105b88bfa0536adc704ff6d8c04e1407004c5b8cb049a94e9045629b903da44dc031b255303013fb502dfdd2e02c92c7a01b95d3801abd115015ed70f0118915d00490148003158be00051187
  | 5, 1 => 0x2535970d24db21b024d6e65524c9619023dac66923d16713237f05ec22fc56ad2234a5e2221abd1b215c23eb21412ed021282d221fc0bd931ee0d2151e007e9b1dfaa2761ddca70a1db134711da1cde31d9f99951d3da1e21d0434671cdee35c1c4daaf61c46bb5d1c2302aa1baa52611ba383df1b7bcfa21b1e3f021a9387c91a317d9119d5282319a56a32194914c41925f81818eeaaac18e9163918ce4582185f2273182e97bc17f75781177404a71755e55017449e6916a8e23c16a36e751683cd751671c00015f8907c15d2410315b0678e157b2343150cead614cb51d614a5755413cd77ae13c2a636138a551c136ec6f6135bac3412f2a03e12c74be6
  | 5, 2 => 0x348b5453347ec7cf346d9d3b3462984634378c8634201717341c2cf533ae552b33280a6532fe487632b0f4843253421f31e8ee4231513d2331143ba530dc45ff30d490ff30b66f27303b38802f8de0812ea310882e5e9ca52dbb66e82da292fc2d9251832d7866ba2d336fed2cdca8902cc421ce2cb8018d2c6771a92c4d76492c2a0eab2bf7f1ef2b9941372b9702332b90933a2b8e07952b295b8d2b03bd352acfd1142a7454f32a59a91e2a2c3afe2a203ba329f668c629d0e7162996e8bf292c873e292457ad2910162228a89f9f285b17992814edd327f6398a27e6e9d827dc9dd426c35d1526aa58f6269038a32623b96a259f444d2561707425373ae3
  | 5, 3 => 0x441bfaef43e3c1af438877ba43285d0e42d9b00242ac261f423aed8242169fcd41b466a7417c77264130000b40cc3f69406d8eb1403aee8b400b2bf43f87af993f7f18953f49697e3f1f9ea13f0088783eeb6d8e3ee32fb23e5e0c243e4d1d3c3e2b606b3dab00903d35f52b3d2781c33cef49a43c8ed2b43c702cc33c66b0cf3c235e273c1c41a23c0800173be507a23b6d78b23b3491e93b31f9953b1236703af806e43aec227a3a600f1b3a34a50439fa0a913942dd0138a1b82a389db603373f2475372801c0371277c236c5303e36b3c70a3653434c363cd59436154f1f360a010b35d002b4352c8fd735256d7e34e48e7c34c39fe534c148fe34a07c78
  | 5, 4 => 0x54408bb054177ed153e9211253d0845d5387f6935306b3f552fb79f152a8033d5229dcde520a42a551c3971e51b216715192efb85175ef0a5008df634ff5b73e4fe675234fc0ffad4ef823304ee212a34ec674bb4ec178504ea8a5284d8274794d72037d4d1dee504d1686564c4490904c3ed84f4be027974ba9dd8f4ba1ef054b7877a44b19c6ec4b15dba649f9baf849a8b399498dbb12494f12e84939c907492ffb6c48fb3ba848e9dba048df3a0748dd722b4894dff84880894f486946d04863ed13480298e647ecdc2247b36ea7475f5a0a470e8b964654e3234621ca1c45f6326b45d2ba7045a8de79451ab81744faf96444a534b6448bfad74466c870
  | 5, 5 => 0x65698cf064dd799164c5427664ad178763f6178e63cc70aa639ac23563874e4a635f294e632485cf63179a5a62c2103e62b8e9a2626ea91361e295b461c1332d6118de0a60fd545a60aa4fd660a46946604d86715fef2f9b5f907ee35eb24da35e99d8fa5e5e6dd05e3438cf5e2360625e0448e65d6a47205d5984645d4d55bb5cd6e6605c9852b35c9063b45be1c5955b37feab5b1806fb5b1561a45acdcd825a895a9d5a6f5c0d599fecd85924e1e959000f1458795632585cc53457c63472579d1eab578c37135783e4cc57451bde56dbaba4566b470e55eef66755d2342e558cbd415562fcac5560aaac555fd872553f83b254d311d3548d5a02547e99d3
  | 5, 6 => 0x7625c6ff75d1a1d47517cdda74b91d22747e20c37476e853743ce9fc7439bc5d73ea053b737b6301734ac6527340d73572e70adb72c0ffef72a9dd42720bf86871c3391c71bd17707177f70f70f1e388709332d06feeed606fe9af1e6fc84f5e6fa187e36f9b974c6f903ca86f5da8176f19e4f96ee38a806ea7f8076e4eb93d6dd2c6d76d88ea426d8144926d1d6f636d090ffb6c4a48256bc709b36bc516456b20a0526b0b46236abc47e56a948cf36a63f0e96a08f3676996cfd86928cedb68ca1e2368be204768a4d1d7686aa09b6827279067feea3b67e2a04867dac5d467d4547c67a18776673875a566fe2a58664ff51e6638c28d661c165065fc3792
  | 5, 7 => 0x88e15bab88cabc2b881524af880fb7cf87e29b6187e1305b8783eaa9868f2714867d343f864400de8630765c85b388b0856293158519d3c984dce2c3845f33c384546dd483ee327383ba013d83af4954837c458182d823ce827b76ad8255920c823b7f4a821cc5f581549bd48098f02b80145ab98008c2107fb5aa017ef2b1a77e884e727e773aff7dfaed847dbac0437cddbe387cc9d6a17c88a04c7bf1a0d47af822237a99716b7a95e7597a7582db79fb403779f46cea798f53ed78fe81b578f80efa786df510786bfb9b785fe0af782e51cd78200bf8780066bb77f8d34977d5638677969a987792842a778e6eb67774535c776e244976ed86bd7656c442
  | 5, 8 => 0x9a633b5299bcda259964d5a899070f8498ff049198e52c04988239ef98463e909830d98c97ab08819780ec70974c57c9972a879896f5fc1896ca7ee1967d29bb9665498c95e6237995ce1bb39585cf02956f6afb95646c7b953d96039529611c94d2b41594b57be3947f715f94590a30940aef3a93cd18fb930c44ae9300ac059279d87b924f24e991415233913d335e90e2a17b8fde585b8f4c0f288ebffbc98eabe3318e70a3108e481e188e2a43758de96d608dbdac1e8db48d2d8daff92a8dad40268d997f8e8d342e298cd4b4358c88cb6a8c48a0d68ae11f7e8acc9ecc8abd1cce8aa47fd58a0e805c8979cf6a89756d7c896dc099890e09d788f3f33d
  | 5, 9 => 0xae9df82cae94753cae41a2beae12b306ae0d3855add590a2add3520bad7857eaac9eb3a8ac619327ac46d642ac03d614abd017bcabbac2e3ab9f7b0dab2d2b43aaa2f276aa2ce64ea9928971a8bb0728a85c5670a84ad7cba8225819a7f71eb3a72082e6a6c502f0a6ab6511a566d8c8a50eccf0a4bec7c8a4855e9da4353d8fa4205ca2a3944943a385fe79a310fca0a2c8154ea288daa7a271e244a1bb3910a19d86709fdf66179fa258349fa03d9a9f750f419f6a0a4c9f27891d9f1a69c89f165e899e5374029df9ba5b9dbe41ab9d1ee3079cc45b469c8611d09c6816649c65aa8e9c4824579be9739f9bdc03059bc2a6209ba60e379b49b8c99ac35dce
  | 5, 10 => 0xc0646c8abfcbb2c5bfc1ade2bf9ff111bf3c4bafbe83c5f0be75d928be3ef3f1bdc9c5c9bdaf7543bda34a63bd5ffd5dbce9241ebcdb1be3bc60b320bbe89c19bb922986bb2cd889bad04b12baa306eab9fb4968b9e984a9b9b0172eb98ad3f1b9516676b8fde60bb8dec565b7e54a1ab72d2784b6e7999db6a1207db5dd8a4fb5d950d1b5a70723b53143a7b4c64ae7b498192db497ef11b46bce92b387fb55b36f1251b324a4ecb2f90c95b2dc0f52b2928f25b1aa0eafb1a676b4b19dfa0fb198e662b14cc3b5b13f4957b13c63deb10ee878b0fda471b0b0507fb0745d9cb059d610b016ccfcafe84a3dafe32371af97ab48af82412daefca8e4aecc94dd
  | 5, 11 => 0xd21365edd1e10669d0c5d896d0af56ebd051823dd0012603cfff838ccfb88ecbcf7f3c53cf514943cecf96e2ce927ef6ce83eb79cdc05ba8cdb92136cd167fabcce0355dcc7cec14cbace4c8cb9998d5cb7e7cf9cb31aad9cabfbde7ca97f0e9c93424fcc91c2c0bc90714cec81d302dc81ce8fec81ce594c6de3e1dc68c9edcc66152e7c632a9ffc621112fc601f4e1c59e49b1c597d206c533723dc4b770ebc48331b6c46cf7f2c3b5db57c380c838c3572a9fc2bce606c2af5c30c2a490b1c2633517c22902a0c1f6f57cc1e31daac19da971c1846cf2c1827bccc1814d5dc17fbc9ac1229ca5c12042a6c10a9cfbc0f68211c0f07fe9c0a46536c073c887
  | 5, 12 => 0xe3e339b9e2f803ebe2cab297e28d6eb0e27f6c77e2333215e22fbc4be1de14aee183cc20e171079ce10fbbe3e1050f89e0b10b2be0ab1a07e0a92ccfe07990c7e071059ee06d1a58e00e69a0e00a6db8df8592c9df26e211df037f75de9107b9de70a5b2de40b583dccaab22dcc2df5fdbe4f3bedbe3ecb3db2e49b2dad6425bdaaafe88da97aeaeda8fd3e8da36234ada1c0b0ad9fcb5cfd9f23b2bd9e33989d998f350d98488d1d97bcf1dd96cc824d969a411d8dc37f5d86beb13d7378291d6e69d61d6d46918d6288e05d5c4cd63d56905a4d55db1b8d53cae2cd538ba04d4dac68bd477a68fd41c93e3d4182c9bd38e9f10d38c193cd297db06d25262bd
  | 5, 13 => 0xf546146bf516ca71f4ddb4c1f45a0249f3e6de41f3dc434df2eb9b22f2d180a3f2cfe130f2a4990ff28b5caff238ecaaf1eac911f1d78643f19b8fd7f1688fa7f137e862f1008d5ff04f5d42f02c5248f02145cff00b5463ef81dc3fef77530aef5e556bef1608c2eedbd6a8eec688a5eea78c29ee68d640edcf04afedc1f6b0ed6b6649ecdb237eecba6a07ec9530f8eb7d840deb30c40deb2b2f68ea8ad2ebea6b44a0ea49788bea47c377ea2b03c5e9cc530de9af1405e98767a4e906f45ee8cd86e3e8c91257e8485a8ce6de1d96e6cd2dbce6c5e67be6a76407e66e7d04e635cfc4e63509bbe5cf93e6e5a0e371e587f24fe495b76ee45389cde448e4e9
  | 5, 14 => 0xffebcba5ffd2316aff8d1aedff39a64eff28c280feb607a2fe875ebafe23195dfe215cd5fdf2fe6cfd9d5fd1fd9be247fd42e1d2fd2b932efcd0b8c3fccce276fbea1381fb90013ffb590deafb56e53efb315087fb0d3870faaa8d47fa6c9fa0fa045639f9d6078bf9a5a581f974f761f94b36ccf92d3c10f902ff5cf8f0df66f8b66800f8a5af10f87fdc44f857b748f8194ef0f7f3c8e5f7e5318cf7dee4b2f7ba9e38f7a2b905f79f254cf76e9f00f72c2654f7240ef5f71871dff6f76af5f6cc1d38f6b9c127f663d291f62dadc8f5e4095df5abf1dbf58558a5f565de1cf55a7aaaf54d4123
  | 6, 0 => 0x8b7a6f208b32f4d0734909406d6de2f06a33364069be8ba06627b3f06550912062e0e23062699dc05ad69bd059459d205829868056415dd054eb9050547f8750547ce5905282ac10523e7b0050f1fe6050dfa1e04fcb53c04e9e95904de5230049cbf21048c0783047c1ab2046ca063044cb474041d69fa0411d7ce0407b84903fc830603fa344103f0fe3403ef1f7e03c5121003b32716038f0eff03880e4203706fa7036e20e2036938310345bc5303261e51031b255302e70b9b02b1d460020a16de01fa9aa101af129f01958508017e037f0155433401373483012c27c500aa3dab009b257f00988d360076dd010060bb41005b5bd0003c74c70001b54d
  | 6, 1 => 0x12be50b112a75a58122dc8a2122c2687121598db1210a0c2120a56ac11fd72b11116768010f9ab4f10c09fce107b0682103df37410148b420feef3230fbe106d0fb0bc360f962cb10f8950ec0f73d1ac0f621b200f5e67910f4114950f377bf90f31fd0e0f2aa0340f22fa510f21d0cc0ef484be0eefe14a0eb501360ea8bb410e9fcc080e9581bb0e714a700e4944db0defae890deeeb1f0deb40420d81441b0d7581530d4454850d16d09b0ced94a60c6f88b80c5f4e270c009d6f0bec9c250b8311020b8299c00b1be6dd0aa9e3ee0a105bd40a0a9cd009b090d7099fbfb7099a67ec0986ee2009844875098045f80957035d0955c101094a8c4d09445b48
  | 6, 2 => 0x1ca87acc1c782fed1c4f4e3d1c47f0511bfa4d571bf2c4b61bf09d851bb4ed7c1ba5b7ea1b7476cd1b1d00451b0af25b1a6a48a81a2b8c2519ed4cd019eb7122195a01f61908f28618b63c9918a15742189f183e189aba91187ecbf21862019b18472636182837d1181a09cd180ea73217f7b74317ee397a17c75c4117bb591517ab75b71756a91c16de645816d8fd2116c4552116b2685416a25f60166d6905165250f9162990ae16164c0115cfa29315b4aa2d1594a6341535f57c15342ed214e144fd14bc695b14a6c577148ece6b14829445147a7c8014771cb5143724861402bb0c13e2e65e13ac7d5113984eae139121d413880932135345c512f84f08
  | 6, 3 => 0x2666c1da25bbc8ca25a9ce352594ed48257eb0c8256c3388252fb56b251240ee250d82d024a7f7c5246dcaf1244e871c24393d1323f747cb23e1b79223bbdd1523948e212378e504234597ea2312171623023de522fc51ee22e93fcb227d91a8225651862249cecd22439351223f5b7b221ebb5321eb1e1521d771f321b130e6218a9c932175b346214a018821282d222117028e20b66b3620792e102056e73a200cde571ff034571fc707d01fa4cc831f9664851f7941ae1f2fef891f0c50991f05a4041ef1044d1ed9346d1e5417921e21e6bd1e13f64e1dfaa2761dedfe8a1ddca70a1d95d35e1d7b08991d77c17e1d61377d1ce994011ccbf28d1cb84804
  | 6, 4 => 0x3133177030feca3730ce9ad130b6f8ce30a0197f3096c462307a05643068c0672f89e2d92f3fda462eed41ef2eb3c6e72e2d17932dc3c7bc2db911722d96e7962d75a4bc2cb60edd2c9b71eb2c7ecc142c5912782c575e252c455e992c3cc1332c37f6da2c0724b12c00dc7b2be0e5702b93e28d2b7ed27e2b7e2d3c2b62a3b82b5aa35d2b3f102b2b2bf1632a60e2bc2a2f97ce2a25319e2a087c4c29ebc42329ddfa7a29d4cf5d29d0e71629aa03b12996e8bf2956ff07295090ee29365b9029101622290b720028fc5d3928f2ca8b28c5a6f528960ff82888c39a28885e3d28656f4e27fcb03b27fc4ade27b453502762a8a4272f64742703821a26d46688
  | 6, 5 => 0x3930676838eebd7438c4e09438a1b82a389e255f386973fe3868db9b38662fdc38566a08384811773821dcf7381a9fdf37fe927237bd8d4537bbfe1837b123b3379da4073773ca85374d8fff373de641371519cd3713a8f536f308cd369ad8993692d1413621e45836160fa33614908e3606bde235ac59143599c8e635889f5a355028483545f85d3539d81c34dfe52334db400534cf4cd834acdb6834abe53a34a8d3823479c87e3478651534509ff8341b17c633f836dd33edfb5833ad81e73380842e335b89fe334716b332fe487632f9b3f532e5fbbc32b0f48432af3863322c839b321eca9f31e8ee4231bde17b31a0703c3191ecb13155444f31430c2d
  | 6, 6 => 0x444fd84f44099ede43e3c1af43bf601d43940cff438ca306438510f7437d8b7f4367db60435ae6114355f4de42f70c7242f132ca42c236e442b67b934294d34c426b12b74265108f425f518b425e55ec423ffde2423fd15e420f34af41dd90fb41dba2db41c16aa9411a6269408ed18b40318ff140003edd3fc98de63fb019483f935be03f651f443f3af3ca3ef57bdd3e9725ae3e356db83e2b4c813deba0da3d0d2ae23d06ba2c3d009e5e3cac98fc3ca1eda63c9e03843c8df0643c72da423c56de523c4ee8fc3c23597c3c20859d3c03b1ee3beab4803bea28ae3bd7cf943bb0bb333b8b77f63b801f053b7a1d2f3b6fda0e3b520a7b3ad518ae3948ee88
  | 6, 7 => 0x4d0dd1664ce89eff4c9d5bc64c9894ee4c65983e4c06e7864beac60e4baa339d4b9eac244b3ffb6c4b29f2c94b1298c54b05fd154afca5f14ae8de084ab3e80d4aa42aac4a9ddf6a4a79e9b64a30969649fe4db549b4329d496b2b3b4954f66248fa880b48cfbb3d48cc845748c248d248b41b04488e9346488532024864966d482fe28e48219e15480986284809494f47d5e38d47ce016f47cb400d47a73aa54774051e476506414742ca224712da574652dd1346499b76462d8d3b462160a7461f957b45e7625045d317b145b8d22945b40f0d45abba4a45816c3d457466f9455a346d450ccc2e44f70ae944e8875e44cb2da344a534b644985a314489d6a6
  | 6, 8 => 0x56044b0855f8799c55ddadd455d2342e55b5ec3855985ce5558cbd415572b6a6554cbd515507004654c6671f54a84f8e54a275ab54a05678549ca50c548a1bb05489a33d5441a5c05437cb875430a3cd5414431953fa4e3353c3340953b59261539b9d7b534194a05255cec8522a8a285225d4af521ada34516d47b1516110965152a34a5123367651025fde50f6580250f04bd950ef6f4c509c6edd506b030a50442788503771364fef30ad4fcf38c44fc13fbe4fc0ffad4fab5dd74fa482f14fa182294f186f924ef2f0fb4ee877534ed9a6a44ed6b9b24ea829a04e7808fa4e46392d4e24574e4dec48474dbec81e4d99e4c54d7ccff34d72898d4d2ab782
  | 6, 9 => 0x5e21dcbe5e18cdcb5e107d855df47a175dc0e8435da408b75d9b48db5d95c95f5d7808ab5d6c71605d62378b5d54e8625d330abd5cd9a9d95cc27fac5c9955605c9852b35c9703a35c71ae835c4ce0575c441cbb5c05ab075acfe0485aac00e45a712f905a569ccd5a33ed0059e07bb9598e4854594ac708592f979c590234f558f9de2458e0758158d2eeb958a3843d588d9b9c588a5663587645d258684bb25842d63c57eed49157c7cdf8579023d95774eda05760398b57395e0957339f055715faca5712ef0b56e74faa56e33db356d6f5fc56d4262c56b74a1256b43e5356aff05556ade22f56ac8f8b56848cfb567d4bbb56417b435636ac865608ccd0
  | 6, 10 => 0x67a18776679a5fa067948f0167651b556741f6aa673424326733acbd66fc82f566e0445f66dda59a66928c8d66096fec65ec1daf65e79ed065c3bcc665ac7140659f75e2656d1dcc656a3197651a29426513c231650bbeb065024caf647fab51642a871863ee41f7639738336352d6ca6348869762f8a4c862dd661962b68d3a62b5977762a552de62688d9461ee216d61cc3be861ca5a3761c1332d618636ce617efe5e616226296127861660fb85df60dd785560dd12f860c765b66091ceba60874bb86084115f607e143d6052d120604de7886005bb5b5fc6f26d5f9cf80c5f5d82335ee0e8ab5ec4d3245eb096645e808d765e540abd5e42261e5e3f78b5
  | 6, 11 => 0x70bddc9870b76d1570a8fe1f70562b0b702b59b670235e0570091dfc6fc4add06fb7f6eb6fa8e7b46f5cf6996f4395556f24dc006ef92c106edc025f6ece99b86eba991c6ea13c366e9e6d776e97e0cc6e6994e96e66e0456e5265b26df992576dee7da16dec2ca96de9e46d6dd77df36dc4f0fa6d2552836cdb3f316ccab9e86caaf3a76c55b9546c1bbafd6bcb97766b9970e96b9292336b90307d6b5f37666b4a802d6b43e6cd6b3e973e6b3ac0316b041d1e6b00c1da6ab4ca2a6ab2e2ac6a9cb21f6a8a39b26a8910506a8138566a69113f6a4f11f96a0de4bf69b122a069901a93698d47336970f286693f81c068eaae22684139466824605d67f91058
  | 6, 12 => 0x78c53c9d78aa5600788d0285787ac8447870c3ef784a25ed782e51cd781e42a17812133777bd7dca77ac95e07798515b779422d47789e4f1776682217765610f774de528772c328c7722710d7720c4cd77080f7576d08fcc7662672d76549d66761584ac75b1c5cf75b16072759f45f2758ae68a758734307534df8b7517cdda75014db774d7e0ad74cc1eb474c1d5d974b91d2274ae2f40748c00b474819bb87460e1ba7446ecd473dde66573773e92734c16e973070fb872e4caff72e27c3a729535bd7236b8c9723685057221e9d47205363c71d8081171c74ca771aaa56a71a9c8347196cd26714bf4b2712033477110b7c070e5847a70db7dda70db53be
  | 6, 13 => 0x815e70218124ef1180823d4a80648ffc803d67828031d9de801619aa80145ab97ff13e087fac54017fa5ca937f8a064b7f81ee867f652aa97f5585d07f3ce5e17f38cbf97f0105ab7ec707547ebebec37eb5d2137ea79d8e7e9531eb7e8bd46d7e881a727e57215b7e4549697e4118b87e3681337e1d23047e11bf057e0d86e47dfc07137deab7867dbfabec7dbd3e257db40f0d7da426277d5789437d19c8467d0dd7437ce05acb7c835dca7c78e8e67c68dc7b7c63dea67c198fe07c1644247b6f6b4f7b2bb3d17af0fa4d7acb015e7a8c3bf37a450fab7a3eedff7a32123a7a30087a7a018d5979f9cd9e79f46cea79bff56a79600a99794ed396790159e1
  | 6, 14 => 0x8ba063bc8b84ec7a8b4b0ab58ab449098a5697e38a1e1d6c89d59b31896dc0998924b56c891ac6ba890c08fe88f1239888db55ad88bfb7c588a1e83288993fae888a989f885e59d5882cc9808824ec5a881fa4aa87f937ac87e244fd87b9bfce8743b7438728cec6871b914286591fe48655d1168631b38a860f258f85f195e185ee9980856ec4e78562be0d854bad308534c69085136147850a76db84b20614848fb5f984737763845fad4b84546dd483f360df83d294ec83bbbd368394b0278379f8b283472a548340c70b8331b2ce831b47fa8317bde882d1432382c2cb1b82bc97c5825c5958823631ec8222180e81c683ad81bd91ee81a07daf8166dac2
  | 6, 15 => 0x94f7185c94cee2b594cea7ab94c9e0f5946e2fe89462b80e934e755b92f6888992e927fd92e1d45e92a9bcdc929db488926eeed3925d149e924fd7579234cfd6922c566e91f7440b91ef9728918d74a89175c9cc914c92ba912274d190f7ab0390d4eeae90bdacac9095c60690662b1f906471f09057f2d690160847900ffcbd9005c1388ffba9988fcbc2e18fc23c1d8fb4ee468f37f26e8eff0ace8edb8fe08ed941b68ed77b7e8eb695988ea226318e3c2b908e355f3f8e11170d8dfb956e8db3866d8d9baa588d7ea37a8d6e77e78d684e228d1690178d11e9cc8cf2901b8cde57f88ca853a58c88cb6a8c7de1088c4f0d268c1e74948be147998bde5c2f
  | 6, 16 => 0x9e77176b9e4ff2429e475f629e3d19149e0c3a529e0125fb9df368bb9df1418a9dc571129d94053f9d927dfa9d7c73a79d1ee3079d0f7f629d0147ee9cf060489cdae0bf9ccd85269c339ee49bc573619ba78b859ba60e379b8282949b771d799b49b8c99b1d683e9ac2e6fa9a0f4b3799ffe62799574d219903fbb998e6837598c7ae5998c55f9498a29c439894ba3b9868fda19854b03f983fa8e4982cb085982adbb5982aa9fb9817ff1b97f5429997e650a697cde5b797c97a2e977d46b7975ed02b9758eedd97443339971b0d91971257e396d542319676917996369fde961b561d95f7133e95d40ec995646c7b95477e3a952e5e94952d936d94fb764f
  | 6, 17 => 0xa9188130a913f03da90c21d0a8fb4906a835730ba7a95faca77e39e5a76277f7a735c3e3a7305970a6f22686a6ccd3f1a6baf5f4a692e9fca6821376a65d3eb0a6597c81a5e25b97a5e01288a582f11ba56ce2e7a54631d5a51f6ea3a50aa9c1a502e1eaa4e9ecf3a4e7811da48e133ea4893bc0a4447cafa4353d8fa430b761a40c3fe8a3e4e538a3ce9304a3ad8f30a3a93688a36da1e2a2dc9af8a2b5d666a2aa506da2a89f32a23eb0b4a21c8bd3a1f82d45a1e6ac37a1b2a572a1840059a1192ed8a0dec85aa0c8151fa08017a2a07f8743a01cb7e5a0149a53a002c2ffa00122a09fec9de59fa271e89f5651309f34f6dc9ee7201b9eae8cbf9e8d395a
  | 6, 18 => 0xb09ffa20b093779ab07bd8ffb063fa5db02bdf96b01d5c0bafe8d78faf3dff24aea0e703ae8c82fdae7763cdae37d74aae2ab2b0adfa67f5adf895f4adcbeecbadbe93cfadbad0efad99e53cad90a37fad76e9bdad6c8295ad409e57ad2c9568ad0dd1ddad07352cacf55686acade7ceac6a2bf7ac4f3716ac4c35b8ac4461baac401ebaac07d508abd57362abc323b7abab6decaba98fabab7def33ab6d8ab3ab6adc7aab58fe01ab4adef3ab3792d9ab26e145ab0ed9fbab02731baac8308daaace255aaab48c3aa9acde6aa8b6d84aa3c1d2eaa2cbcccaa1d3045aa02ac0ea9fd5440a9fceee3a9cf9bb0a97310efa959f9bea957650aa9303295a9300879
  | 6, 19 => 0xb9aeb543b98abf8fb97f7b00b97c19d7b95528a5b938f644b8dc3578b8da458cb8b932b2b89b007db8940c8ab87d7526b85ec83fb839c0e4b7c7d3f2b785fd33b7686052b74e6b6cb70e598cb7086f98b6e08928b6dccf2db6a9bee0b6a1207db68f0ee4b6576731b6476d72b638308bb60538a3b5fa2e79b5f8dae2b5f57b2db5db32ecb597b7b8b573c72eb55cad32b5254638b524fb9fb418b767b3c54776b3a11441b36f8b01b36186d4b3409a61b3375494b32d3f99b31fb619b2f5888bb2ed1210b2d57375b29f6418b28e6158b2146000b1d7302eb1d5506eb1d34426b1cdb218b1b4e60cb148f920b107ec5eb0edb9d2b0e918a7b0cb42afb0b46aec
  | 6, 20 => 0xc1e21f57c1ca31ebc1bebc18c1bbb059c18bff01c17fbc9ac1609bf4c1489750c124a9eec12042a6c0e51fdac0a2949ec0942f47c0866f22c06dc6b1bf9cb82dbf918db6bf76386abf5fbafebf4917c6bf3808afbf2ffbe6bf2c0e0fbf010a46becd5d57bea7cfa0be9b85fcbe935f00be8728dbbe491ee8be28ddb2be2129a2be0dbf0fbe04800fbe0455f3bde06f4abdb31a36bda6cdaabd599848bd53eeedbd2ad0debd19efbcbd19c5a0bcf4d8d8bc60b320bc56522ebc1071f1bc09d1e4bbfaae96bbb42499bb989a3cbb82bd3abb0a33ccbafe499cbafa5477bacffbf9ba865145ba5a61ecba284365ba0b8e5fb9f3bc1db9d8ae23b9d797f1b9bca21d
  | 6, 21 => 0xca9256e0ca64f439ca48b642ca064381ca0323ecc9cc452ac9cbba6ac9a47334c99d7d69c972596ac9725678c9294ec4c9008e79c8f5bcf0c8b72ab4c83d3a6ec7f40393c7de89b6c7bec6acc7b5f8c0c76c534ac7444aa1c73fc4f1c6f7aeeec6b376ffc698fe36c68c9edcc665cbc8c60e3780c604b4f5c5f0759bc5af86c8c58b717ac57e2f84c578a196c5736119c56afaadc53ba9b8c4ff5e1bc4bd2509c4b65fd8c49f93cdc49dc2dfc484678ec46a72a8c43709a2c420c707c40b0599c3baea2dc3b48e88c359bc8ac35221a1c330a410c323a93ec31fbe33c2cce36ec27d1ff7c2724367c26e32b6c24acf77c240d00fc208fad9c200e2e2c1f781b0
  | 6, 22 => 0xd4c21be0d477dd1fd440d73ed4360881d3a5aecdd3979c4fd3721cf9d35a5479d32de505d31eaf11d2ff73b3d2f8a0bad2e2cddcd2c73222d2ba175ad2a1d1a6d26c8d5bd210eaf4d1df93b0d1a34fb3d19e029ad177c44fd1690a2dd1191397d0e4bf6bd0cb1677cf929df7cf8a692fcf670c9ecf60d8edcf2ddabecf25ab1fcf219438cf0e756bce649e8cce4f0824ce19a895ce0d2594cdb92136cd791ba9cd4a2453cd1e95b0cd1a6af1cd167fabcd133ccacd050845ccfd49f6ccb48c12cca3d373cc9e836fcc2ef81ccbbe16cacbb4d6a2cbb11ca7cb94efbbcb71e588cb5dfc94cb3ebc95caff4bdccaf10798cae76c87cacd285ccaaad92fcaa766fa
  | 6, 23 => 0xe1f2e32ae1ee9eb3e15b89b7e131be7be130c238e08a27c6e00b26bfdff51e1cdfd2eea0dfa09acbdf9fb50edf966d64df7c0d52df7277b0df4b4eeade9107b9de725288de2903f0ddef9675ddca0a6adcdf7a17dc89f24adc10759fdbe26fcbdbbe1646db3c6d19db3a1942daf91602da955fd4da254cc4da226c55d9eb4e6dd9c3bb9dd9b83d9bd98488d1d9647bd0d9356ca1d915f03ed8f38acbd8daa819d8d4ca31d8b98fc5d86beb13d7f91da1d7e93eb9d7dfd7b4d7ded59ed7cc49b8d7ae49cdd772c0fcd720867cd6db8641d6d46918d6ce4596d6bfe655d6b2d422d6671eeed665e818d6423237d61c95b5d5d12862d53c801ad520cc98d4fec2a3
  | 6, 24 => 0xe9eaa6c0e9d4f881e9ca0698e93df339e92b035ee90cd113e8f61dd8e8f2dc2de8809451e87642a5e87210c6e8466a73e834d7a2e8004a91e7b125aae7ad1545e74c36a7e7058c6ee6f27c41e6de1d96e6adbb8ce6847fb2e6229cf1e5f86c53e587f24fe567dcd2e55fcd53e5537acfe54c81b1e5362e5de508e978e5029c89e4fbdef0e4d77da5e4a3ebd1e49b9668e49b39a8e494df46e46fae44e43b5a18e4346e29e408cbe7e3e339b9e3a5989ce37b9600e351032fe335c3d3e32cd517e3260358e31ce548e319853de311aa77e2ecdce2e2bfce60e28d6eb0e2651018e255572ee24e2a76e21ee07ce21ac9dfe2179a92e2065f60e1fda5ace1f8a205
  | 6, 25 => 0xf533e051f510be18f4eff3a7f4ef12daf4bf56f8f4ba6223f4a73c1af4a4ed55f412a38af3e866bef3bdbb75f3ab496ff34c98b7f334c704f2f73578f2ed0811f2d73ca8f2c99a06f2b723a2f260431af25a1520f23dbf25f23a5ff6f22bfdbbf15e3fc4f1462474f1066bb3f1024a4cf0f2a8acf0ebcd70f059a541f0028f8fef28358ceefea1dfeedaafb9eec17343eeaecd5fee9c222dee9adc24ee22ba00edfac2efedb2c75bed195fd4ed04c123ecf24f9fecf1f586ecf05579eca0fdf6ec9530f8ec7553c7ec30d88bec277352ebc43fbceb4fb84eeb4c8926eb3fd966eb2972e0eb014306eacac228eab192daeaa575dcea948b10ea099ac7e9f2de2b
  | 6, 26 => 0xfcdbd8d8fcc1f08dfc8b3068fc7626e0fc41edf4fc3f9204fc0886e5fbf71440fba38222fb99469dfb6b020efb0d333efae9c2f3faa6c7a0faa4ff3afaa2d154fa9f8432fa6cc71bfa6c9fa0fa6b00e3fa5daf94fa598b61fa18ebdbfa0c502bf9fadaa9f9ea6636f9e0b3bcf9deed84f9d6ea03f98263eef9803cccf978394bf974f761f908b37af902ff5cf8d133d1f8ca5d59f8ae28d7f8aa157cf8a31c5ef84fe37af84b64c4f811666df7f92999f7f132c2f7bf5165f797df51f785530ef76d0dfcf71871dff700b5dcf6eaaccff6c1eceef6b9c127f6a342b2f68c5e80f64ecb4bf643cd3ff634be31f62dadc8f561f566f55e7540f55cfa0df53c4096
  | 6, 27 => 0xfffcab18ffd654bbffadfce3ff3087dbff0d5be7fedde841fed58bdafea3d7b3fe6482abfe01c15afde075a5fdbfdbd3fd5f8b50fd54e1cbfd465e40fd2c2bb4
  | 7, 0 => 0x2329fa632306141d22ec1f3722891845226f235f2124bdb421232dd12100a2812001ca001f4d06a41ef1044d1e68f14e1e1e6ccb1da82f8a1d3015511c9766421c91f8e41c3278921bb39d141ad67adb1acbddc71aaf9f311a1fb86a1a0469c919876df1195f74301944d73e18d4033b1886e8891794ea17174486b6172a91d01717584a16d8fd21163e719b152d7348145db8a3126e845a121598db103f816c0f85a7b30f58b4be0ef334200ea8706b0e1f18990dc70b680d9783eb0d4a772e0d14f4620d0dde120a8bed6d08f8b39007b25e6a05304ddc04dd395404c36f20036b998202ee9daa023e0b87018aaa500182928b0165ceae005bada700006513
  | 7, 1 => 0x437d8b7f433ec29143008fa742e5c3df42ca85374294d34c4287132741cac51741b06599419231bb4149bbcb40bda86c40a3b386409c766e401f7a963e0a75e93de862883ddc935b3cfa3ba43c618c953bfb07063b801f053aa0a12e390efd913848117737bbfe18358d480d3537f89934e41ba734dae90734d6177a337a6745332976b2327c7d0432624a783226d52131a0703c3191ecb13120cccf308d27023004e6ab2f6d269a2f563d172f1459e42f0e75e22e6acffc2e2278742dc3c7bc2d3836de2ce64b1b2c9b71eb2c694f432c3cc1332a2668082a0c732229aa03b128f2ca8b27f405f927770a2125a9ce352581a054256e45e72548fb58241d2fd8
  | 7, 2 => 0x651a294264c593d56455fb33640080c561c1332d61ad965a6070cf115fe3e2c85f5fa4595f3e9b105ee01e1c5e540abd5de2eadb5d5700715cb0fdbf5b9ff6d759f0cafd59e07bb959d479d9595dcf5f58d37f4e58b947c5588db3be5842d63c582358b857bfc0645791265b56955d3e5636ac865610e49554a275ab546d3160543bc2c850e66cfc4d8eedbf4d4c88cf4c65983e4c06e7864bcce92f4b98d5004b29f2c94a9ddf6a4a751f1f4a6a4d96499f19ae494068f647bcca59479898e74779459b470ee36247000220469151954637ada745ab9a484508b67344b1ccd1449839e44441741444099ede43fbf3be43e2c35c43bf601d43bc545e438ca306
  | 7, 3 => 0x8aceb9468aa3ee9d861f6ee9857113ac856ec4e7848fb5f984156377837ea7848233f95e81d6f8c081a51471817645f3812c2c8f80acf2d57fae091b7f346c797dffc10e7d41b43c7d1812c87d0dd7437c5e53997c198fe07be157c17bdf91897bbaadb37b80e0d17b13a5737aa3c0637a8814957a1ea62279bff56a798c9eea7985f713790fa312788d02857853c2607839cd7a782e51cd775dd8ee76ccbbd7744bcd4e7276daf271b91530709cc632704f405f70235e056f52180c6e66862c6dcb11836cb46a0c6c7434ef6c091bb66b5f37666b3e973e6b3863c96a1a9a796a00ee966921a5eb6877815a67f910586762bf3a66fc82f566c80b7566096fec
  | 7, 4 => 0xab5134f3aaa6de28a9fd5440a9fceee3a975d895a7305970a70f0fe9a6e0c42ea6821376a5e25b97a5b49906a4b57573a3b1d4eba3868a3da2e90667a2201e7da0c6a72aa0acb244a07719289f9677639ed5c8239dbc80f79db09a989b84d4069b697f0a9ad404d69aa1fb479a9192499a15e7e89a0f4b3799574d219956c53d98d9c96598cb39c29852f4fe98459a629816f00698031e8297d0469897c4fcd6974433399734d2d796f744c996dcb8859696e22a969046ad96035f1195ea24b194631e28938a2981928b072691ef97289132a11390b5a53b8fea2f118fd6f0de8f59f5068d9537d68d882dad8caa87f38b84ec7a8b7f2d768b14505d8afb7ec6
  | 7, 5 => 0xd59c4180d2bea29ed210ff83d1df93b0d1ac01dcd177937fd1191397d089c182d024fb53cff11273cfee29d9cf0e756bceda4d2dce30270ccd718b83cd133ccaccb48c12cc9e836fcc7a8dbbcb977c60c9696d97c93de1eac8d0be88c853c2b0c72d62cfc70fd321c6cbd1a8c6a98a84c68f959ec628a439c57e2f84c50133acc44ff00ec435fb28c1ca31ebc13e1e8cbe5d097bbe2129a2bda7e030bd0f3121bb4e45baba2280fcb9bca21db9990584b94d193eb80761e7b79a6cebb750cc4db70e598cb6ac893fb67a6c83b61bbbcbb4e69fc1b447dafcb42d447bb3a11441b2b79cd3b0b46aecb061d295af7648c1aeea3562ad8e852dac092051abd57362
  | 7, 6 => 0xf71871dff6b9c127f68c5e80f64c7153f62dadc8f5fffff6f59ed49ff3d1f12df3bda158f3ab496ff34c98b7f256cf10f2500e80f24fe464f22bfdbbf21735f1f204cb47f1258005f1120e1af0f81934f0f73589f09884d1efef21a6eea47380ee9d9b13ee3f4a8eed1d6cf7ed04c123ebdda1e5eb41a4efe81063c6e7ad1545e72101e6e7146636e702f0b4e68852d7e6804f56e5537acfe5249f21e4f948cde4c76770e43fecd5e3c1d732e3a73dc6e335c3d3e23bf65ce2065f60e1f4d5eae1e6525fe1c2782ee054aec2dff51e1cdf966d64de4e3a7fdb02d8fadaa42842d8d4ca31d857ce59d7f91da1d7d2d833d614e71ed5fe33e3d5faf238d5b63666
  | 7, 7 => 0xfffcab18ff343c92ff18b6cdfe0448a3fc3f9204fc32b63ffaf24518fa1ee6a6f908b37af7e1bbdaf7aa0c1bf74d31f7
  | 8, 0 => 0xe3c1d732e335c3d3e054aec2dda09adccc9e836fc7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb9bca21da323d1d6938a2981788d0285782e51cd6921a5eb6888f6dc66c80b75653667d8433ec291390efd9136487f0130ead9672f8f29321c168bed1acbddc71944d73e
  | 9, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc0000c8cb333333300000000c0c0c8c8c0c00003333010100000000c0c00000c0c00003333333300003030c0c0c8c8c0c0c8ca200220022002200
  | 0, 1 => 0xc0c0c0c00c0c0c0c000333300003333cccc0404cccc040703030303030303000000000cccccccf0300303303003038888888888888888033003300330033
  | 0, 2 => 0xcccc00000000cccc3030303030303030000c0c00000c0c0303303003033030cccc0000cccc00021212121212121210000c8c80000c8cb300330033003300
  | 0, 3 => 0x8888888844444447333111133330000c0c00c0cc0c00003301330133013301c0c0ccccc0c0cccf0303030303000000000888800008889111111111111111
  | 0, 4 => 0xc8c80000c0c3333000033330303cc00cc44cc00cc4400033333333000088884444888844470301010303000008c048c0488008803300330033113311
  | 0, 5 => 0xc0c0c0c0c0c0cccc000222200003333c0c0c0c00c0ccccf2320000323200000c0c0c0cc0c0c0c0000222233333333cccccccc0000cccf333303033330303
  | 0, 6 => 0xc0c04040c0c0407333303033330000cccc0404cccc0c0f333010133330000cccc0000c0c00003333303000003333cccc000000000003333333333330000
  | 0, 7 => 0xcccf3113311331133118c008c008c008c0230022002300220000004444000044462223232222232320404cccc0404cccc000111100003333
  | 0, 8 => 0xcc008800cc00880333330303333333388888888ccccccce222000033330000ccccc0c0ccccc0c0032002200320022ccccccccc0c0c0c3030303000000000
  | 0, 9 => 0xcccc0000c8ca222222220202020c8c8c8c800000003300330033003311cc00cc00c800c800101010101010101c800c800c800c802200222222002222
  | 0, 10 => 0xc0c0000cccc00001010101333333338888888888cc88cf2322222323222220000cccc00000003333330033003300cccc0000ccc00002222222222002200
  | 0, 11 => 0xc0c0c0c0cccccccc000000030303030cc44cc44cc40cc43030303030302020cc00cc0088008803333333333332222cccc000088880002222222200000000
  | 0, 12 => 0x8888000088880000101111101011111cccc0c0c00000003311331133003300c8c8c8c8c8c8c8ca02020202020202000000c0c00000c0f333222233332222
  | 0, 13 => 0xc4c4c4c4c0c0c0c33333333030303030c0c0c0c0000000220033002200330000000c0c0000cccf333333330300000cccc8888cccccccc022002200220022
  | 0, 14 => 0x8888888888888803333303000000000cccc888888888888000003300000033cc880000cccc00022222222222200008800cc0088008800202020202020202
  | 0, 15 => 0xccccccc0cccc00003030303030303000000cccc0000c0c3232000030300000cc44cc44cc44cc000000000030333330c0c0c0c0c0ccccf030303030303000
  | 1, 0 => 0xcccc8888cccc0003333323233333232cccc0000c8c80000000000003030303888888880000888802200330022003300cc00cc0088008b333333322222222
  | 1, 1 => 0xcc00cc00cc04cc073320000333200000c0ccccc0c0cccce200220033113311cc00cc00cc0088033003200330032000000000044444445100111111001111
  | 1, 2 => 0x4444444400000000033003300330022c0c0cccc0000cccf333333332323232cccccc00cccccc0000030303333333388008800cc00cc02200222222002200
  | 1, 3 => 0xcccccc0000000003333101033331010cc44cc00cc00cc02222222222202220008c008c008c008c000333300003330ccccc8c8ccccc0c3333222200000000
  | 1, 4 => 0xcc00cc00c800c91111111110011000000cccc0c0ccccf232323232320000cccc0c0ccccc00003030000030300004444444440404043200220032002200
  | 1, 5 => 0xcc00880088008a222000032320000ccccc0c0c0c0c0c2200331122003311c8c8c8c8c0c0c0c333300003333333300000000cccc0003300220033003300
  | 1, 6 => 0xcccc8888c8c8888b310330033103300cccccccc00008888303030303030202cc00cc00cccccccf333000033330101c0c08080c0c08082300230022002200
  | 1, 7 => 0xcccc0000888b333333000000000ccccc8c8c8c8c8cb333330030300000cc44cc00cc44cc03030313130303131c800c80088008803333323200000000
  | 1, 8 => 0x888808088888080b232323222222222c0c0c0c0c0c0c4c40220022003300334444cccc0000cccf333333033333330cc00cc00ccc0cc00303030303030000
  | 1, 9 => 0x880888088808880a200220032003200440444044404440403300220033002288888888cccc8888032003200320032cc40cc40cc40cc43232222200000000
  | 1, 10 => 0xcccc0c0c303020203030202cc00880088008802323222223232222ccccc8c8cccc888b333030333330303cc44cc40cc44cc43333333303030000
  | 1, 11 => 0x8c048c048c048c07311331122002200000000ccccccccce222222222222233c8c8c8c8c8c888880003333333333330c0c0c0ccccccccf232000033330000
  | 1, 12 => 0x8888888a2222222323232320404040400000003300220032002200000004040000040730033113300330000000000c0c00000101010103030303
  | 1, 13 => 0xccccc8c8c0c0c0c0000111111111111c800c800cc00cc03232303032323030c0c0ccccc0c0000333310103333000000000000cccc4447030303020202020
  | 1, 14 => 0x4444cccccccc000030300000000cccc0004cccc0007030333330303030808088888080888a22222222223222388008800cc008803030303030303033
  | 1, 15 => 0xc0c0c000c0c0c03300331133113311cccc0000cccc000e222222222223333cc00c800cc008802222333322223333cc00cc04cc00cc05111111111110000
  | 2, 0 => 0xccc80000ccc800011110000000088880000ccccccce222222202020202cc04cc44cc04cc462222222232323238c8c8c8c8c8c8c8f310331033003300
  | 2, 1 => 0x40404044444444620222022200220000cc00c800cc00ca222222232322222cccc8888c0c08083333323222222222c8c8c8c8cccccccf333333033333300
  | 2, 2 => 0xc8c888888888888b30133013311331100c800c80088008a200320022003200ccccc8c8cccc0001111111111101110cc04cc04cc00cc01111111111111100
  | 2, 3 => 0xc0c0000000000002222202022222020cccccccccccccc00003000300030003c8c88888c0c00000000000300003333cccc0808cccc080b200320032002200
  | 2, 4 => 0xccccccccccccc0c0000000000030003cc0ccc0ccc0ccc0f330333033300000ccc8cc00ccc8cc033333333333000008888000088888889010000010100000
  | 2, 5 => 0xccc0ccc0cccccccf333000033330033ccc0ccc0cc00cc00000000001010101cc00cccccc00cccf300330033033303ccccccccc8c80003322332233223322
  | 2, 6 => 0x4400000047030303033333030c8c8c888c8c8c88b333333300030003cccccccc000000cc303030303000300cc0ccc0ccc00cc03332333200000000
  | 2, 7 => 0xccccccc0ccc0ccc3333333333223322cccccccc000044473333330303030300000ccc00000ccc3333333333303330ccc0ccc000000003303330300000000
  | 2, 8 => 0xccc0cc00ccc0cc03030303030003000ccc8ccc8cc00cc03332333233323332000000004444cccd010101010101010000c000c00000000000000000330033
  | 2, 9 => 0xcccccccccc00cc03333332222222222ccc0ccc0ccc0cc03030300030303000c0c00000cccc0003333333322220000cc00cccc00000003333000033333030
  | 2, 10 => 0xcc0ccc00cc0ccc03330333033303330cccc0000cc000003330000033300000c4c4c0c0c4c4c0c22223333222222224444000044440003330222033302220
  | 2, 11 => 0xcccccccccccc8083333332233333322cccccc88cc88cc8b333202033332020c0c00000c0c0c0c2323232300000000ccccccc8cccccccb322332233333333
  | 2, 12 => 0xcccccccc40404040000000000110011cc000000cccc0000000000033332222000c000ccccccccc003000300330033c8c8c800c8c8c803330333033203320
  | 2, 13 => 0xccccccccc8c8c0c3333333333333322ccc8ccc888888888000000033333030cccc0000cccc4447333330033333333ccccccccccccccc0000333300003300
  | 2, 14 => 0x8c8c8c8c88888888000000000000303cccccccc44440003300330033303330cccccccc08080808000000032323232000c00cc000c00cf333333330302020
  | 2, 15 => 0xccccccccccc0cc00000000033333300000000cc000000033333322000000000c0c0c0c0808080b333222233222222cccccc00ccc0cc00000000033303330
  | 3, 0 => 0xc000c000c0c0c0c0001000100010001cccccccc80808083333330022222200444440404444404330033003300333380808080c0c0c0c3333222233002200
  | 3, 1 => 0xccccccccc0c0c003030333300000000ccc8ccc8cc88cc8b330330033003300ccc88888ccc88888000003300330033ccc0cc80ccc0cc83333333332322222
  | 3, 2 => 0xcc00cccccc00cc0303030303232323280808080cccccccf300330033333300cccc000ccccc000f232323232223222c8c8c8c8c800c800303333300000000
  | 3, 3 => 0x444703030333030303300000000000000cf330333022202220c0c0c0c0c0ccc0cd010101000000000c0c0c0c0c4c4c4c4000000300000003
  | 3, 4 => 0x4444000000000003330330000000000888c888c888c888f030000033333333808080808888888b333000033332222cccccc88cc00cc03333330033223300
  | 3, 5 => 0xcccccc00c0c0c003333333301010101ccccccccccccc8c80000000131313138888cccc00000003333333333323332cc00ccc0cc00ccc3332332233323322
  | 3, 6 => 0x888888cc888888cf333333033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x38040060602800c080300180802003
  | 4, 0, 0 => 0x304c3812403024280840204c180040306c00114030680019403830001140b840181840b840121640300400154030240014403040240e409840240b40300c001140803c120e406830000b40302812084
  | 4, 0, 1 => 0x3040461640b83012084098403e1640b830120040f030000b4010400209403078440040b840340940304c1821408028120b409880181f4030340600401030001940307818004030002c114030403a094
  | 4, 0, 2 => 0x14818020040b84018094140401e09402040060940303420124008001c0b40303000274130401e09403004000e409804000b4098401e184030040600403094182340803030244030340016408024280b4
  | 4, 0, 3 => 0x983c12084060001c2a4030040011406024102440307800164068101800403030001140b8405e09403030002e40304014184098405a094030405812409840302b40983c1200409830002a40602400244
  | 4, 0, 4 => 0x98401e0940303418004080303e0e4030281200409824002b40384002094030d418004030d0180040304030144198401e09419040180940f0c41800406000220b4060005c0b4030400a0941801802004
  | 4, 0, 5 => 0x8030460b4030006e0e409824560841b0401e094
  | 5, 0, 0 => 0x208d820400c281820091b83940c430806830a4301824100b50304c180921290426102006146210178247ea06098405e185180c47c0c04a84c7a090b02d40c131e0242ca0608030463b5030307400072818200c0c0e540c130600070a020983012085
  | 5, 0, 1 => 0x14830120829a818a4100d02540c5108030a0a0608030124f52084c804e002818264d0005940c0c001281ca0609930180950304c96090b284c18002502d482260810012a06199241809518018200c24281866470602540c460800c12a060611488005
  | 5, 0, 2 => 0x303000150ca81806090418540c601983000a0d08030120b519830120005a840be090717940c132e83012a060996cb80950996c184505a968b2100616140c1006060aea0609830005650304c20550b284018180702d420090b03816a062a0b018005
  | 5, 0, 3 => 0x3040060908a84c18093602d40c1006060d6a6a1884018185031a4260c0029042640049a140c100619ccca062195006005030d87c0c04a818c80c0c0394ca130803030a06318b00016509990181805a818865b01825420631618816a061983012085
  | 5, 0, 4 => 0x30c4c60300290420400c03940c1308068a0a303a8c41800503040340929a818201a049d142631080bc12a7308030120b52d0c4200c39281800163803940c0c049c41ca061990012085098002c7005a80818090403940c133783000a6e09824da085
  | 5, 0, 5 => 0x304c380c0c2818200c0c1f540c130e0242ca06080242c7d5081f0180905a818267b060614621006024f4a4119900120050304c12003ca91820030482d418452200016a0c049a01c0b50304058622528c4201a0482d40c13081e0eea303b04018185
  | 5, 0, 6 => 0x984080094228186c0c04801500100620c1ca131f0602c0b5080242c5705a8c0624906025460312383012a06098303082528840180905a81826090b20540c10008242aa063f840181854004c201a2c2818202c0c05940c7f080242ca0609840127e5
  | 5, 0, 7 => 0x32281809072818268b0d0254268a0602416a06218400650509880185844a8182610062214d2130600016a06438c4180050304018440c29d8200c048fd40c861603000a3306024100b5031d4260c0028d8204004a1140c853183000a061f0602c0e5
  | 5, 0, 8 => 0x9840121649281818094883940c133180c00a6a09840801850304034090ca8190c430180140e100602422a0600830000e54004c205c2c2818200c4803940c134783012a8e08030120b50310c120046a830126c0702d40c130602518a30300c418005
  | 5, 0, 9 => 0x304c00970b281800180b039426000c05816a3608068120b50304c200c0fa818665b0602540c100d82422a06098301296503214200c0c2a0086100196140c362483012a064a83012005030d88e0c04aa50261020139426100d02416a064984034095
  | 5, 0, 10 => 0x1b030120005a84c2040049e940c9e0800c30a0009840122b40304d3a0c0c281826104e05940c130602536a411990012085180c4200c3ba904263e2002540c13049e410a0608030129a503264260c0028183c1306001408130803012a5a4c04c18005
  | 5, 0, 11 => 0x304c180050a818ea0c0003947c0c0483816a1350030120b51827c20090b29d4260c0002d40c630600022a102a030ce0b501040180929a81930130600140c360602410a061b18018005080b0180905a84080090721140c134597012a060687018095
  | 5, 0, 12 => 0x304c180953a818200c4403940c10062981ca061b040061850984018a605a818200c0c29540006080281280609a901800509840b80905a81926102e0254200c2206016a060d824001550328c20095128c13e100606140ca0060241ca10049102c0b5
  | 5, 0, 13 => 0x183c0c00203012910702d426630180016a0656840061850304c18ac1da818262f04801528330810012a0609aac060050310c128d042aa8200c0c2a5554100485952a304c04c1800509840b01644a84d500c0482d486100182416a060602400395
  | 5, 0, 14 => 0x3040121608a818260c0019940c33080602ca064a8301208503040180912284c620c0025d40c13060255ea06098f83418503040181817284018095702d482362002400a100d0241c0b50310c3409002a4c201a0482d40c13320314ca063180c000e5
  | 5, 0, 15 => 0x304c200f04a818c00c0003940c0c04800aea06268b018005180c4b60c04a818962c0602540c13580242ca0609840f0505030cc200c28281826630d80140c1e080602ca060c058100e5098602c0805aa7c200c048fd40c100606022a063016418005
  | 5, 1, 0 => 0x3040183a0ca994260c04801482132490012a410991c80095400cc200c2c280926100602540c98060001ca3008030122454c04c180005a808200c0486546c0c0482016a0624830123950304c06002528183c100602540c13228002ca064304d62005
  | 5, 1, 1 => 0x3160001607284cb0000b02d40c13100242ca060d82410155032dc660c00281826b60606140c0c04800d6ab50984012165350c41809002818261004ad140c1359830a0a0643830000e5401d8200304a81964100602550e130600016a06098307a4a5
  | 5, 1, 2 => 0x209802640002818265406001460760602400a49060241c0b5209001200072818fe100d02548e0c0483816a065c04c18005030301239042818863e01861482980983000a06098680018503040187707284c200c3b82d40c0d0800c12a060988018185
  | 5, 1, 3 => 0x3030124448a8197a130600143c310803030a06160240016503078202204a819760c0c03940cbc0803012a135d830300b50303012003ea9046c400482140c430d02410a0609ae8180053704c205f04a81826b90485940c131782410a061b16c18095
  | 5, 1, 4 => 0xf040180905a84d820c0482d426450005816a13188308a00530030000e05a8c062100c059426103c02416a060998c0016519840180905a84006093082d40c1c1603012a060984030c051484018095fa818c61b00039460be0803012a0628840189c5
  | 5, 1, 5 => 0x3284c180904281826c60600156a10048581ca1359830a00b50304c20c504a8000c100485100c430180030a3308100120b5030301244002818260c0c3114200c04b0c16a066104034095180c4200c28284018671d82d40c0c0495c10a0609830d83b5
  | 5, 1, 6 => 0x304c34180429a826400480140c760800c30a064f84034095030b092090b2819920c0c039426c90606016a0609b201800509880181805a8186cc606001482130803c12a0606024106b5350c4180904281826c70005940c1e3203012a29098405e095
  | 5, 1, 7 => 0x3098200c0c28184c100485940c13083342ca06098242ccc508031966705a8c0ec0c0482148240048201ca061b040301650304c12166528190a0c0480140c54060001ca06099c80016509950180005a8c4200c0c0fd46210048587ea060984030165
  | 5, 1, 8 => 0x998c001605ab402610049b540c2c0485810a130833c2c0b50304c0200072840c6620702d460314583012a304f840340950304d56000b28190c1306001418092224416a0606024107d5030cc960c04a818264e0005940c3608030a0a13060259c0b5
  | 5, 1, 9 => 0x30310600072904265b20025418092200016a066984c1800503034c60c0028196e13060015003608030b0a0609868b00050304c4a0c0c2a0062100d02540cd20806144a0609894121650104018093ea818663e0606140c136883030a06318002c0e5
  | 5, 1, 10 => 0x9830001905a81826000b12940c1306001aca0608188940e509840c44a05a8198c0c0003940c430186010a060600c0019503214920c04a8c062d506025426c60600016a060602488085030d80609002819a6360600140c0c048014aa0609b5000165
  | 5, 1, 11 => 0x304db61a0029a826400482140c100c0581ca13080602c0b52d830120e05a84c20093c82d40c9308024f2a065680c1200523040180954a8c0200c0c3694821308061b2aaa0602400a9508360180905a81826103184940c13318011aa130803012d75
  | 5, 1, 12 => 0x3034200c0c28c0200c04b7540c0d080242ca06060240011509840180905a818261c3198940c330600030a06428301208513040121605a89862100602540006008001c8130817c305e5030cc12000b285c200c048fd42e310803012a060984018dc5
  | 5, 1, 13 => 0x304dc40c04a8184a0c0c039426102f825c2a0608004060950304c200915aa50264d0600140c1306001c0a4109b1880005032181800072a18260c0002d40c430196000a0609990301650304cc60c6fa8d8200c0482d40c136f0312ea30188405e095
  | 5, 1, 14 => 0x304c202f04a8186c03048214260c1e82416a41098408050503030120852a81862100d06140c090b1a01ca0c04910100b521840128d05a84c12163402d460311f03030a060983000e35030400209072818260c65801426100082416a1006025b43f5
  | 5, 1, 15 => 0x31804a0c33a818260c730015540c0482152a100c0581c0b503030000e1da818a210060614260c000ec16a0645830120e5098308a0054a8412a0c0482d4268b0602416a060983000e5508030120e6ba830000e0c82d40c490602422a0619b9018095
  | 5, 2, 0 => 0x3284c20180b28183c0c0025d40c0c0482022a0619830300850304c200c2aa81866090b02140c132e83030a06559f018005080308a0e73a84018500702d460310806830a130b840180950304cc61a002818264d0600140cad0182410a0606830004a5
  | 5, 2, 1 => 0x30040ce1605aa0026100607d40c64060241ca100d8242a0b509990180905a818268a04859460310600030a3018824001650304c20122528186c3e0606140cd5060241ca1308025b284509b54180905a81866100627140c130480180a060803012275
  | 5, 2, 2 => 0x304c3472002818260c6f92940c0c001c01ca3108068123f509830007005a81826100d06140c852d83012a06750401818508030120e74a84018091c82d452060600032a060998dd00050304c3862252818260948859420010483816a130632c000b5
  | 5, 2, 3 => 0x304cf60c04aa0130130600140c1306001dca4308068120b5031d806090028002e1006025026ed0602416a062198c060050304c38180b2818202f0483940c330616000a13080bc120b5030d8201a0c29042610048ad420ec0182416a06083ac18095
  | 5, 2, 4 => 0x98f8121605a818260c04a0940c103198822a061303012005031fc200c04a8189a0c00039426102006108a061b0300018509934180005a818960c048394264b0602416a061b0240016509831cc0005a818261c0602540c1006024faa3106024003f5
  | 5, 2, 5 => 0x180c418180428c062090b021482132683000a066902400a250304c3409342818260960021452060800412a06098414c1650304c205c0c2818200c2a83944c102002508a1006024ae0b5030f8121607281826a00485940c75098002ca061603012ca5
  | 5, 2, 6 => 0x80bc120e05a84c18097882d40c130600022a0608068300e509840341805a904264b2002540c930806830a06098401812509840180f04a84c12910b02d40c13083c012a1006024d60b5033bc260c0028188687060014c62c0600016a062184006185
  | 5, 2, 7 => 0x9870180905aa006610200254200c049f416a0655040340950303000f307281826c60180140c760182410a0616030004a50304c200c79284c200f2002540c130606136a41098f8801851803012006d281826090b26d4821304801b2a130803012925
  | 5, 2, 8 => 0x310c06093428181a0c048014260c04a0416a061b0303008540214200c2c281930130005940c360485810a1016030300b503041e8090aa9fc200c0482d4202c0485816a132f824005e51883012081fa8c4205f0182540c1c060241ca3018830b0005
  | 5, 2, 9 => 0x80308a4473a818260c003dd40c333183000a1308030900b50304cc6b100281826630028940c1001825eca064384c00165033d4200c04aa5026107416147c0c0c03816a0209840181850309818090428181809410394201a0499c16a0606025020e5
  | 5, 2, 10 => 0x14840181829a818621a0480140c1306001f0a4108100127d52084c80000c281892090b03940c47048581ca13248242c0b50991c121605a8000c0c0004500c860980c00a06690254408521840061805a81826103b8594200c0491016a1308030122a5
  | 5, 2, 11 => 0x48002c0e05a8186cfb0602540c131f06812a0608030122e542840180905a8401809072494200c7d06416a0609831be09503034920c04a81826bb0c05940c137c83012a06300401823503030000e08a9a9261020025554100602552a061b030b0005
  | 5, 2, 12 => 0x180c43409002818260c7e00140c1031bcc1ca06300002c0e506810200c04a98026000b02d40c13081e030a06060012e0e503040180908a84c18004b82d40c330803030aaa08068120b503040061830a83000180702d4600c04821b4a4109825b2085
  | 5, 2, 13 => 0x30cc20400c2808200c0c03940c0d0602410a6509824001653704c201836a818660c2700140c100630c30a132f824105e50304db60c00281826fe0602540c10062701ca060819c2c3b509840189c05a8c00c0c0006540cfd0803012a060f04012165
  | 5, 2, 14 => 0x309418671da8c062630600140e130803012a06450b018095180c420096028d820030482d4200c04a9416a0609b243016508030120e152818260c8100140c100082422a1308404e00b50304e000c0c284018480702d40cd208025fea06098308a005
  | 5, 2, 15 => 0x307820220c2a0026200616140c138183012a30030400209556840060905a818621a0482140c852583012a4109840809c5030d83409002840185807225482132006010a06218f806095030cc180934281826540005940c130d02400a060988018095
  | 5, 3, 0 => 0x30342063312818261004b0143c100606016a0c0c0201c0b514aa8200c04a87862100602540c365c83012a090b0201c0b509900120042284018090882d426bb0602416a3308030300b50304e08000b28cc20090b02d4200c048b816a0621a2806095
  | 5, 3, 1 => 0x304c9a0300281826c60005940c13060020ca0609924340950304c200c11a81826470d02540c132e02400a0606114000e5030d8c60c00284c18450002d482132016000a3018830e40050304c18483a2840180982aa5460310803030a301886812085
  | 5, 3, 2 => 0x6160000e05a818400c04839426200602416a0609840307950316c121607284cb6090b02d40e10060241cab508030120e50304e120c00280026100607d00c130005832a06840403409503078c80c0c2818260c04b1140c10060260ea65098242c085
  | 5, 3, 3 => 0x1884018091fa818260c04ab140c631600c00a06098681208503034260c00281868100602540c600986800a0621a800609509840190c05a81a16130600140c1a048001ca1364830120b509868120005a8186610049b540d0a0983000a411984080185
  | 5, 3, 4 => 0x310c8e0304a8b018090002d40c13084382ca061304018095032e418090728182610063355281308134c4a135c830120b50304c8e5c04a8182e10060254603106024d0a064304c00165030d8200c0c2818260c04c3540c360d02410a13080303e895
  | 5, 3, 5 => 0x1805c200c04a8308a000702d40c13060021ea060989418095030cc7c0c04a808260c0480140c330817c12a0609840347750984018cf05a8186a100602540c601603000a0608025800e50984012c005a84c8009042114000608030468062192406095
  | 5, 3, 6 => 0x304d16090b281886600180140c130635000a800993418005030002c0e0ca84c20090b35d486030480016a06098002cd650304c200c88281826ab200014260c04b1016a0609970120853527c200c04a818c0132e00140c43080611aa060983074005
  | 5, 3, 7 => 0x16124180905a9d820030482d40d130983000a06318300039514830120029a81826100644940c3606024d0a0606840c44a52084d724004a81826101106140c130005876a0609c4418095000181a0c00201820950606140010060244881384830000b5
  | 5, 3, 8 => 0x98401e09422818c013062b1482133190000a0609c58180950304018180728181a100c059400130803c1281308030300b50304c18098aa84c20090b02d40c1a048201ca06081402c0e509868120805a84c20450b39d40c0c04c501ca13081402c0b5
  | 5, 3, 9 => 0x983012cc05a818660c0480140c0304800c2a068c84c0016509840be092f281826d50485940c0c04b281ca060996c184551b040181805a84c18096502d40c0c390001ca36080242c0b50304e301a04a8182717060014260c3900016a000304c20124
  | 5, 3, 10 => 0x16030120805a96862100d0254b49808030cea0655830000e50304036180aa84d560c0002d40c13320242ca0606138000e5198408009422a0020580b0394260c2700016a0609c6c180050304018098d28181a100602540c0c04b301ca2608030120b5
  | 5, 3, 11 => 0xc25060241ca060996c3409509894180905a818260c67c715a41004a8816a0619900120050103012000728cc205f0482d4c60c0003816a6e09824006d5
  | 6, 0, 0 => 0x20818260c0006180c130803031206034642610048598200c01824ce0b62081826090005986013188301200609840191f0482d82610060263c0b68e81826100614180c1006024e40e62084c18400482180006098002c7050304c21170602580caa08030120e60984018093902d80c760984018186
  | 6, 0, 1 => 0x18018260c0c021826100606016a960304018092202d8200c0499c1c0b60304cb60c2002582610060249c0b60304c211b06025860064f840180961801826090b021826100485816a960984018099082d80c6006024000e60304c20c6061618004109840801853004c18090002d8820608030127d6
  | 6, 0, 2 => 0x984018095102d80c13080242cc063504c200c0482d8c01308030ce0b60324c200c588258261031830c40b63501926100602580c130800c126d60803012da0702d80c1331934180060001818093403940c1312830123b60001862100d0254001306024d00b50304018092703980c1006024a6156
  | 6, 0, 3 => 0x304e46100602580c13080301238603260260c0482180c604c04c180060818c18090702d80c1318924180960304c6247060259009f098401809600018207c0602540c13318300016603041560c048399002908030120e635018200c04839a4406098401809609841560c0482d82610062c4120b6
  | 6, 0, 4 => 0xc062100d02540c130602400536030c418030480180006098f8301650004018180702d452060984018186032a8200c04aa580c13928403016603040183a0483980c130803030d960004012160702d40c1308030130560304e4810060258000628840180950304c200c2c2258dc1308030120b6
  | 6, 0, 5 => 0x304c205f04a1180c60098c418006030d8260c048018000619830120850304c200c3112986080188401809694818202c0602580c100611412446030c41809000398200c0499c16a96098c418090002d80c33940401809603218c0100619da4e0608030120e69384c200c0482d80c130803013266
  | 6, 0, 6 => 0x304c7c0c0182580c1006024940e6031808e0c0483980c1306024103f60304c206304c7180c130817c060960310c260c0c0218261006024940b60304c12160402d8c01323830120b60304ca80c048018006509840121650304e54100602580c10060601c3b60310c26090b0218600609830b0006
  | 6, 0, 7 => 0x324da410060258000606024d80e50304d8c0c20001a5610060241c0b60304c200c0c0598261006404120b60304c7c0c0483980c102a0b01809603040360c0c039954100600c120b6000c0620c0480140c1308134181860304c18fa048018821308100124e60304c204d0485980c1306060100b6
  | 6, 0, 8 => 0x8e818200c0483980cb308030120e603078200c0c25d80c1396840181868e84c200c0482d8006008030ce0b50304ca8a0060258821318830120060304e5a100485980c1308030132c6208190a1006025800064704018095032b4260c0480180c1308030125665504018090702d9a41308030120b6
  | 6, 0, 9 => 0x34b826100602580c13081003016620818260c0c0218000609840340950304c38630602580c10060242a1960330826100606180c6019840180962081826090b021860131883012086033082610048599000609840301660304c200c22a25900062d830120e64004cb60c0482d80c133182400166
  | 6, 0, 10 => 0x3180200c338ed80c6909840180960310c205401825800060980030165000186c100d02540c10318b0181864a018266306001a4e4109840800960304e5e100602582610060242a0b60318018090403980c10318b0121666801826100602580c930803012156208182610062718c01306024100b6
  | 6, 0, 11 => 0x55040180905aa582610060260a0b60304012163803980c1308030305e60304d8c0c048018261004b642c0b60984012163802d80d0809840180960304cb20c0480180c13081bc180960304e601006025900061b040180960304c18580002d80c9309840340960310c260c2c00180c130803080506
  | 6, 0, 12 => 0x30c420630182580006080b0180950303012000714d8607518840180960327c26100606180c13080242d3260004c204004a11426b3080308a096000186c0c0480140c9f0984012166034206c100602580c13988401809614818200c0c03980c13060240084603218268a060258521308030123f6
  | 6, 0, 13 => 0x20818260c2c001800061f030120e5098426c0c0482d800063a84c180050004c7c0c0482d400060815018675080308a092202d80c13060241053609c94200c0482d80c310600c120860304c213506025a680609840180964004c200c2016180c13060242c68620818200c04a95a66060984018096
  | 6, 0, 14 => 0x3031f4090003980c139583012746030d8260c048218000609840b80950304e70100485980c1350030060960304c8003048018261016030120b609840be030482d80c3106024100e60324c202c060258600609868120060304c1809002258263106024100b60304c200c04cdd80c133192412166
  | 6, 0, 15 => 0x9840be0c2002586006188401818600018861001825400301883012085034f026100602580c10060602c0e61801862100485980c13063e8120860984018180b02d80c1308030133b64a018261006061a74139c84018096180c650100602580c132a030120864a018261004859800060984018a65
  | 6, 1, 0 => 0x182663018014821318830120860324c8610018258600621840180960004c18094882d67a0609840180964004c621006061882061984018186032b4260c048219001318840121662081866100485996610060241c0b60321420630602580c13048002ca2603218260c0480180c1306114000b6
  | 6, 1, 1 => 0x18018261004b018272f08030120b6370182609000598b406098401818600018201a0483940c1324830060960304cc6090b02180c13238300609603218202c060258b40609840121660004c201a0482d40c7509840180960001926100d02540c130602400a969f018261004859886130800c120b6
  | 6, 1, 2 => 0x1826180b02140c1006062840e640018200c0483980c1324830120e6180182663060018261006062840b60304c8e0c048399001308030120b60304c625b0602580c1308030134163484c200c0482d96a0608030120e60304d660c04d018200c048382a0b60321c62100602580d3f0984018096
  | 6, 1, 3 => 0x30c4200c048fd80c0c01824000e60304d8c0c04821a740609840121660983006090002d80c8621840060960304cb20c0482180c1000830120e61b04018400482d8261006060165e60304c200c0c2358261004858165e60304c200c04d0d8261006100120b61818062100602580c10060241ce76
  | 6, 1, 4 => 0x321826490602580c13a28401809603218264706025800064c04c180050983012000702d80c13a204012166000186c0c0482140c130e030124a60304c200c0c1b580c60098300600600040580c0482d40c1306024108460304c20090b1b580c130818c06096030da501006025a74060984018186
  | 6, 1, 5 => 0x4001826102c05980c9909840180960307826100602580cd209824001660304e4a0c04c718b49809840180960304c200ca314180c13080252e1660304c202f0602580c10048602c0e603180260c000398000209840180950984012180b02d80c1380824001660304c1809000ed80c0c048201c536
  | 6, 1, 6 => 0x310c26630600180d3908030120e60304e921006025a901308030120b609ce4200c0482d8600609868120860304c1809042259281318840180960304e8e10060618261076030120b60304c200c338ed80c130d830120060304e8e1004859826100602416e160318026100c059800064384c18005
  | 6, 1, 7 => 0x304c2063a6025826100652c120b6a5018200c04839800430800c120b520a002610200258603108030123f603031f40904039a941308030120b6031d8260c048018600609840181860001826580005940c1331830000b6030401809074ed80c132000c120861801826100485980c600803012746
  | 6, 1, 8 => 0x304e9a100d0258260c0480016a961814862100602580c130817c121660304c1216510218604308030120b600018920c0483940c860983012086000188e0c048394001324830120b50326026100602580c863004c18006001042640048014001323830120b5030d8c010060258600609830e4006
  | 6, 1, 9 => 0x4004018090702d80c7509b54180962081826630600180d4e09840180960304c20a406025882139c840180960304c1809042a580cbe09840180960304c200c04a85800290803012535031d4200c0483980c130817c181863a84c200c0482d80c1031830121162d04c62100602580c131f03012166
  | 6, 1, 10 => 0x182003049854000c048001c0b514818260c0480180c1318840185060304c7c0c20061860060803012da620818261004b6580c130803030f860304c180900365a9e8008030120e60803080090702d8200c0483816e760304c8e0c048ed8dc06098242c0860304c62100c0598000609aec18185
  | 6, 1, 11 => 0x324c20630182580c1308030300b600018c00c0003940c1308030123f60304c20ab0182580c43098401818600180260c0002d40c13080242c0b6030cc200c04a1180c130854c181860304c200ca90258000609840f00950304d760c0c54580c13a80401809618260261006025800061984018095
  | 6, 1, 12 => 0x304c200c2850180c9319840180960303006090403980c13080303418618018200c0498586006098301268600018200c338ed4260c01824100b609d50200c0482d900130803012da60304012163683980c103180c120e6a7818261028059800060f040180950984012163682d826103180c120b6
  | 6, 1, 13 => 0x984018184b82d8b406300401867603180b21006025900131884018586000186610200254260c048201c0b60304c200c049998000208030120e50304eae1006025826310803012976035582063160258006e09840126d50304c205f0497980c9309840f00961801aaa10060258263308030120b6
  | 6, 1, 14 => 0x3524200c048398820609840121661801926100485980d5909840180960304c20630d82580cd2098242c0860306c18090003980c13ac040180964004eaa100602580c1326830120060304e02090b02180c1306024103b60328c26100602580c10060612e0e60984019460482d80c6009830003b6
  | 6, 1, 15 => 0x304c20450485980c860984162096032182610319898000609b241818503180200c048398c01308030120b60304c200c2a82580c10268b01809618018200c0c0398601308030300b62081826100606186006080242c0e61801926100606180c13080242cff60304c360c0482186013080242c0b6
  | 6, 2, 0 => 0x20818260c27001826102f8242c0b6ae04c200c0482d882139404080096098c4205f0602580c9808030120e609840195b0482d9301308030120b6208184c10060259000609824001660304cc80c0c25d80c132c96c180960304c200c2286180c130800c124a60304c200cad02580c760983012086
  | 6, 2, 1 => 0x304ca80c018018260c0482016a964384c200c0482d8600655040180960310c260c049a180c6316030120060304c200c740618820609840801860010426400482140c130610000186035742610060258600695840180960304cb60c018258000609950180050304c800900059826102f830300b6
  | 6, 2, 2 => 0x310c200c018618275608030300b60304cb60c04a25a520609840180960355820090b03980c10049602c0e60304c200c04bd982756080242c0b60984012580b02d80c130e0401809640018260c04a0580cb7198401809618018200c04c7980c132d830120e60304c18093402d80c8708030120e6
  | 6, 2, 3 => 0x32e026100602588613080242c0b69404018090702d800060998c0016514818180900039882980984018096000cc200c0482d40006098419e1650304c9a4906025800060818cc40e50304c201a04861800130818cc40b50304c200c0494d80d5608030300e60304c1809001798601006024ce0b6
  | 6, 2, 4 => 0x30401809070fd80d5e08030120e60304c920c0485980c4308030300e69d018a2100602580c10048581c0b6098401809058fdabc1308030120b60304c18096c82180c132383012166030401952048398861308030300b60324c200c048fd860060803012a26098c4200c0482d860063004018676
  | 6, 2, 5 => 0x304c62d50602580c1308584180961801862100d025a9e13080242c0b620818260c049a180cc2218400609603148200c018258826009840800960304c20540602580c1006026380e60304ec010060258261006026380b6af81826100602580c10060601c0b60003012080702d452060983012086
  | 6, 2, 6 => 0x1826c6060014200c049881c0b6031942610048598275808030120b60304c200c04d8d80c7f9c8401809603148200c0483980c1308030136262904c200c0482d80c10060241d4060304c20ba06025800301884018095a7818200c0c039826102f824165e6a784c200c0c02da9e06080242c0e6
  | 6, 2, 7 => 0x2084c200c0c02d80c13080301364618018620c0480188206080242c0e60303012000b03980c1326830120860001826103112948213080242c0b62d01826100d02580c6316124180960983012000b02d80c103186c120e61824c62100602580c130803030da64a018260c0480180cbd0984018096
  | 6, 2, 8 => 0x304c200c04da1ace0609840181860304cc60c04b299000642840180960304c200c0c18582610228242c0b6098c4200c2282592806080b0180963004018090702d80c60098300016649980200c0482d80c13080301366620818200c0c03980c130818c1216609842ca0c0482d80c1b06024100e6
  | 6, 2, 9 => 0x2d018260c0480186006098f8180964a0182610740258004119840800950304c200c04b7580c6008030ce0b60001826100c059400062d830120e5000182610049e54d40621840180960004cb60c0482d6d20609840180964004c620c048018820619830120060304eaa10060618261006114300b6
  | 6, 2, 10 => 0x304018030494d80d6b0984018096030401803049d180c1308318180960324c26100c05980c1306100300860304c2018a885980c13200242c086035a8261006025860aa08030120b60310c20030486180c130800c30166035111c100602590006098242c0860304c202f048fd80c13060001c196
  | 6, 2, 11 => 0x190c13060014261006024a60b6098301200059798261006024e80b60304c18090023580c1308320180961884018030482d800061b04018095030d820c60602580c51ab0401809609840180905db180c1308030128460304c20096385980c1308030065060318c580c0482180c13080602c0e6
  | 6, 2, 12 => 0x304c20030c5098520606024100e61b04c200c0482d80c1306024006d60304e56100606180c931b0401809608030120e058fd8b40609840b80964004cb2100616186210060241c0b60304c18090417992806099241809620818c0100619d80c1308030a00e64004d66100602580c10060241c536
  | 6, 2, 13 => 0x304eda100602582610063e8120b60324c200c7d025a9e06288401809603040a80c04839900130803006586032a82610060618600609840340960304c204004a1180c1308024e41660304c200c04a25826102a030120b6032a826100485980c930815018096208182610049b580c13188f818186
  | 6, 2, 14 => 0x304c20092705980d44080b0180960304c200c04dc5826100499c2c0b60304c20632698980c131f030120b60304c200c2ad01ae0060984018096031802609000599001308030b00e60310c263e06025ade060984018096b7018261006025860061b040340960304c200c04afd80c13080323e186
  | 6, 2, 15 => 0x20818a210060258d40609840181860304c20010483980c13082ac121663501826100485980c8609840180964004c200c2c22580c13ba040180960304c18402c00195a1308030120b6b98182610048598000621840128d50001826090b1a14b4060991c180960304cc60c0012980c130803013726
  | 6, 3, 0 => 0x303012160403980c1031830300e60983012160402d80006060001c1954a0182610061398261031830300b60304c200c04dd980c10318242c0e60310c268a0602592806098301208609840c6090b02d80c8eab0401809609840180905d91aea0609840181860304c200c5886180c130803030a26
  | 6, 3, 1 => 0x304cbe0c048018dc060984018186032dc26100602580c1308030137860004c20180b02d40cc2aa0401809600018260c000ed4b40609840187260304eac100d02580c130806812586030401809075a186006080b0180960001820950602540c1308032ee09618018620c04821862100602416a96
  | 6, 3, 2 => 0x4c200c2802d4b4063004c18006b504c200c0482d80c1308068120b69381826100485980c130835012166035e466100602580c1006025060e60304c18094882d90013188301208620818660c0482180cd309840180960303420630602588206098f8180962081826102f82580006080602c0e5
  | 6, 3, 3 => 0x304c200c049e980c13188300018600018200c0483940c43a384006096030418c0c0483980c100600c121960004c200c0482d40c131882400166098418c0c0482d8265908030120b600018200c280394600609840b8096938182610060618b40609830120860004c200c22b9d40cd31b04018096
  | 6, 3, 4 => 0x98401809a882d80c130818c128d608030120e2982d80c1308030304a6035e82610060258261006024320b60304c20090b12980c600991c12166180188610018258d40608030126760304c200c04b598003608030120b50984018030482d80c10060241c846a781826100d025826100602416846
  | 6, 3, 5 => 0x5504c20090b02d800060999018095034ac200c0c039954131884018096035f026100602580c13080320218600200200c2c0394600609924180960304c200c048ed860060991c180960304cb60c0485980d56080b0180960983012080597980c13080242d7b60984018090702d80c13060251a086
  | 6, 3, 6 => 0x3040580c0482d826102000c120b60324c20400182580c1308030137d618018201a0483980c130836c340960304018090722580cd209840181865504c200c0c02d8601308068120b600018201b0485548206098403409609840180905a2586006498403409609840be0c04aa580c130606812006
  | 6, 3, 7 => 0x9840194c0482d900060988018096030cc200c04861a9e13080301289640018265b0485980c10060241cbf68e8182610060618000608004120e50304d6610060618200c7d0241c0b60304c184504a45a3a06098401216600018c0103385940c1359840121660304c18093682180c1308030137e6
  | 6, 3, 8 => 0x3218200c048398261004859440b64a01866100602580c43ab040060964304c200c0482d80c430800c125860304e8e103182580c60098242c08609dd0200c0482d9280609840c66260304d920c0c50980c13318b01800609840180905dc980006080301239501018261006025a9e06080b018096
  | 6, 3, 9 => 0x304c184504801826100602416a962084c204004a119281308134180960324c200c04aa5860063004c180060304c200c04b8180c13100401809600104261020025482130831880096bf81826100602580006098405e0951801818090003980006083b0060950304c200c0c0558601306024000b6
  | 6, 3, 10 => 0x304c200c6582580c4309924180962084c205f0482d80c430991c18096a78188610018258265f06024000b620a4c2610200258261006024177863704c20090b02d80c130803012c061801820ec0602588206080b018096001046c102002569e060984018a660001886100d02540c430800c120b6
  | 6, 3, 11 => 0x304e4a100606180010060241c0b50304f04100602580c13a68401809614818200c0494d8261006027020b60304cbe0c048218000609934180052081826107402580c130803012e360304d720c2002580c13063a0120060304c920c0482d8820609900120060304c8e0c0482d80d800984018096
  | 6, 3, 12 => 0x31fc2610060258200c04838320b60304c620c0c0218600609840187760304cc60c200018200c018241c0b62081886100182580c13188242c0860310c18030480180006080301257500018261006155526100600c120b60304c200c0c60d80006098f8121654001826630600180c1308030127d6
  | 6, 3, 13 => 0x984018091d82d8820609924180960324c200c048ed882060991c180960303012000702d80c4306024000e609840184504aa5928060996c180962184c18090002d92610060241c0b60323820630602580d8409840180960304c7c0c0186180c130803012e560304c202c06061a3a06aa84018096
  | 6, 3, 14 => 0x9840360c0482d80c130818c340960304c204d0602580006318b01800503034200c0492980c1308031cc096001942610060255a413080242c0b603180260c0002d80c9369040121660304c7c0c0c03980c1308024daa26030401809070ed80c433004c180069d01866100602582610808242c0b6
  | 6, 3, 15 => 0x1018200c04839b0a1308030120b62d018265b0602580c4309840061863b04c200c0482d8dc0609840126d603041567c06025900131896c1809609acc200c0c02d80c1306068120860304c200c280598260c22825220b600018200c049ad426b3080242c0b6001a86210060254261006024177e6
  | 6, 4, 0 => 0x304c2018a105980c13c48401809640018261004859860061984018096030401818070558820606024000e62084c18090002d8600609840c662603078200c04a5d9a0060984012166c40182610060258000609840341850984019870482d80c130602400da6c2818200c0483980c130803013866
  | 6, 4, 1 => 0x180181809040398200c0483816a960304c18090018580c13c5840180961804c18090402d9001308030b01660304c20090b39d926100602416a960304c620c2c00180c1308030138a6000c0ec1006025482063004c1800600104204004839460310803012186030da5a10060258600609840f0096
  | 6, 4, 2 => 0x304c2063740258265f06024100b60304c18030006180c13c6040180960304c0609000598000609870180950984018cb0482d80c13988401216600018200c049f540c3608030801860304c18450482180c10318b0180960304c206f0606180c130803080186035e42610060258260c22824000b6
  | 6, 4, 3 => 0x1484c200c0482d80c1006024e00e600018260c04a0545206498401809609c9420090b02d80c13048002c0e60984018096c82d8261006024e00b60304c18e8048218820609900120860304c218e0602580006080b01818500018fe100602540c13c68401809614818200c0486580006080b012165
  | 6, 4, 4 => 0x304c200c04e4180d560818c120e60310c206301825827560818c120b62d0c062100602580c33ab040180960304c200c04cc980c330803012586000187c0c0c03946006ae040180960004c7c0c0c02d71e060984018096030401809071f580c13080681272600018201a0499d40c1306000300e6
  | 6, 4, 5 => 0x310c18090403980caa09830120063501826100d0258861306024100b600018200c04911694060984012166030cc200c0482d860060996c180960304c21920602580c139c840181864026026100602580c139c840121660304c20633102d80c130803012ee60310c18030482180c130864418096
  | 6, 4, 6 => 0x182647048595280609840180960364c2610060258201b060241c0b6a781826103c02580c1026830120e60304c191f04801a9e0619840180960304e70100602580c360803012186098409a0c0482d80c4609840180960303012080702d8261006398120b60001886100186140c131284018096
  | 6, 4, 7 => 0x2081826103198980cc2080300609635018260c048018272d08030120b6031d426100606180c7509840121661801886100606180c1308030139560984018092202d860061884018096180188610048598609f09840180960304c1840049a18000609924121650984018090b02d80c13ca04018096
  | 6, 4, 8 => 0x4a200261006161a4e0609840340964001820090b03980c6306024000e64004c20090b02d8266306024000b6001a826102002540c130602410da64004c6210060258820619840180963704c200c04a1180c13ab040124a6034b4200c04839826102f830125e60304c18b10480180c130602400a26
  | 6, 4, 9 => 0xa781826b3060258821308134180962d01826100602582610200242c0b6031802663060018820606024100e600018200c7d06540cc208030120e618018a410060259000609840189762084c18090402d826100485816e7640018200c0c0399841308030120b6098432c0c0482d9001308030300b6
  | 6, 4, 10 => 0x4004c200c04d018260c22824100b60004c18000c02d40cef09840180960304c18090418580006048002c0e50310d0e10060258dc0609830120060004c12000b02d4206316030120b65504c200c04aa580c1006100300e6a7a002610048598261006100300b60304eac1080825800064284018095
  | 6, 4, 11 => 0x2d20026100616180c9f08030060960304c06090b02180c1308030139860304c20180b1b580c130818c0618693818260c048018820619840800960304f2e1006025800063004c001650304cb60c0482d90052098401809600018260c0025d40c430996c180960001818000c0394261006026840b6
  | 6, 4, 12 => 0x327c200c0483980c1304858100e63501886100182593e1308030120b60304c200c04845a740609840185060304c21990602580c1308031f43b61484018090702d80c1319840181860304c20f40602580c130600c300860304ea8100606180c10c7030120e60304c18000b1c18261006024165e6
  | 6, 4, 13 => 0x304c626306001882060996c180960304c8e0c58825882139684080096000182610809c14000608030900e50304c200ca306180c1e09840181860304c200c049b58821308030801860304c18180403980c1308030319a60304c20184b859a3a0609840340960304c18090012980c4308030123f6
  | 6, 4, 14 => 0x180c6ac10060258603108030125860318026100485980c6324830120e603348260c048019541306024000b60998c920c0482d8001006024880b50304018097983980c1308318060961801826100c059800304f84018095180182610049e580c1016030124a60304c1901048018261020024165e6
  | 6, 4, 15 => 0x20a7c261006025860934f8401809603260261004859a4e06218400609609e50200c0482d9280608030120e6180182610061419281308030120b6032a8260c0482180c13ce0401809618018200c0494d80c130866c1809618018200c049d1800061b0400609500018200c04a9548c1308030120b6
  | 6, 5, 0 => 0x4c200c2c22540c130600cb00060304c200c0c285860061b040180960304cb60c7402580c131f03030166400c4200c018258b4062c8401809603180260c04b3182610060272a0b6180c4200c0482d80c9809840181860304c191f048218200c048581c0b62d018268b06025860060984018096
  | 6, 5, 1 => 0x304c18580003980c13062c4120860304c1809510218d4060983012086030cc20630602580c600983162006000195a10018255003108030120e60304c200c04e7580c130818d620960304c206304a898823308030120b6002a8200c04aa54614f18840180960304c18090005580c870984012166
  | 6, 5, 2 => 0x1801820093385980da009840180960318c18090403980c13ab04030166a784d660c0482d80c1308030139f62d018200c048398266306024100b62d04c200c0482da7c0608030120e60304c219e060258b406498401809618200261006161a7c1308030120b60304c200c04bdd80c130817c18096
  | 6, 5, 3 => 0x4c12160402d40c1318840181860304c20090b0fd80d5e09840121660310c26100c059800060803012115032182610018258604118840180960001826bb06025400061984018185034a020090b0398600656840180960001866100485942728080242c0b60318026250602580c1324830124a6
  | 6, 5, 4 => 0x4001826100611580c131f030800960984018094682d80c130803012f86000183c100606140c1308030311c60324c200c04a358000606060100e52084c20400486180d23080b0180960004c18180402d40c1308030303f60001812160403940c13080602c0b637018260c0482180d9708030120e6
  | 6, 5, 5 => 0x304c200c0c50180c1308030120b60314826100485980c13ab84012166030401809070459284109840800960304c20090b501a4e0609830120860304c200c22b9d80c107a030120e60304c200c2802d80c36ab04018096030d8200c04961a9e0609840301660310c2610061418200c04838165e6
  | 6, 5, 6 => 0x304c1809250218274408030120b618018268b0602580c7509840185860321886130600180c3608030120b60984012620b02d80c1006024da0e60328c2610048598261006024da0b600018260c2280140c1316030120069d018200c0483980c520984018186098c4200c0c25da741308030120b6
  | 6, 5, 7 => 0x3004c200c0c02d80c60080242c0e64004c200c2c02d8c013080242c0b60304018094b83980c9330040121664010c26100616182610060252e0b64a018264b06025a9e061b040180960803012180702d8820609840301661804c62100606180c13060003016618018b2100602580d4408030120e6
  | 6, 5, 8 => 0x368426100602588206098401809600018265b0485948206098401850603348260c048219541306024100b6030401809338fd80c1308568121660351c200c0483986006080301219609d1c200c0482d80c6008030300e64001826100d02580c1306404120860304c200c7e0259000608030b00e6
  | 6, 5, 9 => 0x318256100602580c13080308a096208186c1006025826100610012846030cc200c049398000609b241809500018261a048014000606160000e5d104c200c0482d80c430980c120060004c18580002d40006098801809518018200c0483980c130836c180960304c200c04bfd8601308030120b6
  | 6, 5, 10 => 0x304c20090b1d1a744109840800962081826102002580c1308033480960304c200c8102580c102f830120e620a00261006161826102f830120b60304c1809040558261006027460b6032782610060618d40619840180960303012000705580c1332030129760304c620c049a196a1308030120e6
  | 6, 5, 11 => 0x98c4200c0c02d8263108030123f61801820090b28982631080242c0b6208186c102002580c13080334a096030d818400480180c13632e4180960304c200c0c14d80c13100301289640018202c0602580c1308030307460304c58490602580c3108030061869d0182610a302580c13080242c536
  | 6, 5, 12 => 0x9840184505b9d80c2609840180964001826102e0259001308031d058600018261004b0140c1308150181860304c200c8092990013080308a0b69381866100602580c13d3040180960304c20540485980c36098401818600018580c0480163a060984018776030c4200c0c039860310818c18096
  | 6, 5, 13 => 0xa784c200c2802d9000621840060960004c18450002d40c1331830060064004c200c04aa58604109840800960304c200c0c69d86006098405e0960304018090702d80c130818cc44a6000c06210060614861308030120b60304c200c7d0618003018840121650304e4a103182580c604c04018676
  | 6, 5, 14 => 0x319426100602580c1324830800960304c8e0c2002580c13060602c0860304c20630c059800062180c120050304c2009820598821318840181860304cc60c0003980cad09840181860304c580c0482180caa08030123f61801886100d0258261006068120b6a7818200c2803980c930803034096
  | 6, 5, 15 => 0x310c2603048218603108030127260304eaa100614180c13940403409618018263e0606180c7509830120061804018090702d8820608030120e618018860c0480180c13d484018096350186210060258821308030120b60304f5010060258609308030120b68e81826103c025800b508030120e5
  | 6, 6, 0 => 0x18018201b060259001306024000b60304c20c60485980c130803013066d501826100602580c860998c1800600018261a0482140c1006114120e60001826102805940006161241809500018ec100182540c360818c180962084eac10200258261006114120b62084c204004961ace060984018096
  | 6, 6, 1 => 0x186c10048594821308100120b60983080090002d900063004c180060984019a40482d80c1308030308460817c18090702d80c0c048201c156a784c200c2282580c13080242c846000c4200c048fd40c1308318181864001818090003980c132c840181860001826100485940c130813406096
  | 6, 6, 2 => 0x304c200cd5825a9e4109840800960304c21090602580006130401809500018260c04b3140c10060601c53603180260c2000180c10048581c536000186c1006061460063b0401809600018260c04b2940c1308030061860304c20090b0658820608100120e60984018e80482d80c0c20024000e6
  | 6, 6, 3 => 0x1801826100d0618000609aac180050304c200c0c22580c13080242c89603428261006025aac10060241c0b62184018030482d8200c049601c0b60304c12000b1b580c1306160001660304cc6030480180c360610012086401d82610060258008009840b016503098200c04a1180c1308030300e6
  | 6, 6, 4 => 0x1826250602540c43098f81818600019a41004a8940c13188f8180962084c18400480188610060241c0b603040c62c0182580c10063e8300e600018c60c0003940c0d09840180960004cc60c0002d40c60098403409600018580c0482140c1308100061860304c660c0480180d0b0984018096
  | 6, 6, 5 => 0x18018260c00061a9e0609840185560304c20180b28980006098f412165032182610060618600609824001668ea7c26100602580c860984012166a784018090702da4e3018840180960304c200c04eb180caa09840180960304c7c0c0c02d80c1308032981864a0190a100602588206098428c096
  | 6, 6, 6 => 0x3701826100c05980c60080b0180960304c1803049a180c980983012006ba818261006025900290984018096d70182610060258d4060984018096000188603048214261006025b40b60304c21770485980c130803030a96033082610a6025b5a06098401809620818264b0602580c439404006096
  | 6, 6, 7 => 0x9d54200c0482d80c1306024d00e6000c0200c04b6940c13319240609600104261004b654261006024c20b618018860c04821886100602416a9620818263e0606180daf098401809600018260c0012940c1031830120e609840c60c0482d860060806812676036a4200c0483988210060241c0b6
  | 6, 6, 8 => 0x350182610200258000608030300e509840121605a1180c6009840b8096098c4200c04a118001308030300b54001866100602580006080242c0e50304c20540616180c1308030740968e8c062100602580013080242c0b50304c201a048fd80c750983012086080308a090702d80c1308030130f6
  | 6, 6, 9 => 0x18660c0480164e0609840180960004c205f0497940c1308031a80960304c20180b1299001308134180960304018030c03980c10048581c19640018180904039826100600c300b60324c200c0186180c13080242cd664004c18090402d82610018242c0b60304c20ab2002580c930800c12166
  | 6, 6, 10 => 0x304c1809000fd80c430983000186000181a100602540c9308030300e60304c12000b02d80c1006062a20e60984012160702d9261308030300b6098401818a882d8261084830120b60310c26090005980c93080242c0e60303080090403980c4330040060964984c20090b02d8260c20024100b6
  | 6, 6, 11 => 0x3040c60c048e58261006060168960334826100c059800060999018185036c026100602580c1308030124a6180198410060258263108030128960304c21010c05980c1308030303b60001820631618940c13080242c3b60304c18000c02d80c7fab040180960984018180702d80c10066ac120e6
  | 6, 6, 12 => 0x5504c200c0482db0a0609840121662084c20632002580c75098c4180060304c200cd882580c13198301208609cac200c0482d80c980991c180960304c200c04ded80caa08030060969d01826100627180c130806c181860344c26100602580c1304858da0860304cc6030482180c13aa040c6096
  | 7, 0, 0 => 0x1827250803012c0609840c64d06025c82060984018090c38000c13080242c706031d426310803012e000304c200c04855a3a064984c200c04b8000c6009830120860304c200c0486016e062184c200c04861c00800304cb60c04b0023a060984018096000000c6008030cea000304d6610060258b4300304c200c04b8000cd20984018096
  | 7, 0, 1 => 0x318026310803012e000001826100d025400062184c200304b4ea9e0609840180970004d66100602416c0609d12ac1006025c00060984018180b34e80c13ab040180970001826101603012c0630260261006025c0006098c4180904301826103183012167000000c131f03012b3ea7818261006025c0c1318ca0200c04ba5082060984018097
  | 7, 0, 2 => 0x186c100610012c30a7818261006025c600609840181a04ba000c1308030060970001826100610012c06098418c0c20025e74410304c200c04b8c00c1308030120b71801886130803012e000304c200c0c509800800304c200c04b2000c132c8401809700018200c048382ac06af180261006025c600609d58200c04b8c00c130803012587
  | 7, 0, 3 => 0x1826107603012c0609d58200c0482dc0c1308030125805b8188613ab040180970310c261006024b0e3020818261006025c00060984012180b32500c130818c1809700018260c048001cc800304c200c04a25c000003040580c04a81826102f830120b70324c26100610012e000304c18030480190006098401809073a000c930984018097
  | 7, 0, 4 => 0x4c200c0482dcec410304c200c0482dc00800304018090731040c4309840180970020026100602416c410304eac1006025c82060984018092c38000c750984018096000c00c430803012d4f0304c200c0482de9e062184c200c04b800000621840060950314826310803012e00a501826100602580c4309840180905b8000c139c84018096
  | 7, 0, 5 => 0x1826330803012c000304c1803048218000609d50200c04b0c00c13080301267700018261004858dac000304c20630182580c1394040180304b80000063004c180050304e88103183012e000001818090003940c13080308a0905bd3c8206098401809700000260c0480016a00a7a0026100602580006080308009073000261006100120b6
  | 7, 0, 6 => 0x304c200c0499c16e0609d58206306025c0c60098401809073819266009840180970001ab8130803012c000326026100602580c6009840180304b8000c600984018096000c00c130803030c00180182610048598000609840194604b0000c1308030309760010426100610012c300304c206306025c0006098301208073018272808030120e7
  | 7, 0, 7 => 0x1826100485816c000304c621006025800062184c20090b30000d2808030120e6a781826103183012e00000186610060254001394040180905b0c00c130803012727000000c130818cc4a0018018200c0499d8000609d58200c0c30000c13ab04012166000182610049602cc0609840c60c0482dc0c4309840c60c04b8000c870984018096
  | 7, 0, 8 => 0x18a4130803012c06af24c261006025c0006098401809a03019261318840180970053c0c130803030c00a78182610048598820609840180933bd3c0c13aa840180970001826100602638c00000181809040394000609840181805b0190c60098401809700000260c0482016a000304c200c048fd80006af04c200c04b0000c430984018186
  | 7, 0, 9 => 0x1862100600c12c063004c200c048ede4e300304c200c04b819541308030120b700018c010060241cc003004c200c0482d8000649980200c04b018272d0803080097001040c130803030c002081826100485980030098c4200c04b0000c13060240016600018200c049881cc000984018093102d8820609840c60c04ba000c130803012167
  | 7, 0, 10 => 0x4a2000c130803012e00000c062100602540c1308150180304b8000c1308031f40969381886130803012e0609840184004861c0c1308030120e29b8000c130815018096208182610060249ce064984c200c049d1c00061b04c200c04b0000c3108030120e60004c62100602416d1d18018261006025c000609840180929b0000c130803012746
  | 7, 0, 11 => 0x1826106303012c000304cb21006025800000304c200c282c769e060984018097000000c13080602ca0609acc200c0482de4e410304c200c04b969000609840180979f2000c130803012e000304c18090b0218000609840c60c0c30000c130818c121660304e5010060242ce002084c621006025800065684c200c04b0000c1308024ce166
  | 7, 0, 12 => 0x182000c130803012e000304018fa0483980c930984018090738000c130810006096000c00c130806812c000304c200c04a2580c1308030120e0cb8192613080300609700001001308030b0a000304c200c0483980006098401809a8b0000c10060241c536031802610060242ce00000186c10060254000609840180304b0000c130803012846
  | 7, 0, 13 => 0x1926100600c12c800310c261006025c0000030401809072818275608030800970304c200c20024b0e000004c200c0482d40c130818c1809253a000c13ab04018097001b80c13080242cc000304c200c04aa580c9309840194c04b800600609830120060001826100485944c00032182610060258600609840184004b8000c130803298096
  | 7, 0, 14 => 0x19a413080242cd4f0304c200c20025c00060984202090b30000c1308030123b600018260c0480016c000984018090702d800062184c18090030000c9308030120e6a7a000c130803012e004984c200c0482d80c1308030800905b8000c10060241c1960304c200c0482dcee00030401803048398001308030060905b2000c1308030120b7
  | 7, 0, 15 => 0x18018261006024c4e0609840c62c06025d00060984018e804b800600609830120860004c200c0482d52c00001042610200254600609ca0200c04b800820609830120062081826100610012e00c281826100602580c13ab4e4200c04b8000c7609840180960304c62100602430e4140018261006025cb4063004c200c04b8000c130806c18096
  | 7, 1, 0 => 0x4001826103183012e000304c200c04859800060806c18090730000c13081341809600018260c0482016c000310c260c0482180c13ab550200c04b818272808030120b70310c27280803012e3003180261006025c000609d58206304b0000006098f81818500000200c0483816a00148182610060258000609c9420090b30000c130803012d96
  | 7, 1, 1 => 0x310cc0130803012e000304c204004859800410304c18090430c00c1308030123f70001984130803012d4f0304c200ca3025c00800304c200c0c30c00c131884018097002000c13080242cc000304cc60c048018820609ca0200c04b819261308030121670318027560803012e060984018093102dc000609cb4200c04b01826103183080097
  | 7, 1, 2 => 0x304c63560803012e06098c4200c04961c82063004c200c04b8000c9f0984018096000a40c10060241cc000304c200c0497988206098401809313d3c0c6009840180970330926130803012e000304c200c04d09800000304c18000c29040c131984018097000000c13048002ca0003040c62c06025800060984018400c3018c01308030120b7
  | 7, 1, 3 => 0x4f80c130803012c410304c621006025c0080098c4200c04b00082061984018096a781826100602680e001801862100602580c130803012180738000c10060242c0e60004c200c0485816c004a018261006025a9e06098c4200c04b81826100600c121870001826632483012c06098c4200c0482dc0c934f84c200c04b818275608030131c7
  | 7, 1, 4 => 0x18c013080242cc000304c200c04a5d80006080301218073000261006024300b60001827440803012c000304c20093105980c6009840c60c04b8000c1308030126d6004e80c130803012c00098401809059798000609840180946b00000060983030085000000c130485810a000304e501004859800060998c1809043000b4060984018096
  | 7, 1, 5 => 0x304eac100600c12e0609840180304961c0006098c4200c0c30000c1318840121660304c62103183012e000304c205f06025860060984018090738c00c9309840180971801826100600c12e0000018260c2c001400300304c200c04b018274708030060970304c200c04858e0e000304e8e1006025800063004c200c0c300100060984018586
  | 7, 1, 6 => 0xc026100602416c0020818261006025800300324c200c04b53c0c1308030120e70304c200c0483816f4f0304c200c01825c0c9309840180905b819264309840180970001826100606812c060984018030482dc014f0304c200c283018275608030120e70304c200c049601ce063004c200c58825c000609840180905b0000c430984018096
  | 7, 1, 7 => 0x4c200c0496016c0609840180905aa5c00060984018e804b0008206098408009600018260c2002400c060984018090c059c00130817c180905b1040c1308030120e7002000c130602400c410324c261006025c0c862184c200c04b8000c13080308a0964001826100610012e410304c200c01825c8206098401809423800600608030120e6
  | 7, 1, 8 => 0x304c20630600c12e000304c200c049858000609840c60c04b000820608030120e60010426100602416c000304c200c04b698014f0304018090730029e1308030120b600018200c0483816c000310c200c048398004309840180905b00000060998c180050001aac10060241cc000310c200c0182580006080301258073000275608030120b6
  | 7, 1, 9 => 0x182610048581cc000324c26100606180006098401818a8b0000c93098401216600018260c2002410c000304c200c0186180c1394040184004b80100060983012086000182610018242cc0609840c60c04839c00000304c200c0c281926130818c18097000000c13080242ca000304eaa100602580013080308a0905b0182610060242c6d7
  | 7, 1, 10 => 0x18261031830c4c0000018260c049a140c13ab04018090b3818261006024b016700018200c0499c1cc000984018093382d800063004c1809003018c013080308009700018200c01824cec000304c200c8f825900063004c200c04b8000caa098401809600018272b0803012c064304c206306025c60060984018090b38000c1308030300e6
  | 7, 1, 11 => 0xc10060601ca000004c200c0c02d40000030401216072800dc0609840180960000026100485816b4f0304c200c04859c0cc209d58200c04b8182610060242c0b73501826100600c12e0003040c60c04839800130818c180905b0000c13082ac18096000182610062c412c000304c200c04a898006a0304c200c04b0000c600984018676
  | 7, 1, 12 => 0x2a826100602416c00034ac200c048398000609840190104b018261006024165e70001826100602494c0003180264706025882060984018090b38000c1318830120060049c0c130803012c066110c261006025c60060984018090c3a000c131884018097
  | 8, 0, 0 => 0x304c200c0486180c13080301216600018200c048394001308030120b50304c200c0483980c9309840180960304c200c018258000609840180950304c62100602580c6009840180960304c200c049898000609830120850304e5010060258000609830120050304c200c20025900060984018096
  | 8, 0, 1 => 0x609840181850001826100485940c130818c180960304c200c0499d882060984018096a781826100602580c1308030120b60310c26100602580c13ab040180960304c200c04961860060984018096
  | 9, 0, 0 => 0x60984018095
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff8c19efff8c000fff8c000f808c000f808c000fff8c19cfff8c19e00000000
  | 0, 1 => 0xff2ffe6307f001fff80ffe61ff28c19c00073ffff8d8c06331d0b81a39f0fe1f
  | 0, 2 => 0xf808c1ff00d73e630720019c07273f9cf80ffe003107867907f0019ec60f01e0
  | 0, 3 => 0x31d787e5fe2ffe00f8d8c000c60f07e1fff8c1ffff28c00001d0001ace2f47e5
  | 0, 4 => 0x7f0019cf80ffe63c62f01e507f73e003620b9e5fe28c00000000000c60f07e5
  | 0, 5 => 0xff28c1ff01d001ffff2ffffff808f80000d0019c01d73ffffff8c1ffff2ffe63
  | 0, 6 => 0x73e61ff2ffe00f80ffe63f80ffe00f808c000ff28c1fff808c000fffffe00
  | 0, 7 => 0x1ffce2f47e50007006000070000062001e537f0b99e07f707ff062001ff
  | 0, 8 => 0xc00f0000ff2fffff31d7bfff3007be00ff2fff9c39d0f81afff8c19cff28c000
  | 0, 9 => 0x7f0019e31d08018fff8c000c60f01e5c608018000070661c608018001d0001a
  | 0, 10 => 0x73e0000073fff31d0be1ff9d8f81a07f00000fe0fc1e0f80fc00031d08000
  | 0, 11 => 0xff2fffff0000019cce2f41e4ff28c018c6080000fffffe1af808f80031d08000
  | 0, 12 => 0x3000b800062707e5f8d8c000ce2f41e0fff8f99e3100801800d00063f9dffe1a
  | 0, 13 => 0xff28c19cfffffe6300d00000060001e000d001fffff8c000f9dfffff31d0b81a
  | 0, 14 => 0x31d0b800ff28c000f9d8f81a01f0001ff00fbe0031d0b8000600000000d03802
  | 0, 15 => 0xff2ffe0000d73e6007f0019cf808c000ce2f47e000073fff00d73fffff28c180
  | 1, 0 => 0xf9dffe00ffffff9ef808f80000073e6331d0801a31f0b81f39f0f81afff8f81a
  | 1, 1 => 0xc60f07e1f80ff80007f73fff000707e5c60f0000c60f0180000707e5c62f01e5
  | 1, 2 => 0xce28400039f0fe1afff8c1fffff8f99efe0fffe007273fff000701e001d00000
  | 1, 3 => 0xfe08c000fe2fff84ce0f41e031d0801831d0be1b07f001fcffffff9cf9d8c000
  | 1, 4 => 0x39f0f81ece2f41e007f73ffffff8f800f8dffe0000073e00ce284184c0080000
  | 1, 5 => 0x39d0f81a3000b800ff28c19c062001e5fff8c19cf80fffff00073e00c00f01e0
  | 1, 6 => 0xf9d8f81ace0f41e0fff8c01a00d73e02c60f3ffff80ffe61f908c01800000000
  | 1, 7 => 0x7f0001aff28c000fff8f99efe08c000ce0f47e0ff28c1fdc6080000fff8c000
  | 1, 8 => 0x30d0b802fff8f81aff28c1fd31d0be1fcff841ffff2ffffcc60f01e000d73e00
  | 1, 9 => 0xd0380200000180c60f07e139d0fe1a31d7be1a39f0f81ece2f41e4f9d8c000
  | 1, 10 => 0x73e6300d73e02c008000031d7be1afffffe1af8dffe63ce2f47e4fffffe00
  | 1, 11 => 0x70661ce28400001f73fff31d0b81ffff8f81a07f73fff00d73ffff80ffe00
  | 1, 12 => 0x381a31d0b99e00000000c008000000000061c62f01e00000000000073e63
  | 1, 13 => 0xfff8c19c062707e5c60f01e0ff28f99cfff8c000fe2ffe0000073fe5ff28c018
  | 1, 14 => 0x6273fff00d00000f80ffe01fff8c19c31d0801a31d0be1b00070000ff28c19f
  | 1, 15 => 0x73e60c62f07e5f80ffe0331d0b9ffc60f000037f0b9ffc60f01e1ce2f4600
  | 2, 0 => 0x7f001fe062000003007bfff31d0b802c62f07e531d7be7b31d7be7bce2f41e0
  | 2, 1 => 0x707e500d0000039f0fe1e31d0b81af9d8c018fff8f81affffffffff2fffe0
  | 2, 2 => 0xf9d8f81ac60f07e539f0f81a06000180fffffe00ce2f41e4c60f01e0ce2f47e0
  | 2, 3 => 0xf808c0003100b818ffffffe000d03e03f9d8c00000d001fff8dffe02c6080000
  | 2, 4 => 0xffffff9c00003e03c6df3fe3ff2fc000fe0ff9e0ffffc0003000b81ac8084000
  | 2, 5 => 0xff2ffffff80ffe1fff2fc1e000070661c7ff01ffc60f3fe3fff8f800f7dfb9fa
  | 2, 6 => 0x200005ff2fff9cffd8f99afff8fe03fff8c01f00d70060c6df01e0fff8c000
  | 2, 7 => 0xff2fc1fcfffff9fafff8c1e5ff28c19c072001fcffffc1fcff28c000c6d80000
  | 2, 8 => 0xfe0fc1e0ff28c180ffffc1e0fffff9fe000707ffce28418400d0000000003e1f
  | 2, 9 => 0xffffc1e0ffd8f81aff2fc1e0fe08c180f80ffe00fff8f800c7f80000f80fff9c
  | 2, 10 => 0xc60f3fe0ff2fc1fcf80fc000f80fc000ff2fc79c37f0b81ac80f4600f90fc018
  | 2, 11 => 0xfffffe18ffdffffaffdff9faf90ffe18f808c19c31d08000fffffffef7dfbfff
  | 2, 12 => 0xfff8c18400000605c00f3e0000073e1a00d73fff00d03e1ffe08f980ff2fc1f8
  | 2, 13 => 0xfff8f99cfffffffafff8f81a00073f9cf80fffe5fe0ffffffffffffc07f001e0
  | 2, 14 => 0x31d0b81a00000063ffffc600c60f01fcfff8f8020000399e01f03e1ffff8c018
  | 2, 15 => 0xffffc1e000073fe001f00000ffd8c00000d03802f9dff81afe0fc1e0000701fc
  | 3, 0 => 0xc608019c00000601fff8c018fe08f800ce2f4784c60f01ff3100819cf9dfc000
  | 3, 1 => 0xfff8c180fff8c000fffff9fafe0fc1e0f9dff81a01f03e1fff0fc1f8fff8f81a
  | 3, 2 => 0xc7ff01e0ff28f99e3107bfffc60f3fe0f8dffe03fff8f99afff8c18007f00000
  | 3, 3 => 0x1e5fff8c19f0000001fff28c018ff28ff9fce284000ff2fc7fd00d00003
  | 3, 4 => 0xc8084000fe08c00031d0be1bf80fffff3100b81af80ffe1affdfc1e0fe0ff9e0
  | 3, 5 => 0xfe08c180ffffc661ffffff9e00073fe737f08000fffff9fec72f01fcffdff9fa
  | 3, 6 => 0x31f0b81fff2fc1e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff424ebfff42441a54acb14fab42441a00acb14fff424c9a54acbbea54110aa
  | 0, 1 => 0xa5011022077000ebfabfff55a50acb9c000bdbbea27acb77b5c1b8ba18b0ee15
  | 0, 2 => 0xf88424aa5af53463050000885d853488f88fff14ef348cd9054000aae74f11ea
  | 0, 3 => 0xb5ca6304fabfff55a27acb55ef7f15eba77acbffa50acb14054000aa4a3e4745
  | 0, 4 => 0x5400088f88fff36e77f11eb077bdb55b2b1b851a00acb14ef7514ebe74f53ee
  | 0, 5 => 0xa50acbbe054000aaa50110aab08bfb145afeefdd054bdbbefff424ebfd8fff36
  | 0, 6 => 0x5ab53441fd8fff14fabfff77fabfff55f88eef14fd8424aaf8842400ffffff55
  | 0, 7 => 0xaaef7f57efe74510eae54510aa02300041b5c1b8ba4f7404eb023000eb
  | 0, 8 => 0xe54f11aafd8fffbeb5cbfbbeb08bfb14fd8fff9c1080ea14fffeefdda5000000
  | 0, 9 => 0x77000ebb5c0a898b5c02000e74f11eae74f11ea4a340441a54b11aaa54110aa
  | 0, 10 => 0x588fff144a3fdfffb5c1fabeb5cbfbbe07700041ffcf35eaf88fff14b5c130aa
  | 0, 11 => 0xa50bdbbe000acb9cef7f57efa50acb9ce74510eafffffffff885bc10b5c02000
  | 0, 12 => 0xb081b8104a340441faf42441ef7f15ebb5cbfbbea500889802700063fdcfffbe
  | 0, 13 => 0xef3ecfddfff534635af42441a74110ea027000ebfffeef55fdcfffbe1080a810
  | 0, 14 => 0xb5c1b8bafd842400fdc5bcba00300001f08ffb14b5c1b810a74110ea10c13022
  | 0, 15 => 0xffcfff545af53463077000c9b08aeb14ef7f57ef000110aa5af534eba50acb9c
  | 1, 0 => 0xfdcfff14fdcfffbef88fff1400011022b5c020aa10b0a81118b0ac11fff5bcfb
  | 1, 1 => 0xe74f11eaf08ffb145ff534eba54b53aee74f11eae54f11aa000a4304423e0141
  | 1, 2 => 0x4a34044118b0ee15a77000ebffffffffffcffffe050bdbbea54b11aaa54110aa
  | 1, 3 => 0xffc42440f88fff14ef4f15eab5c1b8ba18b0ac11077000ebfdcfff9cfdc42400
  | 1, 4 => 0x18b0ee154a3e0541077110ebb5cbfb14faffff55588534004a3e4745a54b11aa
  | 1, 5 => 0x1880ac10b08bfb14fd8eef9ca77110ebb5caeb9cf88fffbe000bdb14e54f11aa
  | 1, 6 => 0xfdcfffbee74f53eefff424eb5af53463e74fdbfef88fff14a50acb9ce74510ea
  | 1, 7 => 0x77000ebffc42440fdcfffbeffceef54ef4f57eea73acbdda54110aafdc42400
  | 1, 8 => 0xb0c1b832b5c1b8baa50acb9c1080ea144f7404ebffcffffee74fdbfe5af53441
  | 1, 9 => 0xb5c130aaa54b11aa4a3e05411880ee14b5cbfbbe1080ea14e74f53eeb5c02000
  | 1, 10 => 0xbdb3658c53422e54510aafdc5bcbafdcfffbefaffff77ef4f57eefff53441
  | 1, 11 => 0xef7514ebef7514eb003bdbbfb5c1b8bab5cbfbbe077bdbff5affffffb08bfb14
  | 1, 12 => 0x198bab5cbfbbe4a340441e54f11aa02300041e77f11eb000acb144a351463
  | 1, 13 => 0xfdceef9c023a4345a54b11aab58bfb9ca77acb55f88fff14000bdb14a5008898
  | 1, 14 => 0x23bdbff02700041f8bfff15a77acbdda54088bab5c1b8baa54b11aaa50acb9c
  | 1, 15 => 0x5ac53462e77f53eff88fff14b5c1b8bae54f11aab7f1b8fbe77f11eb4a3e4745
  | 2, 0 => 0x74000ea02300041b08bfbbeb5c13022ef7f15ebb5c1b8bafff5bcfbe74f11ea
  | 2, 1 => 0x4a3e4745b5c130aa1880ee14b5cbfbbefdceef9cfdc5bcbab5cbfbbeffcffffe
  | 2, 2 => 0xb5c1b8baef7f57ef1080a810a54110aafdcfff144a3e4745ef7f15eb4a3e4745
  | 2, 3 => 0xa0000000b581b898ffffffff18b02401b5caeb14003000abf8cfff36a54b11aa
  | 2, 4 => 0xffffffdd00000000ffff35ebe74fdb54f7cffbfeffffff55b081b8ba000a4304
  | 2, 5 => 0xe74fdbfef88fff14e74f11ea00000000e77f11ebe74f11eaffffff55f7cfb9fa
  | 2, 6 => 0x300001a50bdb9cb5cbfbbefff42441fff424415af53463ffff35ebf7c42040
  | 2, 7 => 0xffcffffeffffbdfbfff42441ffceefdc074000eaffffffffe7440040fff42441
  | 2, 8 => 0xe74fdbfea50a0188f7cf31eaf7cffbfe000a43ae000a430418b024010000ca14
  | 2, 9 => 0xffff35ebffc5bcfae74fdbfea50acb9ca00bdb14fff5bc51e7740041f88fff9c
  | 2, 10 => 0xffcf35eae74fdbfef88f3500e00fdb14ed0ecf9cb7f1b8fb480e4704e54fdbbe
  | 2, 11 => 0xffffffddffcffffeffcfbdfafd8fff9ca00acb9cfff42441ffcffffef7cffbfe
  | 2, 12 => 0xfffe674500004204e00fdb14000bdbbe18bbffbf18b0ee15b5cbfbbee74f99fa
  | 2, 13 => 0xffffffddfffffffff7c5b8fa000bdb9cf88fff14ffcffffeffffffff077000eb
  | 2, 14 => 0xfff5bcfb00000022fffe6745e74fdbfefff53463000bdbbe18b02401fffeefdd
  | 2, 15 => 0xffffffff000bdbbe00300001ffc424405af53463fdcfbdbaffcffffe000bdbbe
  | 3, 0 => 0xa50acb9c08300401fff4acd9ffc5bcfa480e4704e74f11eaa50acb9cfdcf35aa
  | 3, 1 => 0xfffeefdda7700041f7cfb9fae74f11eaf5cffbbe0030ca15e74fdbfeffffffff
  | 3, 2 => 0xe77f11eba50bdbbea50bdbbee74fdbfef8bfff15b5cbb9bab5cb31aa5ff42441
  | 3, 3 => 0xa53acb9d00000000e74598faa50acb9c00000000a50acb9c00300001
  | 3, 4 => 0x48040400e7440040bdf1bcbba00bdbbea50198baf88fffbeffcf35eaffcfbdfa
  | 3, 5 => 0xffceefdcfff42441ffffffff000b5326b7f02041ffffffffe74f11eaf7cffbfe
  | 3, 6 => 0xb5f1b8bbffcf35ea
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 434 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 434 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 434 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 434 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 45
  | 5 => 1072
  | 6 => 2167
  | 7 => 391
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb79ac87f
  | 4, 0 => 0xf98c2391f19b8fd7e7c18df1e76c962de026ede5d2ac7323d1370341c7bbf2b1c739e9ccc3572a94c01c9f0ebaffdf2eb53bd933acab2052aaed3bc2a9f52712a33e25209d340117994caa0886fe6e2b78dfc40a78bb76e66f9aebd26ae7060d64471e11643be97d62dc52d55b1806fb55baad1a503651ab4f3be4604e3e81274e118b254d3097e742e47b2e40e97ee93ea80e6837f1b532363cd59434a746a32f8de08122dbbc3020ae70f70cec4bf50ca62944
  | 5, 0 => 0x1059a645104f33520fe383630f84b71a0f5770040f5485800f21d0cc0ef5d4c80ee0e49e0eab7e010e8f1b8b0e1f18990df383d90cedc2b60ccf6ed40c8f11fe0c52dabb0c4814850bf9bc850be7245b0b8873a30b8311020b6f1e640aa9e3ee0aa7afa00a99249f0a5a99c4099fa5ce0986d68b0955c10108a524eb084830b70815f1a507ea389607e18ab907b4043607acbbe2077cf904077b5260077112cc07358eee06f35f6806e04491068d6e04062e0e2306015aa505bd10f90494d048047c1ab2046bbe17044cb474041d69fa040baa1402c67101025e044602180df00210cdeb0208a2b901d3880401d367e10182928b011b6c340076dd01006c0b89
  | 5, 1 => 0x1fb1d4801f0ed10d1ef1044d1e8165b31e64f2541e1097a81df596331dbeefa21da41f5d1d6b21da1d39fc191d1229431d0e4ce21cd2cebc1c43610d1c3142c51c168bed1bb766841b8d21e51a5276c61a4cd1441a0e70c519ed1ac6198e6a0e19559b64195358b318fd787a189f183e189d091c1898a0671864266f181ce584180575b717bc2af717b335f6175738231745314116dbc47716d8fd2116175b1615cdbd0015b845e2156c27fb155c33f9147b6cf0147a7c8013eff2ec13ca6b5313984eae136cc2681326f9ec12eabf7c12ded36c129b29b6120eab491204503611defc601181f4671135ddcc1111d25c10ce8a0a10c09fce10881821106e4ace
  | 5, 2 => 0x2a2f97ce29eed3f629e9359c29ba285429aa13bc297d4b2e295d223d29583b88294fba6a294a963428d36dc028c5a6f528af0f2228a14e6728938e01285a208628389f4727fdd74926fc46a826a119c2267d9499264af30c25ff716f25eac4e125d385b825afb68025a9ce352594ed48251e595624e4ebdb24d83233247a7e3e2467ca342452dba623fe67a823d63a8b23bbdd1523bb8b0b2312171622f5cde622cf403522a8cce12281635b2279603822786b79225834d021ed4cd921e60da121c498a821c4574b21a892832175b346216aae51212728352117028e20f86f0420dbe0ac20bb71d520b66b3620618d2e205cc11d2059eff1201db4dd1fd538ba
  | 5, 3 => 0x3ba4846a3b8d0bbf3b8b77f63b6fda0e3b520a7b3b38246e3ab2b90139cb025e3956b3c838baf3f337ce793137a6892e37a12053377e12c936f47ece3673a54e3668b1c33662129b365a797a35da319935c72fed359f50ef35889f5a34b6f89f34509ff834399faa3437ad58342899ef3324579a32b2b5c33273f2bc320c9fad31f2bfe331a07d85316271b731146a2630ae90d9308d27022f6d269a2f2f4d242f2e0a932f0e75e22eb08c002e9e576c2e8cb9f52e60bf1c2e46a6362e2e093d2e21fc572dffd7a42d8ab59d2d75a4bc2d5f4f452d0467602cc5ddbd2c0235cb2bb8a79c2af3b5be2adbd35d2ad9b36f2ab3169b2a7a03102a64252d2a43bdb5
  | 5, 4 => 0x46a802e34666a0c44665246846429c4345a658ac4598470645816c3d4547a7f444fa1cbb44bd278f449b5bc6444174144411841c43f26ca043e2c35c43c1c3ef43c199d343a02817438510f7437680b64368ef7f4361076f433e57ca431af3b0430c3b0e430256b742f70c7242dbef3c42c8b26d42ad8a5642a5a7344294d34c428437d6428027af426b12b74265108f422c88e2422176f7420f417a41b0659941aec00740d31fd340c1d440408c7a0440738bc140425e5c3fb019483f8447b43f80805d3f7c38103f2405e93ec0f3933e4a526e3d7cb2043d3fb3ae3d37a66c3d06ba2c3cd6acae3bf225193bea28ae3be4b4bd3bce01c03bb0bb333baea536
  | 5, 5 => 0x55908627558f4315558eb0d4555c1d925552f76f5522685c5514644f5507004654a84f8e545c97bc53ff071c53db321d53cb09c853c67f6f53251d6c53044d9d52ecfd5e5291ae1d52059abe520202695133a3905121033a50fe2d9950e0944150af715150442788503375fa4febd5084f87067b4f0c401b4efb1f174ef2b5b14e9c6e5f4e91187c4e3267c44e2f9c214e0ff6194db4ac334d86f1124d5f81894d5bd7454d4162424d28405a4ca04ef04c9894ee4c0c818f4bc8cc484b3660154acf225f4abfbe114aba67764a9b6f424a08719649cb4a0a49ba94644969bb514913e8dd490bfad24826676e47d5e38d47d403ec47a73aa5476d5a1e4712da57
  | 5, 6 => 0x671a128866fc82f566d7509b6650bd8c662448e1661f65a7656b876b65392ae6653667d864e1db0a64ad461f6455fb33644c474064291d186415b09963eb3cad63e6aac46345197b62ccc65062974dd3628cc0c3627eeb4b625e1348622e100b61f19aa861ee216d61c1f05c618636ce617efe5e6127861661084f3560d999d05fef20e65f8514335f0495f55ecb4f275e378faf5dba01335d9b48db5d8b211a5d1c77135ba043f65b128dce5ac6b0085a7c2c2a5a6975045a27b5a259e07bb959d5bb03598e34205973eab65941cdfa58b5ba9b583d3cf957a0fa5f574783ba57395e095678eff0564da71f5642fc955629123f561b39a755fb87a655d3d931
  | 5, 7 => 0x75d25c3d7532387e74d5990b748c00b47442a0b0741929b5740f9b4073dd1d71735964f5734c16e973388c67732486ef72ef4fa272dad2ab72bb763c72a769957248b8dd7221e9d4720a656471d5d6e2719d97647182881e7128b87570d48a2370c2174870996c74708bb60f700d0bd56f4395556f24dc006ed15a716e982deb6e59f6666e33e9876de78baf6dcde3076da453506d8194176d58a3cb6d4ce29d6d1854a06cbdc00c6c1954d16c056a4d6c051fb46ae4cd7c6ab3627e6aadd0946a62fe4e6a4f1fdc6a48fe916a4325296a3aed2b6a00ee9669824dff6956c0da6930e53668d3549668ca93b768c95153688aabbc678ce61a6731ccca672ffd4a
  | 5, 8 => 0x858d84b6858a4ffa8515e2cb8512534585037c0784b97d7d848fb5f9842d6a1e83f5078883d294ec83ac751a836efeba83078a0c82f9e63f82a8d954827781068264628b81eca21a81bd91ee81a8966681446223813d4d75811a606880e5b16b80de2b0f80d9b7c780d96d2e803d17fa8017691f7fde67427f81ee867ee89d9b7e84a7937deab7867de9d7737ddc2f057d6e3eeb7d5789437d03180a7cc62d617b20b95f7af1836b7a4f6c9479fd46ce79a9420879a55d8e79194a2f791560a07902593c78f8194e78c253af7893c728788d02857803132577968404777f117977783022776682217754868b773d4571773260c276e3c34f76de94b976ac2f8c
  | 5, 9 => 0x926eeed3924fd7579223be089211b3c591e814759197aaa9918d74a891863d9b915814099132c9b2912274d190a9596290a6b6539077a764906a6bba904f989b9012e3ac8fd22b628f81a9618f58c35c8f233f8c8ee5159f8e889c7b8e7efbd98e5851788dbc10688d9e8f348d95dda08d6454c98ced7fa78cce5bd58caa87f38ca853a58c799fc08c4eb3fb8c1e74948c04d9d78bf003438b84ec7a8b5bfa998b39b1518b37d44c8a3a5dfc89dbad44898b783e88f189aa88d1608f88be5f7b8850b4558801feaa87e0c38687d32a5087af2025877b9bb987551cfc8749ec528655d1168634bf09860f258f86034e9285f6c27b85f6780585ea6c4d85a1f62a
  | 5, 10 => 0xa35a46dea34fa89aa349e83fa311e620a2d06a11a23d3be7a1ce8097a1ce60f2a1711c55a0f13a60a0e591baa00122a09ff61dab9fd85bec9fa271e89f80b55f9f5c2c629f197c9c9f06f37b9ee06ea69eb5c7319eae8cbf9e5a11979e475f629e268f549db7f1b39d7c73a79d777d829d0f25409cf060489baee0d29b5899579b267bbb9acb72079ab69da89aa1fb479a67d3e29a2879de9a15e7e899c4998899ad3da1999f445299357b43990229ca985cf1cb9817ff1b97fe411397e650a69790e7989734fc599694dd0496946ff69672aae696652f5c958a821b95712bce951e308794f0a7a2948da8d394592c5a93f81db1935048559335407992a5650a
  | 5, 11 => 0xb32527d4b3054767b2f0c0ddb2f04c24b2c8e5eab24ffbf3b24b2623b1d7efbab1c83cf4b10e8c60b0e5a5c0b0afdba8af7648c1af4d98d6af422fb3aeea3562aea05acfae8c82fdae2b2713ae2ab2b0ae1a4225ae09c8bdadc00e47adb4fc5cad7173bbad6c8295ad615d8fad0dd1ddaceb93c8accc3f3eac4461baac1a1de0abe34b62abc01507ab93ec0aaae7a6b4aae01c7aaa457948aa1d3045a9864f7aa8057101a7854f39a751f944a751164fa750aa6ba700c84fa6f1f9b3a6c09185a692e9fca69288f0a6597c81a64371b8a5d444e8a587ef79a55f6682a5227bdfa5022bcca4f3e2dfa4be2f67a4aeaeb6a4790f7ea3e65a3da3a93688a386c866
  | 5, 12 => 0xc1d9cb14c18f0d0bc1812462c14a6e9bc124a9eec0b0f5a8c0942f47c0511c8ec035e516bffd5d69bfd83b9bbfd46157bfbb63dfbf76a360bf5e41c9bf5cb327bf31f4dabefefb1bbec82837be6cb72dbe4a26e9be23bb3cbe0597a8bd73caf2bd599848bd0e3238bd08e433bc841e61bc613c19bc262f96bbfaae96bb7edd1bbb061627bae2d2cfba97a12eba969407ba759808ba3c2a8dba2280fcba16e750b9dd79d5b9a3e065b939d9cab917681fb8aa779bb863494bb839c0e4b831687fb805848cb8049893b7dad59eb7c7d3f2b7bf2a6eb7a15adbb778f0b7b6e5dad3b63bd23cb638308bb623a95fb552ee88b4712d57b3b4bc20b3630114b35dd647
  | 5, 13 => 0xd221848ed21dc26cd1e27fb2d1612aa6d0f97edad0e9a497d0b526ccd0939996d08f6320d089c573d0875ab9d0837f28d030b268cf67f790cf5cff0fcf4a961ecf30629dce0d2594cdcde70fcda82154cd6c5c0ccd358211cd1a6af1cc716528cc2ef81ccc10500dcbbeecabcb9dafdbcb5aa095cb4a3229cb3a6d0ccb31704bcad2bf93cad1144bca9c4474ca7872c3ca63369fca3feb16c925df10c8b4d02ec87be0e5c811ed90c78ba940c7213a49c71f739dc71dd22ac69fbda9c66ba8d8c5e2a8d9c5d25231c5a696a0c43b9187c421fce4c3ea8f48c3a6e57fc396635bc330a410c2d2d316c2cce36ec29952d1c26e32b6c240d00fc2404627c1e21f57
  | 5, 14 => 0xe2a958b2e25fb2c0e24e2a76e21ee07ce214bcfbe203dffde1e606bfe163c041e154f0dae0d1d760e0770cd4e043c2e4e02eee0fe011a628dfb2f570df6aeb25df4cc03dde6b278fde47807cdcee5a96dceab1afdce2b031dcbc3ddadc9b1056dc89f24adc5d8d22dbb2979adb77364adb254ac6dad55a2ed9c4c8f8d94ef7b2d8f766c9d8e7a313d8afe7ecd898b611d87982e4d853a757d825ef08d7dfd7b4d7d2d833d79e352ed7968f4bd782832ad778b5a9d7735aabd7212213d6fa36c3d6f574d7d6aab0d8d6919471d5d12862d598a0b5d50a3290d4d7bf0fd4ca46b7d47b449bd4790e57d4594e28d44ebc8fd4063ec3d376930fd35a6f2ad277b693
  | 5, 15 => 0xf4376895f3eaf2daf3dc9a85f3bee490f3bdbb75f1c3fbc1f1abf7cdf160c154f15e3fc4f14b72e4f1258005f10648dcf0db5114f01cbac6f0124c6feff3b1bcefce870cefc4f4d0ef704ea4ef62bbaaef4d86a2ef2cf9b5ef1d57e0ee82e9fbee58fa21edb04b5aecf7b346ecc6c57aec7936d0ec6adcc5eb82f204eb2972e0eae81369eae5d948eacac228eaa575dcea50ba8ee9d4f881e9553d0ae9548dfce91da799e8d7f4a0e8bef6e1e8004a91e7d781d3e7cb0be8e780b900e6fe28b8e6adbb8ce66f6985e61dbf77e5a7ff4be55fcd53e4fbdef0e4d4a4c7e4accf94e437ec46e3f0d7d6e3d400d8e3c1d732e3ac2cc2e3a625b3e36b14fde335c3d3
  | 5, 16 => 0xffc8bccfffbcede9ff922bddff50bfabff337b25ff1b0549ff03bc0ffed98cb1fe9fca13fe03d784fd215d64fd08f8e9fcdf9ad1fcb52c90fc7626e0fc619052fc4bdf0dfc3cc38ffc371e5cfc34ea16fc188dc6fbde12d7fb8558cbfb6b020efb0a37b3f9d73087f9972809f97cf2c5f9745a24f93c6fb4f915a96cf7819a1df6f77549f68c5e80f6857215f633bec0f5c2ee63f55a08faf55046c2f54b5a4ef4eff3a7f4e31f4af4bf56f8f4bc1a41f4b668a6f4aa5525f47da22df4547d69
  | 6, 0 => 0x7af7895079e92ba0785ef0d0785929e0767ff0b075c8616071686d006f9dbae06f6912806e00d0c06cec1df0696801905e3f4b205d550ac05cb228a05b06b4c05a6a92d05a67f11056dd09e055b65f405304ddc0515ad5c050d8bc204e366e104d5218f04c36f2004341b57042cf214041496a1040fd09403b5e5e903b228ee03aac29203a4773203596700034ce49b031436280310647d02d7b68402c0097f02ad0d4402aad8e502723e8302714a8b023e0b8701bb25e7019f3e2b0195e53b018ad87d018aaa500182928b0171deaa0165ceae0141b99c01132df20112603d00ec6a28007f3dc3006fa9c20064ebe20062681a00267bba00208d0b00006513
  | 6, 1 => 0xf0dfd580ef334200ef0a1dd0eee23ac0eee096f0ed4e4720ea9e4e30e9a356e0e85342e0e7784450e5217930e4b342b0e3b84b60e39353d0e2d19890e2683760e1f18990e1309630de725430dce68d10dc39dcc0d9898af0d74921e0d6dba970d64d7280d46a34a0d14f4620cfe2d5a0c7219fb0c5825150c504a6d0c139d070bef518b0bd083430b8b0e640b4d55750b4834000b0a0d470b01c4e30afefb050af36cf10aa4663d0a95a9480a81c4440a7df9e80a301ddf09ecadcb09ec47b309dd977109c1998109bee77809a30c000984c6ef097e89710962e8c90933bba409310e2308fadac108f8b3900857886e07fd437207dfadf107c8cedd07b2323b
  | 6, 2 => 0x14f4da8514d4b14a14c9eb141468faea145db8a3145aaf3b1433d91c140a4a3213fd201e13a6ea751395f3d313856e1d13842337135cd5d71356ffc01354bd14132db72a132d32371314808b12f33d6d12d5171f12b473af128f75c212801aec126f517a125c1d83124c7d471242871b1240b2b01221eecf1208ad1a11ec1f3611defc6011d3640c11c1d739118307081171f8b31163268111600bd7114b0e9c1147a3e51123e3911117368110f4fcdb10e8f32d10e4428b10bb6602109d7f541092cfb3108a6321107f9fde1064af33106286b0104cab7310341efb0fe7e4e10fda9a310fa534960f9f33390f85a7b30f75f1a80f70c5ed0f1856a80f131388
  | 6, 3 => 0x1dcbb9561dbce6a31da82f8a1d6fa7dd1d6ca59f1d01a1981cfd437f1cd5241e1c91f8e41c6806ef1c168bed1be6ac791be5fe381bbbdcf21ba8d07b1b9bbe8b1b9a05171b361f481b028c6d1af11b481af01f9f1acbddc71ac43b341aad09c21aa8d0151a849a341a404ce91a3237dc1a312f561a153265199e30c7195f74301944d73e1921bd3718f451c718d360d118c30c7f18924c9e1886e889187e305f187504c7186aa0be18646a99181f7fa717b57ff61797c5f917815abe17640445175e1e7c17170405170c809616f14ba71675c5e816653848163e719b163c630c1605177515ef8e4915dbf44f15cdbd0015c04231158e30791588fb5215538b3d
  | 6, 4 => 0x270674c226460bbe25f6d37f25ac5da425a317f42581b441256e45e725659f19255aeae3254e209f2546aa412544673c248b17972445fc4c241d2fd823f6fad723b8c99f234e3d7223497d7e2329fa63231235b122dc426022d0d71322b46f1f228213ca22480ed3223d4445220831da21b2e97f2197575a2191c41d217fc2c0216aae512148754021232dd120e112ab209d2e052082a7ea206b8f0f2021a2ef2020f11d201962232001ca001ffe542a1fd668481fd601cb1fc942531fb8c0521f97fb031f8b2de01f57a56f1f3d0ddf1f271df01eff1a811ee1a9111eb2c98c1e82f8591e5595b21e48fa021e422d241e2d49cb1df6e4fa1ddcec521dd0329a
  | 6, 5 => 0x2ed5ee352ec7df8a2eaad29f2e99af172e6acffc2e6913092e612e902e2278742de502ba2dd851c72db5b2dd2dab4eb12d9b5d922d8a63572d8447b82d79a10f2d3836de2d299f7e2d1738102cfc124b2cd5142d2c4877f12c3a9b8b2c27871d2c2385d22c19f4872c0cd1c92c08d8b02bec720c2be61d052bacaf8a2b10927c2af890b62af292e22ad412d02ab142f22aad0c422a948fab2a2e969729dca44d29bd703d29950c48296ca59d2962e93a294bc9bd29263cbf28e28e8c28e18cd8289ef64028938e0128861a6e28759aff285d9db1285a2086283512b0280c26db28063c5727f8b3f827a78b9f2783101c275468662746fbcd27426948272a8fc7
  | 6, 6 => 0x358d480d358c57e335863def35615de4355abccc3540c7e63537f89934fd929234edaf9d34e41ba734d6177a34cbb97134b9400934b52b07347764e43457865834399388342bf2e93426fa9a341c769a33f8d5a033dfb60633abf8c333ab030033783d9c33720f1b332976b233054d3b3301974532ffb61d32fc763232d34a5632bfb59e329dc57a328d09d4327c7d04327939dc3273786b32624a78326104e6324fbdff3183e478314c469b3100ae8d30ead96730969801308d270230661b28305fd6543042124b300a6cc22ff04dcb2fd654342fb5feec2fb5a0612f9ed8a72f8f29322f7217c02f6d269a2f349eed2f298d022f12ea032f0e75e22eff6b28
  | 6, 7 => 0x405811df404ce24540218973401583393f9d85133f40a2ee3ee689ae3ee3e92a3ec988593ea234533e8d0cd33e0a75e93dd9844f3d759f8a3d6d67863cfff9103cb983e73ca83e843ca1dd873c3acca63bfb07063befd8773bcc35ac3bb03fab3ba4846a3b5a20363b3a7dcf3b180c243ab56be53a943ea53a63ed503a48aea83a3056653a1af7bb3a0f69333a053c9839bf3959399ca66b39432896393df5b3390efd9138e83da238d45f0e38d2cfbb38b71cd538a4bb4c386a86f338376233382e90ec380e9a1e3794aa803732628f372c2556370e908436c87cc536afdfcc36aa36c4368095103671d15c36638b3d364d22af36487f013608b43935b56025
  | 6, 8 => 0x46311eac45fd373045fb4db545eb334d45cfd48945b8e52545ab9a4845a50b4d459f59df459ba3ac458f8164457123d1455f1fee453d2cff453a68a2452cbeca452036164504ddae4502f49d44b6cbf9446851c244599143445669f34454c151444e756c44460e5c44417414442676e944265af9440ee24e43e7abde43e2c35c43bc545e43b9fafd43b26b00434b12a043420936433f0ae2433ec29143039db143008fa742f5735442e5c3df42d4fca742871327427e0add421f0a7a42016d4c41f4747241e9ac5041d97baa41d05fc541c059c241b7c93d41b06599419231bb4149bbcb4109470240f1f83f40bda86c40b8f75940a3b386408d101340803a2b
  | 6, 9 => 0x4e47719d4e2f9c214e0c57614dfb523c4dd557364d8b6a4f4d7305674d4b5b834d44c5f64cf8073d4ce6abbb4ce383264cdf981a4c9490604c744bb34c6bd7704c3ec78c4c0c82974bcce92f4b6c17214b4a3c294aeb452d4abdd9484a9118094a751f1f4a6a4d964a5df1574a5ba75d4a4c61294a31c5e94a028d8049ff8d32499f19ae4988a75049682b9c494d8c10494068f64928fb1148f39a7248f0e1b748e3e2ba48cb8ba94869cbeb483ab654482b45f9480783c1480464c247ecd013479f329a479403184779459b4742e834473ecbde473552604711222046eedbc446ba3b7f469bb2644680115f467afffc466bdf45465be7e8465831f24637ada7
  | 6, 10 => 0x56955d3e5690511c56769b78566d8bcb566c7f1a56572a5455e06bbb55c338d155b3fe5455a1cd225561144c5553781c54866192545cd50b543bc2c85427b0da5422289353fd8fde53a37cf2539aa298537ed69b531d45d1530bd34252fa22df52d884c652cb84c55295ebf75282c4d3524826545204fa0351b428eb51b16e5151a9b72f51822b25516c6063515b11a0513da30251072e9d50ed631850e553d650c8618750c6089450c402335055f4bc503d0b3750105b7e4ff8e12a4fc298004faf51874f8a1fd64f6591ec4f51a1b34f3626164f0d1d9e4f02f26d4efdc2dc4ef7141b4ed97e8d4ecd458b4ec571e64ebe8c6e4eb8f2a44eb06aad4e936fb8
  | 6, 11 => 0x5f3e9b105f0a77245f046c8c5efac67f5ee01e1c5ecb4f275eba83c45e8116495e73c1485e50f6815e30ce805e2e70655e1119a45df502ea5dd21dc85dcf7d955dcbb9cc5d5700715d5391525cef10f05cde6e4b5cd1aec05cb0fdbf5ca835075c5dc26e5c4d967a5c2226565bcfe9955bc3759e5ba6f3fb5b9ff6d75b8977475b721f565a95668b5a7195f35a681b715a5c95b35a36b5d35a03f5eb59f7ec15597cd309595dcf5f595a530259414839593c9f3c5925387058b534da58add89e588d557b582cf1e15821c53f581f1d515805f67257b936bc579ca9095791265b577cf5a657487f29574216ff573df851571e44ee56c8c1ec56b603a056adc924
  | 6, 12 => 0x668a8a7b668876656685bbcb662809666621603a661c732a65c6391965941c5d6579abe6656bb902653e34866538a06d653667d865356ba5650808fe64c593d564a95846648c8d73646ea94264004f9b63f8690063e6aac463cb61956384b827635594df63404b2962fe02b962e0403b62be0cb262bc2c9962a98c3162a69682629810b262315908620abc3061f20e0061eb5cf261e2a01761c52f8061b7d0a061a94713619e0c4a6186961a614d5e5f613f5b9261305b96612dcbe56127e562610858a460cb5c8a60aa641660831dac606cabd2603b5257602e360b5fea92455fd838bb5fc1d4295f9562395f8585315f631d445f50cee85f44e1155f423ef6
  | 6, 13 => 0x6d5a90986d537d9a6d290a6d6d264d456cfbdfe06ce67d4d6cbfad2a6cb6da576cb46a0c6ca6b3576c9cf70e6c7bd31d6c6881536c43c6ef6c3ea6896c3e72066c3399cb6c2fff5d6c1a9ff86c091bb66be3f0286be2b3866bcffa2c6bc6c3d66b8e3c296b8d084c6b7378616b4ae8f26b27ff116ae7c1086adfe9d76a9840066a5e0a7e6a00ee9669fdb38469f2f2c169dcfde069c426786997c0e8698fb30969799ccb695f393b69393e0e6921a5eb690b87f868f34ca868ecdfaa68afe76568afc54b68ad2aaf688e26926888f6dc6877815a67e79b9367c3cc0d67a88a3767842f11674d25b66738966b6711cf2a670b12c766c80b7566bfa6f666ad7399
  | 6, 14 => 0x74ed443e74a3baee748740dc7486f643746a5acf746738527466764a744bcd4e7445d9ac73a7966d73388c6773186ed672f5765372aac89a72a604c07298d9a37276daf272523554724c17e2721509ae71e73c0e71cf1c0a70e894f570e23e6a70d538f270c2174870ad9b1e709cc63270643e85704f6a7b704f405f703d27fd7028496d70172929701691ec7007986c700427426fc13b4e6fb1d3d96fb0ef5f6f82a4e36f766de26f52cb3c6f496b4e6f46ac7b6f368d816f23f42b6ef691846ee785fc6ed843656ebd57ef6e7a91006e66862c6e5400a86e347a566e30f0626df797666dedc7766dd46a746dcf36d36dadfdf66d8cad546d72ef376d5f81be
  | 6, 15 => 0x7c07e8ec7bf065337be157c17bdf91897bce1c077ba8d0147b938ce87b80e0d17b6e33597b5ca93a7b3b91017b356cf87af1836b7ae93f9e7ae674f47abe25997aa3c0637a6869d77a259e1e7a1ea6227a09b91f79deb99079dc567879d6ee7079bc1d3b79ba08db79ad37807985f713797da5c0796c6bcd7952a631794d83857942f6bc792df57c790b0ef678f2e4c978d5dad778c0305778a40efb7882069f7843c5ea78305a7d781c2e8277e3282077e2095377c4b1447784776877550468774a7911773754fc772633777705a68276ea747c76e3c34f76ca45c776a3c8f5766e3706763e1426761bee3675ed04cf75c2940c75669c007557dcea753368ee
  | 6, 16 => 0x834ede7a83461fd7833c6110832fa9d78326f1ad831c103983053ddc8303923982fd8b2a82e47abd827781068260face824f9445824155438230877c822ede12822b189781d6f8c081d02d5a81bd20d981b541e481a9b2eb817645f38171e0ae814c4096814048c9812b052180fede9880fce22f80c97ae1809b1150806a6a9b8002b2617ffc4c8b7fbf1c007fa9b1527f6599de7f606b487f5fb6637f51e7357f346c797f207b637ebbd0217e842d1a7e6c0e627e2825457dffc10e7dabf5bd7d42e22e7d3cf70b7d33988d7d1812c87cf539e27cee1c6f7cc1f5777ca0d9757c9ac3177c8fd8bb7c6a98877c5ef4007c5e53997c41d1a27c3128037c25cbec
  | 6, 17 => 0x8acff6fb8a7687868a1f0fe08a047f3289d3a35a89c1307c89a5ce7a898a6a5f897288e3893d5f838913d82b88f189aa88aca28188a3c238887af40c88343d62882b52e38801feaa87e861bd87d5f4b187cc12aa87c17e8787a267fb879c7459878422ea876e1d31876d61f287551a4f874886ac873dc3a186d81e7786ca85fc86894b9d86215996861b729a85e2051f85cd759f85bae2cc85a8abfd8584ee99857113ac8554a79f8514a21285110882850d27538506571e8502c6c084d28a8384c9ad5684b5f15a847646b784757cba8472e288845691e4840845dd8400f28f83ca7e8583bbd37683b3050c83a5db0c837ea784836f2b47836dc3d6835ab1d0
  | 6, 18 => 0x9158140991565bbb9132a11391200f3a90f3dba290d7eca190b5a53b908fbf90906ead75906afa5490629a15904bd94290316cb0900e76629003ac318ffd16f78feba1758f854ce58f6e5e9c8f4b17338f4330258f328bc08f09deba8effd2e18ec5ba278e9c39338e756e3a8e640b2e8e4c076e8e150b9b8dfb16b58db66c738d882dad8d8503ae8d6caecb8d6293558d2297208d05dd7a8cff9f0a8cfd434a8cf50b338cdb164d8cc199e38caa87f38ca41e328c98febe8c965a7b8c8f18d28c7c65958c67fd978c456d7a8c1f32658c164d788bf7d2038bdf43418bb36b578ba1c52c8b7f2d768b14505d8b1219788b0964768afb7ec68af957958adb1215
  | 6, 19 => 0x99885fb9993a8e90991c1a719912741d990d267498f5940998cbbc4398cb39c29892e2fd98811315986797969852f4fe983d0711982eff4a9816f00697ff532d97d0469897cc176797b83afe975b37519734d2d796fcf17e96fc4b2a96d5554f968644849672252596639a3e96035f1195753c579550449e94cce0a0948c19af94829444944a693c943dd9ee942d68f7942578b39407a22d93fa0fbe93e17af493dda44c93dca16e939d5c06938a298193555a6e933b11049302fd7792f68f0d92bc348b92b58a0492b18d5a92aefda5929b8114928b072692888f78928043379273462a925d83d391f50abc91e2fd0f91d8495591ca25c891844c5791609d82
  | 6, 20 => 0xa1b751d2a1b569bda1af63c7a19872e6a17b316da1707eeaa16aa7f5a150b30fa129565ea0ffbe86a05639b7a04a0096a00752eb9ff788ff9fd5389a9f9677639f8a4dfb9f7f1ebb9f777c8e9f7687e29f606e189f384a329f0047a69edbc1f79ed5c8239e6aeb0a9e5219739e314adf9e1401399de314c99dd589e89dbc80f79db7f1b39db77a2e9da537809d711ac89d6876ec9d6060569cd905209cce32699c6428d69c511a609c41891f9c3073a59c1d68a19c1292999bf269a89bcb15519b8e83d39b61f3019b5e14179b42e4839b3859ac9ad404d69a95cfa19a9154df9a69739a9a28f5199a272de59a15e7e899f77fea99e9b0df99e6087499e3de1e
  | 6, 21 => 0xa8f9c62da8f75a06a8e4ef5ca8ce644aa85c7758a7d7599ea79b6136a778a8e6a7624535a726e17ea71efd5ba6e58fe0a6e0c42ea6d9b9f9a6c87843a6b74a89a6b46a5fa6a865e3a65cf9aca65899d1a612a4b4a60c24b1a5fb7b81a5b3f3fca5976b56a57dbf28a5681eaca533ef6ba51461e5a513bca6a50cae9ea4f5a2e3a4e5e5c5a4d17b18a44567b9a4263c0ea424aee7a3f9b541a3f4dadfa3edf0dea3d71799a3b38d84a3b1d4eba381103ca3786770a3662063a3630f8ba3387437a3338ac1a323d1d6a2fd9138a2c5d9a3a2c4f949a2bdc5faa2664891a25f9f20a240fc45a235de8ba1fef82fa1d414c2a1ce60f2a1c958ada1c674a6a1c64a8a
  | 6, 22 => 0xb2b5749db26e772cb26d6a93b2424f6ab23cc466b1f0f1d0b13ce325b128d2adb1131ba4b1107dcab104a936b0c74c78b0a57296b061d295b061a673b05f40aab01bbbb1afff3aceaf7648c1af692d46af2a4383aeea3562aeb2b0ebaea7a42dae98a7faae95f3fcae937152ae5892aeae2a9f83adf067ebadee3baeada5976fad8e852dad87438dad4ae950acf63f56acdc7762accb4d93acc7cbc8ac778967ac64c932ac58ed2bac21d46fac092051abc3a638abbf67bcabb780baabb50ed8abaed3e2aba2a76aab5dc642ab5941deab5134f3ab4c6619ab21fb7faaf972f6aaa4ffa7aa70c84eaa54cce7a9f08a16a9ebce07a936f325a923f1c2a9160d7b
  | 6, 23 => 0xb82815c5b812636ab80761e7b7f28452b7d4bed7b7c9650db7a6f664b79c0266b79a6cebb7921374b750cc4db73d51aeb72fd6a0b718087ab6ec4614b6eae5c7b6bcd302b6ac893fb6a8623cb69fb3f2b69db4fcb67a6c83b641033ab63ff8feb626c2e9b61bbbcbb61460a7b5bdd1e9b5a2e2d6b59101f1b5810d73b561f170b55e4df1b53aee9fb52dd880b5156f1ab4e88eb1b4e69fc1b4d12d4db4bc7021b4a11a22b479dde1b4565933b447dafcb42b7e98b4233395b411ad49b3f7a87bb3ddb367b399713cb38ca408b34e23acb3150e2bb3059859b3015292b2f2f20fb2e88c22b2e6745bb2e377a2b2c8d7c5b2bbd4a4b2bb96b9b2b79cd3b2b76243
  | 6, 24 => 0xc2456a57c237972ec22d87ffc225b6f4c2222d78c216273ec1ea0bffc1dddfccc1c3eae6c1ba709ac1812462c17b7f64c1713339c13e1e8cc122ec71c1128281c0e48d2fc0e3e1f8c0ca2c5ec0590ca7c01da115bffce247bfd8d7a5bf762516bf6964e8bf2f22e0bf16ad12be63590dbe0b409fbde33854bdd32c82bdcba780bdb93cd6bdb1d094bd38c873bcaba718bca9122bbc95e543bc6faeb0bc4cf660bbfa99f8bbd776b0bb91b651baff0650bad50313baccfcb2ba867660ba520ca2ba37da16ba1ecb73b9fb368eb9fa6301b9e8af5fb9ab478db9677c4fb944649fb8f8fc61b8ee0603b8bf4dffb86ace65b862b6a0b8553a6cb84c41f8b845f2c3
  | 6, 25 => 0xc7ac3e4dc79e75a9c799c625c788d32fc771c7d6c7678797c756fb03c72d62cfc6cbd1a8c6cae7a4c6ca9b3bc6c74ec9c6b99df6c6afb8c4c6a7f0c5c692f31bc640f709c62d3e06c62a5ef8c612bf9cc5f87abdc5e4cb44c5e00587c5ca3b38c5bba541c5b30f05c5a0cc1cc58596cbc53e27d9c5136691c50d3d9ec50133acc5005d91c4fe15bec4cf76b7c4ae8ce6c4a64b39c49ae229c48e0f44c480cbb4c46f8666c465c370c4221afcc4092b3dc3f58a24c3f51877c3e571f6c3d096a4c3b86d42c375f955c36b6523c344b8bcc30e4354c2e0a862c2be4c71c2b1ca53c2a4578bc29a51a8c29795dfc2923671c280de30c258ed3ec24824f1c247c3b8
  | 6, 26 => 0xd03cddabd0352689d024fb53cff7cfbdcfec73a6ce5428c0ce501e50ce348e2dcd9d87ffcd9b80fdcd694369cd51d13bcd3f1bdfcd37041acd1a403dcd0c7999ccc98838ccc6d1ccccbb0b7bcc7a8dbbcc76c50bcc6e7310cc5aac27cc46cd98cc2f5768cc15e8accc003137cbd281fdcb79af71cb741dd8cb4d2461cb4b0206cb442bedcb3ddcb8cb148ce2cb08075acb03e5f5cae8ae21cac21cb6ca7b867bca585889ca42e0c1ca136dafca0bde92c9a57ac7c97a82c9c965a32dc9629271c94de30bc9461c75c92ca15cc9113a5fc8f37decc8f16790c8bf69fac88225ccc8747b1ac85c2637c83ef911c82a8908c80486b3c7f8b3dec7d0788ec7cbd850
  | 6, 27 => 0xd96b7b26d91139afd908122bd90634bad8c965f1d8c3b38bd8b288f7d857ce59d80351e6d7e8a107d7e5c25cd7d2d833d7b2392cd7735aabd75d2b5ad758cdc7d740a434d7288efad7011532d6d57840d614e71ed5fe33e3d5faf238d5c70cecd5b63666d5a9b448d59c4180d5908256d5782d73d551dc61d4dd4ea7d4d411d2d4ad251fd494b939d4867a3cd44a85fcd4063ec3d3dc7724d3d32c02d378238ed376930fd3667cc4d310a41ad2fa22ffd2f84e60d2d1a5b1d2b383e2d2b01556d2757cd1d26527e7d24aaebdd23b1ec3d21a5b9ed210ff83d1fbad68d1ac01dcd1737a2fd12070fed0db2249d0da2292d0b9d72ed06bedf0d05d794ed03f9845
  | 6, 28 => 0xe01865dae0122a32e0087f11e000a833dff5a6efdf8aed44df89049bdf88e8a0df7df2b0df74421ddf66b5f9df56cbe4df35d370df312fc2df2c8767df2a53e3df21353bdef81b2cdea7f1c0de973c89de8208ddde4e3a7fde20a95ade00eed6dddf9d47dddd30d4dda09adcdd5389e8dd3073b1dcf6714cdce496d8dcc57bf1dcbd37f1dca2c892dca1fd67dc688fecdc4e69fcdc38bcb5dbddcdabdbd65f08db6227cbdb565c6cdb3f4424db256737db02d8fadafec81ddafd53eddafc49ffdae6c016dae53a4ddac86283dac4cc40dab65ea0dab5d8dfdab059badaa42842da9d9947da880f5eda83fd7cda2b6631da226944da0a1e78da06df54d9cf4590
  | 6, 29 => 0xe6b9721be6a9fc4be6a7879de68852d7e6804f56e676dd55e671749ee650bdace61dbf77e5f4be78e5dce5efe5d89510e5d2ac75e5b79219e584970de58204dae567b1e3e5679a30e55af2ade550bda7e54af411e51f3580e513e5bfe5112b25e4f948cde4e0e440e4d8473ce4c76770e4c2b443e45a81cde430bd3fe4185af3e3d20c87e3c1d732e38af691e37907e1e35730bde317fccde2e95e6fe2c4efd0e2c0c6f8e2b23c11e2a423ade28be96ee27ce94ae25b306be23bf65ce1f7ae52e1f0ff94e1d722c9e1c2782ee1ad0360e1a2ff75e185b838e134fb8be1335efde0ab9c8be0a7c597e0a604e7e0632a72e0612d5ee054aec2e0430d4fe02f146a
  | 6, 30 => 0xee1b43fdee0c738cedb92b30edadc2d4ed7903f1ed741c66ed50e68eed448ad2ed35e97ced2425c3ed1c2ad2ed1a5339ed14e0faed14113aecfe3b71ecec1692ece054e2ecd79f60ec6d6c22ec65e227ec57aad5ec3b9130ec181caeec1142c5ec0d4252ebffa574ebf14dd6ebdda1e5ebae919aeb82f204eb37aa6deaf3f0adead8f9b5eab3c607eab08b6aeaadceb4ea99cedfea939c50ea84bc13ea67dd4eea4c7aedea326c8cea1c90f8ea00999be9b3a7dce949c5a7e9426e8de909e6e0e901e5fee8e628e2e849c656e8396692e828ad6be823af7ee7ecc1b4e7eb144ae7a5f32be7a120a9e7389a09e72101e6e7146636e708ad03e702f0b4e6d02556
  | 6, 31 => 0xf4a75d90f41b4a31f4166038f3deab54f3cdea7ef3a5dbb5f385af17f3782732f34c419cf34b7220f338f693f326fe5ff3211610f30b6077f2ed90e4f2db2b1bf2d60438f2d14906f2bf7865f2b3928df2a4052ff274d3f8f256cf10f2500e80f24fe464f24535a7f21735f1f204cb47f1ff73b9f1c033a6f1a4d52cf1a0c301f18ea2a4f181f457f1522293f1258005f122b776f0f73589f0e3d991f0bdfbf4f0bb3d21f09884d1f07636edf0714e3cf04d10f8f0337da2f00caaeff0031b76efef21a6efd1a167efce870cefbd6360efb699f9ef8adb71ef706606ef4b3ab6ef205e68ef1aafdeef18e3f6eede6bf2eea7f1b1ee9d9b13ee3f4a8eee343dd0
  | 6, 32 => 0xfab555e4fa9f241afa9c7873fa6e20f2fa4c6a90fa1f418bfa1ee6a6fa0096f8f9ea6467f9e65ef9f9c67263f9c5e7f4f9c0dc52f9925109f967373cf93a7825f92f2fbdf9294722f8eca86df8d89f87f8b18d5af8ada3f9f89089aef8742b23f87255d0f866785ff84a3846f830a821f82a493bf81e021df7e2caeff7d8f2dff7bb7936f7b5cfe7f7ab2a36f79dcc81f7911ec1f790f4a5f783d79bf7674005f74cdf80f74b9fb1f745db88f72155cef6c2b189f6bbe55ef6a2dda9f686fcc4f66e977af64c7153f6184b94f5e2841bf5d06147f5bed4fff5b3859cf5929109f53953dff51912dbf5175ac9f4f9e1faf4ea99fef4e157daf4bc1a41f4ad4080
  | 6, 33 => 0xffcdf7e4ffc0ee5cffa1059aff82c712ff75a1eeff598dd9ff50bfabff34dafdff343c92ff313e07ff18b6cdfee8a339feb5954ffe62c6aafe5969b0fe4a8b5afe1eeff3fe16bc07fe046961fe0415f2fdf10938fdec5896fdebdaa2fde02635fda5b8a9fd7ae96cfd64f5d9fd514330fd33c874fcf9e8fdfcf95f06fcdaa21cfc8bbe5dfc838915fc6c23bafc3cc7f0fc32b63ffc2f1863fc17b468fc092c34fbfdead3fbf9cff3fbf13dc3fbdcfa7dfb8d8194fb7f4818fb7e49c5fb785df9fb4eabbefb3fd64cfb263271fb209760fb19ee34fafa0a33fae69909
  | 7, 0 => 0x2962e93a289b38b228938e01285a208628384c9b27d7af5b270d52a32673c9ce26460bbe253422e6251a2e0024fe151c24a032fc23b7f5d72100ebab20a3a60d202c3c241fa5db851f691af11eb71bda1e4218c01c5d81641c168bed1be1f9781bde04401b8e04da1a81b71a1a404ce91850e30716efb45616da217914c1a58d14afa1aa1450d9ba1444a9b5124c7d47120450361201c27a11e7cd94119f7c540e1515b80d269c4a0d0d1e2f0bf45c850b8b0e640afefb050a2114ba091b8bef09001826081de5f405cb228a0599a84b0569d20e052795b2044e667703b5e5e903a809000367beeb0205d3ff01fcf0900112603d00abb66f00a1405b0091c189
  | 7, 1 => 0x4ed059404e47719d4e2ffb6d4e2f9c214dff09a44d74c1dd4c1c455a4c0c82974afc36454ada33d349445596491f9f7048d06f7b48ce277c48cb8ba948512ba4473ecbde472e055f472a00a4460e446945f44f8344d0662e44460e5c44265af9429514f9418d4402412fc6e5410e0e704090f4b5401671513dc29e753d6b66b03d0c9a153b68b60b3b287f753b1a2ded3b0e8a8f3ab958783a33bd14399ca66b399b0e05393df5b337da229e36487f013627e8cb343d686b33f9da02337cde2a33054d3b32e1b836327939dc3139f6ef3120020930ead9672f9824cb2f8f29322ec86fcd2e5426bc2d6c78762d299f7e2ce410e52bb164252a3149d129989ac2
  | 7, 2 => 0x7f6599de7f3f611b7ed29f3b7e8c62627acc46037a96a99b799e708679847ba0794d838577e3282076fc678f76b2c6f176ade485761bee3675a9f64d75a6680a747577fd7445d9ac7435e8ff71be07657192843a6fba6cfa6ed843656da1da9f6d7c93306c6881536b07f9c36ab349886a0f53d069393e0e6888f6dc68884d476877cb86674d25b66711cf2a6685bbcb653667d8649c40aa648c8d73643375bc63a4a6ba60f092d460d834c35f542ded5e11b6335d490d725d14cb615c2c0a365b4d5b545a03f5eb58bee1c658446e8f575860645755de3e5732413c5695347555835f945499cd6752e90fe9523d81b051b16e515105c3a04fee7b674fc4bec3
  | 7, 3 => 0xa4c4297fa44567b9a3d4c07da3491945a323d1d6a3098e65a1944aaca16452a8a0ffbe86a05639b79ff788ff9fbd8aa89eb03ec29e1bd5bf9e0ad3b09dd878eb9d51c5ee9c94cf369b942d679b78659c98be55769865dc4d97756794967ced4496134ad5951bcd1e9480bef193d0639a93b66eb49360afdc933610cb92bc0a079282389a9204ffa791af0a4290eadd1d90522e0e8f6e5e9c8f6a6b898e9142a78e72be008e58c91a8dae27558d170dcb8cff9f0a8cfd18e58c7e9ded8c5054668b622bdb8af957958ab6b04b8947884588fa7fb388bbe2338852739a87c081bc868dd36a862dcc4c8610d792858bf50a83cdf05783b3fb71831faa8c81357f02
  | 7, 4 => 0xd543b5f3d410a580d3b21256d389dde9d3798aa9d0da2292cf7d53b5cc47a547cc3269eecc003137cafecd51caed0908c99fd69fc8ec71bfc7d0788ec7ac3e4dc7a5af52c7902569c771c7d6c75fc3f3c6b1a4a1c692d749c68eba89c610db75c5f6e68fc5ba9f02c2be4c71c2a4578bc0e48d2fc0c3c02ebfa8fee2beff6a1fbd5303dcbc5ef589bc569538bba8f595bb5360b3b9d991f0b99876f9b8651bf4b7cc6ce5b60b817eb4d3ee5bb479dde1b3ce3ca8b2df212ab1f37632b1ba6d0fb1b6a2f1b1793095b166c5ebb12a3107af2a4383aeb2b205ae1a988cabc7f008aaad701caa55eb51a9550c6ba7f95c36a78aa80fa67660daa664eb58a4d17b18
  | 7, 5 => 0xfb2e9981fad67edcfa1ea177f8d43880f75822e7f66afed4f4a6a8c5f499f33df467baa1f354f555f26747dff21302d4f0bdfbf4f0bb3d21f09ecd18f054d800efd0ee2befc8dff8ef75757fee5ebb01ee343dd0ee1b43fded4766b6ed448ad2ed28a316ecca6adeec719de3ebddf4f0ebd8eed4eb0c2bfdeaf3f0adeaadceb4ea8783a3ea6d8ebdea56ee67ea18036de8865fd0e828ad6be822043fe708ad03e6a9fc4be66f4d47e39d9898e2cd9f8ae18bd8efe185d94fe14111c7e0f329e0e02f146adff5a6efdf323e79dea8d90cdda09adcdd7e052cdbdb81addbb40ce1dab5d8dfda547b24da226944d8c16ed4d8b6a7a5d7e10fc0d79d5069d704a15a
  | 7, 6 => 0xfe6b3c8cfdf10938fd3c3506fbdcfa7dfb7e49c5fb534a36fb439ac1
  | 8, 0 => 0xe8865fd0d3b21256b479dde18cff9f0a26460bbe
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18205101000c1038808000800c4040030006202000244090100011038808008098840400314c4202000200510100002038808006808240400240412020021062901000c80388080000080200000180e2020008203101000000000080000000002000000a1000000024880254d0008c0800000042000000000000a80820518100000018400006010a40000000000044a824209810000000000caa080146040030049200
  | 1 => 0x12260101000d02048080001014404000180a20200122209010010132080800629804040021484202001020710100000214400000008220400340022020000a0310100081018808000908240400324022020019203101001000188080040814404000280e20200082051010004103880800289804040010484202002024210100091310808008090a40400324c82020018005101000c003880800821924040000806202
  | 2 => 0x600810000021040800609804040010402202000000108100000320408002088040400000c11020000064881000c5028808006281c40400000c4102000224210100000204408006481c404000440a2020002203101000000184080008988404000000a102001a005101000c93008080064814404000000e102002006290100100028808004880c40400304062020012003101000c8008808006400c40400400c9202
  | 3 => 0xa005101000910388080062014404003100e202001a203101000400188080048004404001400e202001900510100085028808004281c4040030402202000a001101000c5008808006280c404002000a202001000710100081008808004801c40400210022020010803101000d00188080028814404001000a202000800710100081200808002881c404000400e2020018801101000c4018808000018a2040000085102
  | 4 => 0x20081000002004080042804404002140620200108051010008403880800688144040020006202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x6030c02030803070b020a070802040903010807060201000502020401030201
  | 4, 1 => 0xa0d070a08070a080c09000906
  | 5, 0 => 0x211190c0d081811170d0f160d1015140613020c021211021009040d080f090e
  | 5, 1 => 0xb021608102304220b212008021f1f1e1d081c060c0202090402081b0813061a
  | 5, 2 => 0xc020e28270804020e021a02090c11261108082508150e0e0e0606140e242402
  | 5, 3 => 0xd020d1502110e02261705180c0820040e242d08042c2b2a1b04080413290604
  | 5, 4 => 0x2040d1f081104230d32313002092f0c020202060e2e0c09020611040c080f1b
  | 5, 5 => 0x20d16140f021002092e260c02020e0e130c2d14060e14040224042409090423
  | 5, 6 => 0x216021028372c2d012c080823040c22110d36200d343502020e32150d343302
  | 5, 7 => 0x8082a18372011041a06021f0238063a02090232023908150438060e02141a02
  | 5, 8 => 0x23c022c2c1008083b1a261e0502082409210214020c0d210d14182b0828060c
  | 5, 9 => 0xd18110e0606060c0e040e2c02022c04023237041a23340c3d22211a0616090d
  | 5, 10 => 0xc2d370e371406022c080c26080406090231090921170222090608020c023a04
  | 5, 11 => 0x21080506040908060c1126041a26080e063d3c0802220d080918383a11020602
  | 5, 12 => 0xd3208170202091a061a0c140802080d3208343d3c1a0f042c08023702092c1a
  | 5, 13 => 0x2a040206291408080e401a223f190208080421022327062206023e1f040c1111
  | 5, 14 => 0x42240241200a310924080b0917140d2b052a081409080902112602020e020208
  | 5, 15 => 0x3e3e021b02040411430d0e0d020c092d37063a1a38082c020e07383104092a1a
  | 5, 16 => 0x27080d081806091d450e281c06161002210e23022c084429440c080606080c1f
  | 5, 17 => 0x110e3c0802110402180d0e0206080c1d32240d473c0b14100c09462b3e2a0929
  | 5, 18 => 0x4312b09022a2c19020d060c0e0e3102144811380c02021b041404060d0e0e3d
  | 5, 19 => 0x20d111b0502144b480604080222084a274914041c0b134402081c0e02094608
  | 5, 20 => 0x80608160219102102021c152b022a02020e34092b251d0629204d084c084802
  | 5, 21 => 0x3c1b0208020808462131170608110c1a024f310902023f08064e113a1e021b2c
  | 5, 22 => 0x41d4405110604031308500c2b0e2a0409023204240d2823020c132c023d0d04
  | 5, 23 => 0x20602260204113f023c1110163e021008320834181c3d20093c1610021a0d05
  | 5, 24 => 0x20208240606220c0c0932321a3c041502100e0d183705513a2413021c091104
  | 5, 25 => 0x83d083208090214131304372b08022a0205112d05280e020d11020821020c0e
  | 5, 26 => 0x37383f1402142609023e375211082d2c2108020e3e202106362b3d4f163c0810
  | 5, 27 => 0xf021113090804023d34021816020f02080838240d1c0c3a442714020c04082d
  | 5, 28 => 0x2d192137142406022a0c110d2c2e0253140c4f11141306060d0c281d4c0e0538
  | 5, 29 => 0x1e041402110e0902443f21080c060c0814063e3411023d0438161a021136260d
  | 5, 30 => 0x4e0f2a11500802022b022a09082e382c080e080c080427200225211602021c10
  | 5, 31 => 0x211150a3108190438020e081b2411020e213413082d180408090e042011082b
  | 5, 32 => 0xd23021a02220b1127210e0806130c0d0f020408240e1a210d0904080828370d
  | 5, 33 => 0xb02060e0c02080606040e0446250806
  | 6, 0 => 0x41348040d04085952084e025808080d025708564854550808065448080d0c04
  | 6, 1 => 0x80c5b0811274c4e0d520d350e020e57020d0d02045a08060852080d2c08480d
  | 6, 2 => 0x5e0e5b4c085b4c4e08045d044e0835350d06080208020c025c04090406180804
  | 6, 3 => 0x5a5a5208112c4c4c4c0e024848112348080d08220204180f08364e5b4e095e08
  | 6, 4 => 0xe04060e480c4e0d065f0e600c0c090806020e04044e0c080e525f0d02523552
  | 6, 5 => 0xc090806480e190c08025e083548020d5a04080808480209020808020808085b
  | 6, 6 => 0x81f02041e61024c08040848080e52580d082c5b4e4e0d090e4c080e080e0806
  | 6, 7 => 0x44e5e5e4e040902040e0e04570408085e5f600e240402040904080e540e5208
  | 6, 8 => 0xe0909080d0d024c64084c45090d4c020463083b4b623d52163c5b4e0810024e
  | 6, 9 => 0x5f0e0d480608085f4c0e5e0c0e025408080411084c0d20045a0d080804580d0e
  | 6, 10 => 0x4c020e040e085a08170d0e0866525a025e0e650d0e0e5e264c04483509080860
  | 6, 11 => 0x48610d02580e0402044c20540d0857480c4e08080e35081b61090d08040e0e5d
  | 6, 12 => 0x4c480e5e4e0e5e48080621040e0e525e085b5f02024e5b0e0e084c4c4e084806
  | 6, 13 => 0x5408080e3508080808044c363804086826080252675206364c080d5b08024c09
  | 6, 14 => 0x85e0248024c5448080804080869020d08040d0861060c0c04025f0408080208
  | 6, 15 => 0x4e08106a48085b094e21520808240e080657350808040d040802520e02084c35
  | 6, 16 => 0x5209045204080d4c024c4c084835060d4e0208080c0208365b150d4e08090e3c
  | 6, 17 => 0x5b160e5b3c0d4e4e180209104e085e045e020835350254570e5b4c0d08080848
  | 6, 18 => 0x6040d080c144808020e48025b0802604e4c5a080848084c14040d040d3d065b
  | 6, 19 => 0xe0e4e540408385702040454082c585e0d0852020d0d5b080d4e080e044e0e20
  | 6, 20 => 0x80e080204025a3508664c040804575f5e6108025f0e023660090e4c60080808
  | 6, 21 => 0xd045a045b024e0808044e4e060e0d0c350406020e09040808350802025b084e
  | 6, 22 => 0xd06040d360c5b48020d08083504096c0e0e6b580808060206355b0c0c4e4e08
  | 6, 23 => 0x4e080c0808085c6e5f084c0f0832480e0d026d5f110d024e0e0249045108090e
  | 6, 24 => 0x25808026e36485408704c026f083648343d080816020e0d0d020d610652570d
  | 6, 25 => 0x57084e324e21343d045f04580e163c0d100e4e35080860080e35080466060852
  | 6, 26 => 0x13085204020d61085961080d09090d023509040e08044c5f0408085b0204545b
  | 6, 27 => 0x60811080c35080e0d72020208080452020471044c0408353508025a0902060e
  | 6, 28 => 0xd0d020204080808060e081608040c025e5b10085e021408244e0d0402083508
  | 6, 29 => 0x38730906090d04040e040e020e4c090d0d0d485f08600208040e025757040208
  | 6, 30 => 0x4e4e080d1c085f5235040d4c04082c0d0e0d0458020804025a36085f0d045e08
  | 6, 31 => 0xe09604c0d605748580c09080e040808063d110d165b3c5e045b0d5e10614e0e
  | 6, 32 => 0x809060e080c02040d08020d611a045f080d0204540d08085b06091148660c48
  | 6, 33 => 0x86102044e350802020d080804160d0606080c021024020204580d080808350d
  | 6, 34 => 0x8040e0e0d0d0809572123040e355266022257020e740861445e5b0261040d57
  | 6, 35 => 0xe08084c0802482006080c0e020402020c4808024c540276090e484804756004
  | 6, 36 => 0x3502140e35020e084c060408770848020c08125f04020d524c0d4e0e0e04082c
  | 6, 37 => 0x4802481a5908605b024811090d794e0808083502025a5a78260261044e520808
  | 6, 38 => 0xe580d48380e0e0d06083504085b5208060d0e4e0e0d085f020c084c135d4808
  | 6, 39 => 0x85f5a085b0e08040e4e046108576008080208113508350802080e540404024c
  | 6, 40 => 0x4e544e524e0d0d0d0d4c4e58080d4804020d0802520838045b21084e5e140417
  | 6, 41 => 0x90806020229480c020e4c0804484c5a087b544857087a080d02025b0d080d04
  | 6, 42 => 0x5a5b4e0808085a0e5d043509080c02085f0804262b4c2a0214020e08084c020d
  | 6, 43 => 0x380808020d06080c090e08080208084c4e064f48060d080c02115a0808044e08
  | 6, 44 => 0x4e58020852080908351802350c020e20040848315852480e600804080408240e
  | 6, 45 => 0x480e04614e0d0d020213200e0e04020808045b0d0e4e0402084e0e57025a0d58
  | 6, 46 => 0x5208044c0d35085a020e7d09084c087c085f042c485b040e0e0e045b5e5f6108
  | 6, 47 => 0x3d1d5e0804165a3c084c081008020e350408080604060c260d0c4c0804080e08
  | 6, 48 => 0x85f5b065908080c5202080d04110811117e0e020802115d08020d57080e0848
  | 6, 49 => 0x9080809100e7f5f5f08085e0602040c08350e18360e09080e09080808080808
  | 6, 50 => 0x59080248084c584c080d480e084e04080d040d080c080e0808084e663c020808
  | 6, 51 => 0xe025408480230045f2f08024e5f520802525a583513080802045204090e4c02
  | 6, 52 => 0xc480808084c080208500209080e5b0808080802045e5f0802240e060d024c0c
  | 6, 53 => 0x20085808580808040e0e0e81570848430d080857080408804e0d5b081320484c
  | 6, 54 => 0x90202044c0c180d0e04020d0d5f0208350d0d020e04085454080c0802350808
  | 6, 55 => 0x8060e0e4e3a0c02092108350808024c090848604c04060e480c0c0226480d08
  | 6, 56 => 0x5954080808040252350204354c08544c06082c544c080248480c02090e084e04
  | 6, 57 => 0x114808140e0d4c344e08023d08080c485a164852020d08085b04084e244c0202
  | 6, 58 => 0xc080804363d0d02540d083c0e545a0808110202580e080628060e0e1a08080e
  | 6, 59 => 0x3848084e5402480d0808520804080d0808020d085808082058040e040802060c
  | 6, 60 => 0x48020d083e6608092608040d5e115e5e085f4808521408045f0209025b4c084c
  | 6, 61 => 0xe060e0c83025d08043f0d820d0e0e570e095404520808044c02044c48084c08
  | 6, 62 => 0xe0e5e0e08060d0e080c020808045a1152540e1c52600d0d08044e080e110408
  | 6, 63 => 0x8093502480e2b0d2d040d2a0e1837085285020e024e08040d8408084c090d48
  | 6, 64 => 0x41d4c4e04020904410804080d04040d3d040e3c0e084e0d5b02085a0802084e
  | 6, 65 => 0x24c52210d585a2c0d5a134c0808480406020c060d4808573602086002020242
  | 6, 66 => 0x480c59090402020d0d4e020811520802115f0c0e4c042d484e084e5b37480d52
  | 6, 67 => 0x615b5d0802600e4e4c02045808065a06085e060c08080c
  | 7, 0 => 0xe0260080e0e5f5b080208025b4e080257350e08860e5a4808084e0808080808
  | 7, 1 => 0x8080e0e575e0e5b0e0e080804080e02080e0e0208040e610e080e08080e4e48
  | 7, 2 => 0x570408610802024c084804080e0e48605b0e4e0e5f0e350e0804044e86044c0e
  | 7, 3 => 0x350e0e0e020e86080e0e080404480e6008080d0e5f0d08085402085804080802
  | 7, 4 => 0x4c085b4e0e040e5b3586520e870d08083508085f0e5a0854614e085b4e486108
  | 7, 5 => 0x8080e0e57020e080e4c08080e0808080e0e085f0208080808085a0d54080e58
  | 7, 6 => 0x5a0e084c0e350d5e0e08610e0e080e085b0808540e0e5258480860870e5f0d0e
  | 7, 7 => 0x874e0408080208350e4c480e86540e0857580808080e020802040808080e0208
  | 7, 8 => 0x8520d0d4e58874c0e5e080e520e045a0e08080e0e080808080808085208085b
  | 7, 9 => 0x5e600e080e08080d0e5b0e5b0e024c0e0e08480e86025a0e08080e0808080808
  | 7, 10 => 0xe5f085e0e520e4c480e084e0d5702080e0e0d0e084e545e08580e080e0e4c0e
  | 7, 11 => 0xe0e52028708080861025b870e080e0d040d0e08080e480808604c040e080808
  | 7, 12 => 0x808084c480e0e
  | 8, 0 => 0xe0e0e0e0e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 5 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 3 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 4 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 84 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 84 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 954 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 944 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 954 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336))) (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)) (range_split (range_split z5_416 z5_432) (range_split z5_448 z5_464))))) (range_split (range_split (range_split (range_split z5_480 (range_split z5_496 z5_512)) (range_split (range_split z5_528 z5_544) (range_split z5_560 z5_576))) (range_split (range_split (range_split z5_592 z5_608) (range_split z5_624 z5_640)) (range_split (range_split z5_656 z5_672) (range_split z5_688 z5_704)))) (range_split (range_split (range_split z5_720 (range_split z5_736 z5_752)) (range_split (range_split z5_768 z5_784) (range_split z5_800 z5_816))) (range_split (range_split (range_split z5_832 z5_848) (range_split z5_864 z5_880)) (range_split (range_split z5_896 z5_912) (range_split z5_928 z5_944))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1744 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)))) (range_split (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736))) (range_split (range_split z6_752 (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848)))))) (range_split (range_split (range_split (range_split (range_split z6_864 (range_split z6_880 z6_896)) (range_split z6_912 (range_split z6_928 z6_944))) (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 z6_1056)))) (range_split (range_split (range_split z6_1072 (range_split z6_1088 z6_1104)) (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 z6_1168))) (range_split (range_split z6_1184 (range_split z6_1200 z6_1216)) (range_split (range_split z6_1232 z6_1248) (range_split z6_1264 z6_1280))))) (range_split (range_split (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split (range_split z6_1344 z6_1360) (range_split z6_1376 z6_1392))) (range_split (range_split z6_1408 (range_split z6_1424 z6_1440)) (range_split (range_split z6_1456 z6_1472) (range_split z6_1488 z6_1504)))) (range_split (range_split (range_split z6_1520 (range_split z6_1536 z6_1552)) (range_split (range_split z6_1568 z6_1584) (range_split z6_1600 z6_1616))) (range_split (range_split z6_1632 (range_split z6_1648 z6_1664)) (range_split (range_split z6_1680 z6_1696) (range_split z6_1712 z6_1728)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 460 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 460 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 27 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 10 := S_61.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 16, 18)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (12614489106349337088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [10, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126078__k11_aux

theorem PEqualNP.Outside.V_meta_126078__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614489106349337088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614489106349337088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126078__k11_aux.upper, PEqualNP.Outside.V_meta_126078__k11_aux.lower⟩
