import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100310__k11_aux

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

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xeeeeeeeecccccccc8800880000000000eeeeeeeecccccccc8800880000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfafafafaf0f00000f0f0f0f000000000fafafafaf0f00000f0f0f0f000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfefefefeccccccccf8f0f8f000000000fefefefeccccccccf8f0f8f000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfefefefefcfcccccf0f0f0f000000000fefefefefcfcccccf0f0f0f000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffeeeeeeffccccccff008800ff000000ffeeeeeeffccccccff008800ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffafafafff00000fff0f0f0ff000000fffafafafff00000fff0f0f0ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfcfcfffcccccfff0f0f0ff000000fffcfcfcfffcccccfff0f0f0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffefefefffcccccfff0f8f0ff000000fffefefefffcccccfff0f8f0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_107
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (10, 74), (11, 43), (11, 75), (33, 97), (34, 98), (35, 43), (35, 99), (41, 43), (41, 105), (42, 43), (42, 106), (64, 66), (65, 67), (65, 97), (72, 74), (73, 75), (73, 105), (96, 97), (96, 98), (104, 105), (104, 106)]
def r1sG : List Nat := [2, 3, 10, 11, 11, 33, 34, 35, 35, 41, 41, 42, 42, 64, 65, 65, 72, 73, 73, 96, 96, 104, 104]
def r2sG : List Nat := [66, 67, 74, 43, 75, 97, 98, 43, 99, 43, 105, 43, 106, 66, 67, 97, 74, 75, 105, 97, 98, 105, 106]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [80312284176706, 80414860067425]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff387464
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f00000000a0a00000a0a00000a0a00000a0af0000000f0000000f0000000f00c0c00000c0c00000c0c00000c0ca0a0000000000000a0a00000000f0f00000f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0ff006c7bace3c3800677c003d07fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e4ff42ecfbace3d394def7d647d47ff577
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 6 := S_107.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (20, 52), (20, 84), (21, 53), (21, 85), (32, 36), (33, 37), (33, 97), (48, 52), (49, 53), (49, 113), (65, 97), (68, 84), (68, 100), (69, 85), (69, 101), (80, 84), (81, 85), (81, 113), (96, 97), (96, 100), (112, 113), (112, 116)]
def r1sG : List Nat := [4, 5, 20, 20, 21, 21, 32, 33, 33, 48, 49, 49, 65, 68, 68, 69, 69, 80, 81, 81, 96, 96, 112, 112]
def r2sG : List Nat := [36, 37, 52, 84, 53, 85, 36, 37, 97, 52, 53, 113, 97, 84, 100, 85, 101, 84, 85, 113, 97, 100, 113, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [53967629407268, 89151464612948, 76077113549921]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033000000000033003300000000cc000000cc000000cc000000cc00030003000300030003000300030003088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc0ce0e3c01e03f0d9db2fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf95fd7ceae3ca7e6ff5d9db2fff928
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f0, 32, 36)] (by decide +kernel) (by decide +kernel) low_107

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00cc00cc00cc00cc, 64, 66)] (by decide +kernel) (by decide +kernel) low_117

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f0000, 8, 24)] (by decide +kernel) (by decide +kernel) low_107

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300330033003300330033003300, 16, 24)] (by decide +kernel) (by decide +kernel) low_117

namespace S_126
def pairsG : List (Nat × Nat) := [(2, 66), (4, 36), (6, 38), (6, 70), (8, 24), (10, 26), (10, 74), (12, 28), (12, 44), (14, 30), (14, 46), (14, 78), (16, 24), (18, 26), (18, 82), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (32, 36), (34, 38), (34, 98), (40, 44), (40, 56), (42, 46), (42, 58), (42, 106), (48, 52), (48, 56), (50, 54), (50, 58), (50, 114), (64, 66), (68, 70), (68, 84), (68, 100), (72, 74), (72, 88), (76, 78), (76, 92), (76, 108), (80, 82), (80, 84), (80, 88), (96, 98), (96, 100), (104, 106), (104, 108), (104, 120), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 10, 10, 12, 12, 14, 14, 14, 16, 18, 18, 20, 20, 20, 22, 22, 22, 32, 34, 34, 40, 40, 42, 42, 42, 48, 48, 50, 50, 50, 64, 68, 68, 68, 72, 72, 76, 76, 76, 80, 80, 80, 96, 96, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [66, 36, 38, 70, 24, 26, 74, 28, 44, 30, 46, 78, 24, 26, 82, 28, 52, 84, 30, 54, 86, 36, 38, 98, 44, 56, 46, 58, 106, 52, 56, 54, 58, 114, 66, 70, 84, 100, 74, 88, 78, 92, 108, 82, 84, 88, 98, 100, 106, 108, 120, 114, 116, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [83657612204116, 123472426834004, 123240500569172]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff000fff80000383803e01ff0001c1f007c003fc000738001f8f8e00000e7371b9b7ffffc00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff108fffa4141bc3a93ea1ff2b09c9f057c12ffc129738a57f8f8e25253e7371b9b7ffffe10924849
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 36), (5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (9, 25), (10, 26), (10, 74), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (17, 25), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 36), (33, 37), (33, 97), (34, 38), (34, 98), (35, 39), (35, 43), (35, 99), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57), (41, 105), (42, 43), (42, 46), (42, 58), (42, 106), (48, 52), (48, 56), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 66), (65, 67), (65, 97), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 74), (72, 88), (73, 75), (73, 89), (73, 105), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 82), (80, 84), (80, 88), (81, 83), (81, 85), (81, 89), (81, 113), (96, 97), (96, 98), (96, 100), (104, 105), (104, 106), (104, 108), (104, 120), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 33, 33, 34, 34, 35, 35, 35, 40, 40, 41, 41, 41, 41, 42, 42, 42, 42, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 65, 65, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 73, 76, 76, 76, 77, 77, 77, 80, 80, 80, 81, 81, 81, 81, 96, 96, 96, 104, 104, 104, 104, 112, 112, 112, 112]
def r2sG : List Nat := [66, 67, 36, 37, 38, 70, 39, 71, 24, 25, 26, 74, 27, 43, 75, 28, 44, 29, 45, 30, 46, 78, 31, 47, 79, 24, 25, 26, 82, 27, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 37, 97, 38, 98, 39, 43, 99, 44, 56, 43, 45, 57, 105, 43, 46, 58, 106, 52, 56, 53, 57, 113, 54, 58, 114, 55, 59, 115, 66, 67, 97, 70, 84, 100, 71, 85, 101, 74, 88, 75, 89, 105, 78, 92, 108, 79, 93, 109, 82, 84, 88, 83, 85, 89, 113, 97, 98, 100, 105, 106, 108, 120, 113, 114, 116, 120]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [84761435576404, 46400417110059, 80312284176706, 45412055602212, 89160086070356, 80484082868547, 56139905767467, 89391844563028, 89279875392609, 114410703380772, 38514338124836, 84761873815636, 114414999131180, 46240984290596, 45410945213537, 45300383356971, 75897061845826, 89280179940162, 23420710044244]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 90
  | 7 => 783
  | 8 => 801
  | 9 => 59
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc7ae666cc405e489c0484943c001035dbfd47d9eba2a0d04b96108cfb24c71d1b1c02771adf4fb33ad3b7755aa82ae29a95c47f4a731161ca6a37ec8a4068a6f9a13846493f220529396acda8cdb9e198b72df238b41bed488463f1584f336af789afcba6d822f06677ece55666c8fe760b8b4d65e58887e5e0cd01e59a48d29594311d4591270ca56ebc3fd513851254a219f0043def20f419673b33fffc2ae3eefe8443aa9feda3701c37131450d0f31238b5830d6b87e2c0753bf2bd0d8992abe9e9f28c7985f27f1a938239a57541c0dd1ac1b90f51817f6bf5a17ab0d1014820ea51191eed6096066f907d0c1c4072265370517f8980215a36f00b25d06
  | 6, 1 => 0xffcd2e34ff5cda43fed3f6a6fdd013b0fa78f321f7bdfed0f745d63cf2798b03f20b26aaf1eaa9a6f04807e3f007232aee2bf749ec6e63e4ec500855eae19db4e870d8f4e850ec8ce704dad0e6cccc91df4548b4db18deb2d12d4ba0cd5c8322ca6e0203c8446de6
  | 7, 0 => 0x1584b8b314c20e4a13f18257137d159a12e1a7ed12b0971f1250e7ee12468c3812378f801184775f10ffd79210ffcc9c10c2f50510820ec20facef040f4c529b0e9bbe830e657e930e5087eb0e470e660e150fb00d1c85c60cd582ae0c110c300b4507a70b37ca880b0786ce0a91bd830a6e173a0a5779500a503fce0a35e04f0a15f3e709e8b8d70959526e09380fd4092ba00008c240fe089a90f10891d3ec085b4148084e437e07fc3f3507fc343f07b3f6a5076ca8b50728576d06f3af7a06931115067fba650648ba3e061c45b5060df97305d95f5204c274a204952179045ad592036ac18802d6b59702af43b60127e61400e3454100b2724200a61875
  | 7, 1 => 0x274327e326bde4b626a0a84a265d765726041914254d36b023daaaca233bb58922fe1ce922ee679722776461222e29c8222d056d2192358f20d44a1520cd21e820ae5540208cfc252014f6c61ffdbfd21fdd55ed1f951b0b1f5c86281f051b731e8e49031e4bb9171e1458bc1e107f421d8e46ca1cf51ab41cbc460c1caf01861cadccc41cabaefd1c71e4881c2ddfdb1c2ac9171c1b4f211be5404a1bd7173a1bbca6341ad7126d1abab8251a42a17d19fa848c191fe157188ddd571874ded01806a6f717f82e6017f2add517d0b1b817bf34b4179f56e0175f864b175808f01720c06617115e6916f4d72516aed34e166030cc163d2d17160187df15e1007b
  | 7, 2 => 0x3dbcd7213da1925e3d6d90453d306db33cf239d73c4d647a3c338dad3c165b9f3c1464d73c0b48e53b6da7023a6dfa2b39f0b0df39886664395d73d2390fc926390150a3386e3519386bbf5337754f5e36eae53a36ae235836a54b323652973f364a85543601a2323582d567354326c434ee810e347febe23424fe3e33a2557d33153461328181fc32385ea9318250eb30e893b330c1874830be6335307d7e7c3045cedd2ffdb8462f3605002ea2529b2e2d98992df7d7e62dcef4e22d964cd22cc663a72c9654fe2c8d27402c6000622b6264c42b57f9062a9d141729e34875290193c529018c1128e7344628c747de28a985ec28727a44284d8d9527f0a735
  | 7, 3 => 0x57896fd0577cac4656ebc3fd56cf2e8f56b3e7e0566cd1dc560b7c0555e5f96d55cf86e754ff352253d69f4a5302960f5212ff9451d5b2f25025c54b501468924fc893494f8217a04f5a36684f3dc68f4f2366ae4ebf7f264e8b8b504cdeec904cafc42b4a7aa9714a77870c4a39303b4a0ee07149ea995849ddea4d4982a83a48eba98648d1af4748471d164842a79c474f6aeb472b46ac4575c7ca45553f88446036eb43def20f4384788b434e2aa4428bfec1427d6d004173eeaf4128b85840f555e24062af31404f3bbe404389863fffc2ae3fedb9963fd7371e3fbaa9753f66c3a93f61959f3f5a453a3f4384b93f3f760b3e9e3d9f3e466f023e02b9c4
  | 7, 4 => 0x6def1a866cfe579d6cf2899a6caaddd26c38ee186b47c2456b34f9f16b12ba756af397156a34a4c469d0a35668c8a28a68c83129683716da6834ef7c6810f87c67886c8366c4008666acae2366028f3c65a3f96a659cd13d653b971b64e7d4c564271bc162588ad16200f11861e7721761d6d06561c56d4a61c4ca0961b47e326105ed1760b4ef9f5fe8db155fe1b2e85f5746985f337e7d5f2e7e875efa27ce5e0842b65e0501665d448e255c6f06355c37febe5c240b335c09abb45be1c1aa5bc1c96e5b5bdba75af9d14a5adb56825abb34795a25d2055a0cd13059eaab6659df87b459a48d295991bd9f596faa8b593190ac5843081a5833e8685829d0e1
  | 7, 5 => 0x85325e8684a63bd9848f9194847892e484554d61844e2534842ce84783b60a8a8395fa128303c5de82af60f182a48f0e82649a2082087de4812d36fe80b06233809ab38380761e00803e2e717f7740317f6643967f19fcc57f15e1c67ebd748f7e1af66f7e0913087ddc08ac7d4e079d7cf068a87bf5e21c7bf4613e7b6994847b2246947b205a2c7a9af9cf79f31e1879e1d9507911f3f078c5b3237843119676ba1dcf768628ac7679e2cb75bcd05175ae762f7567283f74ffc07c74849a727480cfe8737a60f972f0c8e172cd55e7729ab36a7265fc27725f716871d18b37708c04e0706e71056fc74e8e6f0d31046ed607c66e295eb96e13b0096e1219f9
  | 7, 6 => 0x9bab27c59b78c7539b2666829a9a9c9d9a98a4469a5ced4f9a552cae9a3f7dfe9a1ae87b99d39a8b998905879969f8b9993a6305991a769d98b91e29979656a29749932f9726fb0a96e2aee996e0fc3f955aa24e934564309248a43491bbdcff91aa172b9191ea2f91519451913be5a1912790949117501e9113a2ba9110daea91109a7f90faa97290bed475904f95f3903084ac8f9538d68f81bb738f4736618ebddac68e1bccad8da15e9c8d93c2658d4c72af8d391bff8d31ab898cc75b0d8c3f7de5898c180c896d434e8959ec9e88e82bac88dc4f8288856b3a881e37f988100a5d87e64047875bae168740497e868e9052867f20358676cf7185ef501e
  | 7, 7 => 0xaf2f93d3af2541fbaeb1f0d4ae999dc1ae322b3fadf88a58adc0bf04ad97e07ead06c62fac9d4b7eac65e7a8ac5bd2c7ac52b293abdbc5feaafa63baaad9a13caac1d3c5aa0b4670a999d69aa93de178a8dbced6a868787fa7dcc229a7a3524ca74ba7daa6f7308ba6d67604a6b7216ca696b787a64064c5a62bfb76a5b70c88a586cc79a4b31deca450281ba3120dc9a2feb719a2d7f20ba2d4b0bba28cf627a23cc061a17419bfa13bc272a0fc0317a0d0ad3ba05b11ed9ffe549f9fe682dc9fdc6b0d9f62832c9ef5815a9eb96a409e743c7e9e5a29e49e4b06549e1e2fe69d94ea5e9d6834e89d1cd3b69d1992669cfce74e9ce80e7d9c8253ef9c542b6c
  | 7, 8 => 0xc3246cf4c2a9caabc28dedf6c21db6f2c1ef4465c1894602c18604b2c1609695c1275bc5c0a48dfac07bc497c041c7febf9f4a40bedeba0fbed35d5dbe31d18bbde414b4bda6d551bd816734bd482c64bc8cd5b6bc7cbc86bc62989dbc5c52a1bc42ac35bbc40b66bba7e2a8bb907953bb616f67bace1b3bbabe8c3aba5f2f48ba4f30a2b99cdd83b9373e31b9012b50b89c9b0fb89a4bd5b7c8b347b7ae08a2b7709ca2b739b4d9b6fad843b6f9f924b6c19e31b690892eb5f12616b55e57c8b55bb435b50cda0bb47928f6b358ba44b32dd002b2df2d80b2de4f3db2a49e13b27c0e72b25f9167b2115aa0b17be717b096b845b03607c1afbaf55fafa095e0
  | 7, 9 => 0xd33149ccd322fe80d2c617f7d276a067d1e59b74d1c1d359d16d7dc2d165bd89d130158dd0e8f49cd0aad1dccfb91ec9cf901841cf81ad46cf007eb0ceb75b5dce229952ce08cc85cd679067cd3d5fe9cd2dcdf1cd1e72efccfc7b30cc88d239cc5c9d4fcc493475cc446739cbb81a26cb87af31cb214f4fca3cff01ca299d24ca1f6623c9a94b84c945605bc90df1b9c8d006c4c8bc9a67c861f688c7d6f5bac7b9d58ac7adb006c71ad989c639282cc61e73d1c5fce653c5809079c5687563c56630fac55a2346c5464492c537b917c5321e52c463f80ac45af3f8c42598aac4198dc8c40ccf2bc403ad38c3f8e2d3c37688c2c3545502c352c8ffc3294b63
  | 7, 10 => 0xe75ca57ce7014dfae5f107d1e5eb0704e5d3c32de4d4099de4d3fea7e4cb9d88e4ae3a4ae485ba91e3d9d697e3ce679fe3aa4360e32084a6e31ab5a9e2279065e2269ec9e206efa7e1a18727e0cf0ae9e02ea024e01c9ac7dfcc9242dfc005fcdf75648adeea97d0de50faa1dda7b50cdd5f9754dcc2863adc9f5b07dc198727dbef145fdbc2816ddbbe72bfdbb49797db8828b0db2e107ddb18d9e7db0c0ad8daf9a3fcdad63e3adac56bb6daa84752da208f12d9ec8cf9d9c529f5d92f797bd8c02ba6d880aa23d839ee6dd74b9fccd72631afd6ecf6dfd670a0d3d64c5e49d633f60ad6076318d544ecead4a41cafd4a27a0dd40d082cd3beedddd3984e2a
  | 7, 11 => 0xfb1d43cffacdb0a8fab00585faa06856fa73d564f9f3480af992519bf9573119f906bdb1f88aecd1f860be5ef85763bff7c7322ff7aedcd5f75b0d17f75b0221f7481018f70d42a1f6d24ef4f64e45d9f5e99d22f4abbd70f4a87c20f494a606f48dc47df4182a96f3e928d1f3d62a70f39be306f2a9e2def264f621f1ee5b8bf0e3d644f0c94cbff0af8180f04807e3efee25bfefc08131efb97255efaa685cef55f99cee61ccc7ee5c41c7ee0f2c2aedbdd211edb1d2a7ed05960fecb0f16cebf8487beba62559eb8a2c20eb7388ebeb0a8804eae07d5bea86bbdde9d2a346e9615dc4e95de944e8c03c5de8b96856e8b67a4ee87e4c4ee83190e8e7e1bd1e
  | 7, 12 => 0xffd52eb8ff6babe3fefc7330fedb5971fed01455feb05e48feae41b9fe39f8d2fdc0814afd3b8b21fc792c06fc5978d2fc09642efb3a3c78fb3a3182
  | 8, 0 => 0x13172ba712dcf80212afea601297dbf8127e0843120d0f3e12034bf411f2fca411aa665d11a74fbc1134d98b10cf47f7100673930fd78a7a0fc3b1df0f3808bd0f0eb80d0ebf39420e5087eb0e1ba54d0dcb36fc0dadfa5a0d3268a60ce9471e0cd5cba30c96cc030c773f860c5d09e50c51f0e90bfe0a830b0609310adca4e30ab35a530a7b81a90a79ceff0a7084620a6e173a0a39349c0a332f510a1fa6d609b19a3509362f25090539cd08f35af207c4f17b072f7f9a069910f80681adb40653c13a0611f02b04c06354039fa6b50335e21d030b9f2e02c61e3b029f3d0302073845012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x2a134ad929cf964b29c1469029bd37e2292cd5a028e43b1e28d33cda27b71d74277001772629e4ba2617efd52603f20d25c7729b254a64ef25050bbd24582c842406283b23511c7e22e2f89f224ab559213adaef211ed87820e76f1520d53b2f20d44a152073dbac1f6c42e51f598dcd1f1de2f31ee09f861e6c691a1d6cc1251d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1b2c93f61afe2ed51a8a871e1a69146e19d9378519adf71319056fde18f6971718d249fc17d0b1b8179e9253168f19c1166078f415ecdf7b1526407d14e4c638143b447a13f1825713e03d4013b9b29913a622901398ef50137f559c13741cbf
  | 8, 2 => 0x3c5a87423bef7fd43bec44403b6409d33ac240543ab903833a9b4ae039b5888339a231d3394fb8b4393070e1392c4c5d38fa1ff638e1339038b5980337839df33758d8c136c21e2336b8da2f36703f8936650291360b263135a63ddb351f28e73517af4534f2412834ee810e3415ef49340a2dc33380ffa732f7a62632ebe77732c6f131326090e2321af59831a90883316461b030f8a76830ef0df930e2f8b830be63352efa42272ee480802ecb0af82ecb07db2e8161812e5ad0f42e4d59812de250752dc2dfc42d964cd22d85324f2d616a342c54b4db2c1b908a2b7606152b61d0852b1fd4852adb030f2a92cbe42a709c152a68cb132a4383fa2a23fcd8
  | 8, 3 => 0x530624a652ffcd5b52f4ce4052c74340528778155259d3f6520cb61851b693ab4fd860234fd261444fb656414f3dc68f4f23b3f54ef8d9b44ea4dd984ddd2f934d6518eb4c197ce34beff0934bb054c54b8cf7014b7de22049d14abc4982a83a48c49ed04881287348729a87485d335648262bfc47b97a1f47aeab8247aa8650479eb2bf4747e7a84729fcca4719203d467d24f3466ebc01465f8381465611ed460f732745d30e8d454ab35b451c491b44e8ce4a44a1f9124464ac9d431145a44273a13c4210a9cf41a5e610416b83fa4129e34b40bb7374404bf1993f6bf1183f22939f3ea9d6383e8e344a3e70b6583e26646d3dd5d1c13d79f0be3ceb4816
  | 8, 4 => 0x668492776633c4bb65a3f96a659bd6d46589e6d0655ad617650d0185640b0b2163e0daa363c0dad3639ff5ea632cf89862e4a8246256236e61c4ca0961aab76f619d587e61437d3a611f4c9560de9ed75ffebdc45fe8db155faa0f485f42f66a5f09e6af5f0070025ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5df314645d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c4f4d0e5c240b335c09abb45c0969285be9bf4c5b642e405b5f44915b104e755aec5f875a659f515a3189ca59f643b959e10fc758afec95583fe4dd5709eed656e8bb2356bc14ea55b5695755802c59555817c955432b305531749d548865cf547a381d53203740
  | 8, 5 => 0x7610422375ae762f75a3384475799391756a51b3755088bc7546e97a744b2fc67433b9e77432ac4a73f2d57473effae773d8428573d65445739aba4d736600f472f0848b72de8bd972ddcc4d7265fc277261ed79724be98d723112c271d18b37716e180b7168e67070c409cc709f29e0709007b3700d6a296ffb47d66ff842d26fe72bac6f18262b6efb5b9c6ecbe70b6e9f6f316e99fac66def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d9071996d7021b16caaddd26c6fb5386c3fb0cc6c2af9786c21c35c6bdfc9916ba5f3e66ad2bbe86aad1ab56aa6156169c6793a69a020e96990f250698745fb6905f1de6810f87c67c38335670c27f966a00faf
  | 8, 6 => 0x879fc4ff878f7c00873a781287229b29869920c38679d8ee863e8dca85e9baae848e733984554d61843c13038379858d8335bccb82d244e082b4986e82912c5381ae02be80f8674380bf2f2980761e00805cdfa18059a2528033a9f3800163fe7fd0a08c7f4e6f717f3218677f07cb617ee8f9c37eb1fcf27e5546467e439ce07e29b6107e29734e7dbe67387cd1c3137c5139427be7163e7be224367be06ce07b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a71e2597a4dbe1a7a4a86af7a32246e79eed83c79eac4a4796de2c778bbf1df789c2ad6781bbe8877d546257761408c7703944876f5200b7656ba3b
  | 8, 7 => 0x9d99e6009d7dd3be9d74f3089d4346a79cc887c49c702a6a9b2729919af4a6149ac5a49b9a24df759a1ae87b99f3538199e605dd9980045f99563c299953801d98a02c339856c76d980b978697e95e7b9749932f973ed5bb971b78fa971b0b0c971576b394964da393ef512a925af4c59250f5f5924c0e4492271bc392251e7692239134916cbbed913ca0a89117501e90bdf75290bb5efa9089b001904481bd9016997d8fd5b8278fb8059a8f7e85b78f532f108f07ff298f0439188d8d8c8c8d7d2b808d7050208d2ca4e58bf9ac1f8bd5dd3d8b44b64e8b313f378af104c38aebb8cd8abc432d8a59084f8a31c075891d8b73890870db887fc3178836d176
  | 8, 8 => 0xb12b8a76b0ba412eafe6373aafdf0f0dafb0ccd5af18598aaedf1bd4ae42d19aadeac070ade478c5adb40031ad3efc7bac857047ac0707d9ac040c56ac03c689abb93d63aba938e9aba72f48ab658904ab623f55ab5143c1aaab0016aa83b7faa87d0737a854886da8249728a7d6ccb2a7b6a8d1a7b45779a7a3524ca7a34756a7451c10a7325707a6c36e48a69ea38aa641cd3da6132c8fa5efcd55a5b90342a5979a20a4f402a5a3a5a005a381d7eaa2dc573ea2856c09a22ad984a1f93924a1893cd7a1227608a11191f4a0580e3aa01ea369a011c4b79fdffdca9f9d36f59f796eda9f7083209e7fde839e57715f9e3da5289e2ebeaa9ddc40279d9b0b2d
  | 8, 9 => 0xc88e04d1c8056c20c78ef939c74fc98cc6fce2b0c665ab70c5abd254c56e85b2c4fea445c4c3a943c439c78cc401c7bcc3fbbc62c397ce49c35c2706c31a71ffc24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c1162fb5c05ae385c01f313fbe9151c1be46a967be3cff8dbe33af47be137c31bdadf2e6bd29a123bcfa3e40bceb6dddbca839f7bca76cc7bc61b383bbe65413ba7e2584ba6412eaba5dd02cb9a197a3b94a71c2b917cd8fb8df237ab8a6039ab816bc4ab7f3667ab777c4cfb7709ca2b7304f88b6e81122b6c6f64cb6b87180b6ad522db3a73663b398956eb36f1e86b3294770b2eae545b288bb04b2840b19b270e6dfb1b9b89cb1835a13
  | 8, 10 => 0xdeea97d0ded08536de2301cdddcd7784dd836026dd2676c2dcae7700dc400327db9cc1d4db1f1e4fdb1011a3da67937eda3e4308da3bba91d980a4dad92f797bd8bf007fd8a058a1d76b586dd7575791d744e4e4d70629ebd6d9413cd64c5e49d5a17579d56e1b5dd54d50f2d4950c5cd46d5c29d4029aa7d33a43c5d3261dd9d303e22ad2ef6187d2ef3c3dd292fa8ed220727dd157a9bfd134612bd0cad57ccfe6e6c3cfa4cb5dcf7e006acf2bfc21cf1e1ca8cee4c0d7ce077de0cdfdc547cd75390ecd3d5fe9ccf611f9cbc2a3a1cb9ed109cb4cccc0cb0bf4d2caff024acacc134fcaada87dcaa8a944ca30b375c9eba3e0c95ae30ec93813c2c92832a7
  | 8, 11 => 0xf2d2750bf2721ab8f1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0ca0198f0c94cbff09d6ea6f04807e3ef8f5aa1ef602a22ef56e089ef463ff4eee682d4ee9ef714ee43f5cfedd61869ed529dd5ed4cb68cec49cb77ec02065ceb9a0147eb96dffceb6e52dfe9c11186e98519f3e955a311e8b67a4ee815afe5e7b46f4be7ab06f8e7919837e7484ecae6c9add1e6b6c017e6666fb2e646e807e642a797e5b9d19ce5b3348ae5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e2b31bb3e2699555e1daa23be145aa89e1424fc0e11b01c6e08e1412e052c65fdffc3c88dff6d8e6df995cf2df7e4a35df752a01df632782df333469
  | 8, 12 => 0xff6babe3ff26a433feda9194fea82cddfe27bbcafe1aa226fe02d276fdcbb131fd95197efcfd74c7fc959272fc481500fc1715cdfbdf11d5fbd7cab9fb8c9ad2fb7f6cb6fb443382fa3b72c5f88aecd1f886cad6f8213c27f7e6f7f4f7705476f6b1a46cf5d284e5f4e5aef1f4abbd70f4a87c20f43ab31cf4063ffcf3f7ad9df2d80fa1
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a4f402a5a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccccccccccccccccccc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000ffff0000ffff0000ffff0000ffccffccffccffccffccffccffccffccfafafafa00000000fafafafa00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc00cc00cc00cc00cc00cc00cc00cc00ffffffffffffffff0000000000000000
  | 0, 1 => 0xc8c8c8c800000000c8c8c8c800000000ffffffff00000000ffffffff00000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fefefefefefefefe000000000000000005050505ffffffff05050505ffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xff00ff0000ff00ffff00ff0000ff00fffffffafaffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f000000000cccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000fffafffaff00ff00ff00ff00ff00ff00fefefefeccccccccfefefefecccccccc
  | 0, 3 => 0xff00ff00ff00ff00ff00ff00ff00fffafafafac8c8c8c8fafafafa00000000fafafafaf0f0f0f0fafafafaf0f0f0f0f0f0f0f000000000f0f0f0f00000000033333333333333333333333333333333fffa0000fffa0000fffa0000fffa0000fefefefeccccccccccccccccccccccccffffc8c8ffff0000ffffc8c8ffff0000
  | 0, 4 => 0xfefefefeccccccccfafafafa00000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fcccccccccccccccc8888888888888888ffff0000ffff00000000ffff0000fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5
  | 0, 5 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fafafafafafafafa0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0fafafafaf0f0f0f0aaaaaaaa00000000fffffffffffffffff0f0f0f000000000aaaaaaaa55555555aaaaaaaa5555555500000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 6 => 0xfafafafa00000000faf0faf000000000ffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ffccffccffccffccff00ff00ff00ff00ff00aa00ff00aa00ff00aa00ff00aa00ccccccccccccccccc8c8c8c800000000cccc3333cccc3333cccc3333cccc3333cccccccccccccccccc00cc00cc00cc00
  | 0, 7 => 0xff00ff00ff00ff0000ff00ff00ff00fffefefefe00000000fafafafa00000000cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fafafafafafafafac8c8c8c8c8c8c8c8cccccccccccccccc0000000000000000050505050f0f0f0f050505050f0f0f0ffff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 0, 8 => 0xccccccccccccccccc8c8c8c8c8c8c8c8ff00fa00ff00fa00ff00fa00ff00fa00ffffccccffffccccffffccccffffcccceeeeaaaacccc0000eeeeaaaacccc0000cccccccc33333333cccccccc3333333399999999999999999999999999999999fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccccccccccc
  | 0, 9 => 0xffff0000ffff0000ff000000ff000000ff00ff00ff000000ff00ff00ff000000ff0000ffff0000ffff0000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffff0000000000000000ffffffffff00fa00ff000000ff00fa00ff000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 0, 10 => 0xfafafafa00000000f8f8f8f800000000fffffffffffffffffafafafa00000000fafafafa000000000000000000000000fffafffaff00ff00fffafffaff00ff00fa00fa0000000000fa00fa0000000000ffffffff00000000f0f0f0f000000000ffffccccffffccccffff0000ffff0000fafafafaf0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 11 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0000000003333333300000000fffffffff0f0f0f0f0f0f0f00000000000000000fafafafafafafafafafafafafafafafaffffffff00000000fafafafa0000000005050505050505050505050505050505ff00cc00ff00cc00ff00cc00ff00cc00aaaa5555aaaa5555aaaa5555aaaa5555
  | 0, 12 => 0xfafaaaaafafaaaaafafaaaaafafaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0aaaaaaaa00000000aaaaaaaa00000000fafafafac8c8c8c8fafafafac8c8c8c8f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f500000000ffffffff00000000ffffffff33333333333333332222222222222222fffffffffafafafafffffffffafafafa
  | 0, 13 => 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaaaaaaafafafafaaaaaaaaafafafafeeeeeeeeccccccccaaaaaaaa00000000ffffffffffff0000ffffffffffff0000fff00000fff00000fff00000fff00000aaaaaaaaaaaaaaaaaaaaaaaa00000000faaafaaaf000f000faaafaaaf000f000aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 0, 14 => 0x55555555555555555555555555555555aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaffaaffaaaaaaaaaaffaaffaafff0fff0fff0fff0ff00ff00ff00ff00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888fff0fff000000000fff0fff000000000ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 15 => 0xaaaaaaaaaaaaaaaa8888888888888888ffffffffccccccccffffffffccccccccfcfcfcfc00000000fcfcfcfc00000000fafafafafafafafafafafafa00000000f0f0f0f0f0f00000f0f0f0f0f0f0000011115555111155551111555511115555ccccccccccccccccccccccccffffffffffff000000000000ffff000000000000
  | 1, 0 => 0xfffffafafffffafafffffafafffffafa55555555ffffffff55555555fffffffffcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfefefefefefefefefefefefefefefefeffffffffccccccccffffffff00000000ffffffffffffffffffffffff00000000aaaaaaaaffffffffaaaaaaaaffffffff
  | 1, 1 => 0xfafafafafafa0000fafafafafafa0000fefefefe00000000fefefefe00000000fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ff00ffffff00ffffff00ff00ff00ff00fafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaa88888888aaaaaaaa888888880f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 2 => 0xfefefefefefefefefafafafafafafafacccccccccccccccc8888888800000000ffffffffffffffffffff0000ffff0000ffff0000ffff0000000000000000000000000000fffffffffffffffffffffffffcfcfcfcfcfcfcfc0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaa88888888aaaaaaaa00000000
  | 1, 3 => 0xffaaaaaaff000000ffaaaaaaff000000ffffffffaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0cccccccc00000000cccccccc00000000eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0fcfcccccfcfcccccfcfcccccfcfccccc
  | 1, 4 => 0xff00ff00ff00ff1111111111111111111111111111111155555555505050505555555550505050fa00fa00fa00fa00fa00fa00fa00fa0005050505555555550505050555555555aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 1, 5 => 0x5555555555005500555555555500550000003333000033330000ffff0000ffff00005555000055550000555500005555ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000faaafaaafaaafaaafaaafaaafaaafaaaccccccccccccccccffffccccffffccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 1, 6 => 0xff000000ff000000ff000000ff000000babababababababababababababababa03030303030303030303030303030303ffffccccffffcccc0000000000000000ccccccccccccccccfcfcfcfcfcfcfcfc00000000000000000f0f0f0fffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa55555555555555555500550055005500
  | 1, 7 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaafffafaaaaaf0f00000fafaaaaaf0f00000ff00ff00ff00ffffff00ff00ff00ffffeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafafafafafafafafaaaaaaaaaaaaaaaaafffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000ffffff00ffffff00ffffff00ffffff00
  | 1, 8 => 0x5555555555555555aaaaaaaaaaaaaaaa0000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 1, 9 => 0xffccccccffccccccffccccccffccccccfafafafafffffffffafafafaffffffff55555555000000005555555500000000fffff0f0ffff0000fffff0f0ffff0000cccc0000cccc0000cccc0000cccc000000003333000033330000333300003333fffcfffcfffcfffcff00ff00ff00ff00ff000000ffff0000ff000000ffff0000
  | 1, 10 => 0xfafafafafafafafafa00fa00fa00fa00f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffffffffffffffffaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f0000000555555005555550055555500555555
  | 1, 11 => 0xff000000ff000000ffffffffffffffff55555555555555554444444444444444eeeeeeeeeeeeeeee0000000000000000ffffeeeeffffeeee0000000000000000ffffffffffffffffff000000ff00000000000000000000003333333333333333000f000f000f000f00ff00ff00ff00ff0000000000ffffff0000000000ffffff
  | 1, 12 => 0xffff0000ffff0000ff000000ff00fff0fff0ff00ff00fff0fff0ff00ff00fffafffa00000000fffafffa00000000aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccff00000000f0f0f0f000000000f0f0f0f0
  | 1, 13 => 0xfff00000fff00000fff00000fff0ffff00ffffff0000ffff00ffffff0000fffafffafffafffafffafffafffafffa55555555555500005555555555550000f5f5f5f500000000f5f5f5f500000000ccccccccffffffff00000000ffffffff1111111111111111555555555555555500ff00aa00ff00aa00ff00aa00ff00aa
  | 1, 14 => 0xaaaaaaaaaaaaaaaafafafafafafafafaffff0000ffff0000ffff00ffffff00ffffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff000003030303030303030f0f0f0f0f0f0f0ffffffffff0f0f0f0fffffffff0f0f0f0eeeeeeee00000000aaaaaaaa0000000033333333333333333300330033003300
  | 1, 15 => 0xeeeeaaaa00000000eeeeaaaa00000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffff0505050505050505555555555555555505050505000000000505050500000000000000000f0f0f0f000000000f0f0f0ffafafafaf8f8f8f8fafafafaf8f8f8f8ffffffffff000000ffffffffff000000aaaaaaaaaa000000aaaaaaaaaa000000
  | 2, 0 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffffffcccccccc0000000000000000000f000f00ff00ff000f000f00ff00ff00000000fafafafa00000000fafafafaaaaaaaaaffffaaaaaaaaaaaaffffaaaaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a000000000aaaaaaaa00000000aaaaaaaaff00aa00ff000000ff00aa00ff000000
  | 2, 1 => 0x555555550000000055555555f0f0f0f000000000ffffffffffffffffccccccccccccccccddddddddddddddddaaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffff000fffff000fffff000fffff000f
  | 2, 2 => 0xf000f000f000f000f000f000f000ffafafafafa00fa00fafafafafa00fa00ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffff05050505ffffffff05050505fafafafafafafafafafafafaf0f0f0f003033333030333330303333303033333fafafafa00000000aaaaaaaa00000000
  | 2, 3 => 0xff00ff33ff00ff33ff00ff33ff00ff33fafafafafafafafafaf0faf0faf0faf005550555055505550555055505550555ff000000ffffffffff000000ffffffffffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbeaeaeaea00000000eaeaeaea000000000a0a0a0a000000000a0a0a0a00000000
  | 2, 4 => 0xffffff00fffffffff0fff0fff0fff00000000000000000ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 2, 5 => 0x55555555444444445555555544444444fffffffffffffffffafafafafafafafafffffffffcfcfcfc0000000000000000fafaaaaa00000000fafaaaaa00000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff151515151515151515151515151515155555555555555555555555550000000005055555050555550505555505055555
  | 2, 6 => 0xccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000fafafafafaf0faf0fafafafafaf0faf000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffaaaaaa00000000ffaaaaaa00000000
  | 2, 7 => 0xfefefefefefefefeaaaaaaaaaaaaaaaaffffffffffffcccc00000000000000000303030333333333030303033333333300000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ff00ff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ccccccccccccccccffffffffffffffff
  | 2, 8 => 0xaaaaaaaa00000000aaaaaaaaaaaaaaaaff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00faaafaaa00000000faaafaaa00000000fffffafaffff0000fffffafaffff0000fafafafafafafafaf8f8f8f8f8f8f8f800550055005500550055005500550055fafafafafafaf0f0fafafafafafaf0f0
  | 2, 9 => 0xffffaa00ffffaa00ffffaa00ffffaa00ff000000ff000000ff00ff00ff00ff00f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffffaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 2, 10 => 0xfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee0000000000ff00ff0000000000ff00ff00000000ffffffff00000000ff00ff0000000000ffffffffffffffffaaaaaaaa00000000ffffffffaaaaaaaa0000000000000000
  | 2, 11 => 0xffffffffffff00000000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeecccccccceeeeeeeecccccccc0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeecccc
  | 2, 12 => 0xffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c033333333000000003333333300000000ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f0000000055555555555555550000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffaaffaaffaaffaa0000000000000000
  | 2, 13 => 0xffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f044444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccc
  | 2, 14 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffffffaa00aa00ffffffffaa00aa00ffffaaaaffffaaaa0000000000000000ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff03333000033330000333300003333000000ff00ff00ff00ff0000000000000000
  | 2, 15 => 0xffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffff00ff00000000000000000000aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 0 => 0xffffffffaaaaaaaaffffffff00000000ffffffffff00ff00ffffffff00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000ffffaaaa00000000ffffaaaa00000000ffffffffffffccccffffffffffffcccc
  | 3, 1 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000ffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000ffffffffffffffffcccc0000cccc0000
  | 3, 2 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffcccc0000cccc0000cccc0000cccc0000ccccffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888
  | 3, 3 => 0xffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff000022222222222222222222222222222222fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000
  | 3, 4 => 0xffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccffffaaaaffffaaaaffff0000ffff0000
  | 3, 5 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0ececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc0000ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffffffff00000000ffff000000000000ffffffffffffffffaa00aa00aa00aa00
  | 3, 6 => 0xffffffffffff0000ffff0000ffff0000faf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 3, 7 => 0xffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc000000f000f000f000f000f000f000f000f0fffffffffcfcfcfcfffffffffcfcfcfc50505050505050505050505050505050fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaa55005500550055005500550055005500
  | 3, 8 => 0xeeeeeeeeeeeeeeeeccccccccccccccccfff0ff00fff0ff00fff0ff00fff0ff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffffffa0a0a0a0ffffffffa0a0a0a00f000f000f000f000f000f000f000f00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffff00000000aaaaaaaa00000000fffffffffffffffff000f000f000f000
  | 3, 9 => 0xffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000ffaaffaa00000000ffaaffaa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0
  | 3, 10 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa30303030303030303030303030303030ffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x282006150380180a080f0080e006028203a1c0d80183408018080e0060282006020c80183008018080e0060285c04070980182c08018080e006028202a140984980a11018080e0060282020020780181208018080e0a607014100206831810020382c140060481410030381980a040180802006
  | 6, 0, 1 => 0x1481410020384d81c051401c260060282004070580180a08138080e006028204c070980180a030101c3e00604814101d0e01d80a0801808360060282006021280180a0801808280060702004070989180a080188c0e0060282006071100181c050101c420060701410071000180a1d0e01c3e006
  | 6, 0, 2 => 0x282006380380180a081b8080e0060280c041b0f80186c080101c26006070141002038d580a34018080e006028cc06020380180a0801808640060702004310980180a080180860006028205e030380181c05040084a2e607014102d038b181c05040745607602820040715001812050400c04076
  | 6, 0, 3 => 0x711410022200180a080110c260060481410020382d81c050400884006028207c410380180a0801808803a6070140407098fd80a081f0080e006070141002098f581c05040f0260060481406020387d80a020382c3e0060481410030106d81c0504008763a602820041b0580180a080e01c72006
  | 6, 0, 4 => 0x28200602038018a208018080e0060400c041b0500180a08019400e0060280c0e060f8018104f018080e00602820061b0300180a4e018080e0060713404070980180a4c018080e4b60282004070992980a49018080e0060701410070992180a08018080e0c60282006022380180a46018080e006
  | 6, 0, 5 => 0x296406020380180a0803818160060702004072c00180a08019040e00602820ae020380180a082b0080e55602950a6020380180a080e9480e006018080e1f0500181c05040088e2e6
  | 7, 0, 0 => 0x282004073418800e050419c040731001c1c05330200e650038380a08320080e00702820c6020398800e0e02820041330801c1c051681c261f2eb8380a080e81c0c007070149c070981800e6002820060203801c1c052601c260625b8380a020397c3e0070282004070997800e0e028205a130d975c0a082e16c04070038241c05040080e5a7
  | 7, 0, 1 => 0x713804070982800e05040080e7531001c1c053a008261b0038141002399c8c4007029c410020399400e0e380cc040737801c1c05040080e6e00383898020384c144b7070141002039b400e6c02820060203801c0a08018080e65003838d6080101cca007048380a080a81c26e0e028202a0735001c1c050400c041b0038380a08348080e007
  | 7, 0, 2 => 0x701410020a19400e7e02820fa0209801c120e02820b80203b81410020384c160070701c26060f82800e0e02820f80203801c1c05041ec0e77003838a2080384c0c007070141002039e800e0e02820047909801c1c05018080e1f0039b0f0080101cec007048380a080101ceee05040080e7631001c1c080e8080e0a00383810130d81814007
  | 7, 0, 3 => 0x4381410030101c00e0907014100203a19c1c0504008ca1b003a040a080101cee1270701410023289400e0504214041331001c0a084200c04070038380a08418081a0074101410070981800e0e028205a0732975c12050400c040709b8241c6b040080e1374081410150384c24e0e028200e8003001c1c0504008fe001d38241c05330200e137
  | 7, 0, 4 => 0x41014100203a4000e0e028211e0203801d04080101c260a0038380a02039943e007070141002201fc74e090701410020a04dd02050417004070938380a0801050d4007028211c020384c00e0e02a35180732801c1c8b0101c260a003814108a0101cc4007028200e770318800e0e040080e8005001c1c050401d12060038380a080384d10007
  | 7, 0, 5 => 0x701410023506c00e0902820060203801d268102820040709b8380a081681c2692707014102f2e01c00e080101cee0a31001c120e02820041312b8380a590384c0c0070702004074482800e0e0401cca0605001c0a080101cfe62003814105c03818c400707014e8020399400e0e02820040716001c0a91040080e620038241c05040080e5f7
  | 7, 0, 6 => 0x4081410020a04c24e0e028080e6a0f801c120e02a35180709b820b80203828c40070282130020998800e0e041040e1305001c1c05041ec261b0038380a084b8080e007028200602038005ce0e0282004303b801c1c05040080e0b003a040a08011480e13707014100232a5800e090701410020986dc1c050200426060038392a080101cee947
  | 7, 0, 7 => 0x293004070998896e9e0282004650d801c0a083e8080e65003a741c05042700e1374081410020986c24e0e028200e9b2d001c120e0401c26060538380a7b0384c3e007048380a740101c26e7e02821341303001c1c0401004260a0038380a082e008600070701410024c81c00e0e2c8080e1305001c120e028080e130fb8241c050400c04077
  | 7, 0, 8 => 0x281c26060f98800e050400d480203801c1c050425c82070038380a080101d46007510380a080101d42e08278080e1331001d3c050101cca1f003a040a020384c3e127028203a020398800e6c3c138040709801c0a080986c0c620038149c020384cc40073f020049a0982800e0e028200ea003001c1c054f82004070038380a080101c72007
  | 7, 0, 9 => 0x725404070987d28e020384c3e0a31001c0a08550080e620038241ca902820041370282108a80998800e0e028080e135392dc0a080101c266200394410020384cc400702820041c3286c00e0e02820f60732801c1c9504008261b4a382004130d828c40070702004075002800e0e02820047253001c1c05040080ea50038241c05040080e657
  | 7, 0, 10 => 0x48380a083d81c26e050417006020d801c1c05040080e135938380a0803ac40c0074081410030101c00e0e02820040758001d0205040080e650938241c05040080e6a707014100203abc00e0e040080e1357001c1c05270080e760038141010018080e0070282004074018800e0e040080e6f56801c0a020e01cca1f003ab00aab0384c0c007
  | 7, 0, 11 => 0x7014100709ae400e70040080e6f31001d70b70101c2662003838100203ac41400707014665c0101c00e052e00c04070f801c1c05040096c1b00381410030101c005570701410a809ad400e0e028d004073b801c1c95040080e135a3814100203a24c4007048380a085980826e050401cca0631001d58ab0101c260a0038380a330101cee007
  | 7, 0, 12 => 0x701410020384c18e094f014100203995c1c05042f80407003814b2020384cc40070001410030106c00c0e028d0b80203801c1c95040080e654a38380a0803818b4007070157a020384c00e8102820040735049c0a08018080e72003820040732828c40070282004bc0398800e0e0282004bb0d801c0a082081c2662003ae80a080101c26007
  | 7, 0, 13 => 0x7014100203b1d8ce09070158a0203b11c12080101c260a3138380a5c0106c3e0070282004076198800e0504009840731001c1c080101cb40a003b0410020384d800070701404770d87c00e000280c04070f80181c050400856073bb8380a080101d7e00704814100709818c4e0e028080ebb0f801c1c0504008606500381408020084cc4007
  | 7, 0, 14 => 0x70159e08011dc00e0504338040731001c0a082e0080e0b0038381002039dc140070701410026686c00e0e02820b83803801d98080101c2662003814100203a80c40070702004cb09b2800e050400c047303801c120e02820043009b8380ac90101c260070701410022201c00e0902820041c03995c10c80101c26620038380a08039dc0c007
  | 7, 0, 15 => 0x701410072f81800e0e0282004d30db19c0005040080e0b0030380a080101da80070701410140981800e0e0282004d312b19c1c050400856130dbb4810d10384cc40070400c04070982800e0e2613c04070992dc1c050401d0c060038380a0203b343e00704814105c018080ee7e02820060203801c1c05040080ed000381410030384c0c007
  | 7, 1, 0 => 0x7014100209b6874e0e028080ed30fb19c1c050404c4a060038380a020384db200702820040709b6000e090701410023b86dc1c050435c04070038380a021581c261f702821ac070998800e000481410030101d81c080101d0c0a00381410030101c3600704839aa05040080ee0907014100203aedc0a084717004070039c00a08018080e007
  | 7, 1, 1 => 0x560155602039a000e0e04008262505001c1c050384c0c1f0038380a080181c0c007071140a340104c00e0e028d0040732801c0a086d8080e1331381410030101da6007048380a082e00836e090701404073b87dc1c080101cbe0a00383810020a04c140070701466020399400e0e028203a0203801c1c050404c3606003814100203ac4c4007
  | 7, 1, 2 => 0x701404650d87c00e0e028203a2d03801c1c0504008560732b8380a080101dbc007070080e130f82800e0e0400c040705001c120e028cc040709b8388a080132cee0070282004072d18800e0504210380732801c1c05040080ed36eb8241c052e0080e1f70282006020382c00e0e02820040709b71c1c080104c360a0038149808018080e007
  | 7, 1, 3 => 0x282004073b98800e05040080ee431001c0a080101c26e30938380a08039940c0070714410840104c00e0e02b88040709801c0a080a81c26620038380a080138426007070141002201dc74e4502820060203801c0a080101ccae00038380a8b0101c26007048380a080101d9ae090701468020384ddbe0e02820040709b8380a080101d00007
  | 7, 1, 4 => 0x3582004070998800e05040080e1375001c1c05678200465003814cc080384cc400707014101b0330c00e0e040080e6505001d0405042100413003814105c0101cc4007048380a020986c3ee0e02820040774801c1c050101c26e800383810020384dce00707014105c0110074e6c3c02004073b801c1c05730080e77003815ca080101c26007
  | 7, 1, 5 => 0x702004073502800e0504008281331001c1c08278080ea00038380a080104de000702820ac030101c00e0e040080e1377801c1cee040080e13003814100203a18c400702820b80303a6c00e0e0293004075012dc1c0503819861f003815da08018080e007048380a080384c0ce0e028200e6a03001c1c05040080eec0038380a08758080e007
  | 7, 1, 6 => 0x7015cc020986c00e0504008261b31001c1c050401c26f3003a780a08039940c0070282004131298800e0e02820b80223801d7405041700407003a040a080384c0c1277901410030101c00e05040b40e1331175c1c05040080ef10038241c0504008ca1b7070148c5c0101c00e05040080e5f31001c120e02b3c100209b8241c080101c260a7
  | 7, 1, 7 => 0x4f02004073282800e0504009001b31001cd8780101c261f003a0410020384c14127028080e130f98800e050400c040731001cfc050400934890038380a083181cb400702a3518070998800e0e028210a023b801c1c0504171361b0038380a08670080e0077a839e8080101c26e0e02820b80203831c120e028080e650fb9b0f0080104c36007
  | 7, 1, 8 => 0x48380a080381986e0e02820601303001c1c0504008d01b0038380a0833808360070701410630106c00e0e7b020040709801c0a0203a003e620038380a08420ac0e1370711410026599400e0e02b140ec403001c100709818146200381410030101c1a00707014b8074d87c00e053a0080e1331001c1c05040080ed317381410030101d34007
  | 7, 1, 9 => 0x7014100203bf000e05040700e137d801c1c05043e80407003be40a080101df0007070141098011dc00e0504074380709801c1ccc468200e1300383810021804c14007048380a087b8080ee0e028200440328e9c1cc50101d880a003814108a018080e0070701404073407c00e0e0299c04070f801c1c0504008ec1b0038380a630101c3e007
  | 7, 1, 10 => 0x701410020396800ef90282004073b801c105c018080e0a003a540a08018080e0070701410027f81c00e0e35930040709801c1c05043f80e130038380a080101dfa0070282156030101c00e0e02998980709801cd878040080e650038380ae60101cca00702820b8030381800e05040080e6531001c120e2282004cb09b8380a02039d83e007
  | 7, 1, 11 => 0x70209e02039dc00e0e02930b8020392dc0a08018b40407003814100203a02020070701600020399400e0504228040732801c126c3c020040709b8241c05730080e1370481410020384cc4e05040080e6a31001c1c0504228041b0038380a850104c3e0070701410770d81800e0e0293804073b801c00050400c0e060030380a4c0101cee4b7
  | 7, 1, 12 => 0x28200602038018ce0e028203a1c03801c1c08011dc360a00381410020384e080070002006020382800c0546820060203801c1205040080e80313814100203c0cc40070701410023f86c00e0e02a2804070f801c1c050417036060038380a073b8183e007070149c5c0101c00e050400a040732801c0a083d81c26620038241c05041700e9b7
  | 7, 1, 13 => 0x28220e070998800e0e28820b80203801c1c051981c26060038241c05040080e687048380a08338080ee0e04170041b05001c1c02039dc3e0a0038241c050418c0407702820060203b1000e0e028080e7f0f801c1c050421150770038380a5c038183e007071441002039dc00e8102820040709c19c1c050101c2705003814101d018080e007
  | 7, 1, 14 => 0x70141002128018ce0e198080e1305001c1d08040080e130038380a083d81cec007070156e0203a8000e0e0282004071d801c1c050401d9a0600381410030101c260070701468070981800e820282004073b801c120e0282004073b3838b8020387c140070701530020987c00e050400c040700049c1c050421404650038241c0504008e6727
  | 7, 1, 15 => 0x48380a084280826e0572820b80203801c0a080101e18620038380a082081cee007070209e020986c00e0504008601331001c1cb85b8080e77003838100203b3414007070d004070982800e0e5b8080e1385801c0a080101c270a84ba5410020384cc494702b1404076218800e0e028203a020d801de405040700e77003a080a082e0080e007
  | 7, 2, 0 => 0x7008261b0f82800e090701522080101dc1c052c97004070038380a084c008ca007048380a08450080ee090701410073b819c0a080101ccb0f003c381c05040080e13707014105c2081c00e0e02820050d09801c1c4f0101c261f0038380a0401004ee00707014b202039dc00e0e028200ed303319c1c050e8080e1f0038380a130d8183e007
  | 7, 2, 1 => 0x7c81410020399400f1302820040709801c1c05044480407003bc80a080e01cbe0070282004074019400e090702004073b829c1c0504009001b0039f80a0801268ee0070701410030101c00e09070141002039fdc1c05040082711003ae00a08018080e007048380a082e01c0ce0e02820040788001c1c080101da60a6338380a042e00802007
  | 7, 2, 2 => 0x295010030101c00e0504008ee1b31001de40504070261b0038380a0801224360070701411160101c00e0907020b80203829c1c050419436060038241c050426004137070149c020399400e05040080ebb31001c1c050101d001f0039f80a082e009340070282006022001c00f150701628020384dc1c05260080e6525b8141003298080e007
  | 7, 2, 3 => 0x7014100203c6800e0e02820051903801c1c050401c0d1800383810023286c1400707015180709c5c00e0504170041b31001c0a02039dc3e62003bc80a1c0384c3e0070701404074487c00e050400c040700801c1c7004008de1b0038380a07328183e00702820b6020384c00e0e6602004073b801c1c08278080e6500381410030101c004b7
  | 7, 2, 4 => 0x48380a080986c0ce0591820040709801c120e02938040709b8380a080101e440070282242020384c00e0e0282108a832801c1c700101cde1f003814100203c80c4007070163e020384c00e0e028223c0203801c1c05040080f1d003838a2080101cca0070282238020384c00f1b02820040732801c12f902820040709bab00a08018080e007
  | 7, 2, 5 => 0x4101410020399400e050400c04070f801c120e0281c26060fb8380a080101e500070701410020384e4ee05198080e1331001d5805558080e770038241c08278080e13702820041c03a1800e0e02938f60709801c1c05260080e13933839a4086881cee00702820052509c9000e0e0101cca1f05001c120e028203a0203b814b8020387cc4007
  | 7, 2, 6 => 0x79014101c0399400e0e028080ec30f801c120e0282108a809b8241c05040080e13707014112b0384c00e0e02820040795001c120e28820040709b8380a080101e52007073b804070987c00e05040080ecd31001d580555970040700381468020384cc40070282006020380074e090702004130d829d3c050400c04070038380a080106d86007
  | 7, 2, 7 => 0x2820042b0384cc4e094101410020384dc1c05040080f2f003814112e018080e007071140a082084c00e0e02820820732801c120e02820040740383998080104c360070701410020384e5ae0e5c2dc040732801c1c05044b004070038380a0801280360070281010030101c00e0e02821b602039ddc120e0101c261f0538241c05042a804077
  | 7, 2, 8 => 0x734810d10986c00e050420c060203801c00050407438070030240a080101cee62704bc80a080e01c26e0907014100203a25c1c05980200407003a040a080101c261270701410400981874e0907014100732819c1ccc0101c261f0038380a0401004ca007028200407699898ce050104c361f31001c1c052c8080e650038380a0203a803e007
  | 7, 2, 9 => 0x702004400982874e0907020040732829c120e0282004bc03b838104f010c026007070141015039dc00e0902820b80203989cd80e330200e1300381410030101cb40070701411330101c00e7e02820049a32801c120e02820820709b8380a020384e6400704838e0080101cdee09072e16e020384dc1c050401c27312eb814100709818c4007
  | 7, 2, 10 => 0x701410073401800e0e66020040732801c1c050418c0e0600381410023286cc400702820049a09ce400f380701410029b84dc0a082e0080f0400381411360384dc000702b3c10020998800e080101c260a31001c1c05040080f350038241c050200802137028200e800318800e0907014b2020384dc1cd26881c261f0038380a080104e68007
  | 7, 2, 11 => 0x7020c6020382800e0e02820041b2d001c1c050417046070038380a08039d80c00707020040709cf128e050400c04073b801c1c6b040080e770038380a08399c80c007028080e650f98800e05558080e139d801c127e02820049a09b8241c05040080ec37048380a08013080ee0e0299810073b801c100203a0014620038380a020384e74007
  | 7, 2, 12 => 0x7014100239001bae0e040080e7605001d5805558080e650038380a0801050ee0070483998080101c26e0e028080e5a0f801c1c08011cce40a0038240a080104c366270734810d10399400e0907014100203a81c0a08018080e0f0038380a080a8502600702820b8030101c00e0e02bb5480203801c1c0504008273d0038381002039a014007
  | 7, 2, 13 => 0x701411420101c00e0e0282004770d801c1c050101d89410038000a08018080e006028203a1c0399400e050401c0cc331001c1c05040084a770038380a08a00080e00707014105c0105000e0546820380732801c1c05040b40e772eb8380a080a84c3600707014100203cfc00e09028080e130f989e2605040080e5a0038380a080101c273e7
  | 7, 2, 14 => 0x7014100203c8000e0562820060203801c1c053a0080e770038380a08039fc0c00756014e2020384c00e0e02820b8020d801c1c050101cee1f00391410026584cc400704ab00aab0101c26e0e028cc040700319c1c0546a300e77003d0c0a08018080e00707014105c0109400e0e02821b60203995c120e69021a20709b8380a150384c3e007
  | 7, 2, 15 => 0x701410024306c00e0504008a40732801e260504170040700381410022004cc43a704814100203994c4e0e028225c02038b9c1c050101e921f0038380a080101e90007048380a080101e8ee0e0297004070f801c120e02820040758b8168c020384e8a0070701411440101c00e0e0401cee0605001c0a0801808261b003838d6080104c36007
  | 7, 3, 0 => 0x5041700e9b31001c1c05040080ecd0038380a0203a183e007048380b4e0101c26e0e02820045f0d801c1c05040540e650038380a08a68080e007070159e4c0104c00e05730080e1331001c1c050400860a0003d329605040080e1373c020040709d2800e0e040080e7f05001c0a030101c261f003838d6020384c3e007
  | 8, 0, 0 => 0x380a08010ac0e13707014100203d44ca00807014105c0384c0c0085601410020384cc40080701410020384c015080701522080101c260080701410020384d940083f0380a080101cee0080701410029281c2600807014108a0101c260080701410020384e140080282004070084cc4008070141007099dc0c0080753c0a080101c2600807014f0080101cee008070140407098183e008
  | 8, 0, 1 => 0x4f01410020384cc400807020b8020384c14008072540a080101c2600807014100203b2cca008000241c05040080e777070141002039dc36008070141002aa81c260080282004070987cc4008070141002aa01c260080701410020384ea60080701411520101c26008071c00a080101cee008000380a080101da6c67000380a020986c3e007070200407099dc140083f0380a082e0080e008
  | 8, 0, 2 => 0x702004070982ab400807014102d0101c26008000241c05041700407707014105c0101c360080701410023984c3600807014100203d6426008070141002ac01c26008070141002039940c008071c00a082e0080e008560380a080101cd0008048380a080101c266f807016ae080101c26008000380a080384c0c00702820040709988003a80702004070982aac008408380a080101cca008
  | 8, 0, 3 => 0x70158a080384c0c00807016bc080101cca00807014f0080104c36008000380acf04008260070701498080101cee0080003810020384c14007075740a080101c26008070151a080101c260080701404730384c3e0080701410410101c260089c0380a080101c260080701410020384e780080281010020384cc4008ae0380a080101c2600807014100203b4cee008070141002ad81cca008
  | 8, 0, 4 => 0x731410020384c14008000380a02039943e0070701410020384c015f807014f0020384c3e0080701498082e0080e008048380a080101c260683f0380a080104c360080701410020384df600802820041c0384cc4008000380a08011943600704a041c05040080e1380701410020384d8e00807014105c0101da6008408380a080101cd400807014101d0101c26008048380a080101d96138
  | 8, 0, 5 => 0x701410020384e2e008000241c0504008261b7070141002039dc016280701410aa0101c26008048380a080101c267280701411610101c26008070141002039dc00948071c00a080104c36008071c00ac5040080e008071140a080101cee0080701410020384c016086901410020384cc40080701410020384c001280701410020384e1e0083f0380a020384c3e0080701410022001cfe008
  | 8, 0, 6 => 0x70141007099940c00807014f0080101cca008000380a0803819860070701410026984c360080701410026984c4a0087c8380a080101c260080701410020384eca0084e8380a080101c26008000241c050101c261f7070141002b201c2600807014100203a0026008071c00a020384c3e0080701410020384ec6008071140a082e0080e0080701410023981cca0080701498020384c004b8
  | 8, 0, 7 => 0x3603810020384c14008075a00a080101c2600807020040709994140080701410025e01c2600802820b8020384cc40080701498020384c3e008070141002b381c26008000388a080132c26007048380a08011cc0e1380701404076984c3e00807014100203d98260080483a9605040080e1383f0380a080101cca008028200407099dcc40080701498080104c36008360380a080384c0c008
  | 8, 0, 8 => 0xa60380a080101c26008000380a0801100263a7000241c05040080e657071140a080104c360080701410020399436008048380a78040080e138071c00a080101cca008075ac0a080101c260087a8241c05040080e1380701410020384e72008075a80a080101c26008072e00a080101c260080282004070998a0200807015da082e0080e008070141002b481c260088d8380a080101c26008
  | 8, 0, 9 => 0x790380a082e0080e0080701404070987c00948070141002039dc140080701410026101c26008071140a020384c3e008001b0f0080101c26007410380a080101c26008000380ae60101c260070001410020384cc40070701410022001c26008790380a080101cee008049f81c05040080e13807014084c0101c260080701410020986c009480701410840384c0c008070141002039ded8008
  | 8, 0, 10 => 0x701410020384e62008560380a080101c2600807014100203a68ee00802820040709988005d8048380a080101c261b8048380a08012700e1380701498080101cca00804838e005040080e138070141002039dcc4008790380a080e01c2600800014100203a00c40070702108020384c14008510241c05040080e138048380af4040080e138000380a082e01d3600707014100203b4cca008
  | 8, 0, 11 => 0x380a08011cce4007048380a080101da613807014105c0101c1a008075bc0a080101c2600807016dc080101c260080701410020384c00b4807014105c0101d34008000380a080101cd0007000380a08338080e0070282004070998980008000380a08318080e00707016da080101c2600807014105c0101cc400807014100203aa0ee008048380a080384c0c00802b1410020384cc4008
  | 8, 0, 12 => 0x701410ab0101cee008b98380a080101c260083f0380a080126826008790380a080104c360080701410020384dc6008b90380a080101c260080701410020986ee200807014e8080101c260080701410020399400948048380a4c040080e1380701410020384c017080483810020384c14008071140a080101cca0084f0380a080101c26008000380a080101cec007790380a080101cbe008
  | 8, 0, 13 => 0x701410020986cc40080701410020384e94008048388a05040080e1380701410070981aee008071440a080101c26008bb0380a080101c2600807014100203ac4260080701410ab2e0080e00807014112e0101c26008000380a084280826007790380a020384c3e0080701410230101c260083f2040a080101c260080701410020986c140080701410020384c0175807016e8080101c26008
  | 8, 0, 14 => 0x380a082e01c0c0070701410830101c2600807014102d0101cee008000380a91040080e007072540a082e0080e0080701404070987cc4008000380a08450080e007000380a08039dc0c0073601410020384cc40080701404070987c1400802820040709994c40088a8380a080101c26008048380a080101c269480701410840104c003a83603810b70101c26008072540a080101cee008
  | 8, 0, 15 => 0x70151a082e0080e008000380a084c00826007408380a080384c0c0080282108020384cc4008070149808010c026008560380aab0101c26008790380a080101cca00807014117a0101c26008bc8380a080101c2600807014105c168080e0080701410b70101cee008000381002039dc14007070151a080101cee008bc0380a080101c260080701410020384cb4008000380a080101cfe007
  | 8, 1, 0 => 0x72540a080104c36008003e40a080101c2600707014100203a68ca0084083810020384c1400807014100203994c4008070141002039dc0012807014105c0101d880080701410020384c017c807234d6080101c26008360380a080101cec0080701410db0101c260080701410020399414008070151a080e01c2600807014105c0101c00c680701404070987ef600800038105c0101c14007
  | 8, 1, 1 => 0x701410020384d6a0080481410020384cc40080701410020384db40080701410020384eac0080701404070987ea6008075f40a080101c2600807014105c0101c26008000380a080e8080e007000380a080986c0c00707014100203aa0ca008000380a4e0101c26007070141007099c80c008073480a8d0401c2600804bc81c05040080e13807014105c0101c00128000380a4c0101c264b7
  | 8, 1, 2 => 0x701410022901c26008048380a080101c26628070200407099c814008c00380a080101c26008498380a080101c26008000380a07098183e0070701410026881cee0080701410850101c26008560380a8d0101c2600802820040709a6cc400807016fe080101c26008bf0380a080101c2600800038104f0101c2600707014102d0104c36008048380a080101c260a8072540a020384c3e008
  | 8, 1, 3 => 0x701410730384c0c00802820040709988010980003804070987c140070701410ab0101cca008070151a020384c3e008000380a08550080e007048380a080101d50138000380a08422a026007000380a080101c26007071c00a330101c2600800038a2080101c260070701410020986c00c68048380a080101d34138070145a020384c3e0080003810020986c14007070151a080104c36008
  | 8, 1, 4 => 0x701410022001cee008070170a080101c260080701410024601cee008072e00a082e0080e008072540a080101cca008076100a080101c26008070158a080101c26008002080a080101c260070702004070982b060080701410020986c001280701410070981801828076040a080101c26008000380a080101d00007072e00a080101cee0080701404070987c00c680701410020384e16008
  | 8, 1, 5 => 0xc38380a080101c2600807014102d0101cca008070141002039dc004b80701410030101c26008048380a08558080e138071c00a08011cc0e008000141002039dcc40073f0380a080384c0c008c30380a080101c26008003c80a080e01c260070701410020384c00dd8000380a080101d120070701404070987c00128000380a08039940c0070701410980101c260080702004730384c14008
  | 8, 1, 6 => 0x7014100203e20260080701410b70101cca00807014105c0101c004b80003810020399414007000380a08012f00e007070151a080101cca0080701410026884c3600800014105c0101cc400707014100203804ee008000380a082081c2600700038e0080101cde0070701410020986eca0080003970b70101c2600707014105c011000e00807014e2080101c26008028200407099bcc4008
  | 8, 1, 7 => 0x701404d10384c3e008000241c050401c260670701714080101c260080701410070986c0c0080701410023981da600807014105c0101c020080701410020384c01898000380a040100426007071c00a080384c0c00807014102d0384c005d8560380a080101cee008360380a4e0101c2600807014101d0101cca008048392a05040080e1383f03810020384c14008000380a590101c26007
  | 8, 1, 8 => 0x70141002039dc3e008000380a080101d86007000380a08013080e007072e00a080104c360080701410020399400128071c010020384c14008c68380a080101c2600802820040709818c400807014100203e3026008048380a080101e6e138048380a08168080e138560380a082e0080e0084081410020384cc4008300380a080101c260080282004076584cc40080701410020384c018b8
  | 8, 1, 9 => 0x72e00a020384c3e008070141002c701c260080701498080384c0c008048380a080101c26c68070141002039dc003a8360380a080101c26008048380a085b8080e1380701410020384e82008000241c080101c260a707014102f0101c26008048380a8d040080e1380702004070986c140084f0380a080101cee0080701410076984c0c0089c0241c05040080e138001f80a080126826007
  | 8, 1, 10 => 0x3998080101c260070702004070982b240080702004076984c140080001410020986cc4007076440a080101c260080701408080101cee00807014105c0101c003a8000380a080101d40007028200407099c8c400802d1810020384cc4008048380a080101c26c48c80380a080101c260084f0380a082e0080e0080701410022004c3600807014105c0101c3e00807014118f0101c26008
  | 8, 1, 11 => 0x362b00a080101c26008ca8380a080101c260080701728080101c2600807014112e2e0080e0080764c0a080101c26008560380a080104c36008071140a080384c0c0080701410840101c260080701410020e01cee0080001404070987cc40070701408082e0080e0080713010020384c14008048380a080101c261280701410026881cca00836039a4080101c260080701404400384c3e008
  | 8, 1, 12 => 0x76600a080101c2600807014107d0101c260080701410832e0080e0080711410020384c14008048380a08013440e138070141002cb81c26008002b00aab0101c260070282004730384cc4008072e00a080101cca008073480a080101cee008560380a020384c3e0084e8241c05040080e1380721c0a080101c2600800039a4086881c26007048380a088a0080e138cb0380a080101c26008
  | 8, 1, 13 => 0x7014100203994004b84f0380a020384c3e0080766c0a080101c2600800014100203994c40070701410020986f34008cc8380a080101c260080701410841681c26008048380a080101c260080701410020384e76008029e010020384cc400807014105c0101cb40080701410020384d5a0080701410022001cca0080701410024601cca008000380a080101d620074f0380a080104c36008
  | 8, 1, 14 => 0x3801410020384cc4008048380a08011000e138048380a08012300e13802820041c0384cca008000380a080101cb4007a60241c05040080e138ce0380a080101c26008560380a080101cca0080701410020e04c3600807014100203804ca008048397005040080e138408380a08168080e138000380a086d8080e1373f01410020384cc40080701410020384c002e80701404070987c01708
  | 8, 1, 15 => 0x48380a080101c0213802820040709989c0008408380a080101c26128073480a080104c36008076800a080101c2600807020040709828019f8048380a080101c264b807014041c0384c3e008cf0380a080101c26008790380a080384c0c008000240a080101c26627070173a080101c260080282004070986cc400807014105c0101cee0080701410020384c010984081410020384c00128
  | 8, 2, 0 => 0x71152a080101c26008073480a020384c3e008000380a080101cee00707014100709818c400804ab01c05040080e13802820b8030101c260087903810020384c14008071140a080104c003a807014100203994003a80282004076984cc40080701410020384c01268000380a080a81c260070701744080101c260084f0380a080101cca008070141002d081c26008070141002039943e008
  | 8, 2, 1 => 0x28226c020384cc400804a781c05040080e138070141002039dc005d8048380a080101c261f807014100203aec2600807020040709828c4008000380a660401c260070701410020384ea200807014100203e9026008000380a082e0080e007071140a0404008260080701408080101cca0080768c0a080101c260080725410020384c009480293010020384cc40080701410074d04c0c008
  | 8, 2, 2 => 0x70158a082e0080e0080701410020384d4e0080282004070998800948000380a080101d0c0070701410020384f4c008076940a080101c260082281410020384cc4008408380a080101c26008048380a080101c263a8048380a080101c26a18070141002099dc36008070158a080101cee0080701410020e01cca0080702004074d04c140080001410030101c2600700038d6080101c26007
  | 8, 2, 3 => 0x380a081681c265d7048380a08010700e13807014b8020384c3e00807014105c018080e0080701410020384d4c008000380a080101cbe007070141002ad81c26008000380a0801050260070701410380101c26008073480a080101cca0080701410ab0384c0c0080701410020384f50008048380a04040080e13807014105c0104c360080769c0a080101c26008070140407099dc3e008
  | 8, 2, 4 => 0x380a08018080e00707014102d0384c0c00804839a405040080e1380701410020384d9a008000380a8d4601c2600707015cc080101c260086081410020384cc4008000380a080104c360070702156020384c14008076a80a080101c26008072540a080384c0c008000380a080104c4a00707016bc080101c26008070168c080101c260088a8241c05040080e1380701752080101c26008
  | 8, 2, 5 => 0x70205a020384c1400807014105c0101cca0080752c0a080101c260080701404070987f580080701410070981800c680003810070981814007070151a080384c0c008070158a080104c36008000380a740101c260070701410020986c005d8360380a080101cee008072540a4c040080e1380725410020384c14008300380a082e0080e008076ac0a080101c26008000380a020384c3e007
  | 8, 2, 6 => 0x7014100709818001287a8380a080101c26008048380a080101c2677802820040709828c40080702004070982800c680701410020384c018280701411af0101c260080723410020384c140087901410020384cc400807014100709b100c008070158a020384c3e008070141002d701c260080701410023981c26008076b40a080101c260080701404070987c005d8360380a082e0080e008
  | 8, 2, 7 => 0x282004075404cc400807020040709828001280701410070981ac6008076c80a080101c260080701410842e0080e0080282004074d04cc4008048380a082e0080e1383f0380a080101c260080701410020986c01898d88380a080101c26008000380a080101cca00707020040709b1014008071c00a080101c00c680282004070998a8a008076c00a080101c260080701410840101cee008
  | 8, 2, 8 => 0x48380a080101cee008000241c05040080e137000380a080101cd4007071c00a080101c26008360380a080104c36008070141002099943600807014100203ed426008070158a080101cca00807014100203b4c00c68510380a080101c260080701768080101c260080721c0a082e0080e00807014100203994005d80701410021581c260080701410020384c01b380701410840e01c26008
  | 8, 2, 9 => 0x72e00a080384c0c008070141002039df70008048380a080101c265d807014100203b4c260080282156020384cc4008048380a082e0080e008076dc0a080101c260080701411b60101c2600807130104f0101c26008000380a083d81c26007360380a020384c3e008070140407099943e0083f0380a080101d120080282005250384cc40083f0380a08420082600802820040709c28c4008
  | 8, 2, 10 => 0x72e010020384c140080701404070987f7a0080701410400384c0c0084a81410020384cc4008de0380a080101c26008002780a080101cca007070141002039df76008002040a080101c261270701410840104c360080282004070998a480080701498080101c260080701410020384c009280701411ba0101c26008048380ac5040080e13807014105c0101c002e807014100203ee426008
  | 8, 2, 11 => 0x20040709828c400702a3410020384cc40080701410020384f82008071140a080101c26008070141002e001c260080702004400384c140080701410070084c0c008360380a080101cca008028205a020384cc4008070177e080101c26008df0380a080101c260080701411360101c26008070141007098198600807014100709818004b80701508020384c3e00800014100709818c4007
  | 8, 2, 12 => 0x48380a020384c3e00802820040709b10c40080702004070084c1400807014100209a6c360080701410020384f8400807014105c520080e008000380a08010c0260070001410020e01cca0070282004070998800c68048380a080104c3600807020040709828004b80701410020384c01628000392a080101c26947000380ac50101d88007028216e020384cc4008560380a080384c0c008
  | 8, 2, 13 => 0x360380a083d81c2600807014100709818003a807014100203b2cee008073040a080101c260080282004070998800128071140a0842008260084f0380a080384c0c0080701410840101cca00807014040709a6c3e008070141007098183e008049b01c05040080e138408380a080a81c26008048380a080101c266585603810020384c140080701410070981b860080701410020384c01068
  | 8, 2, 14 => 0x70178c080101c260080701410020384c019f8076600a080101cca008071140a590101c2600807020040709828003a80282004074004cc40084f03810020384c140080701408080384c0c008408380a082e0080e0080702004070987c14008070141002039dc0c008070178a080101c2600807015da080101c2600800014105c018080e007e20380a080101c26008408380a080101cee008
  | 8, 2, 15 => 0x70141002099bc36008070141002039df94008790380a080101c260080701498080101d400080701792080101c260080701010020384c140080701410670101c260080701410022004c003a8000380a08011dc36007048380a080101cca008000000a08018080e006e40380a080101c26008070141002e381c260080282004d10384cc4008048380a08420080e138000380a080101d76007
  | 8, 3, 0 => 0x701410023981cee008408380a080104c36008000380a5c0101c3e0070701410020384f9c00836038f0080101c260080701410020384cc40085c01410020384cc4008070140407099bc3e008077340a080101c26008408380a080105026008000380a082e00836007000380a02039dc3e007e60380a080101c2600807014105c0101ce4008070141002039dd9a008e58380a080101c26008
  | 8, 3, 1 => 0x7014105c011cc0e008000380a340101c2600702820040709988004b80701498b70101c26008408380a020384c3e00807014100203f48260080701410020986fa2008070151a4c0101c26008e80380a080101c26008e78380a080101c260080701410020986c0c00807014100203a00c4008000380a330101c260070282004400384cc400802820048c0384cc4008048380a080101c269b8
  | 8, 3, 2 => 0x380a080101d9a007
  | 9, 0, 0 => 0x701410020384c004b80001410020384cc40070701410022001c260080701410024601c26008072e00a080101c260080701410026881c260080701410020384c001280701410020384d880080701410020384c00c680701410b70101c260080003810020384c14007070151a080101c2600807014102d0101c26008000380a080384c0c007072540a080101c260080701410ab0101c26008
  | 9, 0, 1 => 0x701410840101c26008360380a080101c260080701410020384cca008070158a080101c260080701410020384c005d8000380a080101c2600707014105c0101c260080701410020384cee008073480a080101c260080701410020e01c260080701408080101c260080701410020384c003a84f0380a080101c260080701410020384c3e008560380a080101c260080701410020380426008
  | 9, 0, 2 => 0x71c00a080101c260083f0380a080101c26008000380a080101cca00707014f0080101c260080701410023981c26008000380a020384c3e007000380a080104c360070701410020384ce40080701410020384c0c008408380a080101c2600807014100203b2c26008000380a082e0080e0070701410020384cde008000380a080101cee0070701410020384d36008048380a080101c26008
  | 9, 0, 3 => 0x7014100203aa02600807014100203a68260080701410020384cc40080701410020384c14008790380a080101c260080701410020384c00948071140a080101c260080701498080101c2600807014100203b4c26008000241c05040080e1370701410020384c36008
  | 10, 0, 0 => 0x380a080101c26007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f0781f1f81e7e1f3cfffff03e07fffffff8007e007f03f01fc00003ff80001ffff80000003c00ffe00fc1fffc7e079fffff300000000038e079cc000000000000000fc1f800000007ff81ff80fc0000000000007800000007e1f003fffffffff000000000000000000
  | 0, 1 => 0x380001c000000000003ff8000000fffffff80000000000000000000380001c1f8187e1c3c80078ff9fe000000000000000000fffffffffc71f8633ffffffffffc3f80fffff001ffff80001ffffff0000000003fffffffffffffffffc3c00ffe00001ff8000001ffff00
  | 0, 2 => 0xf1fc007fc007fe01ffff80003ffc07f00000ffe00007fffe00000000003f07e0000000000000000000000000000fc1e07c00000000000001e38e71b8e079cdc719719cb2bff80000000000000000000000000f003ff800007fe0000007fffc00000000000ff9fe7f7e079f87cf3
  | 0, 3 => 0xf0ffc007ffff801ffffff80003fc000000000e381e730000000000000003f07e38e079cdffe07fe03f0000000000000000000000000000fffffffffc0f87e0e07e181e0c30007800000e3800007ffe40000000000000003f0781f1f81e7e1f3cfc07f00000ffe00707fffe000000
  | 0, 4 => 0x38e079cc00000000000007f03e0700000000007e007f03000000000380001c1c018701c30bc07f00000001ffff80001ffffffffe03f07e00000001ffe07fe03f00000fc1f8000000071c01c600c8f0e1f8e0e4718783238e6f19c8d7ff87e07c11c7e18cf1c1bc60dc9
  | 0, 5 => 0x3f07e00078001ffe07fff3f00078ff9fe000000000000000000fffffffffc0000001ffe07fe03f00000fc1f8e381e7300000000000fffffffffc00000000000000000000071c639e381e730e39a398d35001fffffffffffffe00000000003c3fffc007ffe007f8007fff8003
  | 0, 6 => 0x780000000000003c000fffffffe000000001ffffff001e38e71871f863238e68e634d43c00ffe00001ff8000001ffff00000038e00000078000000719c800000000000e000070000000000000fe03ffffff007e0ff81e01e0c30000000000001e00000001f87c00
  | 0, 7 => 0xf003ff803ff801ffffff80003fc000000000e381e730000000000000000000000f87e0e07e181e0c33ffff03e0703e1f83fe007f803f0001e3fe7fb80001c1f8187e1c3c8000000000000000000000000000ffffc0f81c71f8632001f801fc0c3c00ffff800000007ff81ff80fc
  | 0, 8 => 0x380001c1f8187e1c3c80000ff8000001e0000001fff200f01fc00003fff81f1fffffe1f3cc000000000ff81e737e078000000001ffffffff0781f007e181e0c33ff871c639e0601f0f03e3c1f1c600003f07e00000001ffe07fe03f3ffffffffffc1e07c7e079f87cf3
  | 0, 9 => 0xf01fc000000000000000000000003c0000000001ff800000000000000e00007fc00001fe000000003fffffffffff001ff8000001ffff000f003ff800000000000000000003ff800000000000007ffffffffff00000000000007800000000000000000fc1f8fffffff8007e007f03
  | 0, 10 => 0x380001c000000000003fffffffffe381e730000000000000000000000000000000000000003c00ffe00e39fff300001ffff000000000000000780000000000003ff8000000000000000000000000f01fc00003ff80001ffff80000000000fc1f800000007ff81ff80fc
  | 0, 11 => 0x3807038e079cdc7007180320007ffffff00000007ffffffffff00003f07e00000000000000000000078ff9fee381e737ffe5fff2feffe00000038e079cc00000000003ff87006011c7e18c8001a000d010000000000007800000007e1f0003ff81c639e39e18cf1c64398d35
  | 0, 12 => 0x1e38e71b8e079cdfff9719cb280000fc1f800000007ff81ff80fc00000000038e079cc00000000000000000000e381e737e061f870f2ffe1ff1fe471f8633ffe6ffe37f4007ffffff00000007fffffffffffffffffffc0e0780c07010180823fff8ff9feffffffffffe5fff2fe
  | 0, 13 => 0x1e0000038e00001c7190000000007fe3fc7e381e7371c7fc67fcb00000000038e079cc00000000003ffff00000fffffffffffe00000000000000000000001ffe000000000078e39c6e381e730000000000000003f00038e079cc00007fe00000000e3800e381e7300001c67200
  | 0, 14 => 0xffe1c718e471f863238e68e634d4007800000e381e7371c64000000001e3fff1b8e079cdc7197ffff283c00ffff8001ff8000001ffff00001e38e71bfe7f9fdff1f7f9fbec000000000e00007070061c070c20f00000000007fe0000000000003c07fe39c6ffe1e737ffffc672ca
  | 0, 15 => 0x1e38e71b80001c1c018701c30bff8000000ffffffffe079f87cf30000000003f0781f0000000000000078ff9fee381e730000000000000000000000000001ffe00000003ff871c639007e18c80382398d350000000003f0781f1fffffffffffc00000000ffe000000000000000
  | 1, 0 => 0xf01fffe7fbff879cdfffffffcbfbfffffffff1c7e18cfffffffffff0000000003f0781f1f81e7e1f3cc0000fc1f8fc1e07c7fff9fffcff001e3fe7fbfe7f9fdffff7fffbffff8000000fffffff80000000000ffffffffffffffffe00000000000007ffffffe381e737ffffffffff
  | 1, 1 => 0x1e0000038e079cdfff90000000000000000ff9fe7f000000000000f003fffe0007fe01ffe07fffff00000fc000000000000001ff80000fe03ffffc007fe0000007fffc000078e39c6e381e7371c65c672ca00000000038e079cdc018701c30bffff03e07fffffff80000000000
  | 1, 2 => 0x1e3fe7fb8e079cdfff97ffcbf8000000000e00007000000000000ffffffffffff80001ffff8000003c07f00000000000000000000000001ffffffffffffffffffffffffc0000fc1f8000000000000000000001e38e71b8e079cdc719719cb28000000000e381e7300000000000
  | 1, 3 => 0x38e079cc00000000003fff8e39c6ffffffff1c65c672ca00003f07e3fffffffffffffffffc00000000000000007ff81ff80fc00003807000000001c7007180320000000000fc1e07c0000000000000000000038e079cdf8007e003c0000000000fc1e07c7fff9f87cf3
  | 1, 4 => 0x3ff801ffffff80003ffff871c639006018080382018104ffe00700e071f863238e00e600d00000ff8000001e0000001fff200ffe1c718e471f863238e68e634d40078e39c6ffffffffffffffffff00000000038e079cdc719719cb280078e39c60001e0000001c67200
  | 1, 5 => 0xffe007180071f863200000e634003f80fffff001ffff80001ffffff0fe00718e4007863200000e634d7ff80ffe00fffffff80001ffff000f00000000007fe00000000000000078ff9c6e381e7371c65fff2ca0000000003fff81f1fffffe1f3cc00000000000000007e001f800f0
  | 1, 6 => 0x78ff9fee381e7371fe5c7f2ceffffc0f81c0f87e0e00018000c03c07f000000000000000000000000000000003f0781f1fffe7fff3fc000000000ffffffffffffffffff001e38e71b8e079cdc719719cb2bff871c639001e18000000398d00
  | 1, 7 => 0x1e38e71bff879fffffff19cbfc000000000e381e737ff800000000f003ffffc007fe0000007fffffc0078e39c6e381e737fc65fe72fa001e3fe7fb8e079cdc719719cb2bc00000000ffe1e7300000000000ffffc00003ffffffe001f8000003fc7fffe00fffff807ffffffff00
  | 1, 8 => 0x71f863238e68e634d40078e39c60000000000000000000f1e3fff1b8e7ffcdc7197ffff280000e38000001e0000001c67200001e00e01b8e079cc0019001c8080078e39c6ff81e737fc7dc672caf01fffffffff80001ffffffffffc007f0000000000007fffe000000
  | 1, 9 => 0x3f0781f1f81e7e1f3cc007ffffffe381e737ffffffffffffe000000071f863200000000003c07f00000ffe00007fffe0000000000000003f000001f81e00000003f80fffff0001f838000007830c0f003fffe0007fe0000007fffc00007f0000000000007fffe000000
  | 1, 10 => 0x1e3fe7f8000780000007ffc8000000fc1f800000007fff9fffcff001e38e71bff879cdfffff19cb28007ffffffe381e7371fe7c7f3ceffffffffff8e079cdc719719cb2bc07ffc1f8ffe00007ffffff80fc00000000000000001ffe00000003ff871c6391c7e18c8e39a398d35
  | 1, 11 => 0x3ffffffffffffffffffff871c6391c1e00c0e018380c31001e38e718000000000000000003c07fe39c6000000000000000000fffffffffc00000000000000000000000000003e1f8381f8607830cf0ffc0001fff801ffffff80003fc007ffffff00000007ffffffffff
  | 1, 12 => 0xfe03ffffc007fe0000007fffc003c00ffe00001ff8000001ffff000f000000038e7ffcc000000000000078e39c6e381e737fc7dfe7efb00000000000000001ffffffffffc3f80ffe39001ff8c80001ffff350000000003fff81fffffffe1f3fc0000fc1f800000007ff81ff80fc
  | 1, 13 => 0xf003fffe0007fe0000007fffff3c3ff00000ffe007fffffe0000000f1e3ffffb8e7ffcdfff97fffffbff87000001c7e18c8e39a000000ffe000000071f863200000000000007ffffff00000007ffffffffffffe1c718e471f863238e68e634d7c07f001c6ffe00737fffe0000ca
  | 1, 14 => 0x1e38e71b8e079cdfff97ffcbfbc07f00000ffe007fffffe0000fff01fc00003fffffffffffffffffc000000000ffe00007fffe000000ffffc0f81fffffffe001f801fc0fff80fc1f8ffffffffff81ff80fc00000000038e079cc00000000003fffffffff0001f8000000078300
  | 1, 15 => 0x3fe079cc000000000000000fffff00000007ff81ffffffffe1c0180471f863238e68e634d7ff80000001c7e18c80000000000001fc0f81c0000000001f801fc0c0000fc1f8e381e737ffe1fff0feffe0000003ffffffe00000000000000000000e381e7300000000000
  | 2, 0 => 0x3fffe00000001ffe07fffff3ff8000000000000000000000000f0ffc007ffff801ffffff80003fc0078ff9fe00000007ffe5fff2fe001ff8e71b8e079cdfffff19cb280000e01c0000000071c01c600c8001e38e7180000001c719719cb280000000000001e0000000000000
  | 2, 1 => 0x1c718e4000000038e68e634d4000000000ffffffffffffffffff0000000003f1f87f3f8fefe7f7dc0078ff9fee381e737ffe5fff2fe00e00007fc00001fe000000003fffffffffff00000007ffffffffff001ffffffc000000000000000003c3ff00007ffe007fffffe000003
  | 2, 2 => 0xf0ffc0001fff801fe001f800000c0000ff800e381e7300001fff2000f003ff803fffffffffffffffffc000000000001ff8000001ffff00ffe1c01807ffffffe000680034040078ff9fee381e737ff81ff80fcfffffffffc0f87e0e000181e0c30000000000e381e7300000000000
  | 2, 3 => 0xfe03ffffc007fe0e00007fffc300078ff9fe0001e007ff81fff2fcffe1c018e471f863238e680034d4007ffffff00000007ffffffffffffffc00003ffffffe000000000000078e39c6e3e1ff3f1fe7c7f3ce00000000038e079cc00000000000000000000e381e7300000000000
  | 2, 4 => 0x3fffffffffffffffffc3c00ffff8000000000000000000001ffffffff0781f1ffffffffffc00000000000000007e079f87cf3ffe0000000007fe00000000000000078fffffe381e7371c65ffffffffe0000003f0781f000000000000007ffffffe381e7371c65c672ca
  | 2, 5 => 0xffe000000071f863238060e030c7fffffffffe381e737ffe5fff2feffe03f07e0000000000000000000000000000e381e730000000000000003f07e00000001fffffffffffff871c6391c7e18c8039a018d05ffe1c718e471f863200000000003ff871c6391c7e18c8001a398d35
  | 2, 6 => 0x3f0781f1f81e7e1f3cc007ffffff00000007ffffffffff001e38e71b8e079cdffffffffffffffffffff03e1f838000000000000003fe7e38e079cdffe07ffcbf3c3ff00000ffe007fffffe0000000000000003ffffffe001f801fc0c000000000e381e7300000000000
  | 2, 7 => 0x1e3fe7fb8e079cdc719719cb2bffff00000000000000000000000fffffffffc0f87e0e07e181e0c30000000000001ffff80001ffffff001fc007fc0000001ffff80003ffc07f00000ffe007c7fffe0000f3001ffffffc000000007e181e0c30000000000ffffffffffffffffff
  | 2, 8 => 0x38e079cdc719719cb283c7ffffff001ff807ffffffffff00003ff800000000000007fffc00000000000e381e7300000000000f01fc00003ff879cdffff80000000078ff9fee0000707ffe1fff0fef0e1c000e4718003238e680000d40078fc1f8e381e737ffe5ff80fc
  | 2, 9 => 0xf01ff8e003ff87801fffff19c800000000000001ff8000001ffff00ffe03f07e071f8633ffe07fe03f3ff8000000ffffffffffffffffff0000000003ffffffe000000000000000fffff000000000001ffffff001e38e7fb8e079cdfff9719cbf8007fe39ffe381e737ffffc672ff
  | 2, 10 => 0xf003fffe3f07fff1fffe7fffffc3f8000000001ffff80000000000001e38e71bfe7f9fdc719719cb28000000000ff9fe7f00000000000f0e0000003ff801fe00000000003ff8000000001ff8000000000000ffffffffff8e079cc00000000003fff8e39c6000000000000000000
  | 2, 11 => 0xffffc000000000000000000000003c00ffe00e39fff300001ffff00ff1ffff803ffffff1fffffffffcffff8e39c6fffffffffc7dfe7efb0000000003fe7f9fdf81e7e1f3cc0000e39c60001e7300001c672cafffffffffff0781f000000000000007800000ff9e07c7fc7df87cf3
  | 2, 12 => 0xf01fc00003f0781f1f81e7e1f3cffffffffff00000007e001f800f0ffe00000000f87e0e00000000003ff8000000fc1e07c7e079f87cf3ffe0000003ffffffe00000000003ff871c63900000000000000000000003f07e380001c1fff87ffc3f83c78fffc6000000000000000000
  | 2, 13 => 0xff1fc00003ffffe01ffff80000003c78fffc6ff9ffff7fc7dfffffb0f003f07e0007fe01ffe07fe03f00000000001c1e00c0e018380c31ff1fffff1bfffffcdfffffffff2bfffffffffffe1e737ffffc672cafffffffffffe7f9fdff1f7f9fbefc00000000fffe07c7e079f87cf3
  | 2, 14 => 0x3f0781f0001e001f00fff80e3800fffffff80001c67200f01ff8e718000000000000000003fffffffffffe000000000000000ffe03ff803ffffffff81e7ffffcfff80ffff8ffffffffff81fffffcf01fc000000f8000007e18000003c3ff001ff000000000000000000
  | 2, 15 => 0xff1ffff800007fe0000007fffc03ffffe39c6ffffffffffffc672caf01e38e71bff879cdc719719cb2bff80ffe00000000000000000000001e00071b8e001cdc719000032bfffffffff001ff8000000000000fffffffffffffffffffe07fe03f3ffffffffffffffff80001ffff00
  | 3, 0 => 0xfffe38e71bffffffe00000000003ff80ffe00fffffff800000000000f1e38e71b8e7ffcdc719719cb2bc07ffc1f8fffe07c7fffffffcff0f003ff800007fe0000007fffc03ffff03e07000000000000000000f000000003ff879cc00000000003ffff00000fffffffffffff87cf3
  | 3, 1 => 0xfffffffffff0781f1fffe7fff3fffffffffff00000007ff80000000fffe3fff1bfffffffc7197ffff2bff8000000fc1e07c00000000000ff1ffff800000000000000000003fffffffffe39fff371c65ffffcafffffffffc000000000000000003ffffffffffc000007e078000000
  | 3, 2 => 0x1e38e71b8e7f9cdc7197f9fb2bff8000000fffffff80001f87c00fffffffffffffffffc719719cb2bff80ffe00001ff8000001ffff00fffffffffffff81f1fffffe1f3cc000000000001e07c00001f87cf3f000000003fff81f000000000003ff8000000ffffffff0061c070c2
  | 3, 3 => 0xfe03ffffc000000000000000003ff8000000ffffffffff80000000fffffffffff07fff1f81e7ffffcfffffffe00ffffffffffffffff00ff1ffff803ff80001ffff80000000078e39c60381e0301c04060208ffe03f0003ffffffe00007fe0003c07f00000ffe1e737fffe000000
  | 3, 4 => 0xf01fc00003ff801c1fffff01c30bfffffffffe00007070061c070c2f01fc00003fff81f1ffff8000003fffffffff001e00000001f87c00ff1fffffe3ffffe01ffffffffff03c78fffc6001ff8000001ffff0000003f07e3f0781f1f81e7e1f3cfc07fe39c6ffe00007fffe000000
  | 3, 5 => 0x1e3fe7f80000001ffe07fe03f00000e01c0fc1e07c7fc79fe7cfbf01fc00003fff8001fffffe1f003c07f00000ffe00007fffe000000ffffffffffff80001ffffffe03f3fc00ffe00fffff8000001ffff00ffe0000003ff8000000000000003fffffffff0001e0000001c67200
  | 3, 6 => 0xffffc00003ff80001ffff80000000000ff9f80001e007ff81fff2fcfffe38e71b8e079cdc719719cb2bfffffffff001ff807ff81fffffcffe03f07e0000000000000000003fc0000000fffff8000000000000fffffffffffffffffffff8000003c07fe39c6ffffe7f7fffffe7efb
  | 3, 7 => 0xf1e3ff8038e7fe01c7197fffc03ff8000000ffffffffe07800000000000007e00000001ffe000003f3ff80fc1f8fffffffffff9fffcff00000700e0000000038e00e600d00000fc1f8fc1e07c7ff81ff80fc0f1e3fff1b8e079cdc719719cb283c001c600001e18000000398d00
  | 3, 8 => 0x1e38e71bf0781f1f81e7e1f3cc3c00ffe00001ff807ff81ffff000f003fff00007fe01c7007ffff23ff80e01c0ffffffff1c01c600c80f0000f800007fe000000001fc03fffffffff000000071c01c600c8ffe00000038e079cc00000000003fffffffff000000000001ff8000
  | 3, 9 => 0xfffe000003fffffffc7190000003fffffffffe38000071c64000000ffffffffffffffe01ffffffffc03ff80fc1f8fffffff80000000000ffffff07e3fffffffffffffe03f3c007000001c600000e39a0000000f000000038e7ffcc00000000003ff8000000ffffffffe001f800f0
  | 3, 10 => 0x3c07fe39c6e381e7371c65c672ca00003f07e0000000007e001e0033fffffffffffffffffe079f87cf3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x224249292ff0789f1f81e7e1f3ceeded03e07db5bb6a0007e007f03f81fd25243ffa2401ffff92a5c02bd2dffe4bfd5fffc7e4fffffff355b02484939e9fbde924025481711212fc1f824a4495fff81ff80fc02000928012078880480a7e1f003fffffffff921104a492512048a3
  | 0, 1 => 0x390189d090002408143ffc092124fffffffa490095205c000209212b90189d1f8187e1c3c9dffbffbff921104a492512048a3aa4fdb7b6c61604216dbfdab7e8c1f80b6b6f00176ff80001b568ff0000000001b7bbed6db6bb7edd723c24ffe00495ffa0124afffff00
  | 0, 2 => 0x8f06e4836d257fe812494254828ff6ffdb5b4ffe99427fffe4a97004484bf07e09291257b6c06d403f0890924a4bfc1e27c6c051b068f3113e38e71b8e0f9cdc719719cb2bffc092124921104a00000000000dfb93ffc932d7ff88492bffffc01dfc9b6b6fffbfefffe979fd7cff
  | 0, 3 => 0x70f6c007feda8017fb6d400003fd56c8b696ee7a7ef7ec941b560fe55b4bf87f39e9fbdfffe07fe83f112009012024a4495a490095005cddbdb6d6d00f8760e07e181e0c33607e49490efe89007ffee4a970077f26dadbff87c9f9f81e7e1f3cfe07f49490ffeeb747fffedab750
  | 0, 4 => 0x77f26dadbfdedfbffb2546d5a3fd122d91f2324a4495a497e955f5f224249292fc0489e1e01c781e38fe07f4949092066b5c925095205cfff4bf87f2dad537fffe07fe03f11212fc1f8208041179e01e600e861c8f8e0e5548f8b271cd719c8d6a915e07c138d851971c1bc60dc9
  | 0, 5 => 0x4684bf2fe1b2f9ad7ffea7fff3f156faff9fe8201042492412040a2fffffffffedad537ffff47ff23fd56d2fe1fce383e7369a01a420e8fffffffffedad537fb6d46d523fc44c78e71de383e732aa9aacad69000fdb7b6db7bbed7b6d46d5a3fcd1c9fc00792044ca124d1ff8003
  | 0, 6 => 0x55b02484939e9fbde92402548173e04024a4bffe8900249012048a3113e38e71a39b471b1c72c67165abd2dffe4bd95ffe85a4ffffffa389093af001252fc80492bf3bdc00890924a4bf41627c6c051b068f325a2648493f02520ff81e1345030890924a4bd81e2685a079f87ca3
  | 0, 7 => 0x8f093ff80092c405692404812171dfc092124f7b7effa490095205c224249292e47c37272375c9f2ebe64e42744c27459167e007f803f055bebfe7fb981c9d9fc987e1c3c8890924a4b9010048480512048a3aa4b40780c6160420001f8017c0f3e36ffff824b5495fff81ffc8fc
  | 0, 8 => 0x224249292fd0589f1f81c7e1e3ce3424ffc00494ffa0124affff700fa5fdb7b6ffffadf1fffffebffccc4c982104ff8be737e878cc3448224d925243f0789f095a1a4a8d43320e38c72e0623f0f03e3c1f1c666c6ff2feed2d1377fff47ff23ffffffffffffe1f27e7f279f87cf3
  | 0, 9 => 0xf81fd252436d224016dbf92a5c023c24db400495ffa0124aedfb70088e91255bd252257e492b92a5ffffffffffffdb5ffea5b6ffffffa38f093ff800004400000004812003ffc092124921104a124ae4a97008d0936d001253fe80492bb7edc011212fc1f8494ab204922f2037a0
  | 0, 10 => 0x55b02484939a9dbde92402548173ffffffffff7b7effedb51b568ff55b02484920804108000000000037ee4fff24efffff7b6dafffff5c0500248001041fa8000002548003ffc092124b6b54dfa490095005cfa5fdb7b6fffe2521ffffdab7e8d56d2fe1fca6a54d7fff81ff80fc
  | 0, 11 => 0x11343887138e0f9cdc70071883200036494900000000136ae4a97004484bf07e000000012480480028156faff9fee7a7ef7fffe5fff2fefff0248493dedfbfe92402548172a9050060118581080001a000d018a091b7801257ac80492bfebfc005b78552a9e39488cf1c64731a35
  | 0, 12 => 0x513ebae75b9e8f9cdfff973bcb2b3236fd5f86decd95fffafff97fc11302084138e0f9cc8200210812156c8b696ee7a7ef7fe961fd70feeec5ff1fe4f3f1677ffe6ffe37f4003f6dedb00000005b6ff6adfa3ddbdb6d6d00e0700c07810180823fffaff9feffffffffffe5fff2fe
  | 0, 13 => 0x101e1042038e02001c719108480044fde3fc7e383e7371c7fc67fcb337269ad3fce4f9eda214691a3afffffdb5b4fffffffffffedfb75cc80d925241b7a2401ffeb92a5c0044f8e39c6e383e73618418460ca15303f84138e1fbcccb207fe812044e0e3904e383e7330c25c67248
  | 0, 14 => 0xeec1c718e471f063238e68e634d444f8c3184e383e7371c64c63248113f3bff1b8e0f9cdcf3bfbbff2b3e36ffff8495ffa05b6afffffa0337e79ef3ffe7f9fdff1f7f9fbec000820842e00227070061c070c2cf80248481b7ffed692402548173e4ffebdd6ffebf737ffffcef7ca
  | 0, 15 => 0x113e38e71b880c9c9c418701c30bffc9b6b6fffffffffe979fd7cff66c0240483f2f9bf69240254817156faff9fee7a7ef7edb41b560fe4484b606c09291257ffe037e01733b061c639007418c80382318935224249292ff0789f1f93ffebffcfe04000000ffe890024900000000
  | 1, 0 => 0xfdbffff7fbffbffdffffffffdffbbb3f7defb1c7c18cdf7ff7bdfb766c26d2daff2f9bf7fa5e7f5f3fd9b1bfcbfbfcbe6fdffff9fffcff77feffeffffeffbffffff7fffbffffc9b6b6ffffffffec951b568fffffffffffffffffffb6d46d5a3fc44ffeffdfe383e737beffeeffeb
  | 1, 1 => 0x55beb6c6d39e9fbdffff937ec971dfc092124ffbfeffa490095205ccf8dbfffe1b7ffed7ffebffffff01000fc000000448012481ff80008fe93ffdbd257ffa8492bffffe8d56f8f39e6e7a7ef7f5d65d772de113228a51b8e0f9cdc218711c32aeded03e07db5bb6a00050006803
  | 1, 2 => 0x77feffefffdedfbfffffd7ffebfc890924a4bf01227868051a068e3ffffffffffffe6529ffffdab7e8fe07f49490920000049250000000000fdb7b6db7bbed7ffffffffffd9b1bfcbfb9010048492512048a3993f3af71baf2fdcdcf3bf3bdf2844c8a2946e383e73608418460ca
  | 1, 3 => 0x993932d413af2fdcccb2bb3add23fff8f39e6ffffffff5d65d772de4484bf07e1b7bbed7ffebffedff000000000024a4495b6d80df805c00043807008201045c7007180320890000000fc1e27c2400090205011302985339e1f9ddfa007f083e1891b6cadbfcbe27c7fff9fafcf3
  | 1, 4 => 0x928005692400000173320618430006018080382018104eec08700e071f063238e00e600d01420ff8004107ea0124a5fff200aa41c31864616042028a68a2348444f8e39c6efefff7f7defdff7de0000000001860b8c4c309318c92044f8e39c6c303e6251465c67282
  | 1, 5 => 0xeec107188071f063218628e6345016809212400076b78000095205c06c00508a4005023200000c420d7ffe4fff24fffffffb6dafffff5c8f00248001257fe800000254800054f8ff9c6e387ef373ce5fff2ca224249292ff7fadf1fb7ffebffcc00002404824040147e001f800f0
  | 1, 6 => 0x88091250012522400492b92a5c0156fafb9f6e3a3ef3f1fe5c7f2ce993900d0100d0640800018000c03e97f6dedb9210048492512048a3224249292ff2f9bf7fb7e7fff3fc000000000494ab20124ae4ab700337e79ef3fce4f9ede71d799ebafbb071c639185c1880a29a398d21
  | 1, 7 => 0x113e38e71b9e8f9dfd759719cb7944d2ca194e7a3e737ff80cea0488f093ff92d257fe80492bffffe8c44f8e79cee787e777fc65fe72fa55bebfe7fb8e0f9cde799799cbabf6c092124ffefff7a490095205cbb7b40d0136d6eda8001f800dc03fc7fffe90fffffa07ffffffff00
  | 1, 8 => 0x31b06121862866145044f8e39c68201042410410040829f3f3fff1baf7ffcdcf3bfffff280420e38004103e2010425c67200113a00e01b0c0e9880019001c808c4f9e39c6ff8be737fc7dce76caf81fdb7b6fffa2401ffffdab7e8c003f4949000000005b6fe4a9700
  | 1, 9 => 0xaa4b5b792ff57adf1f93ffebffcd56fffffffe7a7ef7fffffffffffeec004008071f063210400440053f27fd95b0ffecd95ffffedf975c2002400003f020001f81e120500016809212400014838000005000cefcfffffef657ffa16dbfffffe8e203f4949049489005b6fe4a9700
  | 1, 10 => 0x55bebfe7fb0c1fb896db97ffca89121bfcbfb24a4495ffff9ffdcff113e38e71bbfafdcddf7bf3bdf2844feebdd6e383e7371ee7c6f3caffffffffffce4f9ede79d799ebaff27ffd5f8ffecd95fffffff97fc40049202409280001ffe012a00019b0314239143408c8c310310835
  | 1, 11 => 0x8809125001b7bbed6db6bb7edd73bb071c6391c1c00c0e218380c31337e79ef3e48441292414481228fedffeffdf921104a492512048a3ffffffffff6d665296dbfdab7e8c00000000001e0d8180d8607830c307240001eda8017e9254000017c001b24adb0000000492512048a3
  | 1, 12 => 0x7e02dadbc005dba800006d5a28f3e24fff206dfffb5b6dafffff5cdfb0248493bffffde9240254817044f9e7bcfe383e737bc7dee7eeb00000000000000000492b92a5c023f24ffe29495ffac924afffff35224249292ff2f89f7fa5e7e1f3fc00126c0d800000005b6816a80a0
  | 1, 13 => 0x7802dada0005dad600006d5a3f3e3ff495b4ffe895fffffe4a975cdfbfbffffbbffffdffffbffffffbbb07184301c7c18c8e39a198514eec0240480f3f167692402540170893f6dedb90100485b6ff6adfa3cc818610c031b061218e28661451c0db001d6b6a00536db500000ca
  | 1, 14 => 0x113e38e71b9e9fbdfdf7977fcb7be07f49490ffe8915ffffe4a975cf81fd25243ffbbed7ffffb7edd700000000006de890036dae4a9700993900d0112d2ec88000b800dc03ffd2fe1fcffffffffff81ffa0fc3370208413ce4f9ec8200210812376f6db5b40341d8201686078300
  | 1, 15 => 0x3130208413fe2f9cc920021081211212fcbfb24a4495fff81ffc8ffaa4140180471f063218668663456a90000000185810800000000000000b40780c0000000001f8017c0d56dafe9fee7a7ef7fffe1fff0fefff936d493ffffffedb6bb7edd7044e0c3104e383e7330c24c63248
  | 2, 0 => 0x448dbf7fe09291257ffebfff7ff3ffc9b6b6f921104a480512048a33076c0037e48001292494000028c003a6d8da00000005b6e56ad2a2113ffaf75b8e0f9cdefbff3bdf291210f01e024a4495f5d01d700dc000e186308000000145195094a0a2424cb400494bf20124aeceb700
  | 2, 1 => 0x1c31864000000028a68a234851200901206deefb5b6daedfb75c224249292ff1f8ff3f87efe7f7dc44faef9dee383e737bee5eef2ea00e00005bc000017e000000003fffffffffff921104a5b6ff6adfa3000fdb7b6c00000012494481228fe1ff49497ffe894a7fffe4a9703
  | 2, 2 => 0x307240001e48001280014000000d56e0ff924e7a7ef7b6da5fff25c8f093ff801b7ffed6db6bffffd70000000000494efa0124aedfb700fff1649c97ffffffe9246a54b57556faff9fee7a7ef7fffc1ffe0fe9db924d4900d0760e00018140c3156c092124e383e7320800842048
  | 2, 3 => 0x8fa93ffc91257fe8e492bffffc3156faff9fee7a7ef7fffe5fff2feeac1c018e471e043230c680034d6203f6dedb49489005b6ff6adfa3fffff6d6d3fffffffb6d4254817044f8e39c6e3e3ff3f1de7c7f3ce11302084139e1f9dc9200250816044c002004c303a6200000002000
  | 2, 4 => 0x9299ad6924025481733e36ffff80011000492012048a0224fdb7b6ff0789f1fdbffebffcc000924a4b00000005a079685ca3fff0248493ffffffe9240254817044f8e7bcfe383e7371c65e67aebfff0248493fafdbfe9240254817044ffeffdfe383e7379e75e67aeb
  | 2, 5 => 0xeec04508a471f063238460e430d7ffffffffff7b7effffff5fffafffff6ffaffe48441292494481228d44c082104e7a3e73249008420484484bf07e09291257ffebffe5ff3bb071863118781888039a018d05eec1c718e471f063230c40c420d6bb0514629185c18c8001a310d35
  | 2, 6 => 0x1b0388d0d80a360d141123ffdffb24a4495fffffffdfff113e38e71b8e0f9cdcf3bf3bdf2b76f6db5b403e1d8381b0005000c55bcbfe7f39e9fbdfffe97ffcbf1c3db001b4b6a005fedb5000005c0000000001252ac80000b800dc0264c082104ebcbf7320800842048
  | 2, 7 => 0x77feffefffce4f9ede79d799ebaffffffffff921104a492512048a3993d92d2500d0640805a180a0c0000000000000066b58000095205c0006c0036c00000012494000028dc15b000dbb6a005c6db500000f3000d925240000000005a180a0c00890924a4bfdfeffdfedffffffff
  | 2, 8 => 0x11302084138e0f9ccc309318c9223c3fffedb495ffa05b6ffffffa300091b78000000000492bdab7c0054c092104e387ef320800952048fdbff6d6d3ffbffdfffffb7edd7156faff9fee6a76f7fffe1fff0fe60c0c000e4508003230c400000d556faff1fce7a7ef7fffe5ffb2fc
  | 2, 9 => 0xf91ffaf243ffafc81fffff3bdc02202449400494efa0124aedfb700eec4bf07e0f3f1677ffe07fe03f3ffc092124fffffffb6daedfb75c0000000001b7bbed692402548170000024a4b0000000000012048a351beb8e7fb9e8f9dff7d9719cbf844fbe39dfe383e7379e75c672eb
  | 2, 10 => 0xefcfffffeff7ffff7ffffffffffc1f809212400176ff8000095205c337e38e71bfe7f9fdd719759cb68cdc082104ff9fe7f2480094205870f0000492da8017e92400000173ffc092124db5ffea00000952000ffffffffffce4f9eda694691a3affff8f39e6921104a41041004082
  | 2, 11 => 0xfffff6d6d24844129249400000027ce4fff04ebdfff332cafffff48ff5ffffb6fffffff1fffffffffcffff9f7beffffffffffd7dff7eff337269ad3ffe7f9fdfa1e7f1f3ec0480a29460003673000018460cafffffffffff87c9f9b4946c1a3ccc97965acbff9ea7c7fc7dfa7ef3
  | 2, 12 => 0xfa5fdb7b6ff8789f1fc9e7e1f3cffffffffffb61505e7f251f848f3ddb02484900f8760e02400140033ffc9b6b6ffe1f27e7e079f87cf3bb700080136d6eda800000008003bb071c6391010008082102008214486bf27eb9299bd7fff87ffc3fa7cfcfffc6821104241041204882
  | 2, 13 => 0xff1ff6d243ffffe81ffffb7edc02fdfdfffcfffdffff7fcfffffffbcf84bf87e1b7ffed7ffe07fe83f08901042091c1c00c0e018380c31ff3fffff5bfffffcdfffffffff2bffffffffffffbf7b7ffffeeffebfffffffffffe7f9fdff9f7f9fbefe94924a4bfffeb7c7e979f87cf3
  | 2, 14 => 0x224240280f60689a0001e001f00fffe0f3924fffffffb4d25d7725cf93ffaf75a48041092494401020bffffffffffff994a6db512048a3fffb7ffdbfffffffffb7fffffffffff6ffffcffffffffffaffffffcd81d9252400f8240007e180a0c01c3db001ff920004a492500000a3
  | 2, 15 => 0xff1ffffa436d7fe816dbfffffc03fffffbdf6ffffffffffffdff7def93e38e71bffafdcdd759719cb2bffe4fff24921104a00001204800103600071a8a0014d8610000032bfffffffffdb5ffea49251b568a3ffffffffffffffffffff47ffa3fffffffffffffffffffffffffffff
  | 3, 0 => 0xfffe3ce79bfffffff9650655837bffe4fff24fffffffa4901b5685c9f3e3ce71baf7ffcdc71975dcb2bfb7ffdffbfffeffdfffffffffff07002da800005da8000006d5a002eded03e07921104a00050004803f930208413ffafdcc92402108123fffffffffffffffffffffffffff
  | 3, 1 => 0xfffffffffffafdbfffffe7fff3fffffffffffb6b104a7ffd16ac8a3ffff3fff9bfffffffdf7bfffff7bffc092124fe1f27e24000902050ff1ffffa42484400124944812003ffffffffffbdfffb7beffffffebddbdb6d6d0080400804800000003ffffffffffe1904a7f279685ca3
  | 3, 2 => 0x133e39ef1bae7f9cdcf1b7f9fb2bffc0b6b24fffffffb6929fd7c5cffffffffffffffffff7dd7ddebffffe4fff24db5ffea124afffff00fffffffffffffedf9fffffebffcc090024a4b001627c00001b068f3fa50000003fffadf092402408143ffc8b2966ffffffff4961d570de
  | 3, 3 => 0x7e02dadbc00441280000481228fffd2da1b4ffffffffff80dfa05cfffffffffffd7fff9fdbffffffcffffffffb4ffffffffffffffff5cff1ffffa43ffe6401ffffdab7c0044f0c31840381c0301c04060208fff03f8493ffffffedb607fe8173e4ffcb594ffebf737fffeceb748
  | 3, 4 => 0xf81fda734bffaadc1fffff2bdf0bffffffffff21327a79271e078e3fa5fd25243fffadf1ffffb6add43fffffffffda1f26a5b279f87ca3ff9fffffe3ffffed7ffffffffff27cfcfffc6cb5ffe2534efffff8266c6ff2feff0789f1fc9e7e1f3cfe4ffebdd6ffe99427ffff4ad782
  | 3, 5 => 0x55bebfe7fa9a9535ffff07ff03f88919e4bcbfc9e67d7fc79fe7cfbfa1fdb7a43fffac81fffffebfc01c05b00090b6a00006db50000000fffffffffffff777ffffffff7ffffc64ffe00fffffa036dafffff00fff0248493ffe652892400000003fffffffffd313e6a59675e67aa3
  | 3, 6 => 0xfffff6d6d3ffe6529ffff92a5c011632ff9f865a7eb5fffa5fff2fcfffe3ce79bce4f9edc719719cb2bffffffffffffffffffffffffffffff4bf87f2484412924804800283fc4092000fffffa024900952000ffffffffffffffffffffffffffffedffeffdffffff7f7fffffefffb
  | 3, 7 => 0x9f1f3ffa03af7fe81cf3bffffc03ffc992124ffffffffe978dd345c40848007e09280057b6c000003f3ffdbfebfffffffffffff9fffcff44808700e0109021238e00e600d19b12fc1f8fcbe6fdfff81ffa0fc9f3f3fff1b8e4f9cdc719799eb2a38041c600085c1800208a398d00
  | 3, 8 => 0x337e79ef3ff87c9f9fc1e7e1f3cf3c36ffe906dfffa07ffafffff008f0d3fff01a77fec5cf2bfffff23ffd0f21e4ffffffff5d01d720dc8b0900f801256ec80000b801fc03fffffffffb29145b79e51e648ebfff0248493ce4f9ec82002108123fffffffff92154ca5b6d1ffc8a3
  | 3, 9 => 0xfffe34c693fffffffd75935cc973ffffffffff39184a79e75625aa3fffffffffffffffa9ffffffffe8fffd2fe1fcfffffffedb01b520fcffffffd7f3fffffffffffffedff3a007084101c681000e39a0885009f30248413af7ffcc82002548123ffc0b616cffffffffe901fd20fc
  | 3, 10 => 0x3e4ffebdd6f383e7379e75c672ca4484b606c0028120607e001e0033ffffffffffffffffffb79fd7cff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 467 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 467 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 467 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 467 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 28
  | 7 => 507
  | 8 => 428
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfcf734f3f6071688f0723861e9fb9a9bd839ee6dbc651ef8ba2c2257b7475a27b41e4ab4a53c0c829e743c7e98b91e29961067c69535c49186662308841217797aacd5046be577755c0bf89d57eb5be754265b8149500f8846e552c4431f9ec040186f643d92b7b6340a74962f6e9d7e
  | 7, 0 => 0x1bf5e1041ad303bf1a1cd7b019f6988819a37236193520121931313f19011df91838238b16db87d516d9da46165ad6cc146ac20b13a9910b13870ab2130cb9c81297dbf812373fbc12344f2212210860120d0f3e11ed677b10b7f35f103c9300101631ce1002ae950fd0eae90eacf1130dcbec5d0d69f8b30c7697f70c51f0e90bbd3af40a6cb8d80a106d0709f56c9e0975d7d2091783d608d256430822785408087e5507c4f17b072f7f9a06ec477606eb86ba06a5887306702c4b0653c13a061fa530060a6a3f0562d82e0508f76c04bc78390488472a03d63cb303ab2eb50285c8da0279fc32026759ff01d9bbc601c0a2e7012c01f600ddacaa002bd691
  | 7, 1 => 0x3a3fb75d39b5888339a231d3393e2975393070e1391876fc38f7877538460891373c43c537230fee36fff846367ec4b93535c06534b1ebf2349c32e3341521d833a87e5b32f7a626327e91ab32607e9c30f8a76830e2f8b830cc821c2ff1a14d2f81e7802f2ce4cc2dc2dfc42d81fb0b2d3c4e342d2626e52cd3970b2c6796e52bb7946e2ba14e5f2ae907422a5c92ff2a52b6292a5288482a1f1904296063cd289e16f42879f2b527b71d74276fbca327531fb926cf67d325d0e70c249f76b323f414232398168022e2f89f22bed460228d49a2221d0249220049b520e5525020917237208e22142086e9f01f4709081ec7629f1e8a14b01dd37b561d5ce725
  | 7, 2 => 0x5e7a70745d81b6995d2738d75be9bf4c5a659f5159f643b959b50b9858e63e39588dd5fc585f81d555601229549072755476faa3541c01f053f4d42853ba1c8253ab03fa5320374052ffcd5b51ff286251b27c0b51a4352d508cb81250145d9c4ff74e764fbbe0534f794c924f5f5cd54e924c5f4deb8f024ddd2f934d6518eb4c83a5fa4c76b6584c1f5fb94bb054c54b96cca04b49022a49dd75b749d14abc494aa0a148a7e7ea483e998a4766e93c46ccef2a4601871a45d30e8d421dfd19420c42fc40ca57f6407d2a903e64f3fa3e29e5f33e2400eb3e06d4c33d7fd1de3d79f0be3c5a87423c3132a73bdd40a63b4aeb913acbca7e3ac20c3b3a98b8af
  | 7, 3 => 0x800163fe7f22958b7f16c98d7e36f1407dd0fff87d6d98b07d0061bb7c14b8b77b92d5907b694c667b4e07a07b2df68d7a7d51517a71e2597a4dbe1a79f6d084787857b97827639378273e6277dab3ce7752afe9758df98c7378819a736600f47318b350728c1df77261ed79720bcf6a71f620ba7168e67070c409cc709007b3705096566dc9ac696da735336d9071996d0f56f16cf2dada6bc734426b7f01cc6b30d3f66a5d6d8d69cebe9e69c6793a68ca457667cdcc3e67a26e0d67506bad66a570c9662ec624655ad61764e4a61b64c9200f64b2fce3640b0b2163e67dd563e0daa3639ff5ea6212ade9602d75d85fd8f5d75fc444005f57bf115ec9c80b
  | 7, 4 => 0xa4d55030a48c7509a46037bda20951b7a1f05e96a11191f49f8d98769f473ef19f0023059eeccc309ee8402f9eb668fa9e57715f9dede79d9d693aad9d12b76f9cbc98229b6c60a19b680f909b096bbb9a3a2cdd9757991a973c8cc797332a14963e455495ec4d4595c5ea9c957ed42b9412f55d928f37499250f5f591607a008ff1716e8fe4f7088faa386b8f0439188eba48ad8e112fb38d44168d8cea8bc68c5bedf68b96d4848b41cc588b313f378b02c9b08a6c67b389a8159288ff2a588817a97f87ef607b86e6368f86c239008698f625862eae2a84408b8683d55b4e837e504a8300faa9823e0c4581ae02be816145a28159c9f081516b878146080f
  | 7, 5 => 0xc219a844c120a13bc0c41093c047c27ec03691f8c033dd35bebb03bdbe31eb63bd5d6366bd3559e1bd0f724abc2492bebbacd4a2bb163f80bb08f23ebae5d9d9ba98be81ba7e2584b9a197a3b97e3405b8f1c043b8326cf4b7a1f54db777c4cfb7599c14b73af671b736e016b71e0759b6b87180b678c9cab5a4d64fb51290e2b47ff5d5b4287031b398956eb357b0b5b29efa65b288bb04b1bad7c1b1a32fb5b14d27d4b12b8a76af18598aaee08537aedcd46baec4d780ae42d19aad903227ad8d2de5ad3ce00baba17a17ab658904aaab4b85aa2adcf2aa1d5a1ca9adfe84a8a488f4a890d603a7a34756a681b100a668c145a5efcd55a51e3323a4f402a5
  | 7, 6 => 0xe2bad37ce2a5312be29b2344e270f368e2134819e208b0c0e123dac1e11b01c6e0943642e08e1412e0277a65df9f142bdf7e4a35df752a01df6a9961df0f2d53dedfcd84debbf3e3debad3e1ddac1979dc1e7956dbf4f892db57c61adb38df51db126aabdaeafa2fdae8fa02d9f2b91cd969bdaed9540efed8465216d79fc674d7227789d70629ebd6724d8dd3c4e928d39c51fed3641df7d3407cefd2a1eb78d10f2d3ad02833bacfa4cb5dceb9b6ddce860bb7ce183ed9ce143b7dcde4a846cdd53e1bcd88a925ccf611f9cb6ca610ca0578e5c952a32ec8bc96b5c7e3b267c5f8d7a5c4ffd09cc4a68e92c439c78cc3cfae4fc31dbbbfc2c12ac0c28047fc
  | 7, 7 => 0xff8e117afee8281afeda9194fe5b3c2dfd9c6aa0fd5d2f32fcef2995fce00f9cfbdf11d5fb914d86fb7b65c8fb70e3a1fab4bfa5faa106b5fa7ade33fa72eb9af9ff19d6f9dc8960f986b781f905cab7f7fd7f57f7cb9982f72cb833f5f9e437f5aa601df5a78820f55246cef4216b0bf3ff4328f2426102f23eb278f10f8f43f0efa983f0980234f01e2c64eefdf988eee682d4ee587d50ee4424d3edaa811feda1b045ed71f378eb5b6847eae1bf4feab87239ea43a18aea27aeb4e9b23a08e8b66f58e892bc86e804970ae7ce666ee668c321e5fdd998e5e7e021e5cf861ae575d4bfe3d1af63e3ae8bf7
  | 8, 0 => 0x2337f35b22a83ace227957f7209f67771fdcceb81f233dd11dedaf2f1b5837d81b23c1681aea0a4d1ac0a68719cec221194af0fa191da05117beeb921795e897166637bb165c071915d5932115c9f8f4145fd9fd13d5d67113753dcd134c04e312859ef01203cd3d11f56dd811984aaf1133706110fb98ac0fccaf800f3fa5900f1efb710ebc67fb0e0eabe20e0815b50dd52f760d82bce40c0d30c80a944c7d0a7c280e0a318f1509de22d109d68ccf089b0806089092cb0833f08107db97c8078c2302074f616d068a022605dedabf0542e9eb053879fc04d926380449746d040b579703b7b6530373a72902aad2c502364b0c01dbcf0800e490f200e34df1
  | 8, 1 => 0x455186bb451890474506208844fac76444bce07c4328eb0143007ac4426ce24241bedf3841579f7d4127055141063c8740fbaa5140f5ba4240c7e707404f1c0b3ff68f7c3f3c68383f2081f13ef803273edf9d383eaffdf93e95daab3d5b38783d4653de3d421e443cecc7523cc3a4413c82caf53c1a0eb13b7a38d33acd677c3a93fdb63a5d6d8d3958a0f3379bce51378e462f375cae673674907335fd664935d682b235758c3a353ad8eb343d60ba31e4c1ee31cd2cc231caa44b3157935130290db42eaf12402e1d54c32dbc729b2d4e2c012c07c3d52b6edaf1299e18fb298a64c9294fefd22946da2728c93b4a281f5435263c19f424ebbc0223c8f7f1
  | 8, 2 => 0x6992b6f7696c7d4d68cac957687be4eb686b79bd67fd978d6673a3f3661c891c65b7cff065a9e554658d4dec657e3cb1653f8376652ae40364fe0ced648b31c763edca6b638c7ff962c0d36d623d59bb61ea5a3f615fcb7160e283725dfdfb1f5d9313835d17cb925abc8ed05ab1743c58d9d417586cdc5d5843cc1457071c3856f6dacc56cab36255eec6f455ca6f1f54faa4b6549491a253af9a6d53a138d55398c6f2536d36bc53064a7252d9dbb35288adbf51e8ca485169f3c25146eedb50a5f51e4f47666b4d8b8bdc4d654bd94d1f0d0a4ca88dbe4c976bcf4b8bd0864b68370a4a3e12424999d4f8493fdda9475dbbe84732c7a146710d20462e36a1
  | 8, 3 => 0x92b76c1d925f47ca9222e7708ed83cbc8e9eb3de8e6174548dbb17a38cf9d90f8cf5db518ca08ee28c564a1f8bfe1f158a80765f8870e3ea87d44ae6878bfb77873abcfc86ca8c4985618e778552cf1785096e7584a4eb0984833e2e847d64f584515c6283f51b858245fc6c81a96b4a81825f167e66cd0b7df89e587d7af2fe7bf5a68f7ba151157b9511f57b71e4607b42f7367a73dcc578684b4e775fe21d769239d8762e800a75835276757c98e97506df3b74c2d76b74b531aa748f851c73f5bfea73ce2ab673c806ee712eded3712464306ffad12e6fe334a96fdeeb236fc23a426ce1db266ccba2d86c7230226be59fe46ba28d866b6945db6a43e066
  | 8, 4 => 0xbf043721beaa9bedbcb47917bc493651bbec2fc5bb73ec4ebb57e24fbaf6b536bac7e909b91526ddb8d96746b8c5c946b8acea46b87c35b6b873dd03b5f3d32ab54ee1f2b5416367b359fd8cb2f317fab1c03c6daec60e88ae13f666ad2b887facd12ef0ac905a35ab8343f3ab2c30bbaaa5def9aa913bfaaa8f5ebaaa179779a9dcb0daa9950cc8a9167427a850758ba787170ba54897d8a4219285a3bc95ada390573ea31aba40a0cdf1f5a02f27be9f665d639ea809f79e6b37349d88b8ae9d5b548d9c2db8489a6fb15599a889eb988a940b96d0746a96bfd52d95f6170295cf9faa95beaa3695a5e4029575775e93ed392e936e5d7d92e93b1e92e0a5cc
  | 8, 5 => 0xe9d0a27fe9b0e5b2e98d012ee90c618ae7a23e5ee682d354e60659a2e548998ee42de242e39c45fae1b418c1e04b7191e02ff8c6dfdc66f4df3041e7def13f23dec9a6b6dd4e61d9dcdb46dbdb22e5a3da1a38e2d9ce1a0cd8a178c2d85ec19bd7202886d5785759d3803890d3360f72d2e7ae7fd2cc32a8d170931fd12c9509d0a58c92d0a04b2cd037d80ccf539ec1ce88a557cd087d4bccaea0ebcbf8a2e1cb56f0a8caea6e3dcad798a1ca247a61c8d4d1d4c7b2b977c749d4ecc6961c3bc5d12534c3c94e1ec32161ebc319c056c2f82f95c28895cfc2838668c25b793ec23db30dc13ca045c0b1d38bc0847af0bffa6377bf932072bf5373f7bf203be4
  | 8, 6 => 0xff4ee851ff42f187ff1600c5fdae81a5fbb7c077fbb07c3ffba678c4faea3f8cfad91c3efa8ae9a3fa551912fa15893bf9cf5244f98822def9305a69f83aaf27f6ba45b7f65a6128f6288c93f60d202bf5fca222f589f083f50052a3f4ea3e47f4d53b27f4985f28f4062968f3b5d1abf3481209f27bd459f11ca230f110d2ecf0cb414af09436cef08bbb4af023cf4befced22eee40ed3beda38237ed407379eb937f53eb2abf7bea6b2033ea52f08f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x60081400406002020000280080c00406002020000060081400405802050010180080c0040580204c010280080b0040980204c0102600814004058020500101600814004058020500101
  | 7, 0 => 0x80001400004000000000080000c00002000056008100000c00000000010000100000800000000010000000000c00002000060000180001800004000040000300000c0000400000000020000140000600003
  | 7, 1 => 0x10000040000600004000008000080000200002000018000040000c000050000200001800004000030000200000800006000030000280001800002000010000280000c0000700101000008000040000c00001
  | 7, 2 => 0x18000180000a0000500001b004080000200000000010000140000c000010000180000d80204000030000080000c000020000200001800010000060000300001000008000080000400002c004040000600003
  | 7, 3 => 0x200000c00002000040000180000e00202000000000000000c00006c0102000000000000000a000060000300000c0000600006000028000040000c00003600810000000000c000060000300000c0000800003
  | 7, 4 => 0x100000c0000400004000000000100000a00001000028000180000a00001000024004040000200003000028000040000a00000000018000180000c000030000180000c0000200004000030000040000400006
  | 7, 5 => 0x28000040000600004000020000100000600006000018000100000c00005000020000140000600001000010000080000200004000034004040000c00002000018000040000cc0102000030000100000600001
  | 7, 6 => 0x80000400006000030000180001000002000056008100001400008000060000100000800008000050000200001000002000020000100000c0000c000060000180001800002000020000080000c0000400001
  | 7, 7 => 0x18000140000c000010000100000c0000a000060000200001800000000030000300000c0000c00006800808000040000c00004000018000100000200004000010000180000c00002000008000180000600004
  | 7, 8 => 0x40000600006600810000100000a000050000300000400006000040000080000c0000700101800808000080000200002000020000040000c0000100000c004040000400001000020000018020400003
  | 7, 9 => 0x28000040000c000010000080000c0000400004000023004080000600000000008000000000600002000010000080000000002000018000040000c00005000008000140000600004000008000040000800003
  | 7, 10 => 0x10000180000c00006000020000180000600002000018000040000700101000008000040000d001010000200001400000000030000080001800000000000000180000c0000a00002000028000100000200001
  | 7, 11 => 0x30000180000a0000000001800000000020000300000000018000060000400001c0040400004000060000100000800002000060000200000400000000040000180000c0000100101000008000140000800000
  | 7, 12 => 0x80000c0000300101000028000080000800003000010000080000200003000028000140000000000000020000040000700101000030000040000c00003000000000000000c00003000008000000000300101
  | 7, 13 => 0x2000014000000000300000800000000040000600001c0040400008000030000280000c00002000020000080001800006000060000180001000008000060000180000c00000c0102000010000040000400000
  | 7, 14 => 0x100000800002000010000280000c0000800003000008000040000800001000020000180000200003000010000180000600003000028000080000800003000028000140000c00004000008000140000600004
  | 7, 15 => 0x160020200006800808000140000c00003000008000100000400001000008000040000400002000020000040000a00004000008000080000200006800808000180000000004
  | 8, 0 => 0x18000180000600001000018000040000c00005000028000180000000001000020000180000c000010000000001800000000010000200000c0000c00001000010000040000600006000030000140000600003
  | 8, 1 => 0x300000400002000000000100001000002000010000080000c0000000005000020000140000400006000018000040000600000000008000140000600003000020000040000c00001000030000100000c00006
  | 8, 2 => 0x80000400008000020000300000c00006000020000100000c00006000060000280000c0000800004000008000040000800003000008000000000800005000018000040000200005000018000080000600004
  | 8, 3 => 0x80000c0000c00001000018000000000200005000028000140000c00003000008000100000600002000008000140000c00003000030000100000200001000030000100000c00001000020000100000200002
  | 8, 4 => 0x8000140000600006000000000100000a00005000010000140000600004000010000140000200005000018000000000400004000000000180000400002000030000000000600006000008000180000c00002
  | 8, 5 => 0x8000100000a000030000080000400006000040000080001000000000040000200000400006000020000000000400006000000000300001000006000040000180001000004000040000200000c0000a00006
  | 8, 6 => 0x140000600005000018000040000a000040000300000c0000600001000020000180000c000030000300000c00004000050000280000c0000200003000008000100000000005000028000140000400006
  | 8, 7 => 0x800006000060000100000c0000c000000000280000800006000050000280000400008000060000100000c0000800003000008000000000400003000018000180000800004000000000000000600006
  | 8, 8 => 0x10000000000a000020000080001000002000050000300000c00000000040000080001800002000060000100001800008000010000080000c0000000004000018000100000c00004000030000000000600000
  | 8, 9 => 0x80000c0000400001000020000100000c00002000020000100000c000030000000001800002000010000280001400008000030000180000c0000200003000008000040000800003000008000140000a00006
  | 8, 10 => 0x28000040000600003000020000180000200006000028000040000600005000018000180000a00003000008000040000200003000028000180000600005000030000100000a00006000008000180000200003
  | 8, 11 => 0x80001400008000040000100001800004000020000100001000008000030000200001000000000030000280001800004000000000300000c0000600006000008000040000c00001000028000180000a00006
  | 8, 12 => 0x300001800008000010000200001000006000060000100000800000000050000180000400006000030000300000c0000c00003000008000140000600003000008000140000200006000030000080000600003
  | 8, 13 => 0x30000100000200000000010000180000400005000030000180000800004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 5 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 90 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 90 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 783 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 768 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 783 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 801 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 800 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 801 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))))) (range_split (range_split (range_split (range_split z8_400 (range_split z8_416 z8_432)) (range_split z8_448 (range_split z8_464 z8_480))) (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split (range_split z8_544 z8_560) (range_split z8_576 z8_592)))) (range_split (range_split (range_split z8_608 (range_split z8_624 z8_640)) (range_split z8_656 (range_split z8_672 z8_688))) (range_split (range_split z8_704 (range_split z8_720 z8_736)) (range_split (range_split z8_752 z8_768) (range_split z8_784 z8_800))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 59 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 59 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340277154262438293910873667510353264640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_100310__k11_aux

theorem PEqualNP.Outside.V_meta_100310__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262438293910873667510353264640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262438293910873667510353264640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100310__k11_aux.upper, PEqualNP.Outside.V_meta_100310__k11_aux.lower⟩
