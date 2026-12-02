import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128963__k11_aux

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

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xf0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xff0ff000ff0ff000ff0ff000ff0ff000ff0ff000ff0ff000ff0ff000ff0ff000
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xaaaaffffaaaa0000aaaaffffaaaa0000aaaaffffaaaa0000aaaaffffaaaa
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xccccccccffff0000ccccccccffff0000ccccccccffff0000ccccccccffff0000
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xcfcfaaaacfcfaaaacfcfaaaacfcfaaaacfcfaaaacfcfaaaacfcfaaaacfcfaaaa
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5f0ffaaa5f0ffaaa5f0ffaaa5f0ffaaa5f0ffaaa5f0ffaaa5f0ffaaa5f0ffaaa
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xffcff000ffcff000ffcff000ffcff000ffcff000ffcff000ffcff000ffcff000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xcccceeeeffffaaaacccceeeeffffaaaacccceeeeffffaaaacccceeeeffffaaaa
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xaaaa0f0faaaa0000aaaa0f0faaaa0000aaaa0f0faaaa0000aaaa0f0faaaa
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xcccccccccfcf0000cccccccccfcf0000cccccccccfcf0000cccccccccfcf0000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf000f000ff0ff000f000f000ff0ff000f000f000ff0ff000f000f000ff0ff000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xdfcffaaadfcffaaadfcffaaadfcffaaadfcffaaadfcffaaadfcffaaadfcffaaa
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xcccceeeecfcfaaaacccceeeecfcfaaaacccceeeecfcfaaaacccceeeecfcfaaaa
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5000faaa5f0ffaaa5000faaa5f0ffaaa5000faaa5f0ffaaa5000faaa5f0ffaaa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcccfcccffcff000fcccfcccffcff000fcccfcccffcff000fcccfcccffcff000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xdcccfeeedfcffaaadcccfeeedfcffaaadcccfeeedfcffaaadcccfeeedfcffaaa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_21
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (4, 5), (21, 5), (20, 16), (21, 17)]
def r1sG : List Nat := [0, 0, 4, 21, 20, 21]
def r2sG : List Nat := [1, 16, 5, 5, 16, 17]
def mpG : Nat := 0x3f
def pool6G : List Nat := [23180290883841]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000c000c220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38f28
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3232d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 4 := S_21.noCircuit

namespace S_28
def pairsG : List (Nat × Nat) := [(0, 16), (4, 12), (8, 12), (8, 24), (20, 16), (20, 28)]
def r1sG : List Nat := [0, 4, 8, 8, 20, 20]
def r2sG : List Nat := [16, 12, 12, 24, 16, 28]
def mpG : Nat := 0x3f
def pool6G : List Nat := [22076468498448]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000220022010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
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

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 4 := S_28.noCircuit

def isoMv_49 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_49 : Lower dom_49 roots_49 goal_49 4 :=
  lower_iso isoMv_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21

def isoMv_50 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_50 : Lower dom_50 roots_50 goal_50 4 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 20, 22)] (by decide +kernel) (by decide +kernel) low_21

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (4, 5), (4, 12), (21, 5), (8, 9), (8, 12), (8, 24), (29, 13), (20, 16), (21, 17), (20, 28), (29, 25), (29, 28)]
def r1sG : List Nat := [0, 0, 4, 4, 21, 8, 8, 8, 29, 20, 21, 20, 29, 29]
def r2sG : List Nat := [1, 16, 5, 12, 5, 9, 12, 24, 13, 16, 17, 28, 25, 28]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [32010877862145]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 22
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf44a9fd6eda2b1e5ec73bb34e2ea7789d9eee153d7bc89c9b5efa0daade290bda9cce3cba89ed4e6a5fc9022a4e6fa879fa33eb09699e086680871b362a03cb357a08a914fe4749b4ea4f45b46e8de652d9855e71fed7986
  | 5, 0 => 0xdc9a0b92d7564fbba05e836f95e373678ff03746872b0d7a865805667f3a6b597e9bef7074bc402664e0fdab57a08a914ea4f45b43d60cad11a1f25e0a23838c
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc00030303030444444440330033cc00cc0222222220c0c0c0c0003333
  | 0, 1 => 0xc0c0c0033033303c888c8880300030c0c000030203020c000c0033223322
  | 0, 2 => 0xcccccc033303330c8c8c8cb3332222004400473333030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3b84143088043b4c24198a043984c438824438ca143ad22439942439925419840441840438c4143a0414398a44188204
  | 4, 0, 1 => 0x3985143b8c2480d6243244043a441438de24
  | 5, 0, 0 => 0x1cc22200e33152a71984a7a0cc2538e66129c6610540719849238cc2501d061240e33094e33080a019840401c620a1c6658940732448740cc25
  | 6, 0, 0 => 0x38cc24
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc43f1c2bbce1fc783510038c0ef
  | 0, 1 => 0xfc431e3d440e1cfc43510c4035f0
  | 0, 2 => 0xffc3ffcfc73f10283ff1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa0a95cab28617e7a15355a8c17d
  | 0, 1 => 0xa523febf5f4014a00295ca523dfd
  | 0, 2 => 0xffab9fcf5f7fb7080bfde
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
  | 4 => 16
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xecbbbbbee8a74740dc9a0b92da8a0e89d7564fbbcf9a39c5c2bd6baeb25d3a2c8a321c1e865805667e9bef707933d4db7184a9af1ac68ac7159ce3aa11a1f25e
  | 5, 0 => 0xdf04d5e29d29867a9655067c8c6034cc6b7d44eb68219fae2e4aa4b6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xf285
  | 5, 0 => 0x26
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 1 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 22 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 20, 22)] (by decide +kernel) (by decide +kernel) low_28

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (2, 3), (2, 18), (2, 34), (48, 16), (49, 17), (32, 33), (32, 34), (49, 33), (48, 50), (49, 51)]
def r1sG : List Nat := [0, 0, 2, 2, 2, 48, 49, 32, 32, 49, 48, 49]
def r2sG : List Nat := [1, 16, 3, 18, 34, 16, 17, 33, 34, 33, 50, 51]
def mpG : Nat := 0xfff
def pool6G : List Nat := [54087345307905]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc3cd03a5da721134213af59
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000ff000a000f000af0000000f0000f000f00000000c000c000c000ca000a000a000a0000f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x88e476246884
  | 5, 0, 0 => 0x7114
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fe60e60fe001ca4019f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6feefc6af90d1cac5395
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9e9958d133c1537129c5ac2a23682363
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 6 := S_51.noCircuit

theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30003000300030, 16, 20)] (by decide +kernel) (by decide +kernel) low_49

theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000500050, 16, 20)] (by decide +kernel) (by decide +kernel) low_50

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111111100000000, 16, 48)] (by decide +kernel) (by decide +kernel) low_28

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (2, 3), (2, 18), (4, 5), (4, 12), (21, 5), (6, 7), (6, 14), (6, 22), (8, 9), (8, 12), (8, 24), (10, 11), (10, 14), (10, 26), (29, 13), (20, 16), (21, 17), (20, 22), (20, 28), (21, 23), (29, 25), (29, 28), (29, 31)]
def r1sG : List Nat := [0, 0, 2, 2, 4, 4, 21, 6, 6, 6, 8, 8, 8, 10, 10, 10, 29, 20, 21, 20, 20, 21, 29, 29, 29]
def r2sG : List Nat := [1, 16, 3, 18, 5, 12, 5, 7, 14, 22, 9, 12, 24, 11, 14, 26, 13, 16, 17, 22, 28, 23, 25, 28, 31]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [32010877862145]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 20
  | 5 => 208
  | 6 => 195
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfedf6901fb4bc04aee08a237e4251acac2b00334bbe92f37aed4343c9507132588fe8cec88bf988687a652c07a1ccbc365c6e9d25902faa1533477f64ece41ff49c3eb092367abcf0b75d829080a0a08
  | 5, 0 => 0x41bbc4a9403015f93f73e6823d61efc53cf59b80392b0e6a38371bee37d7a2aa378c1b0b3756f543373ed04d35a0f1f1351ef3d43311365a32dd3ee93248e3cb316b436a312f9e052eab00632dd2e7f32da2906d2ceb82292c183f882aab7433281f88c126d5d4e526b5479224b073f4249b183d247cc0eb228c595720a768e81fb5ca211f672c4e1bae10a41b8521741ae126f51a7bbb521a166b8119e10bec1823ef8b153273ac137692ce12fac5c612eb204712b86151127d487911f700f711031c000fa97ca70caec5ce093ec4be090bf6f308f9d47208d8769f08beeedb088bed700776a8b90692f04e05952dcf029481ac0293c011025dc5c70174bb57
  | 5, 1 => 0x95c0f2b295a5cc9d903955ea8eb0f2a08e546c498b7113fb8afe87528acfdfff887bbff388260a2184db6456842e50c9842d2a0f82585bed81e313a28070fc6a7e3570eb7de578b17977217378857e8375611ce674391d2873b0c00f72fdbff86f23e7886d3267f56c1540406a2972986a0addb068db4b50671f8e17669adbbf65df473e623a5b1f615b868a5f3625995d14779d5d13b6025b0f668c5afe6e375abe661d5902faa158f770b155d4bf9c55b3a445554f6acd550d7fce51e7c38650229e764fd7d7484faf070a4df92f054c9edd784c06f15e4a72542849e7cbaf49a89f2448550b054589261b45103861437f8617435fc70c428d989c41c8efa7
  | 5, 2 => 0xeb52968de9a4b474e46cd8a6e2bccf06deed7345deae46bade18a5dddcd6ff52dcbeda5cda15dff7d957d702d8656ea2d3f9f4f4d3229a7cd26d0cbad2179f21d1953429d02b7e42ce063bcbcde5609bccf0f714cc1e6727caef1260c80ed007c5c378a6c4e7365dc41e0c58c36bcc95c1da0eadc059c654bdda1765bc790777bab27dbbba1b872db9b61b8ab8f3876fb755b5f7b59c7568b5213178b0b0bd70b054b58daf81fc54af1c1317ae8c0102acc34811a708d8e7a6f4c566a646d908a46ad70ea322ef55a28e8f6fa1a53fbca09b4a5b9fdbc5ae9ed2255d9bc5ed9b9a4824e29a0787bf981c950b980470159791ed7c97821777966691b9964c713d
  | 5, 3 => 0xffea9236ff279f43fd0e8560f8578d44f83a821df6f65b19f50f1fd4f489cb05f3c2a8baf376185df36b039df34d364ef022270dee25eacbedf07f29ec1085fe
  | 6, 0 => 0x5cba21e25c34cd135c2e13b05b4f406c58c267945865448156832b8c556b85ef5171b7b94f6731104e94281c4c6898454c67d2ee4c17dab449a89f2449a52f4247f6507146261df444686d6243932059435fc70c4188c1e53fd137863f4a3df73d11f78b3c94afaa39c2a12f38dfb905359062a932a2f01d2e71161b2e0794482cde55712ca7a2c42c50a23e27bebc3025bdec562515df9724daf21d24b073f42200a8ef21c6893b205f4d0c1e50a10f1e2ba0b81d3eae291ceeb5ef1b4f0df7199f3940162a946a151f252713737d60105d54730f7cf7a40f7afd400cb5dee50a9c9a5a0a8a4f0e0974d4bb090f69180752e6ef07433e02042f0bce028c45e6
  | 6, 1 => 0xa973f1b5a8c42078a892e44ea7f9f41fa2514dada23928b7a18c6593a09b4a5ba096d74e9ee863539eb86ca49e13164a9d7cd1db9d5a4f729d4bf3ff99c05aac989ce8d797d8addb95a5cc9d92b47f7091223d359069c14a8f9570a78c461a4b8bf7695e8a6184b887cc21bc863508a88508766b839f2b3c82dce69480abcf998072504d802ccc167f95d5887f5cbff07e6dd5ca7de578b17d2e058d7a9622557a04c1c1776eabe0770f4e3f764585d575d4341274cfc06a74064f5d736c0bfb7308fdf96f367d346e312aad6c6f13c16be43cfb6add4a646964aec26808ddca66bb1336648bc13a63f4caac62446dd561b03f6d6009783e5f84236f5d0a1a1c
  | 6, 2 => 0xfed8b612fe96cb13fdf2ee4ffb6ff64ffab66673f9818a2df7af5776f62828bdf4e7e3c8f414322bf2d7842af1e8a254eea19148ee9983a6ed2257f0ec4ef7f4ec16e3e1eba23326eb523aece8d692d6e67ee6c5e5514195e2fca8e6e214b9b9e05b7550de666465dc45315ad8f0e129d8344ba8d55cb1a2d523cb02d4876499d36f260fce52c4face060c30cba2ea2cca5afc2cc9b67325c80ed007c80e0e6cc5375be9c4ba6a74c24ebdf3c13b0927bffc0f12bf55ea1abc0693bebaa62ab4ba896e2fb74dab72b6ae09a1b61e7e95b58372c9b331484eb1391e7caf59c7e4af58523badfc96a0ade2fa2facc34811ac6dc52bac6d0390a9e72701a99b710c
  | 6, 3 => 0xffbd0d8effae031bff95238a
  | 7, 0 => 0xea902df2e269044ad5d7a2ceceef2316b98e8086b762f0afb41bdfa3aacb8ff0a78f08148fd54a87723d966c62f72036599be9b2569c8b90564c935634b0cb8f2c3561912583c69921a8620b14e17f6b09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000f0a0f0a0cfcfcfcfaaaaaaaaff00ff00f0f0f0f0ccccccccaaaa5555
  | 0, 1 => 0xcfcfffffffff0f0fff0000ffff00f00055555555cfcf0000f000f000cfcfcccc
  | 0, 2 => 0xfffff00ff00faa55aa550fff0ffffaaafaaaf0f00f0ffa00fa00cccfcccf
  | 0, 3 => 0xffaaffaaf0f0f0a0ffa0ffa00f0f0f0ff0f0ffff0000f0f00f0ff0f0a5a5a5a5
  | 0, 4 => 0xccccffffffaaff00ffffff00ff000000aa00aa000055005500ff00fffaaaf000
  | 0, 5 => 0xaaaa0000ff0fff0ffafafafaa0a0a0a0fff0fff0aaffaaaafffff0f0f0f00000
  | 0, 6 => 0xf0f0fafaccccccff0f0f0000ccccddddccccfcfc0f000f0055005500ffffaaaa
  | 0, 7 => 0xddccddcccccccfcfaaffaafff0f0f000ffff0a0aafafafaf00005555ffaaf0a0
  | 0, 8 => 0xf0f0a0a0fffafffaaaaafffffff0ff00ff00ffaacececece00f000f00f0fffff
  | 0, 9 => 0xfffff000afafaaaaa0f0a0f0f0a0f000000f000f00ff00f0ffaafaaa05050505
  | 0, 10 => 0x55505550f0f0fffff0aff0aff00ffff0000ff0000000f0f0f5f0f5fff05ff05
  | 0, 11 => 0xf000ff000f0f0f00ffafffafffaa0000a0a0aaaafff00000aa00aaaac0c0f0f0
  | 0, 12 => 0xfffffafaff00ff0fccccffccaafaaafa00500050ff0fff000000aaaacfcccfcc
  | 0, 13 => 0xffffffffaacccceeee005500ff0a0a0a0a00fa00fa50005000f0f0f0ff
  | 0, 14 => 0xaa00aafaf0faf0ffffa0a0fffffff05050505000ff0000005f005fcdcdcdcd
  | 0, 15 => 0xfafaaaaafafaf0f0ffaaaaaafafa0000fff0f0f0ffffaa0055550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe0809540e1421440e4c2844064808440e4428440e2480440e2478441c0c50441a0808440e2428440e3028440e2428b40e2450440e2440440e18284406080804
  | 4, 0, 1 => 0x60421940e0c0984121421740e580844
  | 5, 0, 0 => 0xe080aa42a1c0842871548c50042283049c59754c080842ea1cf820a1152a40210e28704051a250e1421c42a1c188087143a0040422873e7808450e4c08438a1ce810871419b0210d28c04042175
  | 5, 0, 1 => 0xe0c13608a08084625d43890211aa870609a0450e0459c42a1c106022d438304cc229f049c21750e0c28464a0808b625d580302bce28706b428455c0421c2ea1d69102b154a81204228756180845
  | 5, 0, 2 => 0x760c08438a1c1821e1143a812045a87062821c53e080a32ea1c1857411580212057a82021111750e4c10158a1d7020a11418202bdca870418084506b40ac2eac1409021143b8040422836e042175
  | 5, 0, 3 => 0x86080842ea1c1c208714382022e0a87062428450e2408480a1d702022d4707061422870609f8b50e0c13e08a080bd085d48820210ba83780421750eb430108a1c628021143830a2ce28706088045
  | 5, 0, 4 => 0xf2410108a9523c0211438302b242834e10e1750f1c48108a3818108d543c60c042287049c22150e0808482a0c1278a11438304055287362408450e7c28438a1d702021143c4120422890210e175
  | 5, 0, 5 => 0xe080849aa1c602022d43ae0a10e2870c0421c526080842ea74101085d43ad02b10a87053008450e080bd44a003890a1103ae021192873e0459c50e0848508a1d589022d438902125a87040424a5
  | 5, 0, 6 => 0xeb848108a1d701087141a8021292870404251504045a12ea1c1824e2d43ae022ce28748f008450f4010108b3c1a8021143bc02110a820210a175600c12708a1c8a80211438304067282129c2175
  | 5, 0, 7 => 0xf6848108a1c101088943890a10e28726a00845521c18508a1c101168941820364baa950042215060ac042ea1c101095d439f049c22870210e4150e0c084acac038202c543d50210e2d404042535
  | 5, 0, 8 => 0x60080af42a1c13f16c54389022ce287060671c50e0de0108a1c181097943dd0404228750042145601c1017aa96e020211438202f45a87220808b506082842ea0c101b65d438378045a8726080af5
  | 5, 0, 9 => 0xe045b138a0421c425d41060210ba87069c21c50e08084c6a1f1020211548350045a8304062e153e0808b2ea1c1e0087141826610ba874c0421c50e2408438a1cfbc0211438c0210e282be042175
  | 5, 0, 10 => 0xe084a708a1c084388943820a110aa8120421750e0c10808a1f30202114382022ca28726080845527d40108a1c084627152a404045aa906042405060b2842eb3d4090211439304045a8704072045
  | 5, 0, 11 => 0xea030108a1c10109a941811670ba875a240ac5049c2212ea08084825d4382022f4a8702f421c50e4408438a6c481085d43dd0210e2ae040421750e0f40108a1cf8146717383500422830a10e175
  | 5, 0, 12 => 0xe08084e2a1c19e02114109022cba87060828b50e0c17008a9010109bd4f810870baab120421750ef048108a1c182b011775c04042287060850450f8808438a0c16d085d4382021362870605d6b5
  | 6, 0, 0 => 0x601c18202b1838304045f360e0808443c98003049c21750e0d2010871839f041808460eacf820211980704240846dc1cf8202118382120420b60e0c08438858383041808460e0c10108e5800212042175dc1c1820211800706082845
  | 6, 0, 1 => 0x6080c5085d980706080a364a1c1bc021183ae06080846e81c182021180070210e21506080845e5d8007041808450e0d682022d83820210e2160e0c10109cd81820210be160f5018202118383502408460e0d401087180073e0808b5
  | 6, 0, 2 => 0xf18f82021183830405d0460e7c181087183ab060421c6001d702021143c6060808464a0c101085d83da06080846001c18508715483040421760e0c10508718007502408450e094090211839f5a0808460e08084425d838304042416
  | 6, 0, 3 => 0xe7c101087183ab042408460e0c0845871838202117a160e0c101165d83a606080846ea1c1820211a787060808461c1c18202118007060459c5600c101085d8182021059760e0c109022d8383040459c6001c1010905438304042726
  | 6, 0, 4 => 0x521c10108858383021119c6521c1a802118007180808450e0c08438c981a4040421760e7c101085d8007042408b50e0d6810871838304045b160608084425d83ae060421c60e0c101094980073e0421c5001d5890211439f04240846
  | 6, 0, 5 => 0xe7c1010889800704045b150008084425d43ad04240846001c1824e1140075c0421c54a1d202021183ae040421c60e0c10108898182500421760e0808443dd9287040422160e0fb0202118382120422c6001d302021141820210b9a6
  | 6, 0, 6 => 0x1cf82028d438304062846001c10108897c87060808460e0c4810871838304042786001c1ad02b143835a080ac61c1c1810871800704042315601c18202bd838304045f86601c1010885819b040421760e080841685838302e821c6
  | 6, 0, 7 => 0xe0848108718383f60808469e1c1090211839fb8080846001c1017a114007220808450f701820211800706f008454a1c182022d8f83040421760e0c08439ad9583040421760e0c084385d9487060808b60e0c13c021183fa06080846
  | 6, 0, 8 => 0x7c101085d4383fa0808460608084585d8382120421760ff01820211aa03040421764a1cf8202119807060808b60eb4882021194873e0808460e0940108858007120421c50e0c9820211839d06080846000c101165d41820210bd36
  | 6, 0, 9 => 0xe0c10109bd802548080845600c12802118383480808b60e0c0845e71818202111976001c982021140073a0808450e0c10108d5838304045a160e0c127085d81ad04042176601cf820211802906a00845520c1280211b38706080846
  | 6, 0, 10 => 0xf1018202118182120421760608084385d839f04a008460e0c10109019287060421c60e0848108bd9487060421c6001c10116854383040421a60e7d2020211803006080af50e0c128022d839f04042216001c101085143ab04042216
  | 6, 0, 11 => 0xeac182022d8383040424b64a1c10902118383fc080846521c1090211838202110c160eb410108858383051c0846521c60202119807060421c60e0d6a802118383021059c6000c084385d4383360808460e080845885838304042486
  | 6, 0, 12 => 0x3830210e3560e7c182022d839304240846
  | 7, 0, 0 => 0xc101085d528706080846521c18202118383040422f6001c1090211438304042176001c18108714383042408460e0c10108718383040422360e0d682021180073e0808450e0c10108b18007060808b50e7c182021183ab06080846
  | 7, 0, 1 => 0x1c1010885438304a008460e0d2020211838304042216601c18202118383040420b6
  | 8, 0, 0 => 0x706080845
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff8020794010001ff1fe50040e0fe007fc0fc001c719e5ffff
  | 0, 1 => 0x7fdfffff13f82077fc100000d7fdf800000382000000e38c
  | 0, 2 => 0x7fdff04003fb6077e3efffff280207fff13f82000000e38f
  | 0, 3 => 0xf2fe207fc0103cbf88000fc0fffffff8000ec0000761e5fc4f
  | 0, 4 => 0x7fdff97f103fff881c10000e080000680efc7c07ffe50040
  | 0, 5 => 0xf28020707f03ffe07e1e50040fffff87fc0103fe07e1ff0040
  | 0, 6 => 0xff81f80038efc00000000ffbf0071de003f00001f801ff0040
  | 0, 7 => 0x7fc6003fe3ffe07ffff0040ff8020797f13c01ff7fe50040
  | 0, 8 => 0xff80207ffffc3cbfffffffc40e0fe000038e307c07e000ffbf
  | 0, 9 => 0xff80207940103fe07e1e500400000078f80fc3ca008000fc0f
  | 0, 10 => 0xd7fdf803feff83f801c1ffbf007e00003f03c35ff7fc1fc0f
  | 0, 11 => 0xe0fe00003f003cbf89fe50040f280207fc01038200000003b0
  | 0, 12 => 0xff81f8707f03c01ff19ff03f00d01d8707f00000000000ff8c
  | 0, 13 => 0x1dfffff10001c7181a03bf0000000f80fc0000001ff03ff
  | 0, 14 => 0x1200207fc0fc3fe0081fffff00d01d80f8010034077e00ff8f
  | 0, 15 => 0x7fc0103fe07e1e50040ff80207fc0fc3fe00801a0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff49056c527c2ddef1f6524d5e8fe906e52fc251c719644920
  | 0, 1 => 0xb7ffffffad83fa121abd1d9204d6d955ba482b2292416ef38e
  | 0, 2 => 0xb6fae5d24be964c146eb6dffab6faee09817a2da412ee38f
  | 0, 3 => 0xfafefaee52fc3e3fbe046b40fdcb7fa80527c08fb3f52390da
  | 0, 4 => 0x94f7fefd7f483fffe55d09000a0920002808285c05bff54920
  | 0, 5 => 0xb2000075ff4bffadfeb2100d0fcfff85bc9b7fffb7f5b80200
  | 0, 6 => 0xdcb7faca38f748d201528ebac94f5fe102d00121b241ffb6df
  | 0, 7 => 0xdc7dd64a39e36de4dbfb94b20ff5b07d9ed37c009241f5d9f0
  | 0, 8 => 0xdc81687f7ffd6cadbebf9ff20e8fefadb39e345005a047fdff
  | 0, 9 => 0xffed9559ed37e5205a1b149200300078b80b6bebfbea02900a
  | 0, 10 => 0x5490511ad37fabfa4bd1fdf500b69000090149d6c1fd3fd2a
  | 0, 11 => 0xc8b69011ad02beffbfff4900090926afe248028249ab294bf0
  | 0, 12 => 0xfffffff47f49653df596d26d504010075ff4a80249ab68f78c
  | 0, 13 => 0x6affffffe53cfba0a02df2212028b00b55209241b94bf5
  | 0, 14 => 0x12006afe5bfc3ff25b5fffffa4c25900b808281c041f2af38e
  | 0, 15 => 0x7f49b57fa97e1f5b4d5fe01007e76fc3ff6c149a920a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 127 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 127 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 127 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 127 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 258
  | 6 => 244
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc1691e7935d0428c
  | 5, 0 => 0x3babeeaa3b27f2453a8e0deb388d470638540fd8384df76137be540737b700d3377fa5fb371a3a58364724a536348a503606a3fc35eb5fdb33752c4332f3ca58317ffe712f8df08d2f4a446f2e274e6d2de0f8792db8d45b2c277aa828568412282dcdac2583c699254918ad251a9bf724903f0c2061284f202a09151f16380d1e349fa71dbbc0c31d85073f1a6279dc19ad0466196ece0518afffba182aa38917ac2d6f17a54eba15ef2deb15d708f514e17f6b1461385114392a9913d122c013737d6011bd14fd114131720ed42a0a0e34c38e0c3ac9150943acdb07c2c1bc07885c5b03bef123033350e5028c45e6027c6fe101c9ca6f010b57ac00225fdb
  | 5, 1 => 0x7f9caa847ed8da257e6dd5ca7cd6ad037b7de2717ae11e407a72a42e78ff333e78f2baf97777e7377777156574064f5d72aa997a72733ea2723d966c71ede9d3712822f7703516b16efa63566c6f13c16af269be6a13a2326a0382f469d196bb6891d0b865f5b04764e4735c623f71866208524c61d0f774611b08246085dbc95c3d6f005c1265885b8df9dd5adeeb925a7278f85a5a5402599be9b258bc75a655c98d7053f9558e50be142250a6630e5051f0284dc6f7e84c8ec1674b497f6949ac97fc49a10af348fdad4348c1ab4048795b6a47b69bf245ace20f44a911dd4391681342ec4d234282b00341f0a5384058e7103facc3b93d11f78b3bacb045
  | 5, 2 => 0xbdd955cabd467f62bc50ed65bb08f1e9b7a3286bb6fda74ab4bb1411b4a2ef1bb41bdfa3b3b4cd9db30510bfad57a7f7ac7d9943ab287fcdab06af3baaa6aefbaa66aabba80f9301a7680dc9a6c2bc93a63a8704a5781b63a5404610a2f9515ba2514dada23928b7a1ff370ba0330c009fa1fb179d6c43149ccb4b1c9a9335b598b3bfd5987ca09b984e54329785e30f9602ff3395debbc49518b87d951290bb92f89cf09296927a91ff9bec91120c74904f3f158eecee358ea5022f8e565b6f8d44f64d8c4efcb68c29befa8a6184b889ebadcc88c0f0ca8673f045867015c1847e490383511de182c5d60e82a52fae802ffb52802f39b7802ccc1680155942
  | 5, 3 => 0xfdff64f6fb80f257faf7c734f9b4d14ff5f8dfbcf3caac54f333b5c6f2c53bb4f18358eff100e450f0370f67efe49328ef211502eb5aa78deacebf92ea9c6019ea902df2e84d5e7fe7f1abcde7a42f9be78d9166e7647d99e4709df9e38b75d6e0bc8b5ee00cf3ffdf5e6fb5dd370ae2dcd19f3fdc2c6b03dbb21419dba6be08da78966bda77d4d0d96d9faad9652b0ad7376358d523cb02d4b26b4fd3e09163d3a7587cd3703942d32203add2ac9724d1bfb07ecfbd835ccea64309cdf91d87cd411603ccf33493cc567a57cc4ae8cdc956dd3ac80e0e6cc7ce52e1c7a14220c685a607c48378e5c305114ec2b26538c26a5805bf64694dbf2d0e75bde1f2ca
  | 5, 4 => 0xffc03c01fe31e2dc
  | 6, 0 => 0x3e9f27f53e49a4933c81e8353b1e5a1b37ed8cfd36c6fe853623390134868e873414ebf13412286f32d3405c3216e1eb315e8b5630b117c62fe39c9c2f7dd14f2d2c60c42c4f21532bf9d69a2b00d0ed2a7c12ed2a5ec1b729bbdef928ff012d2815f09727b9bfe1274b45cf269d4de22497746b2311a02022ae3d5a221681751f16380d1e69702e1e2551cb1c4c82211c27b8bd1b7735181b578f6c1b2ce8521b184b811986eab11773a9691708a92515fb06b41495c9761463a74f13f52d3d13c78a9613195c25129dfe4511bd14fd0ebdb6db0e6dbea10df3a9c50caa1e8508669b7e055409fa0550d33f03732ac503254368019d2ee6002ac174001d64ce
  | 6, 1 => 0x8033d1dc7f162ddf7d809bfb7cfbddfb7cab4ef27b72526d792f1bf878b3a66d78a547bc778f0ba975ff193a7560e69a7529471773571db571afabd17151443e712a8d656f92c96d6f841bfa6ec079dc6d5a53076c3d0aee6c05b0166b17bd386ad94e756aba946b69478eab690651f468b659ba65d90366656abff26432baff62f7203662ecbb3b62c36fa260815a696029e0ea6011f9b35fb0335f5e2e0e305c529d945ab570fb5aa3dacd58e6f25c58af978457f58c9057647bd9564c93565606e48855e50f0854b1cb1253b9c923522a38b650ce08e54bb75dea4ad7f59e4975830c47f675d247dfadaf471a91f345eb01f843e31893428d03543f1826db
  | 6, 2 => 0xc9ea7394c9ccb713c685a607c459b9f3c203e708c1ba8ce1c12e99ffbeb7bba7bdd07f3bbd355654bce62531ba91efa4b9f8ce78b9e3b15eb9ac9224b982c026b7f6a156b762f0afb53566ecb49b635db32f8d75b2b1ba1eb066581eaf19960badcb392cab95585aaac2f11ea86bf23ea84eabcda7b7f99da43b2752a2b1593da25fa3a0a23f10eba15198b3a1454acb9fd341cf9f9ebb499f5f58909db708499a8a2f95992ad4619921a6d79642d9139546424994580ad7941bf3619398e02492967d7790b3b74b8f5b40ab8df8ce198d14c11b894af979887f5fa987d829ee87adece68765ed6c87104e6186b042d186981ddb85cb8e4585a091e584a75cd0
  | 6, 3 => 0xfe66fc6bfcf9f456fa9d9133f93d6d4cf85151b8f51082ecf4d2caaef2c3a399f16c2f4cf1063df3f0f4f725ef362d54ee3af611edc02e78ecfb3426ecd1f6daec5232c0eba9b53bea70d81cea5995a1ea0d2eb2e9a3dbc4e8416932e6a1530fe5db76aae5c07ab4e4c561d7e4568cdce4063d6fe158e97ae0ea08dede17f42adda4f1e4dc6c9a6dd9c98d56d96ae784d8d3f1efd8534a6bd6950074d2855e18d21f239cd1cf2b62cf3ca80cceef2316ce900a5ecd39c9f0cd02aab6cce2aacdcbf846eacaa0386aca4ed952ca3a6bce
  | 7, 0 => 0xe39fa026d7376358c3e14ac69dcd98c6974979bd92b4184b7f5dffb9317ffe71258c480e202fbf561f16380d1e29e5df0d59fc0a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4081c400c500880210629002100220000000000840388018a6210020406200429084001102880120209000080e200409824010432480202421000000e10000000002c92048018807100204802000910240041210800040310030402200208804000001840000000011400a2000301c400d1204801080310034006200
  | 1 => 0x6481c401052048018a421001040a20040988400d12108010a40900310022006880c400c501880182421002140220064908400020288018260100310842002081c4001221080182031003100a2006480c400c93208012220100240022000501c4000602880208409002140a2004880c400813148010201100244c0200
  | 2 => 0x20040000640800004110000188200001004000064880000851000018a200002044000042080000c1100001802000000840000050802140e20064804400c5028800a2071001040620060814400c90288018a07100204412006200c400410088010a031003040e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80
  | 5, 0 => 0x3654a1b34642981e5cb15284c911201878e1a3058a12203860a10182
  | 5, 1 => 0x523c7851ea0aa74c94da44688299366c79f0a8501b367cf073a04e1b
  | 5, 2 => 0xa1199b2c5419246c862e0a2d8b00abc2ae5a1c0ac22ad42a0a6c311
  | 5, 3 => 0x767481d7468e051e6cc853e60d177259c0f36ddb051e480832825ab4
  | 5, 4 => 0x4cc92850a3c7be60a13b14684d9b5c3cda8243d5201e6cd3d22a543c
  | 5, 5 => 0xa10a44548cb154f0c90f605c606842c783361a0c01e3c3a51efd41b
  | 5, 6 => 0x22a638f363c8463084b8f326481b1e7d80f0a1589721144921e68097
  | 5, 7 => 0x508e51b0aa13b246c07c990c580f4e3cea05c3cd9c54742a64a6d89c
  | 5, 8 => 0x264b
  | 6, 0 => 0x3754352375275321482d19c3c84ea46cd86a218d8f363e84f9d34790
  | 6, 1 => 0xb06eb85a54669b9d588051f5429ba04294e0b4430f0a42752a54c28f
  | 6, 2 => 0x21566d10a1a9cda41a8900c6cd86af4aa501e3cdcdb33c35a1e3e6d9
  | 6, 3 => 0xa1690fa814dd120142909d46851a96270f0a403101e6e6d10c6c285
  | 6, 4 => 0x213c79bb06c7d2ae16905ad5eace9e6e6d99c1670fa36a68f1f482d1
  | 6, 5 => 0xd3881ba562a1b0b54790a61a70fa73881b203e9cda2142d0b56294d
  | 6, 6 => 0xa536ccea2142d80b347cda53ab4e9a18851a21a84dac1a755a016951
  | 6, 7 => 0xd34d860a6eb8f1f368860b4485a1f36885
  | 7, 0 => 0x1b366cd9b366cd9b366cd9b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 208 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 195 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 195 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (2, 3), (2, 18), (2, 34), (4, 5), (21, 5), (6, 7), (6, 22), (6, 38), (20, 16), (48, 16), (21, 17), (49, 17), (20, 22), (21, 23), (32, 33), (32, 34), (49, 33), (36, 37), (36, 38), (53, 37), (48, 50), (49, 51), (52, 54), (53, 55)]
def r1sG : List Nat := [0, 0, 2, 2, 2, 4, 21, 6, 6, 6, 20, 48, 21, 49, 20, 21, 32, 32, 49, 36, 36, 53, 48, 49, 52, 53]
def r2sG : List Nat := [1, 16, 3, 18, 34, 5, 5, 7, 22, 38, 16, 16, 17, 17, 22, 23, 33, 34, 33, 37, 38, 37, 50, 51, 54, 55]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [6825309245462]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 3
  | 5 => 23
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4dd91a124d44acd315f50b80
  | 5, 0 => 0xec33fc03e6ac928edc488484bb6f0173bade7cd8b5571363b39e473aa8e5d153a52812d99fcf2ae38f028b4c83be0b2d7f5901157e36a1b879d197a06d9883a068111a2b2ca7eb7424180a95225f19f814697dc0126eb6990d9e03af
  | 6, 0 => 0xfc6186b5f7570b67bf98b147a3f876e6902df2c467d0cec25ed8739927b801ee2352f7d61249c6e811927a6101e8f02a003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff0000ff000000ff0000cc00cc00cf00cfaa00aa00aa00aaff00ff00000000ff00aa00ff00aaff000000f00000cc00cc00cc00cc
  | 0, 1 => 0x33003300330033ff00cc00ff00ccf000ff00f000fff000f000f000f00000aa000000aa000000000f000fff00ff00f000f00000ff000000ff
  | 0, 2 => 0xee00ee00ee00ee00005500000055fc00fc00fc00fcff00ff00aa00aa00000000ff00ff55005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x384044198a44188204
  | 5, 0, 0 => 0x1982022b00444546d0110a3611e85119808a8c4c0214cc0422a3602085188cc7a8ccc83d46e1300a7498045199a0228d8042d4660114a9180885
  | 5, 0, 1 => 0x24623015233020a398088519980a28c469814669820a9918045
  | 6, 0, 0 => 0x333010590ccc01186e3300461999501180919804538ccc01180334c04501980245403600885199802218033308f500c46601462330046
  | 7, 0, 0 => 0x3330045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff103e4fc400000e7ea4b040ffca003e4fc40f93f10000039c
  | 0, 1 => 0xffff18fe4ffdccef5fff38d7e0000000000001ffffff801b03bf
  | 0, 2 => 0xa92cf701b03bfce35ff3ffb8400035ffd5b4fbf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffc6bc0fd0af4bfe7eadb0e5ffc0843edfdeff030403d2c39c
  | 0, 1 => 0xb4f18fd2ff9ecff0fd738c3e00b40394003c0ffff0fc03f02f5
  | 0, 2 => 0xfffcff4120210feb0ff3ffb2f5003f7bd524f1a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
  | 4 => 2
  | 5 => 36
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbfe2ece624d1ffbf
  | 5, 0 => 0xfbdd863afa317b8ff1a5266bec1dbcf6e991930de0ad8e9cce35c959ca88070fc3b49ad1a5e2e6eba542467ea0dd3c669d9107609ceb4dcc96f96cd594334fc7936795648f1cbef18d8b89ce7f7334ba7dfd03537be4219c79ebcb45706cd4c2688ac3ec63f25c0d5f214d1356438df52b43d1ba1774382f130f2e17124ff59f12030dc7046f0bf6014eb0a200a7cbb5
  | 6, 0 => 0xfab4a6aef150752eede69525d8f9f269d1cd36f1bef1a836ba2e0454a5e2e6eb9661eed3963660d1959f1d2c82092a6e6e21827555bbd1f444608fe23ed527902932dee32659db28236d2b7b0ed4e76f0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x811000000202100000050e1000a100000040000306100c51030000000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10
  | 5, 0 => 0xba547176a180a31ba898485817605432
  | 5, 1 => 0xa3b9
  | 6, 0 => 0x841a115111118548411811
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 2 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 3 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 4 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 5 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (4, 5), (4, 12), (21, 5), (8, 9), (8, 12), (8, 24), (29, 13), (20, 16), (48, 16), (21, 17), (49, 17), (20, 28), (56, 24), (29, 25), (57, 25), (29, 28), (32, 33), (49, 33), (36, 37), (36, 44), (53, 37), (40, 41), (40, 44), (57, 41), (61, 45), (52, 60), (56, 60), (61, 60)]
def r1sG : List Nat := [0, 0, 4, 4, 21, 8, 8, 8, 29, 20, 48, 21, 49, 20, 56, 29, 57, 29, 32, 49, 36, 36, 53, 40, 40, 57, 61, 52, 56, 61]
def r2sG : List Nat := [1, 16, 5, 12, 5, 9, 12, 24, 13, 16, 16, 17, 17, 28, 24, 25, 25, 28, 33, 33, 37, 44, 37, 41, 44, 41, 45, 60, 60, 60]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 55
  | 5 => 223
  | 6 => 182
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xffb840d6f8e25976f7a2b905f5c2b843f22d421cf064b95eeedc578be99976dee98767a4e972321ce236f906da2cc605d3fcda68d171b605c94c3093c01afacbbd84c024bd0cbd3dbbfc5e51b890f25bb42c5170ae2f7938a897aa74a5ae00e0a28f4d0e992f4d0e8f3d9dee86f86d6f852fe4b1849516b57e3d5d6f7dd510547c87472d7be7034174ba883a73a1d2c26fa4a8446f20ac466a50678e68c805bb5735686056c54a50524feb773fc4ad67363cd5942caa0b222bc252b026cc0cb7223d431d1152728010e2d58d0d0cbf3f090f94c10471b04a0451af3f
  | 5, 0 => 0x3e73329e3d0b225c3c9d8fd83bea28ae3b35c29d3a63ed503a24ad3d396f392d38cb74dc386709263839295b361de61f34b176a832a15a972f349eed2e7ce8ae2d75a4bc2cc0c18b2c102ce22b76cd262b755ee62b3d592b2974d06d27bb457b25ef928224b5588523f6387023678f5e22c74b72222dafb21fca2c681d3a5bfb1d34953d1ca8e4481c8540a21b9ad06b1b61dcb0191a5146165bc785163b619915ccf8831479853d133433a8126810111175b3f6115e58241130afbf10a49c6010975003100b3ca40e95534a0e47204e0dd7dab00d75ad1d0af6b0080adc28b209e3c14e09ddfa9009d5acd009499971074e328f00bab9b9008c8f5c00007bfd
  | 5, 1 => 0x810934e380145ab97fae59ea7f81ee867e4549697c0995e17bd9710d7517cdda747e6e1e73a1d2c271d94a0471713c356fa601406c40a9296bb2643c6b3550aa6ae6c2c26a39023668d008a666ad739966036a36646508556443255d63f332d063ee962163ed056e63d8f4f65fb8ec7d5e59b1f45d9b48db5d6f21a15cd5c1e55b1b387f5b0c99a15afa07e95a2650d058f7494a5723603c56f9cce15657229955716b0e550fc16955070046538ca471530c73865204394e518d640950ec8ab050d8908b5061bd094fb16a374f0a5e5b4b6f9c334b3c301b496b72cf47ddb5b647a73aa547a36d3c45a9e695459640de45816c3d43039db1426b12b73ef950ca
  | 5, 2 => 0xd404dd53d33e5df1d1bc72e2d168bb2bd0cf5b6fd01159c6d000edf0cf854667cf236acecd37041acba47410c98e86a1c91d8b4ec8a3f64ec604df5dc3a00a98c2ebcbbac2e632f0c2cce36ec240d00fbd083485bcbabf19bc2eabbabb9691b6bb0a7e57b8b1cdd9b832bab1b7995af5b76e9528b722eeb7b6777418b524fb9fb462ec7db18e0a8ab0a37a37ac46f340ab7def33ab049779aa4fd689a92fd621a71efd5ba6988907a6616c61a5627b56a4353d8fa3607e9da2c71ee19d27a09f9ca300749c195de29ba60e379aee49be9a69739a9745018f926406c9925766338fd87eb58cedd2958b09651789174137886969ea87dd568b87ba154f83234c62
  | 5, 3 => 0xff042d89fdfbd7d3f93033a8f896d3ecf72d1440f694d733ef4db678ec24d236ebc4f834ebaabef5ea02e7f1e6cf64a1e55fcd53e46e03c4e3d589aee3837371dfbf99a5df569e8adefdfa91de9107b9de369e22dc599b9adc421de3dbc0ec8bdb463241da616c31d9c80c75d941659bd8542448d7a5745dd4063ec3
  | 6, 0 => 0x5b9ff6d7595dcf5f5842d63c56798f4f55796df9546d316053273b715185ea6c5097fb744d41b4924cd6c34a4c65983e4bcc38824b0317474abf1a164a1886f449a76712499f19ae46cfb62345a0ae9d4441741443bc545e438ca30643008fa742e5c3df42831b0e421a8dd241b065994149bbcb3e2f4fbf3d0b225c3bfb0706399ca66b390346af34d6177a34871b09343d686b3191ecb12f9ed8a728938e01270d52a325a9ce352329fa6321232dd11c751f171bde0440195f743018b992351886e889163e719b1464aace1320f15a121598db0f85a7b30b8b0e640ad37b0109ddfa90092ea5f5092839c508f8b3900763e3b604c36f200182928b0122ea90
  | 6, 1 => 0xc8dd8265c7a3dab2c70ad184c17980f9c164af82bffa9977bfe7c344bf6964e8be12207ebd3c0fb6bcaa5343b79a6cebb70e598cb67a6c83b6065436b4e69fc1af7648c1aeea3562ae1a988cad8e852dac97ef53ac092051a9550c6ba6e0c42ea6476472a4dc2004a4d17b18a3b1d4eba05639b79fbcd9fb9816f00695d93b7492a54065928b0726920be0a990b5a53b9009e3f08b4a3d7688c2c3358339e3cb82a134bc820120028021adcc7f346c797d0dd7437bdf91897bdee0dc7b4631cd7aa3c0637a1ea6227985466677e32820747577fd7295c36871fd1459704f405f70235e056ed843656cb46a0c6877815a6711cf2a61c1332d5ee01e1c5e540abd
  | 6, 2 => 0xff343c92fdda1512fd4e01b3fd3c3506fc3f9204fbdcfa7dfb534a36fb439ac1fa6ceca2f7b8d8bcf71871dff68c5e80f67f1223f66afed4f5f2fec4f4a6a8c5f3ab496ff311e9b3f24fe464f21735f1f0f73589ed35f4afeca9e150ebdda1e5ebad92dce9c8cc3fe828ad6be822043fe7ad1545e72101e6e714b859e7146636e708ad03e702f0b4e68852d7e5d998fbe5537acfe1c2782edf19718cd8b6a7a5d86e5d87d857ce59d7be6e9dd614e71ed57b8762d378c9f4d21a5b9ed07eef01ce755129cccfdab3cc003137caed9e76cae00375c9f928a4
  | 7, 0 => 0xe8865fd0e3c1d732e335c3d3e054aec2dda09adcd3b21256c50133acc2be4c71a323d1d6938a29818cff9f0a7f4ea5b8788d028577f3a2c96eaa85556921a5eb6888f6dc66c80b75390efd9136487f0130ead9672f8f293226460bbe
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc888c888c888c88b000300033033303ccccccccc0c0c0c3222322230203020cccc0000cccc00022222222222222220ccc0ccc0ccc0ccc000000003030303
  | 0, 1 => 0x4000400040004003333222233332222cccc0000c0c00003333333330300000c000c000c000c000000333300003333c800c800c800c801111111111111111
  | 0, 2 => 0xc0c0c0c0c0c0c0c2211221122112211ccccc000c0c0c002222222220202020cccccccc00000003300330033003300c0c00c0cc0c00c0e222000022220000
  | 0, 3 => 0xccccc0c0ccccc0c33333000333330000444044404440444000000003033333ccccccccc8c8c8cb333333330303333cc0000cccc0000cf020302030203020
  | 0, 4 => 0x84848484848484873332222303020200ccc0ccc00c000c2222111122221111ccccccccccccc0c3222300032223000000000000c0c0000000333303033333
  | 0, 5 => 0xc8c8c8c8c8c8c8cb300330033033303cccccccc0000cccc033003300330033cc88cc88cc88cc8b3333333000033000c0c0c0c0c0c0c0f333330030303000
  | 0, 6 => 0xc000c000c000c3300330030003000cccccccc40404043030302030303020cc00cc0ccc00cc0e233222222332222c0c0c0ccc0c0c0cf303330033033300
  | 0, 7 => 0x8c8c88888c8c888b030000030300000ccc0ccc0ccc0ccc3333332233333322cc880000cc880001100110011001100ccccccccccc0ccc0303030003030300
  | 0, 8 => 0xcc00cccccc00cccc00033000000330000000c0c00000c0c011001100110011c0c0c000c0c0c0033003000330030008800880088008803302330233023302
  | 0, 9 => 0x888800008888303000003030000cc88c080cc88c082233223322332233cccccccc80808083333333300003030ccccccccc000c000000111100001111
  | 0, 10 => 0xcc000000cc000000101010101010101cc80cc80cc80cc833223300332233008080808080808083333333330203020cc0ccc0ccc0ccc0f333330033333300
  | 0, 11 => 0xc8c8c0c0c8c8c0c33323332333233324040404040404043000330030003300c0c0c8c8c0c0c8cb0303333303033330000c0c00000c0c0033003000330030
  | 0, 12 => 0xcc00cc00c000c3322332233203320880088888800888a2322232223222328888cccc8888cccf322322233223222cc88cc88c888c88b301330133013301
  | 0, 13 => 0xcccc4040cccc4043333333300002222cc00cc88cc00cc8b333333300001111004400cc004400cc000003300000033cccccccc000000cf333333300000303
  | 0, 14 => 0xc8c88888c8c8888b33320203333202000cc000000cc0003232000032320000080808080808080a02022222020222200c800c800c800cb322332230203020
  | 0, 15 => 0xcccc8800cccc8803322222233222222ccccccc0ccccccc0022002200220022ccccc8c8ccccc8c9111000011110000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa6010a4260cb9642a0c58241a2c10a40a0c3944264888240a0c3904062410040a0c40f41c345824182c10a40a0c4884061c1004061810040a0c202406080804
  | 4, 0, 1 => 0xa2410a40a0c11d4180c3824342c10a40a1c10a416085004062c11c40a0808a4360c5944180c5884340c58240a3859040a0c38240a0c30242664b8240a2c40a4
  | 4, 0, 2 => 0xa0c12542648ba440a0c401446345824063438240a0cc08406341014061858240a0d102406345884062c12140634c024065c3024062c12043e3458243c345824
  | 4, 0, 3 => 0x500c582406344824260c92744c0c58240a0c3884062c400406601004
  | 5, 0, 0 => 0xa0d59710a141ab04a54283242c429306498825260d80252a141af1209498e2e2c82835c5c10055a0cb8258a4c1872e0949ab2e205293560948a50a0cb8b10aa89170429499716205293160948a5
  | 5, 0, 1 => 0x261cb8214a4c19204e1499704dc52851c48b9050a0db2f04a6c2831609428316084285064979450a0d78258a4cb8202295a83245c429306ada025260d99704a4c19764b142922e205285240948a5
  | 5, 0, 2 => 0x260c42958a4de3b2e09491704280283565c10050648b8238a141920e094192160802932e21d0a5721418b04a6c1922e5142830e5c128c0648b885340c91704a0cb8b04014283566012ad2e0960a5
  | 5, 0, 3 => 0x260df0b10a4c19705114983250c4293125c10a5260e11710a4d5978229498380094a930648bbf5260cb823aa4cfab7c09429f062c129a245c10a50a0c38b04a14f03160949bd16085285065c43a5
  | 5, 0, 4 => 0xa0c58220a4cb82882956922e0a7ac9065c5885260c5829ca4c1cd2e0949832f3042cb245c10a59448b8214ab419716094983245d92c90648b8852648b9090a4e397051949927c0a2a8006345824
  | 5, 0, 5 => 0x260c3be04a0c9170481569716085293aa5c10a52750b8214a1419705114005062c42130688b82500141980487c6922e0949925f4c528506bc5825a40d59704a4c1d110a549d0765c12ad06acb825
  | 5, 0, 6 => 0x141820284c197302149d12e085293a15cb8850a0c902aca0c6922e2156ab2e085285062c11450ad8b8214a0c9170485418d24094a850750b8250a5c12c14a4c192a75942925e08528506ad7825
  | 5, 0, 7 => 0x265ee0214a4c95b042949832e200a931c488295264ad02b2a4c1970561428324214a93242148a5260d58852a002830e0900031608020506b8b825180c92f04a8c283160964830e5c1293062c4295
  | 5, 0, 8 => 0x4c0c91704a14b8b04294983c05c1293065e6445260de8b10a0c9171001498310e94a800a0c4824260d81704a14192be094983bc6012a31a48b825260c39710a4c18704a549832e21ba85064845d5
  | 5, 0, 9 => 0x260cbe404a0c69704b1418d24bc12851c0c58252648be39ea4c1e22e09498e065dd2932e09d0a5260c49710aa01922e0942831a2c1285565c10a5267c93e10a1490b04294283562c12850784b825
  | 5, 0, 10 => 0xa0cb82cea4c1872e41499710b0529304a560a5260cb881eab41922e21568324094a93065c4445260c12988a141e62e0946122e08528c06acb825260c93f52a0c6b62e0949835e601293245f28a5
  | 5, 0, 11 => 0x260e89710a4df0b04297483245c1293250c10a5260d5c304ab4917102949c22e0852ad240948a50a0db1710a4c71720b17403245c1285065c42c51c3491704a141925e2156922e08829307501295
  | 5, 0, 12 => 0x64978200a141f02e09498e065e6293de48b885dc48b8214a4cbcc0429428316085293da5c10a50b4018b04bb01922e0964922e0852c906acb8250a0c58200a4c1da160949832e0b5a93ae5c16a5
  | 5, 0, 13 => 0x4cb980429400c062c120d245c10a5063559704a4c917e429418d242c12831a5c5825260cbc188a0028b042909da160852836c5c1005274412914a4c19705c5419704b002c92e2c10a5
  | 6, 0, 0 => 0x2648b821565899f0649f026004c19710e951850648b826260c91710a5898325d0b826260c9572e218283245c1146004c1872e094013065c1375260d5bb2e09898324094f36260d5970511898e065c12c6004c7122e414013065c1015
  | 6, 0, 1 => 0x2648b8b04298983565c5826260cb825829804b0648b825274019704b1898324bdf026260c91705d580130624b825004c1ab2f0540133e49f025260c95f2e09898324084296267c1c22e09801306f45825260c91711758003245c1005
  | 6, 0, 2 => 0xa0d5922e0989922e0a98a6004c1d52e0940130750b825004cb82582949bc0648b826267c1922e21899f0648129626ac9170429898e065c58265a0c9170429801306497d35260de922e21802d0648b825004c197051149f60648b826
  | 6, 0, 3 => 0x260c90220a58983245f1826260c9772e0989bc06acb826004c1d12e094983245c16a60a381922e09802d245c10a500141b62e0942831a48b826267c9170441898e245c10a626381ab2e098005065c12c526381922f4d800506497825
  | 6, 0, 4 => 0x2648b82153d89922ef810a6260d5977c0989922e085466260cb8259e989832e2c10a627401971609898324094ce627e41922e0989832e0842c62648be304298983245c1786260c91710b1801306484295260c92f2e21898324bc1296
  | 6, 0, 5 => 0x1491704294992b45c10a600141ab2e09499f065c12c6001419216094013565c10a5001419716094283245c10a60b401922e0980132e2c10a50a0c917040189832568b826260c917052189d0245c10a6260d597042989d006acb826
  | 6, 0, 6 => 0x4c19710b1401306094ac5260d5922e21898356481296260cb8b042189835e5c12c6260cb8220b189922e0948a6260d59704a5800c0648b825260c917162189835e24b826264ab9704298983575cb82627ec1922e098013065c13a5
  | 6, 0, 7 => 0x267819716098983bcacb82601241922e094983241cb826274019286098d850648b826004c1be1609499e0648b826004c19286094283245c1086004c1c22e09498e0648b886263819204a589922e0840a6260d59730098983bc48b826
  | 6, 0, 8 => 0xa7c1922e0989d0075cb82600002831609099f245c10a6267c1ab2e0989bd245c10a6260deab2e0980130744129527f41922e098049065c5825267c19716099c850648b826260c91710e989830e5c5826004c19798094983f848b826
  | 6, 0, 9 => 0x4c18b04a549838e48b826004c197300949835e5c582626381922f058013a15cb825260c91710298983240948a6260cb8b044189d00648b8862648b8282298983245c4786274019204a580031a48b825260c9177c218983245c1456
  | 6, 0, 10 => 0x260cb8259d58983565c12c60a0c92f2e098283245c1106004c91710294013240948a5004c1ab2e2149837648b826004c1ab04a54983245c144626497970429898356bcb826260c9170539898e0648b9062648b8220298013065c5885
  | 6, 0, 11 => 0x271c917042980050648b885001419204a54983a848b826260c917055989922e0960a6
  | 7, 0, 0 => 0x260de922e098983245c1086260c91704a58983255cb82600141922e094013245c10a5004c1ab2e094013065c5825260c917042989d00648b826260c9177c09898e0648b826260c917054d8013065c12c5260d5922e098983245c5826
  | 7, 0, 1 => 0x983245c12c6004c1922e21401306481295260c92f2e098983245c1106260c9170505899f0648b826
  | 8, 0, 0 => 0x130648b825
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x992e644240281e3fffffc7264b9910f92ffc4264b99106ff5fbfc00000e3
  | 0, 1 => 0x3e4bff10f92ffc43fffff10900a04001b400ef980e04019b466ef
  | 0, 2 => 0xb1caac72e37a70ff92ffc4264b9910fff55003783c1e0b71aafce64b9910
  | 0, 3 => 0xf9effc73e4bff1066d19bbc00000effffffc73fffffffd8df043e4428910
  | 0, 4 => 0xd71b37cfe4bff106ff5f8727ff99fffffffc7264b9910000000001b400ef
  | 0, 5 => 0xb9eeec73783c1e3fff553bc87c3e1fdf2f67c3ffd54e04e35538ffcbff10
  | 0, 6 => 0x21c0a873783c100fff5d832c42ab10de1f078ee4bbf10b1daac7f78bd5e0
  | 0, 7 => 0xd92f7442c42ab10ffcfaff3fcbfff0d92f644118040e0fffffff138954e0
  | 0, 8 => 0xdedf07bc18000e00610038c834260fb10aac43603c100980e040378bd1e0
  | 0, 9 => 0x12095400d92f6442e7fbf1fffff7443ffd540cffff54001b400ef
  | 0, 10 => 0xd80f040118444e3df0f27c37cbd9f0910a2443fffdd10de3f578ffcbfff0
  | 0, 11 => 0xb9eeec73ffbfbfc20c0883258281e0b1caac72df6abff00c000308783e1c
  | 0, 12 => 0x21f0f8737cbd9f0980e0402e7bbb1c9ffe67ff64bd910df2f6443787c5e3
  | 0, 13 => 0xf9effc73ffd5400de0f0783ffd54ef20d0983c034000ffff5503fffd54e3
  | 0, 14 => 0xb92eec43e4bff102120f842e4bbb1008244002442891021e0e8737cbd910
  | 0, 15 => 0xf92ffc4364bd910ffeffff00481810f9effc718006600
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffee5f7d23ffebfff88573ffe215ce00ffa086dd99350b777adc001dea3
  | 0, 1 => 0xe4888123edfffb7e0088003ffe2000f48885207fc017dfe8e85a392266ca
  | 0, 2 => 0xf5c885706818722f48885206dc0114fff00003fa3e1e8ea3880840019800
  | 0, 3 => 0xf5cfff7bd23ffca00011a08001dffffffee5f7ffe217de17f8257d72215c
  | 0, 4 => 0x11411e5bede21140b7000501219848ffffff7bd23b94800077a087fddfff
  | 0, 5 => 0xfffee5f7fa3ffebfff005f405c1e17ffffe7f7ffc01680a377a8ffa22148
  | 0, 6 => 0x1400053fa22148fff88123d72215cfebf87a46dd9f37f5f88577fa3ffea
  | 0, 7 => 0x1b777edf8022000ffcf87f3fffffffe00fe20392260c8ffff87f0281dea2
  | 0, 8 => 0xffff87f47a001680a3000840000602f4888523d23e1c81a060483faff9e9
  | 0, 9 => 0x1b7004d4001de82f5cfe7706dd9f37fff00453ffc015cfff885201200048
  | 0, 10 => 0xe00f82000004682ffcf87f3fa3f9e811400453ffe215cfebfffaffa3ffea
  | 0, 11 => 0xf5cee573ffff9fde4888123fa22168fff885f7ffe217d15c005700501e16
  | 0, 12 => 0x1700053fffe1fc1b7604d46dd99351ff665f7ffff9fdfffee5f7fa3e7ea
  | 0, 13 => 0xe48ffb2bffc0135ffff87f7ffc00480170185c05c0015fff00057ffc0021
  | 0, 14 => 0xfb7ee4d7c53ff960000780b803b8000a3660846dc013501706057ffe215c
  | 0, 15 => 0xfa0ffe8bedff9b5ffcffff805c1815ffffffff8026682
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 126 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 126 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 126 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 126 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 24
  | 5 => 310
  | 6 => 268
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf5e914b7ebc4f834e2bbf180d86e5d87d5b96468bf355eb5b7e4e07fab262b48a8409d5da5750b649f3c63039b14d77a9257663390743d0e8551ef477fc3d2c67afee55a71d94a04700a5bf16880d7d756f9cce155716b0e3ef950ca22bb829c
  | 5, 0 => 0x301cfa452f1debb22ed5ee352e3fd1472bf666a82ba307122a7484b529861cee28938e0127e501d4275c94c32691b8762526fd3b2349b3e42346e3d522db7bff2282492b2233bf2721bc2cf0210067382011ff711dfb0b3b1d64ec731cd5e4851c268fea1c02ba781b8e17151b3b287018ee1bb515fffa94151b0496147a7c801464aace143fcd7c141ad48513d8976f12b99d0411defc60110118ca0f6120080de791320d64d7280d0cf1770bd754a20ba6e7190a105bd40984487509818a640976fc1809457f87092ea5f508eae8b908b46d5106c21f30064683bf05c5d0bc050d8bc20497dd08023a421f0186dbfb00ed7c3f003b8c98003794b9002ddea4
  | 5, 1 => 0x5bbab7295b98807759c7a0185898989257395e0955796df95571868354a84f8e546da08a5260287f5185ea6c50df79e850a0404650030c514f6c29224f08a7674eca9d804e7e4afc4d62d0454d5a5ef34b6fc64f4b4bb58a4b24831649f2ec9c48df5f7048a499e647f60a54477d02e9474455fa46ea080546e3a32d46cfb62345a0ae9d450a2d7f43216c4742abcbe14125908340fdbce5402ec5c33fc20c153fa2b2643f02724b3e7cc52b3e676c4a3e2f4fbf3e0fee803dfb38863d9a85b93cead0cb3bb133323b8b77f63aa9af3e3a053c983914d5eb38a1b82a387d97e837eeee5f36fb77fa36b114d83592c64e324fbdff3150ff4830ead96730643156
  | 5, 2 => 0x94f909f79438e15a92c0884992bf4313923b0f8d91db67928c253c858b9a53a78b8202478a7c6c0189c6920d88c2c33587d0eee18792a4ea878d70f08744db8287378f25872e01f086ab7bc68223b01a7f4ea5b87f22468b7dee71b17db26dec7d625e527d1db9a07c660fde7a17a9e07a147d7079d0cbf079a7d137790e717b78f8194e78f1195278da8141788d028577f3a2c974b91d2270d14beb709091936f91abd96f4395556eaa85556db29a366cbbb0a86c2f9d4969aceed768dc8eff687157ee6634ac316621603a659d3459654f8661653667d86503d49d64a15e51643146f662f7543c62dc01df615339ac60e7f4035c1aa7425bc8a3795bbe557f
  | 5, 3 => 0xd10a0a73d0d20906d07eef01d045f5a7cfa23d38ce97576fcdc39f5ecae00375c9027342c7863dfbc6c66399c5f5664fc5c54ceec55b257dc4cf121ec42c1df7c26e32b6c1e21f57c14fee51c0f1b079be12207ebcaa5343bc20f7bdb9e4b2ddb94c0b03b8f7aa6ab836a079b7c5cfa5b79335e5b6624b37b5975e3cb5254638b3128a63b2b1d796b2867704b225c437b0050414aff17954ae56697bae503d81ac968142ac624968ab225252aae22c1fa98074b0a8d12569a692e9fca51d27d0a50cae9ea449aa98a434632ca309c78aa2c148c5a1ce60f2a0d0022a9fc9821d9e42276b9db7f1b39a96779299e722f798e111c79854274096b8ee3095d93b74
  | 5, 4 => 0xffdad9cbffaad520ffa1cb45ff8d7b70ff50fc45fea57cd1fc184de5fb19ee34f7a72d32f7a45ecbf70dcd76f5eee4daf4bc1a41f499ce99f279b02ff15e3fc4f0a672d6f09bc323edc4b002ed9107d4ec30d88bebad92dce947a202e7fb4921e670b3e9e631eafbe61dbf77e5d998fbe4f84155e4dca5e4e4509285e3d67993e3c1d732e335c3d3e1ecd950e071bcb7dfd38485dfa743eaddd7ed6ada000124d86e5d87d82a5e5ed7b95473d7883325d6c29123d6592b9fd5d6ca2bd5323613d4f9f116d49398a6d378c9f4d2dfad39d2b01556d268e29b
  | 6, 0 => 0x4a9ddf6a494068f64905b9f2473ecbde4637ada745ab9a48449839e4444e756c44460e5c44099ede43e2c35c437d8b7f42871327419231bb412fc6e540bda86c40a3b386405e499e3fbc9c7e3b801f05393df5b33848117737bbfe183537f8993426683c33dc4ed833054d3b327c7d04327939dc32624a7831a0703c2ec86fcd2e2278742d8918b82d299f7e2c9b71eb2c02122f2a75092825be3b3e256e45e72442a683243ffb44241d2fd822b8f4bb2100ebab1dceccb81db81c0c1a81b71a17e1cd4c145aaf3b124c7d470ef334200d14f4620afefb0509457f8708ac1fcb083381dd0599323205304ddc029e9db001fcf090018aaa500112603d00006513
  | 6, 1 => 0x8b14505d8af957958aeb8cbe881a756a857113ac83cd2fa2827b89de81d6f8c081a26f4a817645f381357f0280e04955802e4f707f6599de7dffc10e7d1812c87c198fe07b80e0d179bff56a794d8385793edcd2778349ad76ade485761bee36747a5434744bcd4e7445d9ac73ee40d5710d2bc4703c28f26e66862c6e5917de6c68815369393e0e6921a5eb68c5b77067f91058674d25b66685bbcb6651368a653667d8648c8d73646a8f585f3e9b105dcf7d955c2c0a3658b4109956955d3e55fbfd8255b9b0ae559928b054a275ab5376c973524699ac523d81b051b16e515060bce14ecd458b4e47719d4e2ffb6d4d74c1dd4cb2e00e4c06e7864b29f2c9
  | 6, 2 => 0xc1ca31ebc1a35669c13e1e8cc0e48d2fc0ca2c5ec047a634be0e6fe4be0ae1a1bdedfb5eb8be70f9b80761e7b6fe88c0b6ac893fb61bbbcbb5e10cc7b5810d73b4d3ee5bb447dafcb3a11441b2b79cd3b061d295af2a4383ada26761abd57362ab5134f3aaf972f6aa73dc03a8c1066ea717dceaa6821376a66dc3a1a5e25b97a57944f8a44567b9a3491945a323d1d6a0ffbe869ff788ff9fbd8aa89f9677639f6683e59ed5c8239cfe46fe9ad404d699574d2198cb39c29852f4fe97d04698976864ab974433399673bc8794a4f83393f13410938a29819360afdc92bc0a0791ef97289132a1138e72be008e58c91a8cd8e3ec8c7e9ded8b84ec7a8b7f2d76
  | 6, 3 => 0xf64c7153f62dadc8f34c98b7f2500e80f22bfdbbf204cb47f1fa7d4df18ea2a4f09884d1f05dd5cdee3f4a8eee343dd0ee30414eedca5036eb0c2bfdeaf3f0adeaadceb4e8865fd0e6a9fc4be6804f56e66f4d47e4f948cde4c76770e4509285e39686c1e0a604e7e02f146adff5a6efdff51e1cdf5bbe60dea8d90cdd59c1a7dd262fd3dcd68a51db02d8fadab5d8dfda69793eda226944d8d4ca31d83b6a75d7f91da1d612a0ecd5fe33e3d5faf238d5b63666d561927cd3c6a572d3798aa9d1205bcad0da2292cef24d01cd133ccacc79dd0ecc3269eecc187508c9c77a93c7d0788ec7a5af52c73718d2c700fc03c5ba9f02c330bf9ac2328e76c208d707
  | 6, 4 => 0xff630257ff18b6cdfe6b3c8cfdf10938fbf13dc3fb7e49c5fad67edcf9da22edf94173def908b37af7808877f6b9c127
  | 7, 0 => 0xf5eee4dacc9e836fc7ac3e4dc57e2f84c2a4578bb9bca21db479dde1782e51cd653667d8433ec2911acbddc71944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x48082404812008098a621010280e2020000000ac902880a02421011400a2024081c404d1210809826010124002202091084040000000d0a421010080e2020301c4048100880800070812040620200000004000000058207101204c12024201c4048401880890031011308420242004404000000018842101000c5101
  | 1 => 0x188204c900880992031013040a20262804404c501880800030810000000482102404d00188099264101304022026080c404c903880992409010080620200108204c921080822051012444020248980404411008082440901410c92028418a404910188098a07101204c520268902404020288080c0510131484202
  | 2 => 0x20881000801020018a20400214408006088100040102000042040030040800640810000a10200102204003244098a0510130484202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1c10600081020400102000810204140040608080
  | 5, 0 => 0x28489820e2890b040811116407821c3410c160850204081091008003
  | 5, 1 => 0x14088820034d82142ca141648102000811b0468599305c1020428b15
  | 5, 2 => 0x2409182040910242285121a081200428f823c1ce8d044810a2408e0b
  | 5, 3 => 0x5cb562b380812a240868b02a430a5009380040410204093252401212
  | 5, 4 => 0x142da9c2ec0582040838a68cc1024c08132042d8824c2982f042c100
  | 5, 5 => 0xe0010a2a4c527045412f20bdc0f1c08612160818a0c09bb6040878c
  | 5, 6 => 0x24ec13a420850222294020450114040c1026e485382e08c9804bdc94
  | 5, 7 => 0x50f97bd4e0948a040812626481124485c99042893c3e2899e0474102
  | 5, 8 => 0x362932624fc130724880f2400d9f5a0978214b012b14d4e26040492a
  | 5, 9 => 0x20820c0893716d47c0182c91d600890b0c08102
  | 6, 0 => 0x1b0c10d86297c672bc5af24be2c424bc5c404086c304481020508902
  | 6, 1 => 0x73209128ee4102251e239871a382720810b5f1dcc7171e3827209c92
  | 6, 2 => 0x251c6921a4810b162a602984850d872e10b942c902042c90a14be4c7
  | 6, 3 => 0x44a18a88085485e2c50288481021b09f8b880850b8ee45399a08146
  | 6, 4 => 0x8608147171450b14341028ee62479ae453996e620b1710144140868d
  | 6, 5 => 0x8f11c92050e1925e2812f171c90a24085ca0428149862979204e414d
  | 6, 6 => 0x140869286286c396bc10d950c90a5e4978d86097c91b121c824bc549
  | 6, 7 => 0x72e66827e085028c4859216089128f126442510139151450a1b0c52f
  | 6, 8 => 0x5e08112891058d852dfc7
  | 7, 0 => 0x162c58b162c58b162c58b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 4 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 5 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 55 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 55 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_208 : ∀ i, 208 ≤ i → i < 223 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 208 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 223 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208))))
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 182 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 182 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 16), (2, 18), (2, 34), (4, 12), (6, 14), (6, 22), (6, 38), (8, 12), (8, 24), (10, 14), (10, 26), (10, 42), (20, 16), (48, 16), (20, 22), (20, 28), (56, 24), (32, 34), (36, 38), (36, 44), (40, 42), (40, 44), (48, 50), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [0, 2, 2, 4, 6, 6, 6, 8, 8, 10, 10, 10, 20, 48, 20, 20, 56, 32, 36, 36, 40, 40, 48, 52, 52, 56, 56]
def r2sG : List Nat := [16, 18, 34, 12, 14, 22, 38, 12, 24, 14, 26, 42, 16, 16, 22, 28, 24, 34, 38, 44, 42, 44, 50, 54, 60, 58, 60]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [57398816411664]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x85d3f3cd
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaa80002aaa80005555555500000000aa00aa00aa00aa0141414141414141422222222222222220000555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x4ad15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f8007ff2000c621f0063341e000073b03e0fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e0fa91ffe0844e731f316b30be16b273b03e0adc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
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
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcb7fe949b88e7d9fa92b75249e7b792b60e3fb451a3d9d910c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x792
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 3 => checkCutEntry dom_50 roots_50 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (2, 3), (2, 18), (2, 34), (4, 5), (4, 12), (21, 5), (6, 7), (6, 14), (6, 22), (6, 38), (8, 9), (8, 12), (8, 24), (10, 11), (10, 14), (10, 26), (10, 42), (29, 13), (20, 16), (48, 16), (21, 17), (49, 17), (20, 22), (20, 28), (21, 23), (56, 24), (29, 25), (57, 25), (29, 28), (29, 31), (32, 33), (32, 34), (49, 33), (36, 37), (36, 38), (36, 44), (53, 37), (40, 41), (40, 42), (40, 44), (57, 41), (61, 45), (48, 50), (49, 51), (52, 54), (52, 60), (53, 55), (56, 58), (56, 60), (57, 59), (61, 60), (61, 63)]
def r1sG : List Nat := [0, 0, 2, 2, 2, 4, 4, 21, 6, 6, 6, 6, 8, 8, 8, 10, 10, 10, 10, 29, 20, 48, 21, 49, 20, 20, 21, 56, 29, 57, 29, 29, 32, 32, 49, 36, 36, 36, 53, 40, 40, 40, 57, 61, 48, 49, 52, 52, 53, 56, 56, 57, 61, 61]
def r2sG : List Nat := [1, 16, 3, 18, 34, 5, 12, 5, 7, 14, 22, 38, 9, 12, 24, 11, 14, 26, 42, 13, 16, 16, 17, 17, 22, 28, 23, 24, 25, 25, 28, 31, 33, 34, 33, 37, 38, 44, 37, 41, 42, 44, 41, 45, 50, 51, 54, 60, 55, 58, 60, 59, 60, 63]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 16
  | 6 => 226
  | 7 => 438
  | 8 => 162
  | 9 => 18
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe8a28d07e384316ddc546c1d8caa9991864c3e86834ae4c76bf7c5c961f49cde55c25ec645dde9603f63c9a43211da282806ac2e223a307b0485544b01eccfc5
  | 6, 0 => 0x46b0d2e345d7393444233b1a40aa5dd03b234e093ad87bec3a9733553a472fa9381d73c0374bdbfd36c83d9c36158861360251313534e3f234a10cb13227e91a31e9ed9e30e4085e30a56c3b3063d59e2f7403fe2edc38fe2ba4bef62a6792dc27d542782785739f26b7396825fb634625cc3d9e25c96d9125643f3b2560350d2509d5b62201581d201eed42200beb341f869aad1cae494d19e45ff217acea091784ae7116e2550413bdca4a12cc015e124b748e1236034510a0b16c106028630e0b51e90c8763d00bfc7e040b9517d90b330ded0b26354a0a49f93508819e68087377a6078d35b105feafbf05cff2a203f476ae024d6dfe021ce27c00db1bec
  | 6, 1 => 0x9ceb2bd7995dfb0b960059248faea26c8f9b9d3c8eebfe558c7780738c6a526f8a7b16dc8a27eefc89eb1762890806d6863b3ea0828f9342818603e281006ec68098f6a87f162b5b7e71c5bd7a06a1fc79fd796e7758d17375bc1dd475a9334873916f7e7336cb6a72d49bab722aedf36f34f8476c0ae98769db603b697cc45867f9875e66b157966609d3d065db2f6763f98f375f2dbeeb5f220fe35edbf1c55e24cc2b5cfdedab5ced94005c65981d5c1c2d9a5c06ee935c054bff59ca8965594805055662e917564fb1e755a1065153418ff2533fffbc525257744fd4642f4f83321a4f1453234e560d574c945ac44c68b76c4b7e4f4c4aafc10d48fdba52
  | 6, 2 => 0xdcf6cef5db391caadaeefb15da75a2fed6e94ca2d62db75fd43bd96ed406cecad3424aedd3178a00d1cf021dd18b8866d0c8ca79d05b63ecd02915e7cf24bf1accba52b5cc63d009cbbfc114cb45a701cac5d78dc9ed95f9c9255f8fc6f42a03c35d5995c335a4c1c2a42e86c175ca54c0d3522dc02f3c25bf8cd6e0bf71a02abec0b665be1cf001bdb728b6bd0c01ccbc8d147fbc4baaabbbfba6ffb8f54be7b7d52928b5c87ed5b527a96ab2e9f5cab2d2b782b1c44b61affc0322afba1250aee9886cae6bd85eac1c0a32aad9fe61aaaad8afaa7706c3a8d7fed9a8ade79ca7f58537a6365129a40195dda3abbdb7a35559c1a1d36498a0206af39e555de4
  | 6, 3 => 0xffd18c8cfe06c19cfbbd15a5fac303b4fabae4b5fa47c604f7e8de86f7619e2ef49177aaf447bfcff3cac657f3a36f3df21c62d3f1b8a0b2f1825414f076769df06d57b8f06a5848ecb7c3f9ec319825eb192dd5e865ceece79c6b9ce78fa6bde3f61ee4e1f462a7e1db2403e1d405eae1c034b0e0d68739e069a30fe0402588df287abcdded84bc
  | 7, 0 => 0x26ae38cb26539a3726451b6f2642b9a326126047251668692509d5b624b30e0f239a5deb22e74c3d22d4d0f522031d2b20c135d4205a50c12038dafe1fff2c111ffe706b1fed371c1f45c32c1ad83a871a9983851a84e4be1a2a190d19f498b919c43f5d193fa4741849b63b17a983b516d92f2b16992b5315f0a56f15a573ef154ab0921516600d147e6fab147314ea144be1ce12f6189b12ca5ad01280c9e3125859421234ab311054d13c0fea5f210efab75b0ce380be0cceb97e0c74e7920c2ce1d90b4683600b03a6c9096bda9708ddb12c087377a607eda90d077d8f0b0740429c05f7bab905bebe820340b1c903224d330299eb8701d7e3a101126cc3
  | 7, 1 => 0x48f04eba482b184d46fb99814679e471458dceb144c96a084493bcc0448b9dc141e4d9174175ff7f4132573a40eb12ec3fcfe6593fc152fe3e72b1d13e6230b63e5c52233bed1bdf3ba2b71d3b6208a63ae6e43b3a70288b3a472fa9389716f137c7ccd337bd7c813740ab803695c0743595b9c83563c0c3341aa60433fda965337332143371cdb1334cbfcc331b7b143315932232f5620a321f7b4831605fc9301296502f7e22632e2207a12dfb95592dafa0032d5e21812d1506012cc248482b93e4162b90edbc2b86633a2b3ad81c2a7bfa672a6792dc2a3744eb2a2ee33b29548a7f28b3c7f02870786b285bb2f527d5427827b1970027711dd527475e27
  | 7, 2 => 0x6d6b16f76af0773c6acb9f0e6a2b09cd69efa64e68c165fd67fb1c1767f45a5f67a9cb0c66b19036666f0f8f65db2f6765cd61246516361e64d8fe776460629363b518fe6352e4c26304f19a611de51c60b30e10608a04f460560de75f87d4045e4f28b75d798e5f5c8209255c2c669e5b54f8c45a948b2f5a636f4c5880b10b57f1df0d57cdfde556df74ad56acd9c0569290b2564fb1e7561247ff55fd9ae554cd12e8546806ba541ab24153da069f530119bd524430b251cd900850fe87744fcf68cb4facca034fa3bb394dc420694d241f5d4cc485d94bed9b884ba3be234b8838d24ac95b1d4aa904ed4a3ef3444a1bbb3249c60b8f499508ce490e26d7
  | 7, 3 => 0x98e50c2f975c960996f4d86995f27fed954f0858952dddae92dad20292ce735e92a9857a91039db290cc528d90b1633290818bef8fdcb33b8fa7f2408f8ba1558ed026018df3f4268d4a0c9c8ce099228c2471368bf7e0df8a786a838a489eb78a1526d4899de64287ac320f87093aca868cb11884a934f883b886c183abeab683782aca833d806b819885df816b45d27c0b056e7bebfb5e7bcde4707a7625477a348eaa79066d5f7818985b760bbd9175c28e5375795029746812f773b542ec72f4c3a772cdeb7f71bfa2437164570871562cab706c33d2701cc9816ff3e55a6fdcd8446f9cf6aa6f8b17d96f16e8846ece6ac86e1290706e080ed56da39934
  | 7, 4 => 0xc32e8d08c20ff8cfbf45071abea38046be8ff672be0c2f22bd078476bc7664c3bbfb478bb9326ce5b91362d5b6e29f9bb5c1d7e5b4c13048b3e14272b3c23862b3672423b2f6e630b1bd565bb19b673ab13299b9b066cafcb02abe4faff552f6ae38646bad239dceaaa42883aa6055e9aa484e14a9d1ebe4a8fe77f7a7f992c5a74a476ba6fd5447a6be4d0ca69b2745a405e777a3598e80a1e5e695a1641e92a0b03354a06349bea05134b9a04ce0c7a033a223a0206af39ff6aa979fe231b49f64701e9f44a0429ef7a6649e561f909e4295bc9e38bfc69dfa2d2a9c4602dc9c395c149c223ffa9afbb6549a59a16f9a4d065b9a1345ab99757fc5992eba0c
  | 7, 5 => 0xe5ad6957e56b6482e4555c7ae424bbbee38d6875e2beecdde25b5c16e21e5bb5e1b5f254e12d4f15e0601c26e05e2a2fe020d982e003a00ddfe041a6df83d173df043207ded3914bde9fbf5fde4f8b32dcab8b0edc9a57d7db439f28da18057bd9a5a933d96c5648d90417e9d8615116d83cc0c5d7d6624fd7982294d76f6809d70073bed61c7e10d449238fd3f8a808d2d62598d273d46dd1efe4d1d1e6bb65d18b8866d143eee4d107817bd05d6a24ce8e1549cc3a5df3cc1fec63cbf02097cb4c102fcae15587cadfe36ec94bd8adc7163040c67de15ec58eb8fbc56008a1c529fe4fc51182cdc4a884eac40f51ddc3faae3ac3d75b08c3ce327ac35d5995
  | 7, 6 => 0xffe879b0ffa41e88ff4bf770ff43910cff3d6dcbfef86276fec68884fe9cebe8fdd6409dfdbf7cc4fcb7e5ecfb95046dfb21b774f9faccfdf9ccbc2ef98c3dcaf929eedef91b6819f88a217bf83c594cf6886c31f64bca9df5ecc33ef5a45a1df59e82f0f48b9917f4643114f4310ef5f4190720f3c4d8d3f27ea0a8f278679af1d1fe11f13741bef076716df0532faaef9ae0d1eeb7bc7cee6fbd74ee6c7c9fed323122ed1e0483ebb69fa1eba41da4eb6c21b7eab666dfea384d73ea21edc5e94ac208e8d3fbcfe82616f0e7cae636e7af7646e5b14699
  | 8, 0 => 0x7521ca9874384be87015d47b6cb805496bd3d6376b69641c6a9de14769167c386901ef8966de800063b0c51663105d8060a9e8376069e45f5fbc9cb25ea9b2d95e4f28b75c9b13dc5a6b723f5a258a4859bb182d5958886652ae6a38524430b24f8f778e486da4f447a6f9a94561b8ea435cf6d6425ada8740108e773fc10d1b3f6f3bfc375eeb7f34b1063634871feb3409067f320dc10c2f7e22632df574ca2b86ab602514583423e8be8723317c972295353b2168dba01de052241dd9d3ac1daff8c81a84e4be185ece5515c0d9a31533ba4b131c91b9117f857510e6e94c0e793df609d4320a0915c026087439520860af7e083a5173030325f102e41be1
  | 8, 1 => 0xbf4a0935be38cc03bcc57cb3bb351014b9ed828db9ad9150b8ee932ab7d8c7e1b6e29f9bb39e5a20b249320fb1917528aff69d0cafabe873aee6ef2aaea9b783acf8079cac656233a9df6cc0a890cb93a87a6be5a652c231a631ece7a5fd1faaa4980c50a48e424da33fa120a2516a17a1e5e695a0b3da36a0b02db99e38bfc69daabfab9d914bd69c94bc229b9bd1129b62afc3984021639794d97596953ee59558f1de949a142991fbd15990cc528d8e3e17e68b46b88b8a786a8389920c0a88436add872939d68527401084b79d478267cffd81d80f63818e358d7dce62717d43eb207d1d78d87ce8749279bb382479606c7377974a1f7693015475649d22
  | 8, 2 => 0xfea2cd51fcc79f3cfa378408f6642105f615faa1f1ca4bd1f112f692f0c4d02eedd6a083ebb69fa1eb34d79ee65f8d3ce60a1520e3dfa8a3e3248721defe96baddd35caedc1ec7f8da9e41b8d95c5a61d7570834d5c899ebd566e6acd54d1745d449238fd41957c3d0d9f3d6d08d2951cd0e3977cb3bfedec9420fd4c83842efc2d7266bc03061c1
  | 9, 0 => 0xfc19eb1bf3b025ccf261849fe76204e2d0f9f2e2c6b92d9eb2d2a895a98d55bea17d05419c2bdace8f3271f6812fa48b6d0235a364559dca3fe6b3ad2cf5402d246efac400b358a7
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00a5a5a5a5a5a5a5a50000ffff0000ffffffff0000ffff0000f000f000f000f000cccccccccccccccc5555555555555555000000000f0fffff
  | 0, 1 => 0xcccccccccfcffffffffffffff0f00000ff00ff0fff00ff0fffaaffaaffaaffaaf0f00f0ff0f00f0ffaaafaaafaaafaaaaaaaaaaaaaaaaaaaffffffff00000000
  | 0, 2 => 0xf0a0f0a0f0a0f0a0ffafffaaffafffaa00ff00ff00ff00fffffffffff0f0a0a0ffaa0055ffaa0055f0f0f0f0f0f0f0f0aaaa5555aaaa55550f0f0f0f0f0f0f0f
  | 0, 3 => 0x55005500550055fafafafafafafafaf0f0f000f0f0f000fffff0f0fffff0f0f0f00000f0f0000000000f0f00000f0f5050555550505555fffafffafffafffa
  | 0, 4 => 0xfaaaffaafaaaffaaffa0ffaaffa0ffaaa0a0aaaaa0a0aaaaaaffaaaaaaffaaaaffffaaaaffffaaaaaafaaafaaafaaafa555555005555550000f000ff00f000ff
  | 0, 5 => 0x5555000055555000500050005000f0f0fffff0f0ffff55005500550055000f0f0a0a0f0f0a0aaaaaffffaaaaffff0000aaaa0000aaaa0f0f0f0a0f0f0f0a
  | 0, 6 => 0xff00fa00ff00fa000000fafa0000fafa5500555555005555afafaaaaafafaaaaaa00aaaaaa00aaaaff0fff00ff0fff00f0f0fafaf0f0fafaaaaa0000aaaa0000
  | 0, 7 => 0xf0f0f0f5f0f0f0f5ff00ff05ff00ff05fffffffffafaaaaaff00f000ff00f000ffaaff00ffaaff00f0f0f0fff0f0f0ff0555055505550555f0a0f000f0a0f000
  | 0, 8 => 0xfffffffff0a0f0a0fa00fa00fa00fa00ffaaf0a0ffaaf0a0ffaaffa0ffaaffa000fa00fa00fa00faffffffffa0a0aaaaf000ff0ff000ff0f0000f0f00000f0f0
  | 0, 9 => 0xaaaaaaffaaaaaafffa00ff00fa00ff00ff00ffaaff00ffaaaaaafafaaaaafafaff0fff0fff0fff0fffffffff0000aaaa5555000055550000f000ff00f000ff00
  | 0, 10 => 0xcccceeeecccceeee0f0fafaf0f0fafafff0fff0aff0fff0a0050005000500050ff00ffffff00ffffff0ff000ff0ff0000f0f00000f0f0000f000f0a0f000f0a0
  | 0, 11 => 0x5500000055f0a0ffaaf0a0ffaaaaffaafaaaffaafa0f0f0f000f0f0f00fa00f000fa00f000ff0aff0aff0aff0a55ff555555ff5555f0f0f5f5f0f0f5f5
  | 0, 12 => 0xffaa0000ffaaf000faaaf000faaaf000fa00f000fa0000ff00f000ff00f03333111133331111a0a0a0a0a0a0a0a00505050505050505ffaa0000ffaa0000
  | 0, 13 => 0xf000f000f000f0aaaaaa00aaaaaa000f0f05050f0f0505faaaf000faaaf00000000000ffff5555f0f0a0a0f0f0a0a0f0f0f0a0f0f0f0a05f5f55555f5f5555
  | 0, 14 => 0xff05ff05ff05ff05000000ff000000ff000000000f5f0f5fffaaffafffaaffaf005500ff005500ff00ff00fa00ff00fa00ff005500ff0055ff05ff00ff05ff00
  | 0, 15 => 0xfffffafafffffafaffffffaaffffffaaffffff00ffffff000055005000550050000000005f5f5f5fffaafaaaffaafaaaaaa0aaaaaaa0aaaaffaaffffffaaffff
  | 1, 0 => 0xfffffff0fffffff0fff0fffffff0ffff00005f5f00005f5ffff0fff0fff0fff0ffffffffa0a0a0a00055000000550000a0a0ffffa0a0ffffaaaaa0a0aaaaa0a0
  | 1, 1 => 0x505000005050000fafa0000fafa0000f5f5f0f0f5f5f0f0fffffffafffffffaffffa0a0ffffa0a0fafafffffafaffffff55ff00ff55ff005555505055555050
  | 1, 2 => 0xff00ff55ff00ff55a0a0f0f0a0a0f0f00000000f0000000f0a0a0a0a0a0a0a0a0000050500000505fafaaaaafafaaaaaffa0ffa0ffa0ffa05050505050505050
  | 1, 3 => 0xffff0a0affff0a0afffff0a0fffff0a0ffffffffffffa0a0fafaf0f0fafaf0f0aaaaafafaaaaafafffff5050ffff5050fffffaaafffffaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x81203021150e04030f095081202111551403020905508070b02015081312020950e0a02090550807021110504030f090050e030201055080d0b02095080c0b02095040a0209005030209050050807020605504030201005
  | 6, 0, 0 => 0x8040c02092860827120209056082612022505608040c1202246082304120222608040c1202216081b0302010560812020920056081202091f05604071e020900608071d0201056081c070b0209608071b02011a6080407021910608181702090560804161202096
  | 6, 0, 1 => 0x8040712023460807023310056083212020905608120302302f6081c0d1b02096081203022a296080a1202300560e0407120f09608073102250560802012c1005608120230152f6081202092e056080a2d0209056082304022c10608040302092b60812022a15296
  | 6, 0, 2 => 0x804073f0209608041202241f6081e170209056080a1b020905608043e12020963d0e04030209608043c2d02096083b1202090560804073a020960812020939056081238020905608371202090560e0c12020905608072d020936608071202350560804320234106
  | 6, 0, 3 => 0x82312022c056084612020105608451202090560812022c052f608441202090560812020943056080416120234608040d12020964207120225056080c1202250560807120219056040712020100608042d03020160804124102096080a12022a05608072d0201406
  | 6, 0, 4 => 0x8230712021160712020905006082d030209056084e12020905608071202112f6084d0209100560804120209206080c12024c0561423040302096084b12020105600080407020654a0702091005608040a12024960e071e02090560812480225056470c120209056
  | 6, 0, 5 => 0x80458030209608040c12023460807570910056080a120209056080702095605608121702010560804551202096081202095405608531d020905608071e0225056080702341005608462d020905608040a2d020960804520209516081250020905608040c12024f6
  | 6, 0, 6 => 0x804071202196085b12020905608040a12022a60e0712020105608120222090560807022510056082d170209056080403023451608040c3f02096085a0209100560e23040302096080d02091005608040712023560004030209005080712025905608040c3a02096
  | 6, 0, 7 => 0x80712096305608070230102f60807022a10296000e040302015080702626105608601202095f608125e02090560812480201056080412022c2f6080209101f0560407120f09006080412025d09608040c02095c6080416020910608043202011060802092c10056
  | 6, 0, 8 => 0x8531202096760812660209056083b02091005608126502090560e04030209056082d0302250560804120201646081202012e0560804531d020960804462d0209608230412022e6080432120234608070b02091a6083202091005608042d0302096081202011f056
  | 6, 0, 9 => 0x80702096d056086c1202090560804073a02016080d1b02091a607120209056b6080416023410608040d0209106086a0302090560826120209056000e040a02095080201101505608076902090560807120268056080c1d0209056000e030209055080c1b02091a6
  | 6, 0, 10 => 0x83165020905608040702092860831030209056083c1202010560804701202096080407120224608120209640564a12020915056080731020905608043202095c6081202016f05608030201100561407120209056080c12026e05608042d17020960831020915056
  | 6, 0, 11 => 0x40c1202097560807120234056080407120211608040702015c608047412020960812020973056080412020972608040209102064a120302090560e040302090060804030201516084d120209056084b020110056084d12023305608040d12020160812020971056
  | 6, 0, 12 => 0x812035709056082d0302010560804070b0209608040c02341060878120209676080a0209100564207120209056080c120233056040c120209006083c2d020905608771202090560804550209106081257091505600080712021150860120209766080c2d0209406
  | 6, 0, 13 => 0x80a120201056080702095c056080c02011005608041202097c608040a020951607120209057b6080c69020905608042d0302256087a120209056080712027905608030209510560812022515056085a120209056080d12020905608072d02254060008070b02095
  | 6, 0, 14 => 0x8043212020160812030225056
  | 7, 0, 0 => 0x8072d0209100570008040302011060804071e026205708040d07120209708070209301005700081202091f0560008046c1202096087e046012020970e0407120209007080407120201517080712020149057087d04073a0209708041202091f05708230412030201708040c120209767082304071202497
  | 7, 0, 1 => 0x87f043712020970008043c12020160807120209052f708230412023015700080712022a296000804120209646087d07120201057087f040702091070804071202302f700081c0c1b020960008071e026205608071e1b020905708040712022a297081c040c1b0209700087e6012020960008041202016f6
  | 7, 0, 2 => 0x8041202097360804070209101a70008020910150560804071202098170008044b0201106082307120209057080712020980057080402091015057000823120230156080c1202091f057081c040702011070008071202302f608180712020905708231202091505708040c2d1202097087e04121702097
  | 7, 0, 3 => 0x87f0407120201708040712020982708071202095105708040302091005700082312030230608043b120209057000804071202346087f043c12020970807022a09100570823120302090570804780c120209708230712026205708230412030230708072d120201057087e23071202307087d040702095c7
  | 7, 0, 4 => 0x803020910056000804771202096080407023410517087d04071d02017081c043c120201700083b12020905608071202090536708045307020910708042d1248020970823040a12020970804072d1202257081c04120209647000804073a020960823040c020910708041202096f057080712020925057
  | 7, 0, 5 => 0x81202011505608040c0209105170083071202090560823040712022a7081c23071202307082304071d0209708043c1202091a70008040a020910608043c120209057087e040c1202097080412020115057830407120209057087d041202091f708040c12022a09708040712022a2f700081202096f056
  | 7, 0, 6 => 0x804530712020170008040302095160804071e2d0209708040702094910700084b0209100560804120302010570008040d1202096081c07020910057080712022a0105708840c1202090570823041b030209708071202010540708044b02091005700083c1202090560804071202011a7080c07020910057
  | 7, 0, 7 => 0x81c04070209517080c07120201057087f071202090570804071202098570008040a12020160804071202092b70008040702095c60008040c0201106080407020910767081e120209150570004071202097b6087e040c6902097080712024c090570008120302010560807121b02010570008040c6902096
  | 7, 0, 8 => 0x804071d02016081c040d1202097087d043b1202097081e1203020905708072d020905407081c07120201057000804181702096080412020149157087d071d0209057081c3c1202090570804072d02091a70804071202098870887040c120209708040712024f097081c23071b02097080486071202097
  | 7, 0, 9 => 0x80412030201497088c04071202097088b0712020905708040712023409708078a12020905700082d0302090560804071202017670804072d0209107087e041202091f70807120209051a70008041b0302016081e46120209057081c047a12020970008041202091f608048907120209708042d030209057
  | 7, 0, 10 => 0x8040a1202306081c072d02090573d0e04071202097081c04071b0201700080402012c10608040a1202090570804071202098f708040c0209100570804071202092f708530712023305708078e12020905708230c120209057087f04071b020970804078d12020970804120209152f708180c120209057
  | 7, 0, 11 => 0x80407022a09107087d531202090570804071d02090570804072d12020170008043212020960804071b02091a708040c120209827080712020990057081c041202091f70804120302092f700081c071b0201600080a1202090560804071202622f708120209011505700080c0209100560804073a1202097
  | 7, 0, 12 => 0x8911202090560823044612020970807120209056770812030209010570008041202093960804320209105170008071d02090560804071202095f7080712020949057000e040c1202096087e0407020910708041b0302090570804071202099370008071b02091a6080792120209057080491120209057
  | 7, 0, 13 => 0x81c071b02091a708120209301505708040712022a017081c071b02090570823044b12020970823040702011070823046a03020970008041e17020960008040a1b0209600080c120201056080702091005297087f1c071b0209708230407690209708070209109405700081b03020905608040c120201057
  | 7, 0, 14 => 0x804071d020976700080445120209608041202091f827087f0412020915708230412170209708840712020105708072d120209057086007120209057087d040c0209107081c043b1202097080407020110517080c1e120209057082d12020915057000804120209436087e04071202017142304071202097
  | 7, 0, 15 => 0x8044b12020160878071202090570804072d0209407080407120209957000e04071e0209600081202012c056082d120302090570047040c1202096081c04120201157080407120201217087f040712020970823071202302f70008230412022c608041202012c057000804461202016081203020930057
  | 7, 1, 0 => 0x823070230106087f04461202097081c04120302017088704071202017087d040c12020170804071202091a70812022a09150570008072d0209406082307020910057080407581202097080407120233057081c044412020970804120209151a7082304070230107088c040c1202097087f04120302097
  | 7, 1, 1 => 0x804530712023370e23040712020970008040702341060804120302091a7087e07120209057081c04451202097080712022a09057080c12020910057084d071202090570804078a1202097080c531202090570008071202330560004071202090060008042d030209608040c1202092f7087f04076a02097
  | 7, 1, 2 => 0x80c12020905677081c1202091505708040c12020951708040c1202095f7087e040c020910708230712020105708071202096e057000846120209056080453120209767081c04072d020970804461202090570807120201052f7081203022a09057080407120234517000804121702016080702091051057
  | 7, 1, 3 => 0x87f23071202307080412030209497081c12030209057088707120209057087d0c1202090570804073102090570008045a0209106087e04071d0209708071202099605700084b120209056000807020110056081c07120209057080412020949157087d0453120209708044b120209057080407020110057
  | 7, 1, 4 => 0x823041202091f7087e040712026e7004a0712020905600081217020905608071e0209100570804070209102b74a0407120209057087e040c1202017080712022a05297081c040a1202097080712020961057081c040c0209107080412170209057000e04071202016000804120222096000807310209056
  | 7, 1, 5 => 0x87d040c1d020970807020910051a70804072d12020970008040209101f60898040a1202097087f040c120209708071202093305708049707120209700084d12020905608040702014910708071202098105708042d12020915708230712023005708044d120209057080c2d120209057080c60120209057
  | 7, 1, 6 => 0x804071257090570e040712020905708072d120225057087d0407020110708042d12030209708040712029a09708071e120201057080c1217020905708990407120201700080407026261608780c120209057080407023409107081c040c1202017087f0407120280708071202091f0570804071e0209517
  | 7, 1, 7 => 0x87e0c120209057087d040c12026e7000807125709056000e07120209056080c12022a090579c8304071202097080c1202090540708230402091015708079b120209057080478071202097087d046012020970853070209100570804071202018870804070209102f708040c1202091a7082d12480209057
  | 7, 1, 8 => 0x89e0407020910708230403020910708040d1202091a70807126a020905708040712022a097000804320209106089d040c1202097080702090110057080c121b020905708040c53120209708230712022a0570823043712020970008041202011f6080412022a0915708048907120201700087d601202096
  | 7, 1, 9 => 0x8043b0209106000807120225056080712020110057085307120201057081c041202012c70804071202012f708041203022a0970807120209940570008041202012e608120209150529708071e2d02090570804124802090570804078d12020170804071202250570823041202096f7080432120209517
  | 7, 1, 10 => 0x81203020905297087d070209100570807120201900570823044b02091070804073a02097670008040c1d0209608040712020921708041202092c05700000e040302095083b07120209057082304071202907087d23071202307081c0c1202090570823043c1202097000812480209056082304120201157
  | 7, 1, 11 => 0x80731120209057087f04071e0262700081202092c056087e04076902097088607120209057000804020110156
  | 8, 0, 0 => 0x82307120230600082307120209057000823040712023070008040c6012020970823040712020905800000804121702096081c040c071202098000804071e020910700080407120209617087f230407120209800081c041203020970008870407120209700087d040c1202097082304071e1202098000008044b120209600000804070201106
  | 8, 0, 1 => 0x8040712020110700000807120201056087f04071e1202098000804070209011070008040c121b020970008040712020105700087e040c120209700000e04071202096000804079b1202097000804071e12020170008040c1217020970000080702091005608230407120209108000804071202091f70008040702091005708871c04071202098
  | 8, 0, 2 => 0x804071202092f700087d040712020170804071202091005800000804071e02626000804071e1b020970804530712020905800080407020930107000008041202091f60008040712020149700087d04070209107000804071202019070008071e1202090570008043b07120209700081c040c12020970804071e120209058087d2304071202098
  | 8, 0, 3 => 0x823040c071202098000008043b120209600080407120209517000823041203020970008230407120262708230407121b02098087d04071e12020980000080402091015600080712020901057087e2304071202098080407120209010580008040c1202091f700080418071202097000823041202091570008071202091005700085307120209057
  | 8, 0, 4 => 0x80407121b02017000807120209300570804072d120209058000008044b020910600081c0407020910708040712020930058000804840c12020970008040c070209107000008041202011560000830407120209600087d07120209057081c2304071202098081c0407120209808087d0407120209058000008041202096f600000804030209106
  | 8, 0, 5 => 0x8041e4612020970000081202091505608040712022a09058087d040712020976808040712020905408000804120209150570008041e12030209700081c0407120201700087d04071d0209700081c043c12020970008040c07120201700087f04071202097087d04071202090180008041e1202091570008072d12020905700000804120302016
  | 8, 0, 6 => 0x8040c07120209058087d040712020930800000812030209056000807121b020905700080453071202097000804078e1202097087f1c04071202098000823040c1202097081c04071e120209800080412030209057080407121b0209058000804180c120209700080712022a090570008071202090540700088b04071202097000804071202091a7
  | 8, 0, 7 => 0x80407020910947000008041b0302096000008049112020960008041203020901700000804071d0209600080407120209497082304840712020980008040792120209700081c07120209057081c04071202091a800080c07120209057081c040712020905808230407126a02098000008040a120209600080412020901157000008040c0209106
  | 8, 0, 8 => 0x8071202096205700080412030209307082304071202092f800080484071202017087d04071202096e808040712020962058000804072d1202097000804600712020970008040c1e12020970000081c071b020960008041202093015700081c04071b02097087e7d04071202098081c0407120209018000008040c120201600080407120209767
  | 8, 0, 9 => 0x82304071202017000807120209052970008840712020905700080407020910517080407120209052980804840712020905800087e040712020970008040712022a0970008040c120209107081c04071202093080008230407020910708877d040712020980000080c120209056000008041202012c60008040c120209057087d1c04071202098
  | 8, 0, 10 => 0x87e040c07120209800081c04120209157
  | 9, 0, 0 => 0x80407121b02097000804120209156080407120209307087d040712020970804071202090170804071202091070008071202090560804071202090570804071e12020970008040712020160008040702091060823040712020970804840712020970008040c1202096080407120209627081c04071202097
  | 9, 0, 1 => 0x8040c071202097000804120302096
  | 10, 0, 0 => 0x804071202096
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e03e03fc00371bc3dc6ff09f000eec001ffdffffc44fff80080c02003402000000000000078f1c1b4eec2cdffdfc000000007ff7f
  | 0, 1 => 0x1ffdffffffffff80080f83e0fe03fc07ff2fc4fccff080c72f0f5d7fc27f92c44f4c80080e4b113d3200203fffff28a00000
  | 0, 2 => 0xc4210351200203f3fc4fceff08007c1fc1fc03fffffffffff80080fcb1fff3203fff1c878d7580fe0e4bfffd33ffffce378728a7f01f
  | 0, 3 => 0x340ec0cc03dff9ec7cf7d80fe0c721035d600203ffc7cfff80fe0c721035d600200003830007f01f030eec0c5ffdfffeffcffdfffe0
  | 0, 4 => 0xe4bf13d33fc203f0fc0fc4ff080c42103512002039fc44f7f80080fff113ffe002039ec7cf7d80fe01b4e002cdfc0001c07b07500fff
  | 0, 5 => 0xeec001ffdfc0000000000000c72fef5d7ffffc603800807f00038d010a280000392ffff4cfffff00000000000000e378428a7f000
  | 0, 6 => 0xf83003e02000000003800000f60180eec201ffdfff3c44fce80080e03003c0200003e3f84f8aff000c721e35d603f8392c44f4c80080
  | 0, 7 => 0xc721ef5d603fffe0f83f80ff01fffffffffe00203e0c00f8080000fcbf13f33fc2031c87bd7580fff1b4eec2cdffdff10840d4480080
  | 0, 8 => 0xfffffff3a0020380c00f0080000fcb113f3200203f2fc4fccff0800781f01f403f83ffffffce80080c02e0f403fc07c0003800000f60
  | 0, 9 => 0xe4b1ffd3203fff80f80f00ff000f83e03e03fc00392c7cf4c80fe0f8fe1fe2bfc07ffffff28a000001b40002cc0000300b80d00ff000
  | 0, 10 => 0x1e3c70e378728a7f01ff8fe13e2bfc0000c03803100f60f83eefe03ffdffe3c04f8a8000038d010a280000300800d0080000
  | 0, 11 => 0xec00003dff10bc0d44ff080e7f1f3dfe03f80e378428a7f000e03003c0200003e2f84f88ff0001fcffc3fdfffff1cbfbd75fffff
  | 0, 12 => 0xe00001fc00300800d0080000c02003402000001f07c07f00fe0ffffffffe1c38f10840d4480080184e0c209fc07ff2c44fcc80080
  | 0, 13 => 0x701e01d403f8392c44f4c8008038de1ca29fc07f92c44f4c800800000035d7fffff1c840d7580080c721035d600200ef7bf2bb7ff7f
  | 0, 14 => 0xf87e0fe0bfc07c0003b00000f7f0000000c5ffdfff2fc7fccff09f0340ec0cc03dfc1f07c07f00fe007c1fc1fc03fffe1f80f82ff000
  | 0, 15 => 0xfff1f3ffe03f83fffc4fffff080ffff13ffffc2000d03803300f600000000c5ffdfff2c44fcc80080e43103d1200203f2ffffccfffff
  | 1, 0 => 0xfffff3ffffff83fcffbff5fffff000eec001ffdfffcff8ff5fffe0fffffff3a002000d00003300000c42fef513fffff92c44f4c80080
  | 1, 1 => 0x184000208000039ec44f7d80080df61e37de03f83ffffcffffffe0fff113ffe002039effff7dffffffb7e03ecffc0006d0380b300f60
  | 1, 2 => 0xf83eefe03ffdff10878d4480fe000000c0000007c8240420800000000e0c001fc07f9ec44f7d80080fc3f03f13fc2000c03803100f60
  | 1, 3 => 0x3ffc44fff80080fff113ffe00203ffffffff80080e7b1f3df603f8392fc7f4cff09ffff1f3ffe03f83ffc44fff80080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3e83e83fc9023194a8c3e41ba003ffc0036efd7ff000fff2440ad2288308248902b711285078f1c5b4cc92cddb9680000038fbf3ef
  | 0, 1 => 0xadc44af7fffffffffffc7040c10fa3e9fe83fc957fafedfecff3e5d7161f1c125057daeedf6c9b3e5a4b336d3224697fffff00040810
  | 0, 2 => 0xd629a318248f83fbfedfefff3ef05c17c17c036fffffffc70c0db0fe804bfb0920435ca78c7092fe0a48ccad314a940a358738f6d01f
  | 0, 3 => 0x1404804c0306bdeefdf7c9bfe5d728831c249903ffa78fffb6fead700031c0010000058700049015530cc90c14b943feffdffcfffe5
  | 0, 4 => 0xf6bfb7db36cf97f8fedfe0ff3e58433361022469697ccdb5f895affff337ffeb56be96cddb5c89da55b4c812cdd99281405f05000db5
  | 0, 5 => 0xcc80014a9414822042012240d73fff1c36ffd5683204a07624028d214e3cb403e92fffb4cdbbf500333400224694a358538f6d00f
  | 0, 6 => 0xfa3a83e82fc90000efd0009bbe55a0cc9281da942b3ccdbcfad1afa03336c0224697ebfa0fafff24ad73bf71c26ff9692000b4c00000
  | 0, 7 => 0xd729eb1c24bfc3e8fa2fa0ff250ffffffdf3276d7e8a20fa0b6240febe83fb3fc9035ca7fc7092ff509444824d9306b58a20c6092240
  | 0, 8 => 0xffffff1834afc3c8ea0f209b240fea9a3fb2d8f83fafe8fecff3e005817417003697fffff840c99b5d23e9f0836c95400a7800092be0
  | 0, 9 => 0xa4b37ed32266d7c8fa0f20db240fa3fb7e83fcf9692efdb4c9bbe5fafe9febffc97ffffff000c99b55b40012cc9102b48fa0c20db240
  | 0, 10 => 0xadf77e143e7ef4a3dcf38fed1bffafe97ebffc93c0401001000c00fa3fffe83fefd7eba20fafb624a28c000e3c9002b48a68c20923e0
  | 0, 11 => 0x480000204358fedc60db3e5a5f376d7e276bca358038f6d00af22883c8248903eafa5facff2455fccc93fddb96b5cb7ac70d2ff0
  | 0, 12 => 0x3fb40036cf9748eedc209b3e5d23a830826c9001705805f00daa520881ebc1810a10848840801a008440820d9006bfa000fec24000
  | 0, 13 => 0x501601400368292c80b4c8900028c408e3d9006bdaa20f6c92240000003ffcd992b5c848c70805a0d729a31c249f81ef3327bf76e5a
  | 0, 14 => 0xfa7e8be8ffc9680005f000009b5000000e7cb503ffafeffecff3f501417c04c036fc1705d05f00daf05c04817c0306be9fa0fa3ff24a
  | 0, 15 => 0xfffbf7ffefffbffffedfffff7effffe83ffffd9280501001300c0a000001efcfd93ffaeedfecbf3e5a43336d0224697faffffecffbf5
  | 1, 0 => 0xffffe3ffffffabfcfffff0ffff5001edc0016e957fcff8ff0fffe0fffffe103026c0050000130040a843ffe1036efd692848b4c801a0
  | 1, 1 => 0x8400020c9002bde000f7c00400df69e33cedbfabffffdffffffefffe123ffe916abdeffff7cdbff5fb7e83ecffd9296d2304b336e4a
  | 1, 2 => 0xfa3ecbe83fe94210a7884092be000001c000000548248530c0900500040800100043deccdf7c895a5fe3fa3f83fcf814c23043012e40
  | 1, 3 => 0x3ff485fff2d40fffe9a3ffed9fabffffffffe4dbaf7a9e3df24bf8292dcfb4cc91b5ffc8c3ffcdb92bffeedfffbf7ef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 159 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 159 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 159 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 159 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 5 => 44
  | 6 => 802
  | 7 => 2443
  | 8 => 766
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc7f3587f9ccbc2ef89b370aec7e9eddec5502c7cf686f0fc69812f8c1dd5c14bc10e061b66de038b611e958b4f48cc9b487daaab1c7d7c2b19e882e9bc37fab915127788b775574845113ca7d1bf415781fc6c67772c30d7715b40475e0a4e374e4c1d87220cfbd6f18462569d1af605cce935f5a6aea96577d3bf14ecae56f4baa65134a6a53ec494d00b745762241392ada7a350515ea308c9c662c2ef6a92b272c8a2483c807104d890708dd8d18
  | 6, 0 => 0x131c91b912f6189b12e5bd5c121e7ceb121ad68f116daa301168f99f115c699611149eeb10f3ec8310c4659f1074ea5910580b85101674e80fa86b7c0ed7ab280ed412910dfaa7290db9108c0d7467d60d2e12a10ce143f10cceb97e0c87654e0c74e7920c6917d10b917b730b60d4af0b423c7b0b1384960b0d3fb50a721ea00a1a322609a0ecc4090d0cd208dbeb2908d6a9e507a9e1ac078e1a79074efd2f073812e9065dac4e05e1996d05ae0290057edce80504db7504eb98a004daae8d03fdd0e4034a50f2030325f102f002f802e41be1029d49700228f6df0220f5750201a07d01f94bf201c19ec601bea86c01b9375c0145eb2d00954d8c004c6e88
  | 6, 1 => 0x23e9890d23d5da6423be60f4236fa2da23317c9722daea6722900f2a223270e0221b563821e8197921a64d37213aa334212b3d4c211e1c4b20e3f4f2206861012060bf0d1f47d50d1f0af5da1f07bb961ecd1ef11e4988701e4935dc1e3baa071daff8c81d5d3d4d1c69ae7b1c1599361bbb89611b7c6c171b7896931b5c41721b2f13cb1ac177701ab958711a9983851a8b1b361a5a197f1a028ea819af85b7193b3fe31939281b18e396bd18b738bb1889c4d11881d3331850fa0e17fdeebd17a983b5175b609f17007d4a16a3ebbc16619d5e15ef0dae14e56e3b14b09c7a14a936701495d458148feb66148854e51482eab4144be1ce1402864c13578ee2
  | 6, 2 => 0x37839bb6375eeb7f36e0c8c0367c701b362c36223565606c3563c0c335283f6e34f69726346b5a8433ea1fb733e0fe8133e0214d33d1186e33a4ef98335942c732eaacfa32bc212b326bdda132273d8631b7148231a9ca4c311eb2f530acf63a305a03ca3037a9f73004ab2d2f6106612f4ee5b62f250bde2f1ce9512eb939ad2e7f55d22e3dbf352e2615862df574ca2d6c3d352cf5402d2cea59d22cc248482c7d6c972c28467d2c134daa2bc51bb32b90edbc2b5aa06b2b30ee962abf7f562ab2ef4d2a486cf12a0554e929ea891f29da35fe297bdf5028b0599c2871eb62284efdb926d39fe826ae60c425fd237b25fcde5a25d91c9c255f5d3624898242
  | 6, 3 => 0x47d02ee24783e75b46fbc17a46994c89465c0ce8464a84314644626445bc8d85458bd25e4582a9d0457ecc344493bcc044803987445a64f344404b20436d7cb442d8102842c5156a42030215418803ea41789e0240a803554059253d401d60fe3fdf3ff63f880f533f7513293f619d0b3f2ab8223f27b6b43e8e910f3e6230b63e4835ce3daebffb3d9b7f633d753d083d7428493d469dcf3d34fd413d0645b43c9cca3f3c08ea173bed1bdf3bded2e23bc9cccd3baf274b3b8959be3b530d203b2f94753b06b9273ae6e43b3ad6f9ee3ac312d93a760dcd3a54c2893a4fe3883a44950439e2d3ae3910e61f38d72587389e5ac43812b3c837a8c15537a5cafb
  | 6, 4 => 0x5ed34d5a5e6558bd5e6465505e590df15d27ab725ce5d6bd5c9cba6a5c5fcad95c51b8a55be4460a5b5987cc5af2abcc5adf21e55ad6efa85a3098775a258a4859b018b85977b6ec59510595593f3fd3593c8cb2587c9a5d5831d04a580278c757fed18057cf28435724390756de6aeb55f363ae55c44836550b875654dc61ae546b4b5b542e5f3753f2475153c241105358270a52e96ab4524430b25216f82b51fc531c51d80ceb51a2abf05129101a50a899ff50a3dff750a07b005062495a4f34280f4dc3900b4d4734794cc325754be3af604bd6303d4b16a4394b0050034a95cda74a770df549e9bdd54994beb949227e57491cb07c4801f91e47d77aa8
  | 6, 5 => 0x75649d227560563d74f441ac74b8a4bb746812f774384be8743317fe740fa1c673871e2e73335f2a72f4c3a77283ecce7273bd8c71f00ca671818d0070eddbb67087f2746fcc1c526fc9f63d6f12c6df6ed1770e6ea8d27b6e30af8d6e1290706d5967d46d405be66ccd02996cc7eb4f6c60c8366c3110166bd211296b5b985e6b3c10d36a5791c26a3372196a26d70569efa64e69da8e4669614fb66948723769167c3867c25e77676d6ea46765bdef66af469f65d9331465d5acf065494f9f6421aed66408ad8463b1213b63adc5c5630bf8ef62835624627be1b362648f2661d122bf60d1365660c1c9ac60b30e106057af45602f8f806003235d5f4fe526
  | 6, 6 => 0x8bb46c878ba5f48d89a2206389920c0a8935ecc288af6508878606f0877749ce87752bc786cf610c868b028686496be986230da68540b2c0851b4a9e84f4071584b79d4784a934f884a66b2d84a58f258468e22484538ba082f39e0b82d9d91a82d6416381f45db4811c9509807cf036800e498d7f3479cf7f2c32a77f20ae107f09a0e67ee1fb797e57e7e47d75a8a47d6b09ea7d43eb207d1d78d87cec07bc7c31a6c07c2f9a247bb1d3e97b932cd77b400c827a7df92d7a3742b87a276daf79dc1d7979ade66378f5c4ea78d4651878a0adc1787f3100786793ea783ce387774237bc77402b2476930154767a9b777674f7ef764e25a37604838d75922ace
  | 6, 7 => 0xa0941150a04ce0c79f79935d9f71bf5d9f2fc35c9ee3509d9ec4091d9e73bf8e9dcf8f4b9d914bd69c96692e9c61275c9c47e8b89c4602dc9c2fa33b9bbccf7f9ba8c5f79b78b6b39aa6535a9a08d16599fbed2a998b144598e50c2f98b4f4a098a7eb31985a4971978f987296cad76396c268be95766cf09564e25e952dddae94ef746694ebe72f94eb537794c8c91e94aa8ff194807a19942172e89419a4549410c9af93d47ee4934dc0c593353f2692e1a27292d12d55929c9514919675829176eaab91634eed90fa1a2190be123790151b708f6027958f411d858eedd4558e8330d48e4a58f68e295ee88df3f4268d4f91428cbe26198c3080968bcea97c
  | 6, 8 => 0xb0ba46edb0882627afabe873af9a10f8af13d515aec5ead2aea9b783ae76bf9ead9e5afaad456512ace26388ac8b1308ac855bb8ac61be06ac487f62ac354832ab794d5daae414aeaa2662b8a9fa5096a9df6cc0a97f79dda916c60ca8fe77f7a8f53bcfa8af4846a8acaad1a89609a2a88beac8a8886ecfa85ae01ba83611c9a816916fa7c6d79da7b94316a7b032f9a701755aa6f8647ea6cea6b7a6be4d0ca67af20ea58e1376a4f9e96ea4b642daa4a86a5ba4a0ec56a43a053da3c7560da340fec1a2d293a1a2c5ed78a2b09fbca2a8cf2fa29fc7eca22f9cb6a22e56cda2248bc7a21f4995a1b482c9a1b2e7c1a17d0541a163e597a142baeda134f9a7
  | 6, 9 => 0xc6ecad21c5ec5a1dc5474a24c528bfa7c5284014c4e4e1abc43e01bec3ce327ac2e6ce90c2d7266bc20d9c93c1d1d854c172d3fac151a676c12e52e1c1298a7fc118d8fcc049791abfeba19dbef4421abec1c79abe7c8b74be73b4b0be6b8fa8be53d1a0be38cc03bd7640ccbd0746dfbcdc4527bcc57cb3bc461c52bc0a3035bbdf0149bb941f65bb4729dcbb45f261bb1d63a4ba83172ab9ed828db967f0c8b9326ce5b8eb09beb8e8ff31b81d63e3b719d7c2b7183819b7160ae5b70fc974b707d81db5e056a9b5135536b5013722b4e4fe7ab4e050c8b467050ab4510ad9b4138c68b33f238bb31e8e0bb2d32a4bb1c6ceb9b196b44ab154cbfdb0e87d58
  | 6, 10 => 0xdea13256de752034de1b63bdde04896cdda065a5dd8c5b14da2d68d1d89fb971d8667453d85a2cf8d7d5a244d770cd06d71a978ad7143d78d6f68a38d6f4c0add648397fd63b0b7bd5809cddd579b220d560b5ecd52db17ed529f395d5261d26d460ed1ed44416f4d3f8a808d3947115d38c8441d37bb842d3079b15d2c9d354d2764f44d1c2bf1dd13e3a2ad08d2951d034bdefcfec3847cfe30fb9cf7236d4cf237e82cf074d52cedd5bf4ce6a91c0ccb626e1cc39c287cc1a7deecbd214cdcb4c6ae7cb14b52fcadb9202cad127d2cabca80fca425810c94bd8adc92ea60ac91c61b5c8d66a2ec8bcb8d2c8ac5b58c7716fe2c74ed610c7424607c703f07f
  | 6, 11 => 0xf5737ddcf4a93afdf43af42ff3b025ccf37d2702f332513af30aa401f27ea0a8f1c623d8f18093a8f1516e00f15169ccf11b98e9f0c73e35f09b067ef03998fdeff1fa0dee2adedeedd73e65ecf45b25ecf41967ec87233dec4fbd08ebc743a3eba41da4eb4dbe4deb441abdea8e05c1ea799c7eea1d99d3e923d34be91d4565e86265e1e84bc5c6e82616f0e6fdc6f5e6828bece63aeb34e5b14699e5813387e5699054e45251fae4084f59e3cc0025e3248721e2fc742ee2a2a242e285adace242d37de20e22eee1cf81c6e1cc8fa2e1743e10e159adf2e10bf1fee0f88a77e0a8aec2e04f5878e0390253e00d8547df9f0644df78f0c3defe96badea3e84d
  | 6, 12 => 0xffec66faffe2a264ff4bf770ff25348cff0d8e28fefa7457fe937de7fe02fd28fddc93cdfd46763dfca3708efc401af7fb6f413afb379066fae734b6fab93664fa55cb11fa2806ecf9c60c02f9bcf147f95fb149f8eddf2df8b3d509f835839ff7b8fae3f7a54eebf77e1e9af6b5f835f6886c31f62c2b1bf629a60ef5f12956f5ecc33ef5a45a1d
  | 7, 0 => 0x8ef869608e7723608e2c15c08dc7c7b0889a5ba08743952083b7bbc0810d06107eb8bf307e57c6a06e75b8c06999661068ce9a40687d6ce064c61470601e8f605e7c0fc05cc009705c9481305abdd1305a7f4190598ea4f0587e53a057c87370575aa2e053b580f04d901bf04d6d93004b8df7304b5e9ff0488d7a504887fe704886bb1044745fc04374fdf0434f8930412892803ec9640038c83d9036436be035a89b90342ace3031af4c2030325f102d3543102c604f30297dd02028b734b0278fe4402669c5e022ae010022ad7e0021b54c50200d1f901b46610019d90a600f18b1500e8f12500e0828000b358a70088ae17003c872b002a8089001ed4a4
  | 7, 1 => 0xeb4bd480e7c59690e70cb270e362e320df79dcd0de3b55b0dd7307d0dbd7f980daf36650da693750d9bf9500d8ca62f0d8b41dd0d86dba40d79d9740d6d0fc20d12e8400cfd41c20cfb2fe10c6469370c6188d90c5dafb40c55c0050c43ff290c3c0b460c2693fa0c0ace360c0021b20bfb6ff40bc4958f0b5313690b4fd19b0b3d70130b2eb7570b122d8a0b11c6cd0b0f5a520abf38060ab4da9b0a8d848b0a562c3b0a4f42020a36c12f0a2865050a1a32260a16ec430a0b8f2909fff53109f7e23309f279f209da4e8509ae89cb099f7102098fad67097fb3750960e41b092c9001092ba51f091fd17a0915c02609013afc08fa529f08f6636a08f32b04
  | 7, 2 => 0x152a9d65152a8e2c1494f8271491c8181489169114758cbd144772a713e13a6e13e0c46413cf3d2a13c1f59a13b0cffb13b048af13ab9df613a1a95f139a854f139a46211379219c1336005a1334dfce131c91b912ff5f1612a174c212609164123cfacb123712ac122f9fe011af52d7119effb6118f0e44115e7213114123f5113f3cb1111f8f1c10ea2a0610d70ed510d6a0d110a3a20710a19ac4109b27f8109192411083c8231083197d1060aa12105a2ecf1048f13e1013c77110065c4d1005fe010fedb9b10fc937ce0fa8aaa30f87f9b40f7dd02b0f79a0070f63c1eb0f4f58080f4807070f3458d80f2ba65c0f1803300ef8f9200ee5fdec0ec17ddb
  | 7, 3 => 0x1bc09ddd1ba992b31b8f739a1b42b1e41b1c3f9c1a9f88d11a9df5041a9b6fb71a8e1b351a77b4fd1a61f3671a5e7d251a5b607d1a499c5c1a387f511a30580b1a22a7561a12382b1a0ba08219c91afa19c8f676198ab186194950cb193f20561931eed718e928e118e64e5b18e1caf418a78f0c188895371874b4e41868c04b1861c1e51844755918429d74183ff8101834cdfb183107f5182a597f181cff91181985c817eac01c17b3a85a1787f8a117701bcb176bb69e17007d4a16eb239f16dba57516da62f116cf221216a783991695b400168a3f6f1652c794164e8b7f162e40e1160c956f15f7766315caff8e15c0d9a3159cf6ac157ab0eb15496f74
  | 7, 4 => 0x233f5d2f23192d7822e3d4ea22b3fd1422ac2ede229ca8122270a3862268518c2264a50f225ac35821d5b6e221a9fdee219a7eaa2158c68b21294e6321289ec921022c8120eb509620bdc87a2065f90a205d3b1d20168b2a2015ee1a1fc6ff321fb3aa371f949af51f92d1c81f723dc51f5f37011f316ef81efe6a8a1efbaac81e9b5fa41e740efc1e71c90c1e55d3ed1e4b19101e40b0231e38206f1e31a62a1df2278e1de052241ddbf8b31dd4b4591dcd0eb11dc421431dbd1c4f1dae04a11d9ae64c1d7d22351d5d3d4d1d14e11e1d0b20141cfbc68b1cf625231cf18bab1cdfb32b1cb9f3e41ca8b6bd1c47ce271c45c3981c2df5101bed72f91bc7c0f1
  | 7, 5 => 0x2a6988642a4542e92a40fe1c2a09bb5f29f52f6329ecd1b829cb431f29c4d6072932c99629218d5228fb1b0a28dc24e8289c50f0288de8a12886b73b28822c132871eb622856209e2845d940281cc7bc2807398727c1683127a69084279af1f52790d2ce278ea5a92787c0872712da9127018f7e26e31d5326da4a5a2699c1fd2682138a2672a42a263521b226270c9c2623335d260f9b8a25bd323e257c4a5b25745cd5255e7bcb25456c7c2517ff2824d6385b24c3bf1a24abcc2124a46f36248e18fa248ceea924881fcd2473ab94246efac424625a512427f07624256c172421a4b22406c30a2405e16d23e6692b23d6198b23a70eef23a6b9b1237575ef
  | 7, 6 => 0x32cd9bd432c8ce8c32adf21a327887f83277e359326e1f0b324d9a7f3247e78132179984320dc10c3202ea9d31f1902b31d1fb81319e428d3139126e3129357330e888ae30b044c1309b6680307cdf6e305344f8304ad1902ffd9bc62ff5e1442ff52fd92fe8d2dd2fd7b8fe2fd30e452fcd78d82fc5c31e2fa6255b2f4659d62f021dfe2ee1ef002ed9e25a2e7c25962e65ee392e3e02242e390f6a2e296a1b2df6655e2de67a792da0e3fc2d7db8df2d76bfb32d40bd452d1697c92cfb673c2cf5402d2cedc8f82cecacf12c73f4b02c5e431c2c2c15222b9d48ae2b8ad0c92b86ab602b2aacc32b2a66fe2b1ac1162aaa19742a87922b2a815de32a80367c
  | 7, 7 => 0x39ef04e639d7f63c398d3f373981a18c395fd1d43945cef1393e1830393c783e3933af113914513c38d7d57738c2159a388fc939388d58c6383b272638367c6d3833505538202488380ba2e537f0654737d5595737c282eb379b889f3799c9ca3778cdad36ffac7036faa3d636eebd8f36d7a2e736d7a02536979f0f369213f73668c2193657dc4935ea576235d9275d35cd5c303590f999356fae3c3556bd4b352e818b35093b1c34d76d8934d4d82534d298c534ce99b1349367f234871feb347ce367346dfa8d345d468d3423ccd733ed367a33e912df33cc68c133b0954e33988fc133978c1a338ca5e9336545d2335b928f331a3d1c3305828b33030424
  | 7, 8 => 0x3ffa5f1a3fe6b3ad3fac9d623f7513293f713d6b3f6f3bfc3f51250e3f4436e83f2faa393f1c352c3f1033cb3ef0c7403ed0fbd93ec8be073ec1a1983ea334a33e9ff3e53e8e914d3e79f4093e60a6713e2959693e229e4b3e17eb9c3e0a7d053dfb65573de6dfa93d9591df3d8eb3e33d8c605d3d88c68e3d6241d43d5e093e3d4b949d3d3b68c03d0298df3ce9876a3ce8496c3c7fc3dd3c4920a63c47e6d73c34a86f3c2462683c1bf11f3bf693cc3bdf05e83bbd36303bbc14913bba87403ba2f93b3b92ffa23b9278d13b90129a3b8ed3923b8382913b5d10493b5cfbf73b3c2b6b3b1af2463b0fca283b07b9423ad0010a3aac4c443a8c230e3a0a5209
  | 7, 9 => 0x45eee5d845e7fa2545c13d3645af2c92459662cc456518164564f9a445502ba945408a55453808ae44db79b044aa4e5644a2632044849d574481eb8944611d73445649464427d84a44237a414404526743fc083743f46fa543c2d6a543bb403e43b0ca61438d6fbc438cbde54373c8be43619a74435cf6d6435b7d41435b0f2443306a554329086e42e5bff942da3fb142c099ae42b6e303428bd5b7428ab5b942848e15426b710c4244fec442196e95420190e741f7d54641e82df1416052ce4141c0774125757c411a1bd940fcc6c040d08fa3409fdf8e409bfd2a40907cdd4069a5d74065e4424061b8be4059253d4038f4b34034da11402c75ed401de3be
  | 7, 10 => 0x4d1b74dd4cf63ec74ce3a7e64cdff1574cd6d55e4cc0bc044ca87e474ca5291d4ca4ab114c68960e4c50f49f4c3dce304c3c878f4bd18b054bbf5e554ba8258d4b9257d24b84193b4b6743674b5d49c34b5ac0d24b2812be4b2253374b16a4394aa7f5634a9f2e464a6d2f4d4a66069849eff5f449df233349c833de49bd200649a5c47349924b4f4971837a496eee08494c87bf493a3d1d4937af0c491cb07c48edc50448dbaa9148d1ef0c48d02b6748aedc7848ae5d4748974190489020f248566a5b4846978b47f9d7a947e2cab447de338447d1a37b47c25c1547b3127e47a6f9a947406c2f471883e646b9641746a68bd7467d6aeb4645cc1f46438f2b
  | 7, 11 => 0x54a48b4554828233545781c5543a97305431900e5413d08053fc1d2153f2cf3853bc301e53bbd6e853b8936c53909c1c5371a5d053520f635342f5d053162f4252bb7fc152a762f152a45ff7528e6b2c527261b35244edb1523ea7d05228d43f52064a1951efcdd751bba11751b9cf4551b63576519bc83b518b78265176962951530d22512280e45113b6f85105084050ef325250ef0f5450bd042750864b9d506b2dab505eeef95042908f5020bfd6500961285004b90e4ff6a1fd4fe2267b4f8f778e4f71d4154f4e15554ec2b0cd4ebfcb4c4ebc6d654eb991f64eb34eef4e8670204e6fb7c64e05b19f4ddbe6554dbaae1f4daaaf374d63f87f4d5dcd2b
  | 7, 12 => 0x5ac443775abdf96e5aa1dc3a5a9fe9205a9af4d95a8759b55a57b2e65a53d2895a06503559fbf21b59eeac1e59e85d6859e4807d59b6410c5962a6fc595e213d5957f7045934d8f359347af758dd29ef58af5a71589dd1ed58958aad5888e8295883b82e587cd984586eb75b5812d4b65806763757f9a51757c189a357bbf03d57b5645157b1a9c857ab76d1579ea3ef5783ff57577d1141576cb25c5724a3a057098a3456b1fcfd567afa51564188945639d0dd5624cd8c560f0c4255ecfe7555cf5ec255cdcf1955bfa46455bd0ef255afda8f55a41e015588bc4e557be24155727c17554c07d2552bef73550cdb5254ff156354e98f7d54e0c8a854b82ef4
  | 7, 13 => 0x60abec7c60aa305c60a62533609360d0607e63876050a65c602380a060230c98601b90dc600f18ae600a51085ffef9ed5fbfc6ba5fbd4aa55fbc9cb25facceb05fa636dd5fa0304d5f6fd22b5f577aa85f22ba605ecc9d2e5ec347775ea9b2d95e824ad65e73df135e71258d5e590df15e5246255e4eccd85e3fcaa65e3deec15de8e5db5dd3335b5dd236365dce580b5d6d13e65d64b2555d61d7e25d56f4865d1b33ec5d189f145d03e55e5cbe2ecc5cb9c8565c9cba6a5c95478d5c52b90e5c44c2e75c3f35e95c3eafb45c28ef4b5c0975475bd0e3475bafff2f5ba454cd5b9583c35b898ce75b898aa55b6093d55b10d1b75b0b5c275ae557f75ad3fabf
  | 7, 14 => 0x67de180f67b5871967a4af04677f7e4b677064b867590c036716b1416714df04670c1aaa670c1a58670178dc66fa0d3d66e15d8466daa65966bbda14668ac46f663a678766167ca465d51a0a65cff56c65c9372365ac4227657539fc65494f9f65248e6464fd7b5b64f7af0c64e0ae6464b4ca68649befd2647ff0ed6473e4d3645ec031645e75b864559dca6452889c643018b1642147f863fad21963d2204163cd436163a920e46377be18633c76c36328a08263105d80630bf8ef62f01fb562dfcf6362c9ad6d62b8d1c262887c906287f1c762495cd3621d7fac620d7aea6174733b6167faa461677c8f60ed404460d5ed2f60d219f960d1365660ce947f
  | 7, 15 => 0x6da667d26d9046816d8b90256d2e2d406d11f74e6d0e19726d0235a36cf187d06cc2f9956cbec5766cb5f6c46cb1eae26ca3716b6c8f5cb46c85067f6c7ec19e6c6dfc436c5d39986c390a986c2a1b106c1a21536be1f86c6bd3d6376bd179f16b8936416b86ac8e6b7573746b3c806d6af912b26af29c036ad5cf626ad136d26acfc5c76ac7ced96abe90186a8966cf6a6405f66a63d1dc6a53d8c06a3497026a1fbf4169fb3e0169cb68cc69bee4306992d3cc6950f80a693a4a3a691f4fc2690c4fb66901ef8968fbbdfd68dd81a868aff11b68a31ee5689dd7fd689243686847385f6843d321683365e268298c09681f04316809b71d67fe201967e81ccc
  | 7, 16 => 0x73ae8fb7738ffed4736f034c733c8c2b73341f4773186c6172f8490072bf81937296fe817273ef4a7248ee2872072ffb71f53b4b71d8d8dc71cb064e71ae334071ac9dcd719d63247175925c716d14a17125a6007118173370f65df270dc05cd70c48c3d70bde80e70a458f470a1c3947087f274708027f6707e399b707970d67015d47b700f2bca6ff741ce6fece49f6fe073e56fd1d1596fcc1c526f994c526f8b24a26f51e8616f4515e16f3e409f6f253abf6f06f2ac6ef330726ee83f256ee6d7d06ecaf0946eb4c89d6ea6f1676e9ec6696e72e3af6e6ddc136e545d4d6e19f2866e17dcc16deb7fe46de13f946dc294256dc1de176db722376dadc756
  | 7, 17 => 0x78cce288789cbeaf78963f6f7892f1bb787f24c778783bfa7868423d785d879978371551782322e57813a145780da8f477e8b37677e119ab77d68fcc77d155bf77ca71f777a24c897772045677719d0877550f4f7730d2bb76ff5db376f04d2076e194e676dde86976cd884f76b0bcfc769301547673d9c7765fa8b5763ae9d27636d0b0762ea1cb762c1232761989b676157c6d760d051a76036c5c75e4624c75c0dbd275bf31517560563d75319e58752b59777516ccc874ff424c74d36e5f74ad046b74903862747445fd7471dcfa746a3c0374667a767450ef8874384be874363db67407fdf773d87a5b73d13d6f73cd9f3573bf068673bae13d73b4f2b7
  | 7, 18 => 0x800d27707fd139c07fb3b13a7f8f6eb47f4a41f37f3d13bf7f19fde47f18aeb27f1508797ec750327ebe86437ea826957ea3ecc27e9b48d67e7c16927e2094117dcbc00d7dbe549d7da6c7a67d6894a27d5109f17d1525377cfd5d7e7cf1c7c97c8e04337c807ce17c7ac5407c741c8f7c3c96ad7c2ada5a7c2ab1ba7c1ff2437bfd5fe57bfbfd647bf8e77e7bd980cd7bafeeb17b7a83587b4c123a7b366fce7b215b757b1919e97b1206457b0514247aed50d17ad74fdd7abbfcfd7a74a95e7a6d1b007a65fdab7a3c0cd479faa3aa79f488bc79e2a90679dc322079d9b10f799e31e4798e970279510e4f7942a43b7931bf6d78fcbb2778f5c4ea78f19255
  | 7, 19 => 0x8687fedd863d4efb861cd824861697d985db168485d9a32385bdb64b859a85d9857fe0578571ef1a8561ba89855c6530854d7fcb854adc118531b6ac852674108514a9da850478b684e3246184e112a584d7723384c5da8e84b79d4784b4421184aba883848834448457b172844a66fb84313f2a8424b0b6840de2cd83e064f883bfbdf28387114b836051ef834abb40831ba939831446b882e604f682e34a6382e19f2b82a7de93828e6a2a8282d889826f13d0824873418238deb281ed029f81ec3fe281dc5bf181797a6181726cd58146221d812fa48b81234de5811f7aaf8116bddc80cbc43d80c6469b8099d80180667980805c76db804d2927804c5aa3
  | 7, 20 => 0x8cd3ac948cbc930f8c9aebba8c9949928c818bf68c5a88e68c4607438c2c2f648c017fdf8bf89bae8bca830d8bad8cc18baa6a8c8ba56b9d8b72f2688b66cf9c8b656d298b58bcf68b4252158af6f8db8adc38ec8aca377c8ac3d5978aa029168a28b0a88a0a240489e8a2e789e33fb089d5295489c1f1b88993b3858987aaf0895f0d40895db6348958c85f8953e165894e7b89893ec0968932561788fd51d188f3150d88d8c4f28897aaeb8878bba38876ecbf8873edaf885717d388550107884b80cf8833630a8825d72f8806cd1f87eaf9ac87dcd4e787cf518b87ccdf0187bdc56e87772dc9872939d6871fbf38871a19df870a69ad8705b64d86b58f44
  | 7, 21 => 0x933b409e9303b02e92f3376392db42fe92c4f0f8928a28be92831332926ea95e9256121a922dcd7d91e5cecb91e278ed91df81f391c6c4bb917c316a917494fa916d38739162cac4915cea14914196309136f96e911f36b19111ecf39105c45490fb10fd90fa7eb290e93cf290d6552e90cc7a8690b296d390a5d25c90888375906a05959050e587903ceb579035e74d902e85e2902db54c901b3d3d9000a69d8fdd5d998fdb4c008f9b29e68f8d46918f4561108f3271f68f04bec58f0234a88f0229538eec97308ee6b0a28ec044658e7cad3c8e17fc828e1017ee8e0682918de9a5a68dd8f0db8dd1f33d8da312cc8d853d788d15cb928d105a4b8cfa5209
  | 7, 22 => 0x987916a2987193419870839b984a8afa98402163983f42f7983eb6c5982f73d29823f08298236db398147f2098121399980dd3e0980b8f5597d5eaa09796e3bb9794d97597830922977550f99761daab975b95ca9734b18b96f389b296ec53a996cd5bdd96a6f243968d47c296884a88967c5cde9666b2a7965e1c71965a538f963594a39631c302961f6e03960c66c795b4af3d95a6e9499589dd489583ca159577c3e59558f1de95581d08952b79de950e306e94d1090f9491e76f9466da4b946686b39458481c9455ec189440d6d8942af5d1941affeb9419e3939401e0a693ea2b749398ecea9391d8c193735d2793689b969365b3d29343802b933e1715
  | 7, 23 => 0xa0b02db9a0aefadea0aef168a0a180a9a086dbdb9ff38d789f99b7229f8186079f1311e29ef15c889ef14d789ed849a89ecd97fe9ec020f49e6cd3009e5260c29e48511d9e10ae989e02983c9dff32e19dff18439dee32299de028d19dd13af89dbb595d9da308f09d5aaee69d4733729d3e2e2b9d2829629d1832e59d00b7bd9ce12fcc9cc820cb9cc4744e9c62ceaa9c5af4d49c35e4c19c2bdace9bfcc0739bcd0c289bc61ad49ba8c5f79b891da29b629a0d9b5e11429b3190c29b311c5d9ad92d779a5e38d89a40dc079a2711c59a1d37a19a16393b99fba19499f5d2c099ee7faf99e77b9e999f5e0299726d0c9904e11b98ea1f6598e54aae98aae84f
  | 7, 24 => 0xa6d55f93a6d1ae40a6c8cf8aa6bae401a69f66cda69a8663a68aafb1a67c4b54a661d261a658e68ca652c231a64b5616a5a253f9a5a19c53a59d35dda575ebd8a5413162a528f818a4f90939a4ef256da4aaf058a4a51228a48eb27aa48e424da472116ca46aef94a4631037a45bf4caa45b4383a45b2434a454fea2a4446144a42915b8a3f0deb3a3e50098a3ae1798a3a9b6b4a361a76ea33bf427a31d52f6a2fa2faaa2edb34da2d5ce1ca2d49435a2d2aa06a2aa1c24a271b148a26708c6a2516a17a2475cfea1ff3a93a1c86e9ea19fe14fa17d0541a16dcf1da169b98ea1495bf0a1433a7aa13b9280a101ecb5a0ff04eea0f5bb35a0e2e2a5a0b3da36
  | 7, 25 => 0xad12b996ad0d21b8acd4fcc5acc8b775acc50af8aca7e99cac92a1a2ac7d5142ac74f2c5ac44d72eac16001eabf898a2abf7402aabf6549baba2bfe1ab736f43ab663bd8ab5fad8cab2c2f14aaeea965aad9ad73aad49031aac584ecaaa97169aa9db08baa76de3faa6d5190aa5f31eaaa4d9d05aa471273aa3e8d1faa352792a9c353fca9bf9ceaa9a62915a98d55bea98599efa97859d1a96649c0a9473fb0a93c5c2fa93a4eeea91aa052a91641b5a9129538a8ef159ba8e50ba1a8acaad1a890cb93a87a6be5a8745f2ea8542dd5a84c0d0da8385a62a83611c9a825bea8a804b691a7d73e8ca7d3d23da707ae86a7010fdea6f58703a6e7d99aa6dd2612
  | 7, 26 => 0xb383721ab38055ccb37a0a35b35f0873b34114bdb339a31db31ecb70b2e28036b2d2a895b2679f70b262fc74b2528546b229b465b2142571b211fce9b1efbd3db1c5136bb1ad5c9eb16c9767b15f0a1ab11b587db0f33312b0e8fb43b0dcd364b0cbfc68b0cadd84b0b7664bb0a31f8cb084fc6cb07fdb42b06353a9b04e7347afb43dcbafabe873afa9ec20af96640baf8a1511af521f7baf4d30a3af341158aee6ef2aaee0c823aee0bd9eaec1be13aeb529b0ae81e2a1ae807108ae6bd0eaae664756ae5d78a4ae401e56ae2341a8ae189ea9ae0966a0adfac3d4add95a00adbe9f2fad7b5817ad609f3aad5e69bdad59885fad3b22b6ad178e4dad151e7e
  | 7, 27 => 0xb9b3f254b9ad9150b97fb588b978d79fb96ea04ab952687cb95241d1b931e5ebb8f5f5c6b8cb70afb8ac05b8b8ab55b8b8a334e5b88c177bb85b3496b8251659b81fb8f3b8016899b7f40649b7e895cdb7e5d99eb7df192cb7d8c7e1b7bdd87db77d91f6b77cbe02b758215fb74ac1deb749f525b7335d5ab72a20e0b7030bb5b7014562b6f97bc0b6e3e77ab6cde97eb6c342dfb6c240dcb6bfaec5b6652797b63eb54fb6395de6b601c922b5f5dd86b5f449ffb5bd7dd5b5650ca4b5561197b52c516ab50d3979b5071f06b4d5f187b4ceef91b4cb0fe6b4c77e7bb4b43b01b4a5a8d2b48f4924b484a335b4802739b401175eb3ed0e76b3b8fb0db3ab180c
  | 7, 28 => 0xc021e8aabf57004ebf4a0935bf1af8b4befa33ebbeefe016bec4fab8be8de401be5e0f4ebe2d8987be262d06bde05ad2bdd6ad2ebdd2f880bd965050bd7640ccbd758a18bd6aaac9bd69cb17bd44bb7ebd434ae8bd3a0ef0bd04d853bcd81da4bccbc0cfbcc57cb3bc9c1792bc819cbdbc67b78dbc60c39abc4a2129bc44a856bc37cfd0bc3511edbc29645cbc190613bc08f2dabbd00fb9bbccb71fbbc0c5b2bbaebf8cbb9bbf5abb905b4fbb5e4fcabb5e49bdbb351014bb2ede88bb0a82ffbb062024bb02114abafbcc69bae32ed7bad6282abac8c892bac8bc7cbabe94c2baab998eba6a060bba5c4cf0ba49024aba277aeab9caa4c5b9c84f69b9bfcdc2
  | 7, 29 => 0xc55bcc56c5459775c544771dc53d4e54c53adcf8c5166a2bc5116e2cc510c58ec4f84c6cc4bab5c0c4abe9fdc4a95580c49030a6c475cca8c44fd19bc44eb239c43dd40cc436b6b7c4131c97c40bf967c4045b33c3eda520c3d94305c3d73c5ec3d3b0b0c3b673a9c3608e1ac31a2909c2f77cdac2b34881c25456e4c24fea0cc24fdb11c21e1d2dc21ceb42c20d099fc1fa69dbc1f3dc83c1ed4205c1ec0e17c1e95167c1e82bb4c1e45a51c1ac80b1c1a34b96c194ac71c1909b30c1749118c168919ec162924ec142bd62c136f094c133ad19c130d326c130435bc11713aec10986fec10148dfc0fc5b94c0d4ce56c07d355dc0781541c0724616c03b2f60
  | 7, 30 => 0xcb1fcdfdcaeb215acad127d2cac0ab5bcab9af5bca881039ca81deadca75d133ca4da942ca4936c5ca21df9dca1d13afca05b315c9eaecbdc9dd14b3c9a19455c994a066c98d9afac9882fdac982b7f1c973a043c963b05ec95b70ffc93fcf38c93a29e5c8f181bac8f1671cc8e6e467c8da59f2c8d14148c8d0bbb6c8ae8308c89b3b9bc8972afdc892c940c85fca76c839824bc82aabddc80ba1cdc7fcd380c7f80681c7c13711c7ac70b4c7a05a9cc780a010c76fec33c76e83a5c7504573c749ed53c724a330c704a2ffc6f9e5f1c6d0e1b8c6b92d9ec6b0c3dec6af3317c6805520c67ff42ec6419459c6025fccc6005330c5c26e8fc5b45216c5ad171f
  | 7, 31 => 0xd32d69c5d2fee4c8d2f559ecd2a192b0d25af86fd22b170dd21cb9edd1f86767d1f3036fd1dce080d1da2873d1b66e38d1a2f900d1937343d15c292ad14e7875d1077428d0f9f2e2d0b0b45fd08aa771d0653eb8d056d344d04a74fad0354d02d02d9e58d00d9c13cfde2d16cfd8c922cf81b432cf6e674acf61136ccf531ce7cf463bbfcf30be4bcf186fd5cf11b43bcf0f1ec9ceec03aaced48a74ceaa77a3ce773a31ce767132ce70a25ece2babf2ce1d0d64ce1862abcda2c50fcda08527cd91a981cd701032cd601a4cccd0a3cdcca16fe6cc91dbb5cc631b9ccc48ca8fcc453f00cc43b551cc0997becbf43b8ecbd25794cba6c5cacb5ee674cb291ed8
  | 7, 32 => 0xda5115b9da0210d3d9f0e5f9d9e10c6dd9d99cefd9d915d3d9d316fcd9bc0100d9a32d67d9913b66d95c60dfd93edd14d930e0a1d9295b97d92316b6d911d691d902b4c3d901e42dd8ef90d0d8dc336bd8d122f7d85d3f4dd8582c43d84417a5d8261e27d81d6409d7e99999d7c48194d7add915d78ffe98d78f6573d766e1f0d750dc1dd726f36dd713fd92d6ff70d9d6da5928d6b3fea9d6b3e7b9d6b2884dd69a8e23d678be6bd645d21ed6433e3cd63c81b8d635b119d616c04fd60c267ad5e8a512d596d2bed55db243d5317b53d529f395d51c5047d4ba9e75d4b76b4dd4851ae1d44a5d76d435f714d41957c3d3c76aebd3a5e260d39e665dd36c2c26
  | 7, 33 => 0xe1dd772ae1cdf40fe16f3a00e160517ee159561fe1502ff0e126d98ce11c58ede0f41d2de0bfa6cce0ae1454e0704510e05e00cee03453ece02e3502dff9e2a2dfc713b6dfb2d21cdf74bb7adf5deb5bdf4a2a13df483b86df4725fcdf437ad6df218b3cdefe96badefd97b0deefb39adec7c824dea1f402de8e6a2ede650b96de3e239ade2f0a1ede2b016ade0a483dddd35caeddc20f4eddbae480ddb72bcddda537f0dd816db9dd243018dd1e79d1dceed115dca20690dc7bbf42dc527a51dc16c2a3dc0a8760dbf3646cdbef9039db9d5b1bdb98f7d3db9112d0db8b2e63db743296db435d3fdaf3300fdaa17c01da8a385eda834fdfda6b2e4eda668395
  | 7, 34 => 0xe9eae718e9e839ede9dd9122e9c441a6e9c242c4e9be2e73e99347bfe98aa369e975af8ae95bb665e94a4c69e946a70fe9083322e9029794e8e8ea4be8d1fb19e8cd24eae8af5a86e8905076e876365ae8703adee864e38de8590283e83c4504e7fa4411e7d35148e7caf3fae7bd644fe7a330b2e76204e2e74746a7e74150f9e7389253e714a3fce6d170c9e6cd54e4e6b31ef7e698d9d7e6125d0ce5e723c9e5af496fe57be75de57137a0e563cae1e545ad22e51135f4e4c4d4d6e4a6f8a6e4a5b8e6e4770c66e43b0afbe4211166e412a27ee36ff07ee33c8db1e300a937e2e6a088e2a1b79ae285adace25e5f8de257af99e2396ecde2358c6ae1e5382c
  | 7, 35 => 0xf083c278f082adb8f047f0b2f044318bf042f776f01dbf43efcac388efb89d4bef9cfe6bef6b998def5f14f1ef461c40ef44cd6aef396460ef231b59eeca0b42ee8c8905ee88010aee7c0b8aee71a562ee7164beee6a6e1aee392d76edde9266eddb8b55edd6a083edb3a456ed99dda2ed884d8ded403da2ed402b65ed3eb91ced1faf0ced11b7cdecfaf159ecf45b25ecba5f34ec9adbffec883e33ec81e83bec6faf52ec657b30ec350c3bec26f684ec170881ec104efeec0d66c1ebf544d3ebee9453ebbd6d80eb571211eb567721eb4dbe4deb388210eb34d79eeb1373f9eb05b2b3eae156a1ead1ea91ea8d4603ea849342ea7a909dea1d99d3e9f0eeb6
  | 7, 36 => 0xf7cb7ce0f7b7e3b2f79d5f66f7969650f76a842ef766fbc1f749b4ddf6b31c94f68bce75f67d7367f6642105f6390802f628e45bf6255855f60f5197f6060938f5e6b92af594c7f9f57a5f12f5370b35f527d7acf5219738f519060ff4bf6271f4b48496f4978aaef48fed65f47a2a75f473f8e9f46997c9f455bc94f444d458f43e0a9cf42884eef421b0e4f40e0cd4f3ee6641f3ddb378f3db58f6f3b80d82f3b025ccf389f3acf38802d6f34acaf6f3469893f32bc0e6f31cfab6f2f6deb4f2e6fac1f2d61ba6f2bfcea7f261849ff2517cccf243a22cf22a4136f21ef25ff1d3aa99f1ca4bd1f188a5c8f13de5ebf13d0ffbf0d3a906f0b29f6ef0a433fa
  | 7, 37 => 0xfe786220fe71171cfe37be16fe33227cfe21d2e4fe1cc26afdfdb85afdee6fe1fde25972fddf2910fdd4482dfda390c2fd95ca9dfd7bd118fd76c08dfd5824e4fd5113c8fd37dd2ffd21c9f0fd11cdc9fcfeb7c4fcef4717fcbaaed6fca84280fc925275fc86716bfc1c0cd7fc19eb1bfbeabbd1fbe82b2ffbb5b292fb551330fb4212e4fb182c2cfac1f39cfab88f04fab598aafa993aa2fa874e60fa2cb350fa167937fa1492b1f9fb775bf9eb7dc2f9eaf6f1f9dcb857f9b57a17f98049c1f97b95c0f95f3747f95afd26f92e664df908801ef904ca64f8f243bef8e48e21f8c8c64ef8bdd03cf8a75481f84778aaf81222f0f7fb39cbf7f92512f7e18d9b
  | 7, 38 => 0xffad4f0aff96aaa1ff72cbf3ff1e6654feec3d5efee8fafdfee560abfed1f02efe9f6d7efe9172d3fe8e4519
  | 8, 0 => 0x16146e5d151c1d8c15131b1814b69fc9147d4bac145523341365597212a174c211e47d9c1132dff510a19ac4107fec2310333ffc10124d650fae88920f2c21390eaa8def0e7a0e8c0d2b6d5f0d18496c0d0bcd0f0cc835e60c144c070bcdc8410bbdfb110b61543c0b1fa5300b0466250b00fc670acd14a00ab8c1990a9ff33e0a1b2f5908ebb1c0082ec85a0820b1fe07fe429307c71ef907baa29c076b9df50747301407464324065255c9061ada35050e399904eb14c4048e9be0047c529a045c266a0419bb5603bd77c403a7202003990875039086ce032db16d0322fadd02db0ed302cf878b025cd0870254648e0232b861022beda20101f1f20093fbeb
  | 8, 1 => 0x2f3483ed2f16662e2eb006fc2e556bec2df1ca722d3138ba2d0d46bd2ce688d82cd162432cb759942c7270a62c3b72f42c0a27d92c0645762bda88122b82c1162b0e83a82a905fd82a2e7ee62a2246d8297d23b629767f7729092b6b28f9a021288b4b632817c887280edca62792c85a2787e4d9269fb67f2649f7a925d2ef002592e842238cba0c222df859214e8c0c2083415920635ecf2013f7481f88973d1f45f88c1f2e6b4f1f019f701eed09531e6170631e52c7bc1e151ad01d9823f71d3ce5321c8d9c291c2bb17b1b7d41671b73b20c1b5222fe1b0674a31a816d6b18dfd7d51847f33d18472a3e18415b6a176dc61a1735a80f1730d35816e3d3db
  | 8, 2 => 0x43fa394d43d1633f43a45cc6438f8170432ff05342c1b1d9428efe9d41cbf2d741b5516f41672d16411bed5740a4db714034da113f7bcc053f38e3843ee7f0a23d9591df3d5afbe43d541e1e3c88bab03c7912313c71d06c3c2235d83bfafa423bdcb0373bc112c23b1014283b0050263a83587a3a7958593a74ed063a547b843a5366c43a2aa19239d4951e39b97409392fcdfd390a1d6c38948af4386ffe98383b272637f559d33727e7be36eebd8f367e2d8c366fe84f359595c5353c0c7f353b279235093b1c33436081333a65653247f56c3235086e3229bb8f318c9d673117ffb330e02416309e0df03083d80330833624305fae1b302e58b22f8e8f4d
  | 8, 3 => 0x5aed17a95ab09c6d5a6b63795a624b4d59e4807d59d6b70d596e25185935cc6458b6b6f858297c2e57a7e989575d5f3b573dc8ce56b75c3e56352243562e68c0561ca42055db8742559bd678556af7f0554c4e075523cc7554ff706354a1f722549d42cf5459f7e253e25b6853dc4835525a5ec651f16b0a51692fb450d16f5950b2e07b4ff0798d4f9a011f4f52fcd24e9130f54e5924bd4dceb5854d7209674d5d3ce54d5aa7734d16b6164c68960e4bfb90ec4bec0dd14bdbdedc4b6e49b24a3775da4a01d25f49ea2e48491cb07c48491b2c48097d0047e0291047bf28ed478c1c8246fa79ff46b295b046572a7745bb74dd448962ae448948104425a29c
  | 8, 4 => 0x6e2022446db722376daa9d9b6d9e86056d1c516d6ccf6a996cb5f6c46cb26bb96c84b6206c4220756bf77f8e6bf5ffd26bbda42a6b6b37b66b41219c6b3e006368fd90c168597328681bd21c681a276d6811789567fe6b8d67a8b2e96794da4f6764cc5166dbd92066b9846366b06c3766a48b2d663a3ff766167ca46561cb0a65602ca664b7f4626432ac7363fad21963bebf176399af826346a5626302a7e362f3cb2a62972abd61bb792861b53a8e615360ba60fd3b1f60d13656609fdb1e5fdc9bbc5f9bb89a5f8e45915f6f3a435ee842765eb04ac75e5a5d9e5df04c6d5dd0b3515d92aea65d49daa85d0d2eb25cb83a9f5b6fb8c25b600a505b4f34d0
  | 8, 5 => 0x825e11d281a6126381442d79813c9c5981327b988114682b80a85931809f3ad6804c5aa37fe919507fbb106e7f7a16fb7f3479cf7f1f868a7f0040ef7e0b9a187ceaf6287cd795147c7eab267c6f50277c4941047bc249377b5d56737afb30307ab941ba7a97eedd796e05217949fdb3791712e27907f024790417ae78d2d70a77fa2e8177c71e6a77aabff1778435dd775d16b1766bfb757644adbc75baee18755b89d574fed94174dea68b74c647417415fbf573bd8ac473b39f1273b2ed3b7296cfd07259957e7203962c71d28de97192213d71774990717615057112400670ab0366708f2ad6706a7b097005dabe6f1a31866ef8b9a66eb4dbaa6ea6f167
  | 8, 6 => 0x96be7f7a96b0aa639675e229965df89c96463848962178ce94f30c43949e503e93c8e8e993894ce8933fa714933170ce92f7f38492e6c5f892db3fb992c354ad91f21f2191c4aa4691aeec90913ebca49067685090604b638ffdc2928f9601818f4d25cb8f398a538f35b2b08eac32bc8df4334d8dc528b18d938fb18d5d918f8d5d76f18d4481ca8ca592208c737fd38bea27a18be0b38a8bc88e528bb8986c8afc93f58aa148af8a59bb028a4c0e6f89c516a289790a528900634588a1b4e58873edaf87fa127587f969cd87db361187cc1e638732fae086af6d4786676df985d609e585c9ebd58560cba684f8c50f84d8724e8304681d8292cea6828abfd2
  | 8, 7 => 0xa881054fa840b80da7f78d4da727ad92a7167c76a6d1fcf0a6660099a623721aa5da2e53a5a19c53a525d304a52541ada51f168ea4a6f237a4729546a41ffa6aa3352547a31a4d9aa2ade2fba27d0eeaa2272630a18262d4a05d83d2a024cf9d9ffe9ec49ff586989fd4a8919f8dc7fe9f74d70d9f4c9b4d9eb21f6b9eb181b49e4877dd9e40400b9e3f26d19e0b503c9d76da419d278b3c9d0e3bc09ce6e84e9c96a1ba9c8c38cd9c32e4659c2bdace9c0fa9ed9bf98d4b9baf65979b474f359af766289a279d929a18b1df9a13499b99d4fac398c4a86e988407fb987edd2a986a02779857292c98147f2097cade5a976f412f974577479734b18b9715f80b
  | 8, 8 => 0xbe8f1cf9bd9a7622bd8fbf92bd50a77dbc46ee01bc444cb9bc3980b0bbd7e907bbd44f38bba991e8bb868077bb35860dba59828cba50e102ba44b8efba03cf20b9e66ee7b8d7abb8b7890a8bb74461d5b700d2a3b6f5c38eb686afd0b67b7658b63eb54fb5a232fdb59f567bb5462c80b542dd97b538d07eb4da7167b38f9d3cb351a39eb2f008ceb2e6fa18b2d2a895b2cc7709b2ae3ab4b25df19fb217f16bb1efbd3db1c5136bb0f4c0c9b0a11c10b048aadfaf7dae82af6606f1aec86818ae2341a8adec450ead91e280ad79c6ebad654d41ad362381ac90fad9ac898aceab757b7bab38359baac75e20aabdf950a9fc5ab6a991ac02a98d55bea96a2274
  | 8, 9 => 0xd227d0dfd21c39dbd2041c16d1e411f9d19d980dd18e7e7ad0cd98aed04c9cf6cfe750e5cfe46598cf42a826cf1b951dcec95c87cdccf3f0cd9c9155cce0f101cc138f5bcbec4a2acb8c978ecaf406f1caf033bbcad21e93ca9c7d49ca61fb61ca1d13afc9e8970cc9dde07cc8eab6f0c88f3f4fc853ae6dc8478375c818e633c7f14d1dc7916cc1c752dc9ec7394daec696104dc5dade93c5ce18f1c50b6418c50964ebc4f21481c48b1e0fc4573e7ec40cc5e0c39ed563c2cd7433c2a1d1f0c26dc188c1d2ca17c19b2b03c1730595c14bd24ac142bd62c14197e7c1417107c125c85bc0d016bfbfddbe26bf6b07b4bef2f018beec8e33bee785d4beb30845
  | 8, 10 => 0xecbe6c59ec619020ebf3e50cebc455dfebc3dba2eb4dbe4deaeeebd2ea849342e99680b0e9784f08e8f8fe7ee8c20684e6f418d4e6557e46e649d77ce4e58491e3f7cad1e3cb6756e370170ee2bad871e2ae9235e2a929a4e27ba15be2413ca7e1f4a98ee1c61fb0e1864986e183165ee0590394e0027c0edfc645b2df1f6cb6dedee97ade6f094addebb8f7dde57a71dda1126ddd0ed021dc9d17cadbd7bb68dbb03affdae2c09ddae2a5ffdaa39f4bda85ff2ada2ac12eda0e4098d9d16a30d8d2e25fd890fd71d83a6b14d80db934d7a9a9e7d7855a6cd755e435d6fe3960d6e11357d68d4c1bd4a2c0a5d3a0fd88d35863fcd2fb19d7d2ce0addd247a5cb
  | 8, 11 => 0xffda6a15ffc5030bffc2b8deff51aabafe99ab4bfe84f40dfe7661defe6c4d51fe264b1efbf60d31fbe4de7dfbd52950fbccf520fb6d237dfb45fd53fb3d5073fac3ec1efac139c4fa9cb574fa94420cfa881f57f9fb775bf9c60c02f922d887f904ca64f8e4240cf82e31b0f7da1facf74ad286f7338794f6e84759f6ac8fc7f678a2a8f60a5262f5e6b92af4bf6271f47a2a75f42feaf6f37d2702f376e221f33846a4f30d6975f2bfcea7f2b5c4adf2b164faf224e6e1f21cc619f209136ef172e479f0fafdacf0a6189ff09c931ef05b68bdefa7ec47ef579724eec9c245ee75cb34ee42ca78ee2bfc8fed7b2118ed32607aecf4294b
  | 9, 0 => 0xf7629b8ceef68c10eb4dbe4de6675ac6e5e062f9e1e5382cdb956352d5895178c9b9d25cc2d4d0bac17b78fdb77b56a7b686afd0b0754439972b607f91b0e21c894c85118649cb3d8591cbce826544007a30672770706f8b6106611b5e4e04b856dc861b4d8e30d00617a70d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x130070246060000806038c04004c0aa07180800000500e20400232a210260200264c0018c04006401409181800d905881303003002a81c6020036500048c0fb26202c62a00f64c0058c1401eca100b212807d94001640500f828c988422008000000000002000000001420400464c8038c10000000000003000000000e1028e9884201c80200464c8008c13b22002c20a00c74c421002401000000000420541464c4211004000d22a641820000000000005420348a988803d92001620500c0000000048810000000000000
  | 1 => 0x344081c6020065484300c04000019201102001842040e301001908a014606000010832080c006c10209181800d90281230300000640044080036416424c0c000000042082800000000610500082a210260200504c4210c04002c82807180800000080e20400318848246060026002038c04000000405102000020180a3010031060804606000080e048c0c0040a8864980801813200a303000000000420800464c4210c04000000007082800003500a20400034a09086020016414048c0c00c099080181800990180e301
  | 2 => 0x2106400460600000c1028810006098003180801940080e3030012a0100c602006210d008c0c006098005180800060280e30100292a418260600620c5008c04000a82807180800981040e30100328628146020031481310c0400a2a8840980800c0058c1301000822001c60200604c8008c0c004c82807180801944340a30300182010146060020548304c0c000018201102000d535081301000042a0146020061081008c04004200403180800c800812303000004a81c4080046414038c0400621080118080188454c1303
  | 3 => 0x3106281c6020036514028c0c008c880071808018121006301000006001c4080042508008c0c00c09900918180099050063010018205024606001600a038c04004200c071808009905841301000040501c6020036002028c0c004c98007180800c42100e301000b20b19260200000c9038810000000000003800000280e204001824218060200064d4018c04000022a641020018d454403010022a409886020000014038804000d22a621808000000000004000006098040800254c8048c0c000d12a601808018830412303
  | 4 => 0x1b00102460600264d4018c0400ca99080181800d440402303001b04080460600560c1424c0c002a90807180800003040e20400328010146020000094008810004c0a8011808018432402301003284081c6060045441310c04006c12801181800c80080a303003024200460200650c9018c0400408040318080141420c830300182010246060006915100c040042004071808010832012303003086a9026020036480048c0c00421a8031808001a504c8303001320b18a602006210d048c0c008402c84981800003200e204
  | 5 => 0x2326201c6020000016304810006492a07180800005000e20400130208046020056081314c04000c928071818009905012303001b20a0146060065041028c04000101409181801013210030300000609904080000081008810004080407180800000000a10500232620046020000000048414004a18201180800991000e301000328a01460600610c9038c04006202c629808018035412303002028001460600314c4008c04004a92809181801812100e301001020301c6020060484300c04006a804051818009800806301
  | 6 => 0x2a0a0246060065109038c0c00c0a2a62180801093050830300102400246060000000300410002002c2098080115450c1303000044a01c606000000a008810000302c409808001a3041230300000a4182406000080a038c0c0060a9086981800191500a3010022a409906080036095048c0c006ca0005181801802541230300000a41824080000000204410000102c609818010d450c1303001000b102606000000003841000c012a071808000a058c1303000aa2a01c6020036414048c0c000000040881000002040e204
  | 7 => 0xb102402000001630480c00000a805100800003140620100000001922080000084018804000001407100800000180a20100000a418a402000000204880c000028840900800000280e203000004a9804020000002028804000010a071008000030412203000004aa004060000006038804000002c629008000020480203000006090840200000d5104804004c82c869818001a3550030300014070246060000816204c04000001001102000c935081301002028001c6060040016404c0c0000000000008018c42402303
  | 8 => 0x6001c402000011430480c000002a0710080000524c1203000004a0824020000084038804000022a6210080000204c1201000006281c402000011510080400001aa801018000031002201000002081c40200000c142080c000012a03100800000080a203000006480c40200000d502880c00001080110080000000c8104000000001420800000c502880400002100910180000304c02010000020908402000010d30480c0000004031008000000080103000006080440200000c500880400001900910180000454c1203
  | 9 => 0x2080c40200000c800880c0000102091018000005841201000004081c402000000000000c00000826210080000354122030000064990408000000203880c0000202071018000002812203000000a0244060000000304410000018a421008000035485201000006490240200000d42048040000102011008000030509203000002080440200000d4018804000020280101800000080e20100000a0990406000009403880c0000128011008000045480204000002a01c40200000c802880c000002a07102000003040a203
  | 10 => 0x8680440600000c120480c00000280310080000104402010000040a10406000009504880c00000aa07100800003050120300000a219240200000d4008804000018807100800002040e203000004a880402000010002880c00001a820900800000500a204000006081c402000011400880c000010240102000001000e2010000060804406000010132080c0000290869018000035481201000008481440600000c4210804000010203100800005050820300000a0908402000010d02880c0000128011018000032402201
  | 11 => 0x608144020000081314804000002c60900800003040620100000408144080000084300804000022805101800004508120300000002102060000085204804000002805101800004048020300000a2902402000011520480c00001022090080000204c4201000006481c40200000d420480c00001020510180000314c42010000064200406000000e04880c00000aa601008000042508203000004099040600000d520480c0000282621008000042402203000000b202406000010800880c0000298849018000025441201
  | 12 => 0xb192402000010903880c000010a0110080000350022040000040990408000010100880c000002c8490180000058812030000080814406000010003880c0000212641018000035440201000004a01c40800000c1200810000002a09101800000590d203000006000c402000009503880400002000910180000304402010000064982406000008004880c0000128091018000035480203000008482440600000c002880400000a801100800004341220300000408044060000041028804000022a401018000035002203
  | 13 => 0x200206000000043440c00000004088180000001091030000000100208000000000840c00000006088080000000c8103000000019220600000000284040000000648808000000081101000000002420600000003144040000000050818000000002101000000010a202000000030440c000000020080800000000e101000000000c202000000040440c000000020880800000000e10300000600144080000141320810000010007102000003240a2040000064824406000011532480c0000192011018000040412203
  | 14 => 0x31040400000004208080000000c0101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80101c08050301e0e018001a000303016000502400080001c0c00028140800018080200
  | 5, 1 => 0xa80c140f0a03c2606058481e11
  | 6, 0 => 0x20a84810128a45010138404c0d00094482311084401f0f074381b0d03c32180b83c2c04
  | 6, 1 => 0x1e0401e2d1d8e872071c0dc08361a80000071a0cc6410188c01a250383c5e2e038b4582b
  | 6, 2 => 0x1a930960700128920007840900f238d08c0712914600000110864220800803f080947c3d
  | 6, 3 => 0x21834a0432c0404a102b8300e372b004000f2a950a61007948a200280409e002701c604d
  | 6, 4 => 0x1a800cc6500990c60f310d4c2040016000600397c205e2e90c1a5c1a03cb65a129641a10
  | 6, 5 => 0x1cce471128001e00380d4de2d12840dc6d1a840d86b2483cd4693410c860f0683c0067
  | 6, 6 => 0x8094c87c02030f6003d1e448000783c1a78029dc1e101909820350e08460761e040ea74
  | 6, 7 => 0x13210403041a08c425038406a100809502250009020803f8903a7e081cc2e7d360400e10
  | 6, 8 => 0x491b12290180d07e071283d1e0d471291a8c4581d14241ba24200f4421c1a0c430b90a0d
  | 6, 9 => 0x5260849721a592a8513250203734a4c0e4f000004a25000006e511b8c04a34128402010
  | 6, 10 => 0x1a124000f4f0013a352c0cc4a004e03d36274d03400290801cd2994a9904a2d001048665
  | 6, 11 => 0x3a8404a63079c45a19038001ea652a9000a31a99144a1039b01e0f0790c4ca002200009f
  | 6, 12 => 0x560400064119cd14ab55094ce0d4003c4aa9140f436070e2005a0f1b8f8eca8079893ca7
  | 6, 13 => 0x890809968345983466321cac9620410041600d2b2515eae180d40870569fc560e
  | 6, 14 => 0x202608034c8071d03c1eb7581140000000412cb6310e16a0d000400e0d348401a34
  | 6, 15 => 0x12870c0641a86c00691a9615abc0603c20bb080004aba5cae00e6c0003d0007039b0d62e
  | 6, 16 => 0x184002710c08c143b00b67f07aa8b2105f804c80d130d17c0d129400e005ea485c44
  | 6, 17 => 0x79ad48c744891460f1b80060c607b14ca992e8d1882d3a81c0e35002f0200c570018649
  | 6, 18 => 0x64200c810000895463079f04c0d0003cae0f082c08c0f34a3c1e002f81cea6a08034d299
  | 6, 19 => 0x3489440210f1f00eca062c4207e000001a00080940e26081900210649c18c07082b17854
  | 6, 20 => 0x34560a931abda03112b3d1e636701d9acc0810c4aa01db2c1e253c0941a91081e40064
  | 6, 21 => 0x6a0c13a43268d51800168352cd312ab80042068340e9f1e29008d2440000000078354484
  | 6, 22 => 0x6e0352ed66d801b4d9003044c641fb61aed6020d41a254803c6807118401ed5038005c10
  | 6, 23 => 0x7383dcc643218c00e572040200f4da8400bf71a89c4c60803c00804f385c0276fb15bcdd
  | 6, 24 => 0x1725800bb4aba420ba022d0d2ab0da640e0d2a0014807360413c63078341ee8180040025
  | 6, 25 => 0x1e10
  | 7, 0 => 0x373e820f97c3ddecf57a041e610080406004333c9b4f1781b1deee1a04020ed763acc8ea
  | 7, 1 => 0x242df70a84bedec10843da0f0682c1207018104203007fbf800697e8401ae17e3280efb
  | 7, 2 => 0x8a44c20241a3ea20001a3d62434020401e0403bf2225e8843c20100843800fb320121b0c
  | 7, 3 => 0x86c558cd3840423f0b69c7a3af67684238ee0246c211a8cbc46918003ca2f161a9920315
  | 7, 4 => 0x9449e17267dbee4a077c80234fa764904b2312bec212202191e9211a481e61088c146034
  | 7, 5 => 0x98801e726984bcc72e8d01d8c10004b4010088bba581008010092b954540ec68fbf42129
  | 7, 6 => 0x689652f2024660a048b3c01b36003fd8cf7004c81e5e9ac166810184cc0f28974402132
  | 7, 7 => 0x21927b3682000c9159e042773a084e640101d44616b03645421388d0420537934b21a10
  | 7, 8 => 0xa14c9fc049a3e8203a023b89341874d281100689c202712cfe4c008d1a67c1012c318d22
  | 7, 9 => 0x1b84294f9a1d25fa0f085225d45944228e00020128d45a23c1e62588ca42027083d6870e
  | 7, 10 => 0x80962f108e8029d4921d347508078000111869a4c908a6515ea641384000259f4d84f4b
  | 7, 11 => 0x803dc210774d04f08a9bca2d5208001e8107f09cc804003da50009f516a3500e03ddd4f
  | 7, 12 => 0x8d566b004a5be04e101834df2ff004e80e1c9dd5e16f9ab040095502550210e00435d8f6
  | 7, 13 => 0x9bd7e26f600436bd5d024a020f69d4668d2b07bfc010b76571ea649f56c5b25ad54eaeee
  | 7, 14 => 0x9b0426965020421b6416c6671220850e5b05b189e3064b10028b209b89c00e1b09eec010
  | 7, 15 => 0x8d4c8211879841fc258b842751a96be5f0f2000404ab0b5536d368b3c9e1610b33ba6a04
  | 7, 16 => 0x24381a008b3fc1a3700042d010020125afd02522916a8881c20ff6d5b01b28b5841f519
  | 7, 17 => 0x323c420046d41420f47b55aae641281020253250c20644c4a0016f9a012bb6ea2cd18d6d
  | 7, 18 => 0xa18929552934f9ff7585bca2c0fba096a604084e84e1012c420b7360c56e4648e19ae370
  | 7, 19 => 0x12de24027bb8118d3a025da342702436175c85c3a034570da9e007badb1012806b6a8c10
  | 7, 20 => 0xa2dde6cf9128001b259009e2957bd4141a079251a5ad38081e0c04023f98c0da136ad979
  | 7, 21 => 0xa3002520f7f49a41287a3caf835001b1b5539141561651289d3010a1deeb91593c467610
  | 7, 22 => 0x80030549c0b869b3a00042020003e02fecaab3ce3c00080021af0635f9f37d0049c1efe
  | 7, 23 => 0x9243c6909a4992413ac36160a009b3e28f848d011e60006b84c8f613c2a192d7b42f0713
  | 7, 24 => 0x1ae2a3b89c301dc207c409eae10084ee4eff080027d1ab661e5c6c70ce869207ed5e76ec
  | 7, 25 => 0xc4319ec64b6514091a02526961079ac2daf800518c93b138428e10138e820040255aa78b
  | 7, 26 => 0x24b4215c084420f8da58341aca06991000f7580217589d83de5560845a878c0019a1d5f
  | 7, 27 => 0x7f812b55281d26681099036f4309f4f1dd8c24bead804082cb1f8e083cec4ff024c80931
  | 7, 28 => 0x8adc6fa307a494097a92bd236d3c43fc20b086011f390080342145aa0118d34a5cd8c8fd
  | 7, 29 => 0x7f842d0f2b2458214691b1a4d72323f4090bae010493913beac2271689d8c0d650e9e610
  | 7, 30 => 0x6d5871d95be803299308035616ac90029755654a1dc0fa054c21919ddb0214b0781e1ac1
  | 7, 31 => 0x9b455e40412bf9dd38b2581f2dacb3fa657f1283420108500008eeb65258c0f32011c368
  | 7, 32 => 0x95042459885bd0c98b0845486357fc6a231ecbc565a108cc42d4c6905a82125b3840098b
  | 7, 33 => 0x8f4ca64669d811f74563318013b994f722c693192183493010752f13d78086408096452f
  | 7, 34 => 0x7d8d2a63513c06230586010210b7c4a22343b9b4c6810be665ec0460802dd4586da9a724
  | 7, 35 => 0x75c1421828e04263368201f220dc63ce6c1007d301ef9c68d58d68c4e042010320d18d2d
  | 7, 36 => 0x7cd2e33270004000e1c24ea1810084820210ad405e1259f42dd90d9d5f2198008318216b
  | 7, 37 => 0x80c3b0a1087011810aabd1a1338039b4213b9e04020f00034f010f085e0201085d625522
  | 7, 38 => 0x8d40e8d6808668080413bf420107ac141f5300011f400aeca1e16a0053e2d7900539e6c6
  | 7, 39 => 0xc181deac6a349c0010081b300d31a318210c9b0100907904c821689f2c00e04084f84ef4
  | 7, 40 => 0x13841e410024a62d6fc453a0610780101e278d4a22305882c284f9c3c384b5c003f8c8b0
  | 7, 41 => 0xc00958d337c01c4a107a842d80479cde1d31584301b1b9284020f408420cd457704008f0
  | 7, 42 => 0x1384328699100292640253b0a043244e97159daf80f347e50c4f44023e61176025170eef
  | 7, 43 => 0x7a8d710fb083c820101a3fa23887b414090c864fa4d0c025018d4dc4010c83588da80f2a
  | 7, 44 => 0x6d3b9df9cb64363010bad5c6a04c6840212b1d45068641ac681b12c74ee939b84319951f
  | 7, 45 => 0xbecfc1ec17cbd60b6cb56018c009b192ed48655f800cac10420027025c6b33b708432143
  | 7, 46 => 0x7503c20107de5df35f024dc219e00042a6e1b489c6b1a08002202d3250c619da5bba8b6a
  | 7, 47 => 0x23c9ef229b50c010e085141f0d9b03594e1084b6511185bb20b898667da70e03c402101
  | 7, 48 => 0xab834011983e832c0003bd8c90884408080000011eb2013be6af68024b4090e08466200f
  | 7, 49 => 0x9ee340168080101eda13c4400e1023e020048584202040203d8d1a809918d3e63001f2e1
  | 7, 50 => 0x9046df2ee7f8421d109055a820f080969e1007b1a8cee9dcd2650802655eb5ea9ce82000
  | 7, 51 => 0x96d4e7d23ca03e112e0842c4a10086841b25630130025326664e2507d684b2876c7a4f57
  | 7, 52 => 0x8190200db5bc0c60f79445f105004ea8d0bb9b1a86277ad3e3a1085811a604020025010
  | 7, 53 => 0x138005a277752e5afe94547234503bba30fac2dfadefd6983e1ec6c55b58d1a8609f3410
  | 7, 54 => 0x86142168944e820b08b002194b8d042411ec004292da9f0025313aae384f497804020f0
  | 7, 55 => 0xadd59a610138e9e064038ea113a083bad4c608042536aa0e202154823fb10270234c2170
  | 7, 56 => 0xcb84216c688040214394ce81a1099435f410ac89de51602042d9456309cc734080344af1
  | 7, 57 => 0xd1040696a7ac3808049dbbae32282bfaaec69a496960088e5a7719860118d283204308c6
  | 7, 58 => 0xa2b06182703b198c270068722f54b0127664024822200c503e681000431f36c1a1904e10
  | 7, 59 => 0x8041fe1070d00010cc1de2fd0198010c610ad406536780594215cd0841d4108b8d6210c
  | 7, 60 => 0x358cc6bbc460affbcc8c2000003e2501086cdef30512e7efec67acb6515702559d843
  | 7, 61 => 0xb401c2064860022327a3012dc6413802ae649a422d72f904300e0d92c64d264a98004a04
  | 7, 62 => 0x92c381f10774b5fe10a63d8614a16bcb3d20020127600084ceae04cfe8c2177b35a2baff
  | 7, 63 => 0x23af3cb0940418c108009c20107b04021221a47f400fcd09e9e076d692b804084e30010
  | 7, 64 => 0xb64a82010320967e0f99369e0f0023ec080d085f1ec6402406934912812d8da363b8213b
  | 7, 65 => 0x9d1932a1079cca32c6086031e048736b0d101d000201007e9408f5084b5f53613bf310ff
  | 7, 66 => 0x783ec4efd9dbdb1cf00855f1e10b8db1b51d7c3ac1a00790d04e348ac772c3585da85b0d
  | 7, 67 => 0xced2e230c08415ff2c85b181f8eacb6a5d488ac49b52469d7217950809dc2350068a0d98
  | 7, 68 => 0x79db6033ba60400f45004faf56f9ed6401989d0107ba39f482500f634d216100231b4664
  | 7, 69 => 0x994ee53037b81dfb271d3f9a735ae000c6101a80069a6023e9dd62004a06810633e5dd6b
  | 7, 70 => 0x82c6420c6aa5a5fc1008480206486e7420048f40ad15c7083e8b259f4aec60791ce808f3
  | 7, 71 => 0x7b03c08f27f4584e04000d2680099cec1b7f94841b557081b1f010ab4c8203560bfc0911
  | 7, 72 => 0x23840934bfca44f348d09e531188416334e084584f55945498d7cbeca9ea0d762c340c6
  | 7, 73 => 0x8ec4696fe321b68a27000344b32000100132a9d280063005721804cfdc18d2da2bb02125
  | 7, 74 => 0xc1bac086c00609f41069cb5b548a4011c20016cd1e669b38401b0d1a841fc10a0b19f00d
  | 7, 75 => 0x633e0213f7fc3a20f012caaae04873c220f5af0346aee843e820f286ca2113b7c835fa04
  | 7, 76 => 0x2c1da10b7001c3790869e7410
  | 8, 0 => 0x26a369acd58436600086c7613ad7ea40064d96c58db0026bc21aed6eb357aad4ea264e1
  | 8, 1 => 0xdbec44fadd66a76204d60100864dcec009acd6ee2ee10d9ecb6f0b326d0c93ad8edb55b5
  | 8, 2 => 0x190c9ac086a75d04d5eea09b8dd6bf5264da6af61bcdd193773ad5eb77464326b369ae
  | 8, 3 => 0x70ef756109d6f760100819363ac326dc0810d619353afdcef40864d86b75dbad76b37bb0
  | 8, 4 => 0x86cc21b5d8ed367ab85ec35810326cf7a040204366dadf03757acd5ebb69add56b35f32
  | 8, 5 => 0xe06c773afd8ee76664d804381b1026ce09ab0204381bfd66d76064996cf53b7d56dcc9ba
  | 8, 6 => 0x326c77004dc9936010dd6b37427d7ceb6bab000137464326b367aed884381b0db6ae1704
  | 8, 7 => 0x996dd95b602012efba13ebdc3bad581382e1e06cb6bab086e1c30cdcea77210bbeb35bba
  | 8, 8 => 0xdeefb68047dc2f6bc17db6b5db5d66f8c804e06c37baad56c0c977df1935610d77037bbb
  | 8, 9 => 0x201367a9df3298db3db6f375c0dcec365bfd8ecf63c2dfee75db16301195c1d66a809c2
  | 8, 10 => 0xd809f67c2dfecb6db170ed0090b086c764c6daecf67b4dd6c00000d5eff73b2da6ff5610
  | 8, 11 => 0xdb6a385b40242dc3b7636b363a9326ab74273270353c2dd6e9c2c6086b35204d58418dc1
  | 8, 12 => 0x866c2efac086d409acda0104fbddeddf74040219357b5d899377acd932b5010d838783b7
  | 8, 13 => 0xd984361ae0870265b3d5eab6dae026fb52c6326b371b0085de09b2d9800c9c1dc6a35dc2
  | 8, 14 => 0x8193853a026ff61bed9f05b5acd9eeb65a9de6b75db8d5ddf5c04d91918dbcd6ecc21b4
  | 8, 15 => 0x6d6b369bfde6fcc810da04359b5bbec775b1dd6c369ae324137d0b006d359c1de42f78e1
  | 8, 16 => 0xd6f0b5fb0d584001b4080436a10d8ed3806413eeb590cdd6af65b6db9935f3adeeb75627
  | 8, 17 => 0xbbc335064d981009b4d9cea09c00801009c2007078410daecf6db0026af5e640804379a8
  | 8, 18 => 0xda368c9ae996cb6c04d7efb7fb1d7010c864826f820e1df04381b4df99371ad080436104
  | 8, 19 => 0x87076010db4eb85ad326aa1664d784375bcdfbef7faed4411c3b5324337064bb8135db0
  | 8, 20 => 0x9d4eb83b708703850b9d6bcc904da6df7204da6c5f600db19373b7de0138064d76f76bae
  | 8, 21 => 0xdd6d009afdfb876410d6ee61810de6d36e0de08404fab0870b5010d40137dbeda6ac4fb2
  | 8, 22 => 0xd86b821c20201009b0326db7210026e4c9abda6c595b2dec1021bbd5ee021b8325df5577
  | 8, 23 => 0x21c1da6e755a9e131821bbd584379aade6d421bd826b4c804326b821a9326e5f7ae
  | 9, 0 => 0x385c2e19d4e8c8e170b84c93a9d191c2e19d4e9c33a9d385c2e170ce8c93a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 6 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 7 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 226 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 226 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 438 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 438 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 162 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 162 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 18 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 18 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (15910371885503740586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128963__k11_aux

theorem PEqualNP.Outside.V_meta_128963__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15910371885503740586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15910371885503740586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128963__k11_aux.upper, PEqualNP.Outside.V_meta_128963__k11_aux.lower⟩
