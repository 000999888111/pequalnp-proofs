import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128522__k11_aux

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

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0xfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0c
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xff00f000ff00f000ff00f000ff00f000ff00f000ff00f000ff00f000ff00f00
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0x33330000cccccccc33330000cccccccc33330000cccccccc33330000cccccccc
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff0000ff00ff0000ff0000ff00ff0000ff0000ff00ff0000ff0000ff00ff00
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xffc0f0c0ffc0f0c0ffc0f0c0ffc0f0c0ffc0f0c0ffc0f0c0ffc0f0c0ffc0f0c
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x33330000fcfc0c0c33330000fcfc0c0c33330000fcfc0c0c33330000fcfc0c0c
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x330000ffccffcc00330000ffccffcc00330000ffccffcc00330000ffccffcc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff00000ff00f0000ff00000ff00f0000ff00000ff00f0000ff00000ff00f00
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3300000ffc0f0c003300000ffc0f0c003300000ffc0f0c003300000ffc0f0c
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x3300220ffe0fae003300220ffe0fae003300220ffe0fae003300220ffe0fae
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_22
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (4, 20), (6, 22), (16, 18), (16, 20)]
def r1sG : List Nat := [0, 6, 4, 6, 16, 16]
def r2sG : List Nat := [2, 2, 20, 22, 18, 20]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6622940365314]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000280028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3038a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cb1b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

namespace S_28
def pairsG : List (Nat × Nat) := [(0, 8), (4, 20), (12, 8), (16, 20), (16, 24), (28, 20), (28, 24)]
def r1sG : List Nat := [0, 4, 12, 16, 16, 28, 28]
def r2sG : List Nat := [8, 20, 8, 20, 24, 20, 24]
def mpG : Nat := 0x7f
def pool6G : List Nat := [30907054950408]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x44aec702
  | 3, 0 => 0xaf94a26663f010e44947a2ab3182b2d41b62bd97155cb7fb
  | 4, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080c44444000002223111000080808080044004620022010101000
  | 0, 1 => 0x10100000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x138341734133613313534323
  | 4, 0, 0 => 0x4133
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33f03f8cc6f264
  | 0, 1 => 0x60
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xabfc2fa54aaaaa
  | 0, 1 => 0x2a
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
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 5 := by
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

theorem low_28 : Lower dom_28 roots_28 goal_28 5 := S_28.noCircuit

def isoMv_50 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_50 : Lower dom_50 roots_50 goal_50 5 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

def isoMv_56 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_56 : Lower dom_56 roots_56 goal_56 5 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (6, 2), (4, 20), (6, 22), (12, 8), (14, 10), (16, 18), (16, 20), (16, 24), (28, 20), (30, 22), (28, 24), (30, 26)]
def r1sG : List Nat := [0, 0, 6, 4, 6, 12, 14, 16, 16, 16, 28, 30, 28, 30]
def r2sG : List Nat := [2, 8, 2, 20, 22, 8, 10, 18, 20, 24, 20, 22, 24, 26]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 2
  | 4 => 30
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xad788a831000e454
  | 4, 0 => 0xf95c47f5e9846662e0beab3fdef16efbcad18b6ebbc10e97b8ae3f5eb2b307adaff159d4aa2fc965a534a522a2d336db9b03c7a7918371a07519cd7f70f35e91669b578663b979be63a7ba1b4fd36b004deeffc140d1823c389e7edf388fb3f435c53082356450cb33788a1a2d6c9d0d24531d1e07b98cf0
  | 5, 0 => 0xecbe9476e374b20ede401e7dc9b6fb73c593c6b8bc639874aeb30c78ad69f77969d5859a586372364f93a7ba3bc9e20836e74ff5
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0001540154002828282d5445544aa00aaab54015542828282844444444
  | 0, 1 => 0xaaaaaa0155415402a2a2a2a54544444a0a0000155515552aaa828280005555
  | 0, 2 => 0x22002355400002a2a000000000055020202020001414002a802a85055555
  | 0, 3 => 0x155415542aaaa82850505000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830988203
  | 4, 0, 0 => 0x3b43143983343342b4304124082284304104799a147182043998142182b4399a543302b43a8c14498204300a84390c54
  | 4, 0, 1 => 0x4980540ac114334284c99604307004398374380b14218284b1820432c054336a14198204304144798054
  | 5, 0, 0 => 0x384114c9cc10280c15810e60810a07982043e8c1029cc1015407300a80399a1401820421cc158140721828f398205
  | 6, 0, 0 => 0x398204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe03c600e0fc74f1ffc7cf1f2854
  | 0, 1 => 0xff83c60f1f3c54f003c7cfe0c07f
  | 0, 2 => 0xe2fc00f00001f0e0c07c0e7c3ff
  | 0, 3 => 0x3c7cfff3c60
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe63262cb9faf7c99f26234628d5
  | 0, 1 => 0xffebf7ab776ddd3463ffffffc067
  | 0, 2 => 0x1423f18b660005488800036772e7
  | 0, 3 => 0x3f7afe60d18
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
  | 4 => 17
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91d6c102cfd3935756d0d80e9dc514e15db1fd2af5ac68899899b5bbcf943eba5960c8da23470e29ed3f3835163bc70fa52cb8850b1fe35c2f19065d3c1455d90d
  | 5, 0 => 0xe7827bf7e17a4c91c84f0f71a757d74d8f1068278908f2205afd4e8e571d9d084f6588613c68d645360efcfa268f6411
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8010185101000010a101021010000006101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x420e34a859448
  | 5, 0 => 0x921324864
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (34, 2), (4, 20), (6, 22), (16, 18), (16, 20), (16, 48), (50, 18), (54, 22), (32, 48), (36, 52), (50, 48), (54, 52)]
def r1sG : List Nat := [0, 6, 34, 4, 6, 16, 16, 16, 50, 54, 32, 36, 50, 54]
def r2sG : List Nat := [2, 2, 2, 20, 22, 18, 20, 48, 18, 22, 48, 52, 48, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [59606462235138]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 9
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf0165126bd9da2889dde2f5c804afdb759976d4f4fdb270f3d61d52833c3841b01e46495
  | 5, 0 => 0xd19745bbcf0cd7f9a56c3aed9f2d00d69ac8fd795330ac99359d7af4165a03e50ee9ea8c0b24ce3b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a110000001100002a80000028000044004400440044aa00aa00a000a154015400000002a8000002a800011001100110011
  | 0, 1 => 0x154015401540002a802a80220022000000000500050000aa000000aa00000001540156a0028002a002855004400550044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x214c4170a4324b4270b474ba421944287643254432104
  | 5, 0, 0 => 0x274b4217465e217452817452174b50321440217042174050174a4d21745
  | 6, 0, 0 => 0x21744
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa86b300cc03316fc7bf04cf80ce9
  | 0, 1 => 0x3fe4fc580e1307c0fbec6b3f6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa960330fb60337fb63c80ffe3cc8
  | 0, 1 => 0x3ff8fedc127001c37fade3fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 12
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe228e26bdef490b1db30d42da3d5e39298b6ceda86e9c2f8817b3d717d22532a3fcfae5921c0a5700af149ba055195bd
  | 5, 0 => 0xff2f4bbff5222b96e8206d5ce1d84cac9f7c71e19f5e475986e9c2f885bd89af5d3dccc23870716c1198c2390784a33b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2101a101610100000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x24c21b448
  | 5, 0 => 0x1040008
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 1 => checkCutEntry dom_50 roots_50 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 0, 2)] (by decide +kernel) (by decide +kernel) low_56

theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 8, 12)] (by decide +kernel) (by decide +kernel) low_56

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (6, 2), (34, 2), (4, 20), (6, 22), (12, 8), (40, 8), (14, 10), (42, 10), (16, 18), (16, 20), (16, 24), (16, 48), (50, 18), (28, 20), (30, 22), (54, 22), (28, 24), (56, 24), (30, 26), (58, 26), (32, 48), (36, 52), (50, 48), (56, 48), (54, 52), (60, 52)]
def r1sG : List Nat := [0, 0, 6, 34, 4, 6, 12, 40, 14, 42, 16, 16, 16, 16, 50, 28, 30, 54, 28, 56, 30, 58, 32, 36, 50, 56, 54, 60]
def r2sG : List Nat := [2, 8, 2, 2, 20, 22, 8, 8, 10, 10, 18, 20, 24, 48, 18, 20, 22, 22, 24, 24, 26, 26, 48, 52, 48, 48, 52, 52]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 11
  | 4 => 111
  | 5 => 468
  | 6 => 817
  | 7 => 252
  | 8 => 25
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfeff0161fe6e3afeba4e7059b41e6cc49182209d692caae666468176576535c8487ff91f2f0fc011202a8368
  | 4, 0 => 0xa50acedaa3bf17dea29e7bc3a20934c0a1d0876d9f5469879c7622af996a57ed96bcaea896a2ca4894c321ed9147946d8f37d06b8abb4a8d8898fbb287bd8d9f8484d378841827bb8290b92b7ecb808279b3bf09760b52a175570fab710553666f8761216f5f529a6f5be6086ea7dff36e6738f167b39c986754775f65f4073064abea0f5e1115cf5c00e3635ac680d95a9d5db05a3cc4fb581416eb4cb2d24a4aaf498e4aa9f2cd496fa84347581db13e530bb63d808397395765e13666d44435de30433176907e2c1bdbe52a93eea228fd188c2366acd222b6d0f01d116bd318109e9e14749cd312fb395410925eb90f57acd60e1983a1082a6b06004034f3
  | 4, 1 => 0xfd117d64fcde3e27fc2c0cb9fa815daef96a9e0df9152ad4f8d9d7aaf508c97aeff1ce23ee2e1962eb2adf13ea9a18b0e58003c1e474c07ce2985eefe1e0ec48e08858a8d3d7ce14d2c987eed0bfb51dce848819cd5529ccc81e95a2c75c1d23c6c0d6f7c6a4aa7cc3585677c2b5e687bef83fffbea1be4dbb4d791cb78d4622b6bb605ab51bc739b4910b14b2398f84b1f8f074b05dab06b0130356ae25674aad2a0c17ad06e095a9392eeea91ef714a8c07fa9a756bab3a5bb1557
  | 5, 0 => 0x26b82ca52624da2321958a83215fc3371fd690b01ec66d2d1ec6565e1e3053071e2936aa1d7a43051d59ce8e1caf57e61cac98e81c12db611c0830ac1b9cc1f61a16775119f6c12a193f4e8318922bae1820f0121811447718109e9e180c23ef17f4287617ec26d71656032215df30cb15c9d7fc152e937213e0003c135fb72a12bbce20127127130f558f940e5ca3420d22a19e0c573b5f0bcdeaf50ba89c5e0a1e9aa909eebdde096e64c8090eebcd08d91dc50825517507948b12074a68b806e49b5306da4d5405cb8af704a5113d049a4ee403bfa0920376c784036b08110334386b01f6869f0198420c0140c068014001b100d699950060802a00475b0f
  | 5, 1 => 0x469bc7a44566e18a451417704476f3fd4452004c443b4a0e4418fd6842acd66e42110dc74136435540eaf9ba3fb8d7ca3fb2c87a3f093f623e68acfe3d9ecfb13d8e87503d7d7f743cd1cc4f3c6855643c620d593c4da6763bb52ce13b94e608396578763960221438c7db8038945bb2388614c9379e972e379ace98373a96d936b1e777357a72933552b91d344fab1833b8b105332868a332ae054c324433953218fc8831f9a887318edba231646184311b72973090ac652fea00c92fcf580d2fabc62a2f8272f42f3a110a2f1c42082eff84412e740e062d27e55d2c7e2ee72c35a21d2998e50e2915be8028c584b12895aaaa286102af2812418d27d78e5e
  | 5, 2 => 0x665537bc65eb6b0165a4a9a8646e0a4463e07ada6243c4d761e2da9a605b7ac7603e1a9d601676d55fa9729e5f3dd7da5edb92535e97542a5ddfb4dd5cf979465b9e697d5af519965ac63c485a9f5ead5a9d1aff5a45812e598f153458cac91c58b9c140585b2999578591905784d85a56c27b79567b59d8563158f45630d91f546c2e1d53e7d469539e528952c6b86e5242dd675211134b50bf1cb64fe6c2d14fda9b9d4ee8e2e24ea63f8f4e10dddc4dfceb114dcbb5794d8075614d620cc34d3d83f64d35ea534d130df84d072f5f4cc109c04ca0a3504b2642954b0b99d94a7652d6497b09c44935b7dc47fb8c3547f0c0f447b6ba8f47309c984718515d
  | 5, 3 => 0x8f49b1778f314e318ce4bdae8c6caa288bbe0ca88b95100d8b2276ed8a3496e389dc8a7287f99a508768d3ed8764534d8759b52d8737fc318706b8f0869a0d18863687a785d91dbd85b57301853b87f4853ac93d8511764082d1452a82923ab282407ec7820dabc981bff7e78127accd801b82877f85a7407f7040857f3fc91e7e21e7147d8006a37d7f74a87cc1a3d47ae5b46a7adf65667a84251e7a2f35c579ba4a0578f4ad7878a5f4407737e1ef76fbb54675b16df1759a5ebe756cb0f374dee5d273af51db7308003f709601ee7008ee786fe3856c6f71091b6d6f9b476b16dd696b105e2e6b0171f86ae5dc0c688e482f6879c5c26843712b66985abe
  | 5, 4 => 0xbcaf5b12b9ef1b66b9a603f7b7cc0012b78d4622b5393143b44c209ab42842a6b40d33a7b377eca4b3061459b20639c7b1f5a915b1122144b0ee7169b0ccba9bb02fdc1baeffd1a5ae9cb19bad8a87dbac9e62b3ac6c9897ac68f8a6aa9a7ca2a9641b46a6e66e67a5d1111ca4177a01a3cfc997a3194646a30c89a1a2d966fba295f6f9a25fa435a1c0ad9ca061051a9fdae7239f11fed39ed1472c9eb2d99a9c6ca8a59ab531279a9b744f9a07b396978382849716641b9706d33296cfd89096b96749966e08a1959078cf956f780a9539dfa794e04d4194ac459b93e2360c935f459e935cb21c934a6f45925da521922d974d91fbbfeb8fa413e78f4db49d
  | 5, 5 => 0xdc003f03dafc72c3da8f053bda754da3da6eb4b9d9fcddfed9f9716cd9cd29c0d9b60899d98bdbabd98a4e27d96796fbd942cc55d92ee9a8d8682adfd7e916ced7b21addd799ca12d6f5525bd4be6e5dd4a0b287d4249e6bd3cc529cd2d58214d2c987eed1746ccbd150430ad0991aaed0166e5ad001afd4cf762792cf709f1acf497573ceb42e70ce546ad0ce0ad727cdcc751ecd307f68cd2d7de3ccbb9c9dca78727bca5d8facc961a916c857bd8cc82765ecc79ad713c677ebb7c6355226c4f9cea9c2e10cf5c219acc8c1ed3a8fc1cc62eac1b8e8d3c0a78d8ebff75dedbf390bd7be4ef433be2df3bbbe15a8c7be107f07bdffba16bd61a867bd5105cf
  | 5, 6 => 0xf8c08403f6ce11b5f65b549ff5d3c0f3f5a02f68f58611a1f5096b8cf4a7c461f490c97af47bd4b8f3a46cabf3098a3bf2ee5ca9f2b30563f1d66f06f1c472d6f1983ab8f171e967f1525cd0f091a929effab029ef3bd28def089468ee19c295edf6595aed89bb14ed5d7dfbec63742beb5c1027eb597ca5eb3df1a0eb332d81eb2d2538eb0b5c3ee9e3208ae997f1bfe98cd37de931bfade908b6eae8abe5dee89fed8fe81b22fee7bc0d41e7b8a0afe6c4295ce69fad0fe5a0b590e50b1943e4c1f279e4acfdb7e48b76efe3efd092e245cc1ee23ee435e1f22a99e1ea2020e19273b3e0b903ade0a8de05e07d594fdf2647c4de9f68bbde2a8f7ddd08a4b6
  | 5, 7 => 0xffd893d2ff3f2005feba7f5efe1f3932fe030cb7fe029483fdc5305bfd71ce20fce4ae46fc4593e3fc341b02fbe51fd1fbd5d3a8fa628990fa1448c2f9f8c2c3f9d55bcff9bb3c32f9b1f78bf94014cc
  | 6, 0 => 0x17c8301817b72a4317b655ee161ab70115f6716e15e21c9715a0492c1599a042157f2146157d4a9c154434ba1543760313f1ffef1352fa22120a538111ed677611d9061b11c8a4ad10faba971072c2271062598910408c350f2477fc0efa62fd0eddfc910ecb6d490e9b23420d448b8c0ca11ccf0c88a11c0c7a8ad00c1cd0980bbe3da60b49a4bb0b3859990b0f4bfb0a47a0500a40e12e0a0a8c36093444a9090390ad08d4544108d3958a08d2cf0608bbe3ad08514989082551750790e7d6062cbb830613459605bc8d1b05b2cd0b0558c434053c0fbf04a49ced048be01e0488738c0419fed804026b09035cfce1027a4c7301b1090d008940180022547c
  | 6, 1 => 0x26753ad626749b65267190df2668dd29264b8dc72583e21c255adc75255616f825130bbb25124d042470867524645def23e1958623dfdef723cc3c9f23c0d6f022e7fc8a22b7dee022940bc2228b8773226cf8c42269be792267263c226651e722454aa0222ad18621977bae21958a8320f8cee72083f4d8204199281ffe4fca1ff3064e1fa9078d1f9fb7c81f187bb51ec9ba931e993ead1e6b194d1e2b284f1e1568dd1dfe0f4a1df015871ddb87581d7eb7131ca9f0671ba0ffdb1b8d14a71b21a7391b187bbc1b1217ba1af76f701aa4217b1a1885e319f7b70019aa5ef6199d467019265f1618efc8df18cc313f18c456a218b9209c18044fc917f48785
  | 6, 2 => 0x389bb6113896105a384933a6383e2cc337d071e837761b5d376ac79d3750382136803f973636c37a359d0d1e3537c3d83520260434435c43343f5d7633f5626833e0f6f53372a6c5333435e332f548f0327e4950326001ed323528e832150cfc31ca2eb731a5a51a319a09363173b69d315724fe3148564b30a95259307d75ec30293e83300f9c5b300ad86e300612f12fea00c92f8dc5592f21353e2ea5fec22e91917f2e2c73f02e1f3ee52dadb4f62cb3b1662c9f89732c0fc8bf2b89ae222a702a0b2a67ec7629d1acde299023bd29843cda297843ef2916ce3728db244828c7ad9628932da32841b5ce27b6cc9c2782b9422759ec60275912642686acca
  | 6, 3 => 0x49cf894e49cc1cbc49b3bb7b49aeb0bd48b25dcc488c5298486a8d124869ce5b482127c748180aa747febe8c47c8ba9c47697ae146d7ca184685c8be463f7de145cfb8bc45069ad944eefd0544cc658944b485bb44832e7f448103d9447f7b984452004c444abef0433cce2842befb0e42423c4a4226af0f41c2ee964199e8ef4198316340b4783340499e2d3fffdc803f6de0e93f691b6c3f1c20c33f087e6b3ea8caf33ea55e613e69de003e1f4db33e1a88363dfba2d23df499fa3dd496fd3d9cd4ca3d6713523d0342383cd1cc4f3c5e25813c54258c3bde9fc03b8f81e83b1143d73ac96a4c3a8b0dc53a47f39939ac90613954e8da38b9f607389e63ec
  | 6, 4 => 0x5cb0bde75caab3fa5c88aaa75c366cac5bfa719b5baced635b85dff95ae9c1a85ac981f05aa52a6f5a866d6d5a5e5a2d5a0cd42e59a61fcc597d87be595b8f7f5956ca025910d8c958d916965876e1bd5852b08f5826f409581566475810a0ca57cd958d57ccd6d657b003c95750402856c983bd569a3026560c5a9055a2865c5584356554d51cd45485f4a05465b0f85452058053b3f3d1530cb3b451dc199851141597510d353d50c94bb55077f7464ee9c51d4ed7556c4ebd55ca4e7435624e2f5b7d4d6babcb4cfad8264cfa75634ccb1d6e4cad04f24c4ed2444c49e4e84c2cfc824c290d434c0994514bdbbb414b86bb114b84b5434b2642954a070970
  | 6, 5 => 0x71d07f7b71c3083d718497e87151d64a71489c5c710c846270be844f6ef930d36e98f9146e78b56c6e2bee976e18186b6d08032f6c019e1d6bb439126b1713406b024c256aa1c4a86a9886566a554d3b6a4ff64269a8071f6954d97b6939e4a069392cdd690a29e868a7ed976817e2c668063ba867ef0ea06793fb2767654f0f670a286566e00be866aea64e6692ab186555266864efb2ba64cb5f12649683956420fd6e641054e863ad0e926382cad262c5624062c4d53862c1c1b262c09cc3625fffc26230aed8620ec53661c20a8a61191904610bfa8860910cc6608840cf5ff40ce55fb335c95f7b064d5f70a3c85f35f0995e8148c45dd73ddd5d392c2e
  | 6, 6 => 0x8741589f8703d45e86b8280d867730d6863e8df185d4c822857839578513088184e13e65849976408484817e8462fab6845512b0844ce05c83146780829af6e5821c4db48217b8f781b498ed8135905080d96bff80cd162b8093d2858090ad857fd2c5617fbeb9187f8fed157f6dd2507ee9505e7ecb75c87e8f491f7e8efed37e0117047d51861e7d4b07027c7279ab7bf300fa7bf242437bccc38f7ba480947a668902795d6f1d79457aea7941101878bb6ab078a89a55783c388878397e157837730b782995c777c4ec737772ae7877088e6a77049cf476c2f199768a4ba27667a19d75f683a575e0b18c759a9bf974c335c674b82ee373f8e79a73089037
  | 6, 7 => 0x9ad820ab9a24da6799d0468a97a5f61097318283972af24a96a5957c961ba7329611c5a495a39f2394e33b39947b450294684d419453587f93d3a2d693a8c74793794ea99373b4d7931feee892f0429c92f014da92bca89292a03a0a9235901f91ff336591c82abc91a3e3699168240690e3bde690def869909bed2c909b2e75905f84868ff3b6008fb310058edb25ef8ed47d058e9a4cc98e70ddfb8e19a0e68d90e2c48d6cb1968d259f0d8d208b7c8d205d1f8ce5db958c90ae348b8648a18b46ff318b4530448b31006c8b0949aa8b04a8ff8a3fe90e8a25ce8b89a13fa2891c6e2e89150d4f891451eb8906aff288f20a6e88da5885885f54bf884046a3
  | 6, 8 => 0xb1d5d41db14e0770b1381bb9b0a5a460b03712beb02eaba6af611934af2f2154af0dcb3faed0d5b3ae5c2a56adf8ea5ead868682acf8c0f9ac31d9dcac285709abab0ddaab97c7faaaa6b8c3aa915fdcaa85f343a9321c01a8c2be7aa7a8ebf4a7843cbea77cab4da76750b3a7470d0ba725d824a6d151d9a68340fda664db05a5d92867a4b2123aa3eaf04fa3428bd8a27d9a6ba248c500a244bbaaa2443e47a1d64ee4a1ce0a66a1cc53d7a1ae3550a12cb724a1183b5ea0cba32ba0683bbda061051aa00953c49fc28d019fa3b9ec9fa2035d9ea9f7f49db399f79dab63389d203caf9d0a80149d030be39cdeac879c5980089bf823529bf3b6af9ba202ff
  | 6, 9 => 0xc87ea608c8627ffac8388676c7e9c554c763887bc722d713c6c4ffbdc68fb06cc61cc3a9c61a2a54c5f4b069c5cda1a8c5c18794c5bf74dac5447114c4b9bd37c486baeac3e7f86ec3abbc83c3105e53c25d294dc21cbc18c20ad678c201794bc1ffdc9cc138dc98c10ecd65c102e48fbfea4962bf1119c8bf0c0b63becc2b5cbe9df0f4be652dc4be155b5ebd315255bd0aafa5bd0895a3bca01194bc992b78bc68f8f0bbdfb473bbd686abbb459590baf5afc1bade4529b9bfc0bcb9110989b89389edb869af75b824a74fb7a4bac3b7540012b74fe0a3b6cea2c0b652e896b556b4bcb51f892ab448b408b3b9c750b376b4b2b2f81ce8b25ab3acb22e107b
  | 6, 10 => 0xdd8ea6fadcd17dcddc6a5a5cdc3fd92bdc344660dbc49d5edbc130ccdb9e7d72db9adc85db8d3926db75dc3cdb4b17dddb268b2eda086d28d9be2d60d91f0fd7d908f826d90800a4d8d63688d890e4a0d88e3eadd84d7d09d7457652d739495ed6abe60ed6a72091d66365fad6357224d631f18dd5fd15aad5d8d7b3d59c78a9d4c20e4ed45a3f82d3d2c530d39034ccd372282fd327a0b7d2e0fc8fd2377178d1d9ad79d165e452d11b6ec4d112f85ad1122459d0eae08cd087c082d073d3fad065ed0acebfb199ce646c26ce5bb87cce345eb4ce0ff997ccbafd38cc6db820cc3a1baccc0d25e4cc0aa7d6cbee4687cb0fe22dc9bc075cc93a2125c8c20d9f
  | 6, 11 => 0xf2c6c15af2bb5683f29ef017f1046632f08e2d62f0487698f03f79b7f02257b1ef049f62eece4a6aeec3d28dee767df2ee591e64edc74ee1eda33940ed7fa1e1ed1507bdec57b090ec54a60aec45beb6eb9007cdeb484280eafde500ea9ac4f6e9a0adf2e97db3f9e8fd0345e84cd3a4e8496712e78e3e56e7765d78e7033ddae6efd524e65e33e0e5fb13d6e5ab8bbce58c85b8e5602e4be4905defe3c75ae1e3584e08e33bd1dee28fb63ee1f8dedde1f5724be1e49e3ee130f235e11de200e10797a8e0e56e1de0e1cf5be0d2b622e0c27d81e042aafbdfeac8fddfe98311dfc09220df3735cadf35c861df262fe6de9c35c7de4030c5ddd79cb0dd996b19
  | 6, 12 => 0xfff12eb2ff975a82ff6dbd92ff0fa4e5fdf80402fdea1d4afdb38713fd9e1124fd8814d6fd6b527cfc7a1422fbfef8b6fbe16910fb4e5a0dfaef75b0faa44f26fa747518fa720a2dfa4108d0fa073437f9fa44e7f9dbaa87f9d87793f9c77aaff99b2342f96a02dff94014ccf9174b0ef9057d40f8d74d7bf879feacf816b856f80dbf99f7cc45a0f74144bcf652dd9ff5cb4707f5ad566ef589ed33f55e1c51f52c5da9f50dab19f5044a69f4f111d4f4df5d57f3d7fb37f3d131d4f33eaae5f30aa8df
  | 7, 0 => 0x456314314453100343f6759242a4d7b041add2ab41ac8afc41453e964031f7c53f2ed2b23f087e6b3ea55e613be4ac673b0dd74538fce69d389af75a33f56268333fcb4b3330c95131c95a623182827d30d8c6ee307ac72c2deafb612d29a9422a7fdd432a07af1529fd525227dd5e9b256f1b31256d7e822470867523a3cfc4226651e72078518b1dc3af571b2d707e1a38d81419b565d918c456a217b655ee15437603129cf0fc11f623a911f3356d11c9cc3c1168d0ce106662df0fda308c0fcbd32f0fc70db20f9f7bc20f9ab6450f1004450f0569e00d3c54130c9289f50b5e997d0b281df30b12039909ec976e05ae739b04394511036994cd012bac3f
  | 7, 1 => 0x86d6be7b85d4c82285d3f3cd84a4a264833f375f80cc57747ee4c9277d1800dc7b62296b7b35d1fe7a9c24107964135476a859d574685c7d73da2afa736dd1a16dd95f946db4f8616a97b20167f615726787a0be669c838465eb5323655fb6a16529033c65055402641ad7b96304fc6862a5bcad60d8f46260921c7d5e5d17965decdf255d844b105b478ae55a81a7f05a55580959f4d09f582b078f57e336d557e2781e5520dbb95494958f5467a6c852d249215175ebe74f6fd5cb4efda9b34eaee8914e0866dc4d54d3a94ce1e6e64cb9d3a64c8498174bb708f84b4bde274a70dfc04a5d770a4968b5bc48e9f6c247fdffd547dbcb3f46c5efee463c5ecc
  | 7, 2 => 0xb9436c8db8fa4c25b81aee53b6cffbabb6cb362eb5ed04e6b5e6587bb3e008abb378d4a3b1e1d748afb786ceafb2c151af6a0245ae3e3fdfad39bea2ad36b41cad311586ac1fffb2ac1b3a35abd82ef8abd77041aa71c36baa456bfea9ad1fc7a9a85a4aa92ee1b6a92b7524a887d2a8a85c9eeba6407c03a5b7f3d5a2c7f440a292d48aa2130047a1bc92ada16944b89fd82e499f91547c9ec973069eb9aac29e8d53559e7b792b9c0957f79c08994099a74c01988dc7ea97a135e59774de7895a2cace9560467f9409aec993787a549374892c9373b4d792e7664f91ff336591fd7cd69196cede8f166cc68cf1dec08c48c62e8ac78e468ac2c8c98a016f89
  | 7, 3 => 0xff015bc5fefc9648fb3ca939fb08b190f65de482f529c454f4d5c5ecf4aca09bf3cd266cf2d0f7cbf115197ff0537d7beffe501aeea23994edad8af4ead57825ea7231cfe98c72b6e7de3c41e72a8853e640298ae5223ad3e501d4c8e3fe4f6be3583137e3097015e18ea52de0d1f76be0006a45dee29ef9dec25b51dc51691cd9d1d6f1d86d9421d612b6f2d459facdcfbca813cf600c8fce2e9e1eca011d10c9075f87c8c2c84ec85d54a0c738785bc6b0cfe5c6847878c6330426c62e3ea9c5cda1a8c492eaf1c3c15dcbc2a3927fc2834ed7c1f7004fbed1e104be959525be623699be012b86bad97facb9f95920
  | 8, 0 => 0xfd6d7d12f15cd53ee96adfead1229a47c872f5e8b9f5ec8eb88e7d9fb4e38dcdb0c2758fa92b7524a21300479e7b792b9c08994085d3f3cd7d2307bf5f32b75e4a8681083ee011902957f7c71c67ee0b1a3d9d911a38d8140c99170a02274ca801faf53b
  | 9, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaab5555555554015542aa22aaaaaa22aaa5555555550505050aaaa0000a0a000015554000155541416aa22aa22a822a820000000005050505
  | 0, 1 => 0x8888aaaa8888a8a955115511551155100000000002a802ad5445544550455440000aaaa0a0aaaab5555551155555412aaa80002aaa80000011001100510051
  | 0, 2 => 0xaa00aaaaa000a0a11111111111111112aaaaaaa800000005500554455005544a0a0a0a0a0a0a0a11111115511111156aaaaaaa800028285500550055005500
  | 0, 3 => 0xaa88aaaaaa88aaaa00440044004400462222aaaa2222aaad50055555500555522222222222222220045551000455512aaa80002a8000005555555555005500
  | 0, 4 => 0xa0a0a0a0a0a0a0a0000000155555556aaaaaaaaa802aaac444441144444411aaaaaaaa0000aaab5401555554015552a802aaaaa802aa80000000000550000
  | 0, 5 => 0xaa00aa00aa00ab540155555415555402a8000002a8002d555555555555050aaaa0000a0a00a0b55540001400000022222a88a2222a88d544001155440011
  | 0, 6 => 0x8888aaaa8888aa895511551141014100008a2220008a222555500005454000088888888080808091110004511100046aaa80002aaa00004444111144441111
  | 0, 7 => 0xaaa0aaa0aaa0aaa00154004401540046aaa2aaa2aaa2aaa5544551155445511aaaaaaaaa8a8a8a95511540155115402a802a88aa802a888000555500005050
  | 0, 8 => 0xa8a8a8a8a8a8a8a95555551000000002aaaaaa22828282050500505505005050000aaaa0a0aa0a15555555400000156aaaa2222aaaa2225544000055440000
  | 0, 9 => 0xaaaa0000aaa15555551155555512aa20888aaa20888d555555555545554a0a0a080a0a0a08000440110004401122222222020222225555555555505550
  | 0, 10 => 0xa0a00000a0a000000001551000015510000002a8000002ad555505055555050aaaaaa00aaaaaa014141555541415556aaaaaaa828282828000005500000050
  | 0, 11 => 0xaaaaaaaaaa88aa895554000155400002aaaaaaaa8282aaad051000050510000aa000000aa000a0154455401544554000002222000022224444000044440404
  | 0, 12 => 0x8888a8a88888a8a95401540154015556a802a82aa802a82d555555555555500aaaaaa00a0a0a0015555540155555416aaaaa802aa82a805050505150505051
  | 0, 13 => 0x88008888880088894141414000014140282828202828282444444004444440000000022000000220001555400155556aaaaaaa80000008d555555500001111
  | 0, 14 => 0x88880000888800000000444400004446aaaaaaa800880088000000055550505aa00aa00aa0aaa0b5401554154015542aaaaaaa828280005555555555555550
  | 0, 15 => 0xaaaaaa895555554155555542aaaaa802a2a2a000000000000000505aa88aa88aa8800015555555555540000000002a828282aa8000505000005050
  | 1, 0 => 0xa0a00000a0a0000011000000110000002a8002802a8011555500115555aaaa0000aaaa02020044015400440156aaaaaaa8282aaaa8000555500005500
  | 1, 1 => 0x220000002200015554000014140002aaa80002aaa8002d555550055545500aaaaaaaa00000a0b5444000154440002a88aa88aa88aa888000555500005454
  | 1, 2 => 0x2200220000000000015556828282aa828282a8000000005050000aaaaaaaa8888888955415555554155540002aaa8080aaaad555001155550011
  | 1, 3 => 0x22220000222200015555555555551112aaaa2222a2a22224040404040404040aaaaaaaa8888aaab55555555551000008888880088888805555444450504040
  | 1, 4 => 0x888888888a8a8a8b55555151555551500000080800000808505000005050000aaaa8080aaaa80815555555555555512aaaa2222aa222225555555555555454
  | 1, 5 => 0xa0a2a0a2a0a2a0a20000001400000016828282828282aaa8001000100010001aaaaaaaaa0a0000000000000000001560202aaaa0202aaad544504055445040
  | 1, 6 => 0x2a2a00002a2b5555414155414142aaaaaaa2aaaaaaa5050505050500000888888888888aaab51515555515155540000000000008888000000000050005
  | 1, 7 => 0xa0a0a2a2a0a0a2a20000000014155556aaa28282aaa28280000000001010101aaaa0000aa88000111111515111115142828282828280005554000055540000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4030c3040c0b30a0100309080030401073010700306040530403013040201303010030201003
  | 4, 0, 0 => 0x423100f40415221640415210f418171316404090e2041110130f4151f1413418091e0041514131d418041c1b41510131a40419030e41804171641514131240411100f4090e000d4
  | 4, 0, 1 => 0x1521131b425040e1c42c18030e4152b1016404032a0e4181c1600415101329415221316404190e0741528101340415211b41521130f40e1c272642504090e4041c160d4151013244
  | 4, 0, 2 => 0x1804031e4041505214150e1713415101332418020e0040411211641c131e2641804310e41513302f418042116415211627418042e16415162d00404030e0d404150e174151c271e4
  | 4, 0, 3 => 0x409191e404232116418040e3841804020e4040e070d4150521134151c133741803361640415162d40310330041510133541121131641521160041804340e418030e004021033004
  | 4, 0, 4 => 0x4152116425040e074180441404153f17164150e1c0041513162d418040e0b404021033404151c1e415131d3e418093d36418030e36409190e004153c10134183b09364153a39134
  | 4, 0, 5 => 0x150e2e134180936474460e1c1341521131641033070041845090e410441626415101643404150e21404230e1c404150e2e4060421164180e0700404031033418041e07404421c164
  | 4, 0, 6 => 0x18044e404154d1013404091e0d44c18093641103101640410330741110160b4150e1c4b40009010031510134a40403104940410490b4040901004481517164150e21134
  | 5, 0, 0 => 0x1502162f005151f10135651510271e07518154e40135041521163851509131e0d515104b1655515540e1c1351553101b005150e1c52135045103101651804090e1e5180441090e5041510165050415310e105151013164f5
  | 5, 0, 1 => 0x1809101b0052c1804090e515131d2f5950423101638515090e5a135151f1013595153110131654140101326504151b2f075150210580051510571638515020e1000515021057165150310160051510160b0051804090e075
  | 5, 0, 2 => 0x415340e10515211013165152e10131655f151c13165155e10131b55d151016385001514131d418041c1607515030e10005041534162f515105c131650415025b1651503162f00510131e07265041503101e551101607005
  | 5, 0, 3 => 0x18151c16275150e105c13504150210165001510441641521131638564151c131651514131655515631016005041562101651561101600504153f1c16515091060165042303101651510131650518151c131b515310e10135
  | 5, 0, 4 => 0x15090e6613546531016275041502162f5150310131e515541044165231016070051553651316515090e10605153a1c131652310131638504111016075150336101650004090e0d45f150e1c135150e1c47135150e1c27075
  | 5, 0, 5 => 0x3b1509361051513163e07515340e10135150914131d5150e1c131b5153413162f515101b27555041502105850468091016504150e10385041510670750415020e10515025b1316515090e13205041510160b50415162f385
  | 5, 0, 6 => 0x415162f0b5041510166a51502101316515531c131b515093d361051510133707504511016075695310131651562101316504090e130d51510521638515030e361050910271e265091016000d515090e391350e1c1307265
  | 5, 0, 7 => 0x4106e16075001804091e42515090e1350415414010511101316075154e4010275150910166d5155e101600510131b552651510136c6b5151c13160d504150e100b5111052160751804090e005150e1c1627515091044165
  | 5, 0, 8 => 0x4804151c165150e101338504091033005041521160751016275526515020e10135151013160b51513162f385150213162f50018090e00418044e090e5155410160b504190310165151c1413165150e1c136f515531c16275
  | 5, 0, 9 => 0x1809731600515090e106d54e4010132657213160726515190e13075150e10070050423411016515162f07005180409361651510131d6f571091016005154509101650415101e0750e1c13162651502101358570156310165
  | 5, 0, 10 => 0x151c101b275150e10130b5105216782651513772f765047509101e518090e13005151f10136f51513162f0b5151013166a51554030e105150e1c141350009103300410131607745531c1316265180409131e5155403162f5
  | 5, 0, 11 => 0x7a150e1c135041509100f525150e1c1350423162f07546101316075041510167950015101330404091016205101b270726553104b162651804090e365151410131d5151c131e075156354101651545090e1051804030e165
  | 5, 0, 12 => 0x25040910165460e1013075150310167c51804093d0e504150e1c07515093610475042309101b52c1503101b51809361316515417b101351c10131b265183b04090e515091b2f00548151c131651521131607504230e10075
  | 5, 0, 13 => 0x15091013305151013167950409190e1651804097316518090e361350415101b5550423101d165180403101b515101330765157e1c1316504157d1016504750910165047109101651c1016272651509190e275151c13161e5
  | 5, 0, 14 => 0x15411013825042353101654e464010135150e1c131e515410e1c13515104b16075048103101650018041c164048110160b504191016075150e401c135150910130f5151c131680509101367265180454090e5531013167f5
  | 5, 0, 15 => 0x415531c16518150e27075154010136b504154e40105151c131b555041572160751502101b005044253101654c150936105150310163851510160b3851502031016504158310165460910162750475090e10504150e1c165
  | 5, 1, 0 => 0x415100f385151c16275550415101685525041c10165151c1312165150e104b07515090e65135157d10131652c18031016518041c131656909101316500150e1c2744653104b16504032a101651541101384553101b27265
  | 5, 1, 1 => 0x15831013165153a1013765000e1c1326415141316075150e136f075040310160d51804091c165041517101651510136c765040919101b5151044168751503101b0051539101377518040e1607546090e1027515101312865
  | 5, 1, 2 => 0x150e1413075150e1c131d515090e1c2751514131d075150919131e51509101e00515090e73005641804090e5150e13070d5154e40104b51c1316552651804090e47504151c101b569090e101351589131e07504151016885
  | 5, 1, 3 => 0x1815414013515171013165151f0e1c13509104b1626500041521164230910160051804101b075150310168750415101b385041502101b5154e7b1013515098a131e51510130f38518021016005001804030e415101316855
  | 5, 1, 4 => 0x1553106016542151c1316518043410165151b272f0750415101b0b51804030e135151016550051803101600504158c1016525150e13075048b0910165151013168854c1804090e5090e1c13265154e1c1316515095b16005
  | 5, 1, 5 => 0x1510131b385150210131b523150e1c135460910131e504158d10165154e0e1c135180409030e515090e270d5153f1c131b55102101600500151c131e40415211316515536613165090e104b265110910521651815131e075
  | 5, 1, 6 => 0x41561101b5154e1013845091013167f50415090e73504090e160d515101b0700504150921165187509131e500152113164000409190e4131b2f07265098e1016005155339131650415031b2f5150e891307515531413165
  | 5, 1, 7 => 0x16272f072652c1510160b50004150e1c4158c1013165155403101b51804101638515101627385041510169151509105800509721316265044210165551804021016551031016005041016070d5041563101b5159010138f5
  | 5, 1, 8 => 0x153d1c13165151c13165653f1c1316265157e6310165461013165550409190e13515341016005044209101651057168726515095a131e504111016385091910160050415100f07504151c165550e1027072651510131b0b5
  | 5, 1, 9 => 0x93150e1c1350018040e0744609104b165151c1016005181509271e52c1503162f5158d10131650423101b07515920e1c13515401013765180410160b5151016270b5090e10137f5150e1c1377515091c131e5041510164f5
  | 5, 1, 10 => 0x2c156310165180409161e5154110133050415311016515090e731351509104b1e515092113165250410160751804094016515025b160050423090e105155310166d52c15030e10504150e1c1351503131b2f5042309162f5
  | 5, 1, 11 => 0x101367072650415090e1c515455310165156210160051502101694518090e1600515101316915091b272f265153d0e1c135150e1c13565156310131b518155e0e135156110131b5045102101650409101b0d5151013776b5
  | 5, 1, 12 => 0x4152e10165150310167851804090e4051510160b78504155e101b5154140102751510131d5651110131638518040e130751510130f07518101607005150e1c135951510163800515105c131e546090e104b515021016005
  | 5, 1, 13 => 0x151c95131651875090e1350415211016504231c10165
  | 6, 0, 0 => 0x7a150e1013076150910131697648041509101b623151c10131661815090e40136041509101655615090e10139661804090310166150903101627615091016270d67a1513162f0763b04153410166150913162f966001510131d59564154e10131667a15410e10136
  | 6, 0, 1 => 0x154140101316615091013165662c041510160760415536310166000415341016515090e36101361502101316006041509101676670150910131661815090e131e6181541090e136000409191016548155e10131664815101316076001503101600515030e1013166
  | 6, 0, 2 => 0x15541013165561540101316076090e10162726615091013168f61553101316996155303101316693150910131d6530910131b2661815090e13076041554090e1061013571607266041510131b07604155409162f600154e101377504159809101660415097310166
  | 6, 0, 3 => 0x9315101627076150910131b876001510131b07515091c1316556001815090e27515090e10139769b15091013166155409105216615020910160063b15090e10136151013161e07615411013160769a150910131663b150913162f60015090e1c1350004151c10165
  | 6, 0, 4 => 0x711509101627615090e101356604153410131661510131b9f0769e151013160767a1510131d1660015413a1013553091016272660409191013166159d0310131661503101316006157e1013160761509105213166041509101b076001510479c0750415101627076
  | 6, 0, 5 => 0x151013160780615090e10139f618151c13160765f1509401013615094010471363b15341013166150913162f596154e5310131b61510951316556151c101316776150910131d596001804090e165150913169f2f67a1509131b2f615093f101600615410e4010136
  | 6, 0, 6 => 0x154113162f07604151c10131665f150910131e693151c1013166154110131d07600180410160751509101627876001510162707515091047131e60004151016385150e401013076000415021016548150910131b6154e5310136c615090e10138f615921c1013166
  | 6, 0, 7 => 0x15091095131662c1510131607604150e101607615095213162f6155363101316600153410131650015131b2f075155410131b076150e10131e07615410e101307615091013167661509031016006151052131b0762c041509101b60415101d160769a15090e10136
  | 6, 0, 8 => 0x15094010131b618155e101316600150989131e53b041503101667a15090e1027604150910167c60415534110166154e531016276154e09101377615090e105213615a10910131661598091013166a0041509101667a150916272f615097310131660415093410166
  | 6, 0, 9 => 0x15090e130d50415091016a46001516272f075155410162707600041510160b51510131b0776604155310160761804090e1316615105216270760415091c101661553101316876041510160778615a310131607604157e5310166a21509101316600041553101b5
  | 6, 0, 10 => 0x150910a7160060415090e10476180410131607604151013163860051151016075041502101316600150e1027075150913162f76609101316872660415a60910166150910131d766157e0910131b6151c10131659604150947162f611151013160761509101316a56
  | 6, 0, 11 => 0x15091016271e600153f1c131657a154e10131664e5310131626604151016070061509101316aa61509101316a96150e1c131607615104713165561541093a1013600151057168751509a810131661509401016276150910479c07615090e1013766150910131b076
  | 6, 0, 12 => 0x4c041509101660015101316385641510131655600150210131651509101316ac604155310131b6a215090e10136154109131b2f600180409101b515541c10131667a155410571662c041553101666815091013166151c105213166ab155409101661804410910166
  | 6, 0, 13 => 0xe10130726504151013160b6000415030e10515531c13160760013162f0726554101316072662c150910131b61510131d1607618040910160761509101627076041509101638600041503162f504155403101669e1509101627610521316072660415020910166
  | 6, 0, 14 => 0x415611016515090ea81013615090e40102763b1503101316615091013167c6094010131626615095a1013166151013166c556001110131607515105216077861554105716876a0150910131660015101607005151013161b55615093410131661509131b2f076
  | 6, 0, 15 => 0x2c180409101662c150910162769e15531013166151f1013160760015091b272f5001554031016515090e10271e61541090e102761554091016a467a154e0e10136091013161e26604155309101b604151057160769315531016276000415631016515410916272f6
  | 6, 1, 0 => 0x1510136e160764c0415090e106001510137776500181509131e5001510136707515131d162f076150910ad13166150916272f07615090e1013ac604150910160b615091047131d618040910131b67e09101316266481509101600600151013160b5155310131b9f6
  | 6, 1, 1 => 0x2c1553101316615093f1c13166151c10131b07615535410131b6090e401013266154e401013166151013160700615091057168760415030e101361553101316ae618154e090e136041509101b00604150313162f6150e10131d076511509101607615090e1027076
  | 6, 1, 2 => 0x155403101316615020910131664c150910131661541091016006231541101316615531013168660009131b2f265540910131b266090e10131e26641090e1013266150910131d1b60415631013166000423101607504156110131665d04151016076410913162f266
  | 6, 1, 3 => 0x15a6090e10136150910af131e6041509030e10604150910a716600154e10136c50913162f072660015030e10135001509101b0050015891013075155310131b55615a60913162f604150903162f615411013770761509101316386151f0e101307600150313162f5
  | 6, 1, 4 => 0x1509101d1627675150910131e60415610910166001563101316515101627a4076001561101316511091013160767a150910131e600040910160d500154140101351554105716076151c104713166151c1016270761509101607006090e101307266154e101316076
  | 6, 1, 5 => 0x15096610131660415531016006150910b2131661509101316b16155310162755600090e102726515540903101660415091016b06155310131216610471316072663b04151016076154e0e4010136000916272f265041563091016604150310471665409101627266
  | 6, 1, 6 => 0x4155e101652c1554105716604150910168764e46531013166153f10131b0762c150910160067a230910131661509101377766001510131e07515091013670764c15090e10136150910131699615411013169661509101316206042310131607615091013160b6
  | 6, 1, 7 => 0x1804090e40910131d1626615531013166b600155310160055d1510131607604154e531016604091013160d615093910131661c10131607266535410131626623150e1013076155310131d166154e0e1013076231513162f076150910131b006151c1013161b6
  | 6, 1, 8 => 0x4155410160761815093d0e1361509030e1013615091013a7166150989101307623150910131b60415105216076151013b41607618040910160060054105716265154e0910131b615090313162f67a15101316556531013165526615091013b31660423091016076
  | 6, 1, 9 => 0x156309101316604150940101661561091013166251509101316615094010131e6154109401013604155e101316609101316782660004150e1007515b5531013166150910af131662c150910571667a151013167661592101316076000415162f075154e0910136c6
  | 6, 1, 10 => 0x1553101316006231510131d16623150910162761509105216876001809101600504150910161e615b6091013166154e0910162761509101316b0615900910131e664155310131b615410910131e63b1510131607675150910131667115091013166151c1013166f6
  | 6, 1, 11 => 0x415095e10166181554090e136150910131b966150e10137707600155e10131651509101316876150910131e0761509190e1316615090e1016006153d10131607615101316075663f1013160726604157e0910166151316772f0760415033f10166001804090e135
  | 6, 1, 12 => 0x4150310160b600150e1c1307504150e10130761509b8101316693150e101307664155310162760018151c1316515191013160761553411013776151013169f07615090e10af136041513162f0761509101316b76931513162f076931510131d0767a1510131b076
  | 6, 1, 13 => 0x154e090e102764e0910131626604510910160069b1510131607615541052160767515090e1013604154109162f615091013ba166155309101600623155310131662c150910b41661509101627b960415090e401067a1541101627600150910271e5154e53104b166
  | 6, 1, 14 => 0x150913162f876155410131607653104713162667a1510162707600465310131653b04155310166150910160094654091057162661510521316076421553101316618091013160061509101627966000415091b2f504155409101b60415090e101e6041541090e106
  | 6, 1, 15 => 0x1509b80e101360051091016005150e1013075961513162f07596157e1013165561510131d075960415090e10076001510131b555700415531016615090e10138761509bb1013166041509162f076153d0e1013076150e10130756609101627a42661541101316556
  | 6, 2, 0 => 0x151413160750415091016bc64e090e1013266155213162f0762c041509162f618150e13160767a151c101316615101316077661553101316966093f10131b26625151c101316604151047160761590091013166154e411013776000910131e2651510162707876
  | 6, 2, 1 => 0x15091057160061509bb0e1013615097b101316615540e101307615095e101316615091910131b6155310131b996183b04091016600150e1c13165150e1052130762c0415090e106041509131b2f60415610310166155413162f07600151016275551509bd1013166
  | 6, 2, 2 => 0x1815090e471367a1509101b27615091052131b6041509101d1660015531c1316515410910131d61509101316ae600154e401013515090e1c13076151013165586604151c10160760415535410166154110131b076001572131607515031013160b61815091c13166
  | 6, 2, 3 => 0x154110162707670155310131669e15090e1013615101316a90761509bd0e1013600101316552651509131b9f2f646530910131669e150913162f600151052167859315090e102763b155310131660415531016556150919101627693150916272f61590090e10136
  | 6, 2, 4 => 0x64154110131665f1510131607615531013169f60415101607386093d1013162667a155310131b61804540910166150910131b7661509105216276ab151013160760015101b2707515090e7b1013615101312165564804150310166150910131b556641815090e136
  | 6, 2, 5 => 0x641510131607615531c131655615090e1c1316604153f101607615091016275562c15090e10136150914131607615411c10131661561031013166181510131b07615091013121661509101316bc604150910169462c150913162f6155409131b2f61553101316596
  | 6, 2, 6 => 0x15101316a4076154e0940101360010131b07265150972131607600041503101b53b150910160064e460910131661815090e162767a155310162764110131607266155310521316615091016277660415410310166150910131682600151c10131b504159d0910166
  | 6, 2, 7 => 0x1509101316846154e0e10137765f150e1013076150e104713076154e0910131e6093d0e10132661553091c13166181510162707615a6101316076151013166c0760415031016076150910131d1668b15091013166154713162f076151047131d0760910521316266
  | 6, 2, 8 => 0x91013167626615531095131660415090e1000600101627072654815031013166153f1c131607615531013167660910131655266041509162f006153a10131607615096510131660415531047166150910521678600151c101627515091013166b604154e0910166
  | 6, 2, 9 => 0x41509101e5a215531013166540913162f266150e10131b0761509131d162f604150310131b6151013160738600154113772f54e46090e101361513161b2f0762c0415031016615b5091013166154e5310137761510131d1b0761509101b2707615091f1013166
  | 6, 2, 10 => 0x15090e10136b6001509190e1350015090e1000504154e090e10615534110136c615090e101384664150910131b6151013166f076001509162f005155409101600615095a10131b615534110131b6150910131694654090e10132660415093f101b615090e10131d6
  | 6, 2, 11 => 0x42309101655d041509101661541101377766155310131b07615090e13160d65f180409101665f15091016276154e10131655615101d1627076002c150310165180409104716615091c10131b61541031013166159d091013166157e5310131b6001c101316265
  | 6, 2, 12 => 0x2309101316966155341101627615b5090e1013615091013771e615101316070d615091f0e101360910131b072661510b213160761553101316aa6181509101b2760415093610166101316270726604150903101b6150e101627076041503101627600150310131b5
  | 6, 2, 13 => 0x1553101627076151c10131d16615091c101627615090e89131e604150910131e693150910131e641091016272661509731016006001553101b275154e09104b1667a2310131607664180409101666415091016276931509401013615031013160764215101316556
  | 6, 2, 14 => 0x48041510160762c150310131660415030e101661509101316be65f15090e1027615093d401013610131d1607266091016270726615090e101300642150910131660004151016555001804031016500150310162751514101316076150913162f0060009101b27265
  | 6, 2, 15 => 0x23150913162f6005310131b2650018150e13075151f1c10131661509101316b965341101316266231510131b0760415093d101660415090e36106041502101600615093d10131e615410913772f6042309101316670041509101660e101316072664804155e10166
  | 6, 3, 0 => 0x2c1509031016609101316a426653101316072660000150e1c13425151013160761815094013166091c1013162661553a61013166151013167755604155303101662315090e101361013160778266150910131e8f67e5310131626615410910139f6154e090e104b6
  | 6, 3, 1 => 0x15093610131663b0415090e1060415411016076150910131b99600151c131655515090310131b604151013165569315101316556150910131b0d60015021016005180403101316618150913161e6a609101316266094713162f2663b041509162f65d15091013166
  | 6, 3, 2 => 0x155309101b276150992101316615101316078767a154113162f604159d0310166041503101600615540910131e604150910521660053101627265000415101b075150910bf13166481815090e13615091047160062315101627076090e1047132660046090e10135
  | 6, 3, 3 => 0x415093d0e106
  | 7, 0, 0 => 0x4150913162f60415540910131670093150913162f69315540910131671553091013161b7007a150910131b60015090e10137767a15410910131670015093d101316600093f1013162660015091316772f6641553091013167003b1509101316600001510131655515530910471316700000415090e105
  | 7, 0, 1 => 0x151016270750015091013165562c7a150910131670015093d0e10136001554091013166007a1509101627600150910521316600001510131b0750015411013160767a1509101316077000415090e101369e7a15091013167009315090e101361553091013166c70015091910131660015091013169f6
  | 7, 0, 2 => 0x4818150910131670015101316270760000101316072651541091013160779e15410910131670000041503101650015410910131b60000151c10131657a1509101316277001554090e101360018151013160760015540913162f6001815090e13166007a15531013166001509101316766000415091047166
  | 7, 0, 3 => 0x6415091013166001553411013166000415093f101660018150910131b600150e1013160767a1553091013167000415031013166181541091013167005f15091013166001510131d1607600150910162707600ab1509101316600001509101b2757a15090e101316700154109101627600150910131b076
  | 7, 0, 4 => 0x15090e10471360009101316072660018150910162760015a60910131660004150903101660015094713162f6000015031013165001509101316a4600000910131b2650015531013160760015091c101316600151013160778600410910131626600157e5310131660000155310131b5181509101316077
  | 7, 0, 5 => 0x15090e101316077041509031013167150910131d1607715a6540910131670015090e10131b67a150910135716700150913161b2f615090e1013161e71541090e10131670000091016272659315093f101316715090e4010131670015093a1013166000015531016275150910131627077005f15090e10136
  | 7, 0, 6 => 0x7a15091013b41670015530910162760000041510160750015090310131660015091013160d61553091013160770009101316272667a15091013169671509101316077870015090e1016276157e530910131670015530910131b6001510135716076000053101316265155341091013167002315101316076
  | 7, 0, 7 => 0x4150910160760015091013168760000151013160754804150910131670000041509101b500041541091016615091013571607700530910131626600041510131607600931510131607623150910131607700001815090e13500151013167707600090e101316266004804150910166154e41091013167
  | 7, 0, 8 => 0x150e10130750009101357162660004150910131b600001513162f075155409101316877001554101316076150910131677077001510521316076002c04150910166041541091013167004815091013166007a15090e1013600154e531013166007a150913162f67a1554091013167001510131607596
  | 7, 0, 9 => 0x151013169c07600150910131607600150910131b9f6009e15091013166154e090e101316700157e0910131660000150910479c50004150910162760093150910162760000150910131b50015091013161e6001541091013166000004155310165001509401013166041509101316077931509101316077
  | 7, 0, 10 => 0x157e5409101316700001509131b2f50015540910131b60015090e10131e6001541090e101360004155310131660093155310131660015410913162f6155441091013167000018040910165000015091016275154e530910131670015090e40101361509101316075970015531013167762c0415091013167
  | 7, 0, 11 => 0x51150910165000015090e102750015104713160760000150916272f5001554091016276647a150910131670004155309101661541091013167670015a30910131660015090e101307600150913162f0761554091013160777a1509104713167150910521316077002c15091013166000415090e10166
  | 7, 0, 12 => 0x4155309101316793155309101316700000913162f26500540910131626600150910131d16600001541101377500151013161b07600151c10131607600155354101316615530910131677715091013169c0770004150910160061815540910131670415090e10131672c1554091013167001804091013166
  | 7, 0, 13 => 0x15091013161b07715091c10131607715535409101316715a64109101316700150910131600600153f1013160761554090e10131671509104713160777a15093f10131670415091013160070004150910571660000155410571650000150910160050015531013165560000090e101326515093d0e1013167
  | 7, 0, 14 => 0x150910131e51541093f1013167006415531013166000910471316266003b04150910166641815091013167001509101627a4600155310471316600155409105716600231509101316615530910131655700154e0910131665f1815091013167181509104713167000015098910135001541091013776
  | 7, 0, 15 => 0x41509162f50004155409101663b04150910131675f15090e1013167007a151013160760015531013166c600150910131696615093f10131607700154e090e101360015531013161b60015093f10131b6007a15411013166
  | 8, 0, 0 => 0x15091016275150910131607600150910131b5154109101316600151013160757a1509101316615093f101316615091013161b6150910471316615091013169c60015090e1013500150913162f51554091013166001509101316504150910131669315091013166
  | 8, 0, 1 => 0x150910131677600041509101651509101357166155309101316615090e10131661509101316276000910131626500155310131651815091013166
  | 9, 0, 0 => 0x15091013165
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc003fffffc3fcfffc3fcfffc3fcf3fc000f3ffc03f3fc3c80003c03
  | 0, 1 => 0x5f343fcf3fc3ec0003c37f3fc3ec0c03ffff3fffc8f3ffc000c03c37
  | 0, 2 => 0xafd83fc533432cfea4288a3d83ecc9781745f3433ffea43fca3d83c0
  | 0, 3 => 0xfffc3ff0c03c135f343ffafd83ffaccbcd30003fecf3fc000fffc3c8
  | 0, 4 => 0x3687e8b015bd77fffc3ff5f34313fea43ffafd83fcafd83fc0003c00
  | 0, 5 => 0x5c27c3fafdbfff5027c03ffffffcf3fc003f3fc0005f343d3fffc013
  | 0, 6 => 0x5f343ecf3fc3ec0003f2cf3fc00052242085f34013f3fc0005f340d3
  | 0, 7 => 0xebf83f45c27c13fbfc3fcfffc3d3fffc3fcf3fc3c0afd83d30c003fc
  | 0, 8 => 0xdb7c37cf2a4288f3fc3ecc57828b0c03ffcfea42bff3fff2cf3fc000
  | 0, 9 => 0xc003fcf3fffecfffc0d3fffc3fcc1781640003c2c522432cfffc3fc
  | 0, 10 => 0xc17800000003ec0c0003ffbffd74f3fffc0cd783fffea7e8b0c0003c
  | 0, 11 => 0xfffc3ecf3fc000fffc3ffc17bc00a3d8000a3dbfc0000032c5334000
  | 0, 12 => 0x5b3437ca3d83f7a7d83cbfffffc8f3fc3c0f3fffc3f3fc3c0cd78177
  | 0, 13 => 0x31032cc8201743287e8853343000c000130c03ffffea429bfea42db
  | 0, 14 => 0x53340000c000d3fea7e9b015bc03a3dbfc3abd83f4fea7e88ffffffc
  | 0, 15 => 0x15bd64fbffff4f3fc3c00000003f3fc288ffffe880c03c3f0800174
  | 1, 0 => 0x40028b000002c0c03c3f0c03ffff3ffc030c03c3ffea7fff0c003c8
  | 1, 1 => 0x3c00f2a7c00f3ffc03f3fc3c0fea428ba3dbc00afdbfd30c003fc
  | 1, 2 => 0x3c130000177cd7817f0003c00ffb43aceff83ff0c03fffffffc13
  | 1, 3 => 0xa0cbc00fffffacf3fc32c4130124ffb43fffffc288a0cbcc0f3fc32c
  | 1, 4 => 0x5337f2ffbfff7c04000833287c00f3ffd24fffffecf3fc32cffffffc
  | 1, 5 => 0xcd7bd77040000bc9781770403c03fffc28800000374d303fff3fc164
  | 1, 6 => 0xc002dbfbfc174fbffffcc978000533437fdf7c3ff00000530003c03
  | 1, 7 => 0xcd781f70003d77fbfc1740003c03f3fc00057343af3687e88f3fc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cfffc33c203f57effc3a830fc3a830fffffff03c57cf03c57cf
  | 0, 1 => 0x33472d03f57ef003cc3d03c57cf03c57cffffffffffffc30fc3a830
  | 0, 2 => 0x33472dfc0200003c13cfc838830033472dfc0200003c13c2
  | 0, 3 => 0x3f57effc0a81003347ef03c13cffccb8d2fc0abdfffc3000ffc33c2
  | 0, 4 => 0x37c77cf03fdfffffc33cf0334720fc023cf03c13cf03c13c2003cc30
  | 0, 5 => 0xfc3ec3d03c57cffc3ec3dffffc30fc3abfffc0200003347e203f5420
  | 0, 6 => 0x3347ef0030020fc0ab1dff3ec30030470d0334420ffffc3003344e2
  | 0, 7 => 0xcbf9bf2fc3ec30cbfdfff03f57e2ff3ef3d03f57e203c13c20000000
  | 0, 8 => 0xcb3cf3dfc02000fc3a830c838bff03c5400fc0200dfffff3d03f5420
  | 0, 9 => 0x3c2fffffff03f54e2fffffffc838830fc0a81d030470dfffbbf2
  | 0, 10 => 0xc83883000003cf000000dffffc30ffffff2c838bffffc77cf0000000
  | 0, 11 => 0xfff77effffb830fc3abfffc3a83003c13c2ffcbbd2000030d033472d
  | 0, 12 => 0x33472d03c13cf03c13cfffffff2fc3a830ffffffffffbbf2c838830
  | 0, 13 => 0x30030dc80000037c77cf0334720000000000047cffc02000fc020c2
  | 0, 14 => 0x33442000000c2fc0a81003fdfff03c57cf03c13c2ffc7400ffffff2
  | 0, 15 => 0x3fdfffffffff2ff3ef3000003cf03f5420ffffc3003c57cf0000000
  | 1, 0 => 0x3cf000000d000440dfc0abdfffffcf2fc0a81dffc77cf00003c2
  | 1, 1 => 0xfc0a810ffc7400ffffc3dffffff2fc023cfffcb810ffcbbd2000030d
  | 1, 2 => 0x881000003cfc83883d03c5400ff3672dcbf9bff00c13cfffffc30
  | 1, 3 => 0xfccb810fffff3dff3ef3d0030020ff367effff7420fccb8d2fc3a830
  | 1, 4 => 0x3f57effffff3d00000c237c7400ffffc30ffffffffff772dfffff3d
  | 1, 5 => 0xfc3a830000000dc838bff3402000fc3a830000000d00303ef03f5420
  | 1, 6 => 0x3cffffb830fffffffc83883003347efcb3cfff00000c2000440d
  | 1, 7 => 0xc8388f203c57cfcbfdc3000c10c2fff742003347ef37c7400cbfdc30
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 192 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 192 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 192 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 192 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 100
  | 5 => 1163
  | 6 => 2417
  | 7 => 580
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x184743da
  | 4, 0 => 0x9da7bf659993972b923f4b3192072931913afdef86846bd082dcd8928017e6267fdaa3ee7fda4e117ebeee837c9198d879a1398378caa9ba784115f1742cedb771d07f7b70969b0f68723ef066f11e4765697f4665295ee164d15ffe640257ec6382acb7621d2d826155570c57852e3755c3c2224a5a26ca4a45940446a698ce3f3811df3f26cbe33aa488e037a2d090371f075f3679b03a312e9a3830fcac562f72d7d72f0449be2e22c6a82c143aa823fa60912236138c21df448e1ebfbe2d1b7f6bc21b1f89e919d1686b1703a75016d1a0e01471d21310aba33f0f6eb6a40ef453be0dd8412f0b9958190a02916a09127b8f06f9d1c0051b270a045887f4
  | 4, 1 => 0xffcf4f1dfe7538b4fcd45cd2fb98820cfa61f28bf5cb4707f51ab4a3f0ccab33edff5d78ec6be2e9eb75f662eb01eee4e81928b7e3822f3ddfb47d96ddd2095bdac037f1d71cf1ded2402de1d132f378cfe5a695cf064895ce8c3b64ccdce6ebcaf2205bc4060533bec06fa2b7be78d8b4a2fcb8b431dd77b3422558ae480697ae31345fada5301fad303cc3a2759c8a
  | 5, 0 => 0xc88a11c0c3702650bc6238f0b5d67220b538c720b0fd9030b024f5e0ad549010a78d3060a47a0500a3d20a70a2d39f709ab8d6509a9e649096ee5cd096511bc09537897089155b3087d1dac0856842b08474217083e83a8083b8af4082635b60818fb9f07efd83007d8e5c60783e91f077b468e07308ec406df283d06bee88506699b6b0664aad005de7bf00570554f056213420550f6140508118b049b17ec048c16cc046994aa043b49260439451103f6c0e003cd5e0803a91b85038fe037032c15e50292bed90284ee1902637feb025c479e025573310230b164021f3765021ea36a020b7e5001b1090d012bac3f00eb8e8d00e2bd52007f03a2005fdd0a
  | 5, 1 => 0x1ca85d681c3e1a5a1c31a7de1c0565ec1bbe981a1ba3ad441b3015291ae1abf71ad8e98a1a8c94f41a6cb2381a2d27a319f7b700199417021978bd4a18cebfc318a1a607189ac217186c5117183978c017b655ee17a74950174fcc0616f7b2ba16e6f19a16bf28eb16aafc2f16a0f6e316917d44169068281687e79716872ce71677558d15e0388715d2d1cc14f9a54714ecfcb7147ab2ac13e25eba1380065113387570128a27c4121e9a2c120a538111ed67761196254311568b2410f3b14b10ebb2eb108ee252105951c20fb80d840f9df10b0e956b120e7b54190e624dfc0db7711f0da3abb80d54371c0d3a297d0d1aafa00d01611d0cb5a2780c99170a
  | 5, 2 => 0x2a1669dc298620712972d8672923e2c22920ea0e28311b7b282b0d6e281fff1c2807d9fb27c11601279c3d87277344312763f7aa2752da882726285726a00a60268def06266b7a0a265bef97264743bb260e68d725fe4fc725a8d6502591a7f02583e21c255dbfb3255adc752536cc4024d276fb24cd655a24b65dc624319f1d240095e123abc19b2377ccc0234e595522e630ff22d4589d22d0ec0b22b31dc222ae0711226651e72260511f225c043c222ad18621f6c1e821eecd7521e47fde21d89c8e21c6bd3921bc3e77218be7a92164fc4420ac971b204ebb661f91edfd1f778af21f2d54ff1ef4a6fa1e973b291d91b4fd1d82a8341d47c01c1d473cdf
  | 5, 3 => 0x36e80c4f36da703d36cc195a361b352035fac17f35dae60035d25bd135ce828535cdaff1359d0d1e34f4b06b34f1132c34eda69a34db24f734c33bf033a7ce81337a989c335c0c1832f6e44732b50800327f558b327e49503243673b3238957a323528e83233f4863216cef831e8538231cca9f431c95a6231be965a31be3397310f139830a40135307ac72c305c1781301b337f300e4500300ad86e2fec7e7e2fb4771a2fafd27a2f5a16042f401d8e2ebf11222e8400e52e3867f02d9675162d52e4df2d29a9422d126e932d030ebc2c7916de2c073c882bfe913c2be8ae2b2bd49f032bbae0d82b80e1b22afeb75f2ae2c74e2accec662a5b6bf52a1beedf
  | 5, 4 => 0x434193a542e20aab42af9eb642736f00426f512a424d2051421fb3f241a645f24157b65c40be2fcf40b337d4407ad0e340499e2d403bbd914022cfd73fd9af6f3f8d40243f43a7473ef08d623ef082523eea4ab83ea368e93e5833fb3e5080693e1f4db33dea48dd3dd6692a3d6713523d41182a3d29b6fb3cf363343cd9247b3ca1d8ee3c8243f33c7989453c73a6f93c6617373be90c0d3bcd683d3bb6ea2f3bb68c0e3b0dd7453aff09033aef02113abb3e113a8238b23a6326723a1eb11c3a1c05ff3a06f8a839eac5e039cdeda439c9fcda39a317c3394d5b41392e34a939085a5138e62a8738b3b3fa3818155d37e0ff3437c0756636f4ff5836ed8c6a
  | 5, 5 => 0x50e2ace850869132505774104ffd235c4fb549394f3cb7ea4ec6cc404ebf59534ea2485b4e27074e4dff498f4df5e3414dee24b44d24954e4cfad8264ce508b44ccb1d6e4ca193854c71eb894c566baf4be043014bd0344e4bbd97f14bb708f84b6e246f4b26dae94b25ceae4ae06c534ac54a394a70dfc04a1539f649fb52ee48b5ca5e48b3a4d9489403dc488c5298488303aa481b4c7c47c0968d47afd635478b1be3474a1cb14724eff746cd18df46cba5b846c5efee46ba5fbc46b6fb744685c8be460372614600eb7245e7406d45cfb8bc45c75e7845b18fe1458585bb456be41f450ce5d744bfea2d44bc7d9b443e2d72443409a243b3533c4363aff3
  | 5, 6 => 0x5ed3489b5eca65cd5ec519f65e536d935e41f8cd5debe0825ca015535c9d736c5bfa719b5bf587635bccd5bd5bac4a1d5b61eb315b37f40e5b1af45e5b0b2d205ada88ee5ac981f05a8faf885a7bc24b5a6fa3f55a42dad45a2ccf2e59fe981b59aa86e2599475c7593f110e591f2949591d130558ca55355865f8c758636022580dd1ce57d447a157709a6157371e2956ffb95956c983bd566b783856549fbf563b4acf561e20685608e327559e8fbd553253595520dbb955063ea654ffff7d545cb23f542a4f4554238b165420d74d53743f435363a0d252ddcdfd52b740a252b0e1ac52416a7f51f686d351f0195a51d927dd5175ebe751286d75512069ef
  | 5, 7 => 0x6ee026c56ecdc4686ec9cf926eb0810f6e9cda246e528fe26e3cfe696e001efa6ddd03106dd812756dc3080a6db673dd6d98936c6d6cbb4d6d57bc506d4ee2326d246dd36cac8b846c64f3d76c0e7f916bc1e7d36bb172ee6b7b211e6b358f8e6b337edb6b1c832a6b024c256ac4c6e16a97b2016a8be5266a2693a169c339f8699ef822698805b86932250d692a66806909113868a4a8ba686e08776847d647681993cf680ca1ad67f5c48766d13a12668fbe3365b16559658128e364e9d73b64bc598263729ce362a4e5836261167861ed6d2b61c20a8a61a63a62618de3506128b59d610bfa8860d8f46260681beb601d2c2c5ffa75d65fc88dcb5fb335c9
  | 5, 8 => 0x7b95052e7b90bed47b3908a37ad123267a97bbb87a5e1c4a7a2bc93379641354794897107929629278fe1e2078a6d2ac78a195c7786d6b3e786c19b3782a2ee8781a34ec77e86ad077c7b06177b3d30e777acdf9774e3ca376f3dc4976ddb3647696741a76852e1e76590c6e7652916275d376e375c7ff54759dcb5075346ed674da3dc4747417fc74290a1d741f61fd73d4429673bb62a373b006f373631d9f731abff073000eed72d0cec772943941723bfb25721f17c872083cf97190e18b71830900712456567110e422710a773f70f6cdce70dad18970caa4b97026ae246fea9ac66fd18ec06fc2e3e66f6691116f59add56f2bece56f2b96466ee98cbf
  | 5, 9 => 0x8b4530448b2eb7e78b0521638a9167e78a706c6b89e49334898ed1ae898dd67e898d9fcf894db308891944dc88ff49d688bceca5889220248835bb2a880b0f8987f5b76c87ac9d0387ab79ff87829fbb86e5b7c886680e9f86450127863e8df1863dc39385d3f3cd85c55aa68524c34e84fd673984cb9d1d84977cf18449cc1f839e9152839b0a2c833f375f82a14ca3822d601381f604d981edeec981e24d5e81a3f63f8176f595816f36368134cd5c8120ad4b811db4978101336e80b774e3807fa92c805e3d937f8b7b1d7ef65cd17e2cd80d7e246fd97e2103477da9dea17d0ee38f7d0c85117d098c5d7cc67f6f7c8800387be13cab7bc4753b7bc08190
  | 5, 10 => 0x99a74c01999abd0a991c8a0998ce91c89845ce29980afe2b97bd08c79776e3549754ee2997126d1a96f2398f96cc91c09669a10d960d64f295ce69c295a809a295a2cace9528d8069527713994f269da94446f8c943ecda793f9713b93e3147893c771b793a8e08d93787a5493287eb29283179d9267278c91e4d39891ced39a91b1245f91947fc09170b0789154e3f29114f09c90c7b4a790a84300909451b3906f0986903cd7129034090a8fa483208f654be98f3df9788ef7a46f8eec48bf8ee390728ee363448ed73ac68e9f5f6b8e8f60388e7df2868e5701bc8e17ffa98e0d10938dbef4fd8d8771c88d840bc28c941ac68c86de8b8c7254448bd13c22
  | 5, 11 => 0xa8a9a31ba86f7ab7a81990cda7f9ede5a7f4fd4aa7c960eea7c32057a7a8ebf4a72a1354a6d151d9a62b6a66a5ec262da57f54d7a5421444a539ceb5a5396dffa5357b61a4e310e3a470bf42a4663b23a3c02db9a3913374a366c629a3281c8ba2e8decfa2beebdba29f71fea1e786b0a1cb55aba1922c11a1272b04a0cf0fbda0ad493ba0968ba8a0949b61a08dca56a03de087a038ea529fce502e9fbd36369ee53b2d9ec973069ea2a4989e9456ac9e896c679e7b792b9e71a9039e6c6c8d9e4f80829e4367279dfcedaa9db8fb9e9d45c3769cc7e1819ca8a59d9c7b393e9c7a175b9c7310319c2a02719bbd002f9b851cd19b81b03f9b2418de9a3534bb
  | 5, 12 => 0xb6cffbabb68a151ab63d06e5b58cb9cab54d727bb544d452b538c3f8b508a5b6b4f61330b4e38dcdb4b19215b448b408b42a5a18b41ab80ab3874992b3598ddfb3558d55b26930b2b17782bcb1610312b13a7152b11d45c9b0e39a94b09a7a2cb097198ab0832706b0727399afdae1bdafbde979afa220a7af8dd8a5af15c2c3aee52259aed0d5b3ae87390bae7029b2ae6cd0e2ae6842c1ae45f4f2adfedce4ada89563ada66fa2ad665620ad5aa812ad531430acedb99cacc37304ac6ef715ac2212e8ac1fffb2abd0937fab70dbe0ab548e44aa85f343aa3d391faa137c92a9f3b168a9983d36a9732a4ea92ee1b6a92b7524a92a3dcaa91aff36a8fb36c9
  | 5, 13 => 0xc460ab71c432a045c41ba67bc3f9b65ec3d06d64c3af0c15c3abbc83c36a9dddc3476730c3362fb1c2d70bb7c28e5c03c27a501ec26bc800c25d294dc2164036c1ebd803c1b64279c15ce069c084f974c08379bdc05e830ec03cb5c3bffd82a7bffa2205bfd198b2bfab4dc4bf6c9bcabf5a053ebf460b54bf0c0b63befcfec5bed2efc4be9facb4be47c29abde2ce0bbdd3322dbdcbbed8bd42f621bc878192bc755c3abc1ce76ebbfe5100bbc57150bb07317eba8574e1ba6534e9ba3b3acdba241317b96b5e52b95b4757b9436c8db8fa4c25b8e149fcb8820542b87e07b1b875d58cb7aebe94b7764861b766443db7390629b734a748b72f2653b6fb2fac
  | 5, 14 => 0xd136a19dd10b82b2d071faecd01ed6a5d015aa46cfd9ec53cfce33bfcf8cfb74cf8beeddcf7a24c5cf695c4bcf3b72cbcf1629b6cec85d37ce91cf21ce766141ce5f080ece5bb87cce3aca0bce20381bcdaf9bd9cd8af118cd60eae1cd4fd44bccbf092fccb091eacc50a980cbebbe6fcb859af7cb65fc8bcb30a7c2cb172389cab13c88ca8bf33aca71e00eca011d10c9c36155c9c16df5c9bf73eec9bc075cc99dad6cc9871b92c98236bec9658b6cc9379c1dc912438ec9075f87c85d54a0c77f6f3fc76f3813c73f1dbdc6fdfd54c6e7f314c6ca8ef1c6ae4cf9c6640af8c6526361c6330426c5fd351cc5ed1d95c538d334c4f82966c4af6c1ac492eaf1
  | 5, 15 => 0xdf38334cded2f50bde8a7714de73afe5ddfdf6f6ddf92279dddab3e2ddc21089dd8ea6fadd795e3add558ef2dc51c73ddc2264a0dc1ea518dc12233bdbdf675edbbe6bdcdb8d3926db4ec04adb1f515adac5a63fda0465c7d9d3fec5d9b4dce5d9ab8e16d98ade5dd9642a69d92ed334d92c7ed2d91f0fd7d907693ed9068dbcd8de893fd8c68751d8954460d77f14b7d762ae4bd7608de3d6dd18c4d6c7ac86d634626dd61fcf3dd5c71373d57ac285d53c50d7d5286e74d50621a0d4f34104d4c46cccd485df7dd4735d4ed4717e75d44907ffd39040abd374e8dcd3733ee5d2a78970d29d0fe7d285b434d249271fd2312763d20f31b5d20bfdcfd17948b1
  | 5, 16 => 0xec3f04c2ec1bdd2fec0ca9abeba7b5c1eb2c816eeb276b2beb15c316eac93d40eaa23a24ea952829ea791258ea3f4bb0ea31aa91ea14b448ea05817ce9915e01e98d3640e97c21d2e95d7b88e95c79e7e92e35fbe8ede6d8e8c732e4e8911c3ce800c37be7bec0efe78ceb4ce77792e7e7567d0de720969de6f3c2d9e6c3965ee68db108e67abd0fe674c741e5ed7e54e5e03845e5a67b86e5a668d2e52a6345e503925ae4b461c0e4049f19e35bba9ae358c1e6e33db0d8e339f418e329841ce276f2b0e268f353e26694d5e253cbcae20a91ebe206d0bde19c186ae18ea52de1585d38e1413d14e0e45e66e0ddf0ede0bbfeb5dfad1b55dfa0f182df5bd275
  | 5, 17 => 0xfda1c534fd9e58a2fd2c69e0fcd3ed26fcab46d8fc7a1422fbf84081fbd32d4efb7dd179fa981441f9dbaa87f9714782f95380fff91a7201f9117e7bf8f03ebbf8efdbf8f8cbda46f8c879a4f8b5a006f891d0bef88ccfb5f8786b16f8615e7bf8603f0cf81baaa5f8183e13f75be00af75bbe4cf71ba92af6cac03cf6a189ccf5f15a2bf5f0b983f5eded99f5a50910f592f151f5634776f4da8462f481b92df44dd537f420d2e3f3ff76c2f3704571f3559c60f309505ef2cda8e9f27b2f53f27a37ddf1c51f51f14c5f50f0fcd48ff05f3127effe501aefe40309ef949374ef93e931ee8482e9ee3d7eebee37a2dfee1736cbedc96165edaef4bfec5e8752
  | 5, 18 => 0xff638743ff30706cff2c21faff015bc5fec93fb2febb7534fe9503b2fe57d536fe5468a4fe318c17fe1ab281
  | 6, 0 => 0x6e15f3806d489cd06bfb5d3066fc16c0659af34064abe9e064369ff0618cc100600f90405f1af870577b48a05619231055c6c69051db2d3050ea8080502d10604f89b5504e11b6404dbbacd04cd99a904a648100480980c046d7d0d043fcd5f043edab104206e24041d6b6a041d3e4b03fdcd69038ba2ac0374c7110366c127030cb93602e46aa302ce4adb02bccb6202b0f06402ae82c6029fcecc026f726b0258152c024652ac0245fd7002274ca801faf53b01d0424901cacaa301b6650401a88ed50192db440171acf3015cdef500b6531b0095fe580094a4ea00757e520071b2040061fba4005f0ade005dde9e005183e9002bcd740019c658000bfeef
  | 6, 1 => 0xed032c60ec5306d0ec110860e67ea200e5e830c0e35c9e60e260ec10e152c500dfb81030de47bf20dcc0be80daadb050d9a8bd10d95bad00d74a34c0d603d620d4fcac50d4c900c0d4af3ed0d3c54130d3050e80d1e45e00d18341f0cbd30d70c99170a0c70c05f0bde9a8d0bdca5560bd6997d0bd39fee0b96a0af0af3f5660acc1d080a97b53a0a6368ed0a527e2b0a4d508c0a49ecec0a33b1500a32d9650a313cb60a05ebab09fb722209e2d532098a7345090e7bee08ecf6bd08a7709b089a11e60890bc3b088abbf60889008e0807e47a0805797807ee870e07dda48a07c3b8de07bba8f207a15ad8076b8de807680341073fb7ba06f4c98506e3e701
  | 6, 2 => 0x181a60f01807966f172c8b4516c23c9a16c101f2168d1896167340ec1635cc121629f6f515c82934154a9a701539161d14f1483814dabd0514c9430614bded3614aff265143553d814081c121404bb7013eb7c0713de42ea13da2e331397d12f138a1125137d075313760776133c174a133ab7ef1336dd4212e7204b12aeb9951285a1eb1249a9471227565f11f55a9411ddcb9811b91b6011b0cbf611a2dcee1191b44e114cc59b113d7a22111d5ed810d8c4d510c692c610ad90051038b0b5102fa63b1024e98c101aca921012106b0ffd05e50ff3a69b0fe120630fdad5f00fda308c0fd217810fd0f8940f968ca50f5363bb0f0569e00eeed6aa0eeab8d4
  | 6, 3 => 0x1e3eab651e3e90081e20ac6f1e1ac0c01e0ae9661e03f1c71df5f4fe1def7fd51dec13431dea8cfc1dd91f4a1dca61691d91b4fd1d47506a1d3e9a801d2f14631d2033741d034bef1ce4d0a11cdd1df91cb2d3401ca110e71c9359631c67ee0b1c62e90c1c24a1bd1c21a9091c0e46851bf4ce431be3d1aa1bcd7ad21bc03c821ba5707e1b8bf0011b5608241b40efd71b2d707e1af6f4f41ae0da9a1aa300021a8c94f41a77c7a71a47be011a46889e1a3d9d911a38d8141a06094419ead2ba19b565d919b22e051968f426196532f81964aab41947dfb0193c2a48190320041900e65918cd64ab18cca47a18b0635f1876479c185833421855e34918301aba
  | 6, 4 => 0x26e8400426d6c1b426c0e8d826be427e26a7d8c826a3a1342693cda32693736b260cd70625dca55d2598811d255979e9252c03372527c3a02438514123f5d9a623f290e623bce98d23b97cfb23aa57a92397b8ce234c314a233f3a982324afd222c72bd022bd2937229dc06a227b354322701d7122599ba02247f7f72208b2f52185d5b921626a3c21608b4f214f2d3421218dda211f5a1e210c512320fda78f20f825ce20cc5aad20cabb1120a86a9b20995310209569c720645cae2045ccf7203539e01ffe7d3c1fef7e771fcf918f1fb3d38b1f9f9ad51f9aaa301f7c0f2b1f6e52c31f6b2ca71f5b853f1f407ab71ed2dcd31ea87e621e8d512a1e793313
  | 6, 5 => 0x2e040aac2def83702def36912debba182deafb612ddad7942dbb551d2dbaea442d91e3a02d8b32a72d7a7f0b2d643f482d3ce3032d2a513c2d29a9422cf1538c2cf08da32cd3c2232cc1be092c6fe7e82bfe913c2bf3e67e2be9d1d12bdc9f842bd5441f2bc532f62bb691f42bac37722ba8cae02ba42b672b570c5e2af539792ad1da792ab3fe9b2a9f3de52a8caeaf2a453a392a26d2652a1beedf2a07af1529fd525229e4ff8029cd5d4229c130382982614e2957f7c72921f4b12912907e28fa8eab28de30d228d6cd9d28d1f70528cec73328b3edc0289078e82888d1d82880f658287a5d6227dd5e9b276895e4275790002742a8a0272b3893271eb569
  | 6, 6 => 0x33b2dcd933a16ebe33922515337d170d3356a2bc334f2ebc334e74b1334ba6d9333db4bd3330c95133269ef833126f61331205093300027932d04c7a32cc251032af39c532889aa43280db6f32765b273235ff1d32117f9c31f404a331f2a49931d5c3b231cca9f431c95a6231be1cc631a30bc5312ce23130dfdc4930d5410e30d4066630abf9e230a2e4e0309c0ce330950607307ac72c306fb57630682a113047288c3043c7ea2fe977eb2fbea1472f9ed6502f7b0e422f7195a42f4a3f3c2f4107442f3b8ffa2f395cb82f349df42f1584722f0449f32ef0b2372ebf11222eba20872eb249422e7f44792e6589b22e44c4e12e3dd9972e3d17662e1cd812
  | 6, 7 => 0x39cc295339b0dddd3991503c3981784c39538910394bf550392c363d391585ab38f1fe6038e7455538c0158638bb82d638a5a49e389af75a387c9d6a383f8dbb3832c1f237e92cd337e0ff3437dd65dd37ba398a37ac359c37a1d8d9379a55f63796075537868d633760e389375dead537484a433739bfc437342a9e372806df37162ba83708dad436c831cd36bcf4db36a1b97c368ed2a736854018366064f036152b5635f6d61e35e61fde35e423cd35d29d3235b70089353c5583351cdba6351147f0350b182f350734af34c5c4863494fb79348acc1b347955b334776902347536ab34712c31346c0669345f73d63430462c342845813418376d33c167e7
  | 6, 8 => 0x4108e3c340d83ead40d54fd8408f396d3fff155e3fe964233fc384ad3fbdf6b83f89888c3f8497f13f5d311f3f2532a43f19163d3f0833b93eed1e7c3ee011903ec1bb2f3e8704713e809aa83e7539ef3e70ef873e6e04163e4ef0c73e3348253df2e36b3ddcf73f3dd0aa863dc7fda63dc649703daabd423d5a09a83d1df2bf3cf880433ceec5c33cdde33f3cc908a63cc0757d3c9eac083c8b6f003c84a7053c7bb87f3c5737783c39e95b3c27ce1f3c23b2963c15df1d3bf7673c3be4ac673bc7f6e53b90409f3b879c113b52e0d93b2fb92e3b2bc0433b210e3a3b0dd7453b0bd35b3aef7d553acfb8f63ace2fc93abac5563a9a63cf3a8a78203a7df89a
  | 6, 9 => 0x4713e9c94708af1f4704218546c5efee468fb42f4680a2c1467dde9146678488465afb59462e950145f541c145d58f9945a9309f459cb29645631431455b36c4454a20fd453990f544d00fdd4499b55d447d5443447bce9e446cb8544463d27a4453ceba445310034450fcd6444b92d34415d7cc43ff1d2d439ad2674395675e43934ea74360fc16435dc1e34348c0ba4326a9724320d5ca42ffa05242f2d18b42e20aab42df8fbb42a4d7b04297f06e428f1c54424ed1ea424a51ef422ea46b4224afd74215cc8b41f6ba4b41e0569d41d8b2e841d4ccb341add2ab417e52fb41782dc64176714c415f13da414a981e4148977341453e964136ab9c4118e729
  | 6, 10 => 0x4d53f2ec4d39a7e94d30466f4ceb065c4ce1e6e64cdf4d914cd9fb694cd359394cb9d3a64cb1f8264c89cfa04c537e064c4e34804c4b5ef24c4a8f804c49d0c94c48e8644c2e4ef44becb7f94bd8b0ff4bd84eaf4bb9f4bf4bb708f84bb383684baefbda4b4bde274b25ceae4b1c1fc74aeaa48c4ac8185b4abed99b4aaf11574a8681084a82b9ea4a7d49104a77d1c64a759e844a70dfc04a5d770a4a2fc11a4a0cd0db49fd507449fb52ee49e889ff498932ee4968b5bc48e9f6c248e480c748ceff7348c0d56148b2eec348ad984f4890fd4948788e264822e587482203a64812c1ad47fdffd547e319ef47dbcb3f4793ea6a474a1cb147395e60471834fc
  | 6, 11 => 0x539ebd565363c8275340f9425309d84a53079ab85300e36552d2492152b0e1ac525437d052374bc5521895e252058b0951f7968a51cb147351c4ee7651ad5a6a519afc1951965fdf5190252f5179587951765fc55175ebe7515791f7514704c75137034b5100f51a50fcc6e850a715ae50a399ea508691325084eb3b5081cbb550790f265049f76050495e37504759fb502edd5e5027f7a8500b32bd4ff924524fdb3a8f4fcb81f34f97a7cb4f841d304f7a97884f6c0f654f56a23c4f5259324f2cc5764f1cb44d4f05ab8b4efda9b34efb8ecc4eac7fc24e883b1f4e7949704e0bb66e4e0866dc4db1f9424dacbfe74da914a44d92f24b4d5eab4d4d54d3a9
  | 6, 12 => 0x596cacad5963189f595cae3e5942e21959378cbd593106e0592f2537592c1ab15912aaf6590b04d458f064ae58b8cdc35896b0375879016a586b63fe583577ed582b078f5821cf975814941b58132ffe5801fd9157e6679d57de613357cf822457aaa240579b13f85790b735572036c4570d3c4356f97eb956d2e56556b37bf0569fcb0b568e7d49568bb73a5669f0b856672a00564f434c563b4acf563ad2935635dc34561e846f55fd6c025592dd68558ff0f155812adf558051c6557e322b5561b1025531eb325520dbb954d8144154ad4c6d54899d0d546f7c43546a76755468d9ed5435275e5422a5bb5421e70454200bae53c54c9353ac821553a66054
  | 6, 13 => 0x608a9f4d6076cfa86053bbe56042d961603e89cb602410e2601d232e6011003f5ff990325fd5f7295fc65c895fc606365f71322f5f6e3b385f32b75e5f1f783c5f1a726e5f15acf15ece28ce5e5d17965e27d1885e1246ad5dfe6c9b5da8fe335d8227675d7b96e85d6ccb125d23aaaa5cf95a825cdfa3935cc431455caa32125ca2303a5c9b55a65c952e7b5c8edfaf5c5f539e5c5d43fd5c536f185be635545be37f315bc34b665b91576f5b8951055b6c18095b5ef81c5b34e7345b1ab5285b15fa695afa38845af95a305af02a365ae4de1f5ad7736e5aacbb905a9408315a72549f5a5720385a3862225a339ca55a2c4e0b5a0c694c597cd53659709f46
  | 6, 14 => 0x68f17cbe68cfb52868cf341768bc49766875e9b5686d2def683ab35967f9de9067f6157267ee39f267db1ef367a00d346789599f6743712a6711762267008f3166ecffdd66eb3da666a042116666dc746648d6aa662b986d661062df65ec981765eb532365b6a1266594da186538d3226508c0946505540264e6fa1264beee3964b1471a642514c763c2a6ef6395127d63891b3c6384d0ab637b59166352f6436304fc6862a5bcad62a401bd62a120226260b292624f4f13624dd5b26243cfe36240d72f624063516223436162220961620f562461dbbf1061917c20618de35061885922615418296151089c6144c2e8613ba03e6125490b60e55db260d2a4e7
  | 6, 15 => 0x6f7204086f41378e6ef248f26eefa2986ec5f1856ec52dbd6e9323da6e7d7ae96e68312a6e574ea66e430f906e3cb6246e2a7b956e124dd26e10a2af6dde0f726dc0aca76db864f36db4f8616d9d2c4e6d969e716d8421196d738d916d5923ba6d4e52e86d30be0c6cf5bf7d6cc237956cb2a1916cadf69b6ca55b826ca498236c8815b16c6a2ca76c4178196c1d865b6bb3bef86b7d91646b76ef856b72dbd46b68a1376b3a9b466b07c3bf6b0630bc6af18b056ad790e56ac9c2566ac8e4b76abf01376abe42806a97b2016a8afbba6a7e19376a6c73d46a3fdc2d6a38795c6a35f78e69e754ce69ca5f5669ca5dae69a25e05696127a16946b5bd692c7755
  | 6, 16 => 0x75bc92c175ba2a247592c07975824ec9756f30227551b7707548ab18752c274575290531751d4b6b751c6fcd74fff23b74fcc61c74d5bcb174cf542b745954d17454483f7444c89874350345740b9109740b5db073da2afa73c00c8b738fd9aa73557bac735440ee7325af6a730b78d672f6791472b3eeaa72a9da8972981496727493ae727451e6725c78907258893f720617a871efc07571e674e671dfbc7671d9c03b71ba277a71b59cf47189da75717d1357712ad55a70fee61a70fe276370c8a98770ba73f770abbd7c70a982ef70a7cb63709df2ce70885186707fe49b704a4334703c414970383c936fd725a26fc7bc226fb6c4606fa0a1186f8b4c7a
  | 6, 17 => 0x7cc65b937cb7da467ca28c4b7c910e967c638cec7c61a6467c5493f07c424d747c12725d7bbc7ded7bb9b4167b990e0d7b9439c07b935c217b67d66f7b65b6fd7b62296b7b5ac5f57b597ee87b4d420b7b35d1fe7b029e557ae8388c7a6fd7d77a5095a47a2404b37a15204d79db5dcf79cf196279c09e62799bd0d2798f639c797e162d7976e77279222543790cea7478f9e33078ea5ebf78a27b9d789e0b18788f0e507881bafb785e389278228bab77f990c277f0dbed77bd10f3777045b1775677bf773811aa7705731576f2b3ef76a859d576a209827684105c767914e17673ba9e766f19127664350b76523c35764eef9d76408f09761f0b1f75ec4a5e
  | 6, 18 => 0x83706a15833f375f832452ad8304813282c550088298508b8235df9c822b4f91820ce30481fffc9981fb690581b2d866817eb18181739c318159b529814ede078146e5c58136192b80fd8a2a80cc577480ac3c6680735d2b806cc9cf8065ae048053948b801e4b43800e7cbe800c60e88001b3698000ff177fc349967f8b7b1d7f8a2df77f5991607f4766e77f114f2a7f0e61d27f0950ca7edbe8a67eb6a0327e7001bc7e61fadb7e4279557e41769e7e2a07f37e2103477e1bf8277e18c1f77e043ce77dfe037e7deca0477ddc02537dd902e87dccefca7dbb74cf7d97d51f7d83cf627d7aacb87d6455857d4264927d315f297d25c0b37d2307bf7ce56510
  | 6, 19 => 0x89939072898998b28973a603896e05c2895342da894db30889378a1889216adb891c034c890a896e88ff49d688f1c89288a16b1388956586887ecc2a8865ff6a885091fc884b08bc880e2e3187e8bcec87dd09508767d63f875692be874426df873aa9388730e7338730977f870c26758707f13186e09c9386d6be7b86c0fb0f86b9d330869b1a258689eef6868050e1867c2c7486605e0e862fd0c4862d02ec8600aa9685dee41485dafbee85d3f3cd85c73d8685b803b2859d79e78573b221854c86ef850c08f484dfda7984a41f1a84a277688482f789846000d783f830dd83f7088283d04dc483bce66d83b8fc2b83a901fb8389f37183792e818374d084
  | 6, 20 => 0x914df642914a00fb91288c2a9117a16890ce7b7a90cb0ee89098614b9070b0a2906f0986904b3a3e903811959028b3048fdf97088fdecf568f9cfba28f64bbe48f6355e58f5273618f4f3ce28f4240e98f3af9928f31d1008f1b3ffc8f092a328eeb7ab18e8aa04d8e867de08e6c59458df030768db093b28da777998d99ad0a8d840bc28d69e1d48d6745628ceacc5f8ce6d7dd8cdc88a38cc75e008c9532948c90b5948c83f8ac8c7b4dc38c76f40d8c6f4db18c48c62e8c26b56e8be7ff488bdc23338b80fb738b67e50e8b32a04a8b2eb7e78b03fdee8af1db7b8abc87638a7bb2098a7459a98a2be4648a016f8989d91bf089be5dcb89bc559089a472f6
  | 6, 21 => 0x988dc7ea9874d69598643c87985b48809848c6dd983c92d7983c115597decf9797d06aeb9790d5bc978c849c975e259097546660974e14679726f00697182c8a96f5f5e296d18d5196c37d8596679864963623e59622f411961623359603a4b795b86a1695a2cace957baaff955d98ff95314192951c467a951b05a194cba56894aeb17a9490e4e7945faf0e9442e2f4943f86f4943ae17f9434485e9433a9b89428b4cd9427ae9f9409aec99401cc9e93d9543d93ba856793ad2cc493787a549377c9829362c7f59325af7d930e45b792ca74039298b8e59298b53c92846100927e964092739566922eaf8c9218afaf91fd7cd691bc226e91ab4511918b3169
  | 6, 22 => 0x9d68840b9d5b259e9d40fb9e9d21e7d29d127c989d0e50169d0e241b9cf465ba9cef1a329cbe94699cbaf34d9c9a718e9c85fdb39c8327919c5a6d279c48e4109c3eacd79c291f759c1879679c179d2f9c08f21d9c0899409bf58c6f9bf066a79bca87979bb6d6499bb66b759b97afb19b85b7439b72595c9b505ba49b485d449b461bb39b01774b9ae0a5339ad87dd49aa5df949a9665479a95a8c59a62fb369a1b218f9a182a729a0347be99ffdb2c99fabb6599f2e1fe99ed4cb599e1ccf999d87eb799d42fd399cb3bf599c9c3c399c6162d99b32e4e99a2f189997864e1995f904299427d049941fe3398d726d198b6ebee98a8847598a3990198a02c6f
  | 6, 23 => 0xa4ffce2aa4cb1d88a4910bd1a48f84a6a48e80d6a4767aaca4584518a403bdbda3daa259a3583023a3475155a32894c5a31f8887a31ce39fa318b0aaa304cd06a2c8fb70a2a8f4e7a292d48aa278afdca2534b17a240d1b5a2130047a1fbc160a1ea4761a1bc92ada19e0cc7a184f5dca181dde3a16d8fdda16944b8a164b3d1a14dadaca13980f0a11f2ae9a115b1a8a104b7e1a0e95a3ba0e30651a0cb2c81a099e5e9a088c8bba03de087a00dbf3e9fd86c919fc609969fbb577c9f91547c9f7b0c909f429f839f3174549f2d7bef9efc99819ef53df79ee543c79ed9e4d39ec65e609e8d53559e7b792b9e78a8d49e50a94c9e3f09139d8ef5799d859a7d
  | 6, 24 => 0xac029fd1abf9cefcabf40709abd82ef8abd77041ab5d056fab261b9eab1b1122ab19c4deab08cf03aafa5a02aaf6c25aaaf1fcddaaef51d1aaab65bfaaa2f621aa93a0b9aa88688aaa17d295aa137c92a9f29b7ca9ceb22da9c1b8ffa9adde7ea9ad1fc7a97b1a89a9762302a9732a4ea956a925a92b7524a90a14a1a8a3a1fda89bfaaca88db02da8851bffa874397ba862a396a85c9eeba82a1f81a7f0f797a7ba7c0da7a461b3a757b4d5a753951ca750ca0fa74bd288a6ef8d17a6c60f6aa6b8298ba6944b58a689f881a67f7cf5a647abaaa6324e71a618286aa5e04b98a5b7f3d5a599e5a2a58cbf82a5550ac4a53e5650a53b654ba52f1d80a5228226
  | 6, 25 => 0xb1e1d748b1a3da30b1a0b6d4b1961a95b14f6cdcb146c7bdb11c84adb11b6fb4b10857f1b0dc0084b0d681f9b0c2758fb0a6f94bb0833631b0588846b0525b3db04041acb0375b11b0030e90affcee64affbebbeafe08b73afdc7d46afce7564afce6e6aafb786ceafa1edfdaf9bf0daaf889123af602b7daf42ed31af33a48aaf152223aee52259aed1a22baebd38daaea54abeae8f59c0ae8881c3adc63a32adbefe3fadbc10eaad6b22efad67e6d2ad58f0e0ad39bea2ad35db03ad2c79c1ad2b9227ad2112d4acfc5d5aacfc2d8bacdcfb1cacd1fa43accd01d8acbdf133ac8a46b8ac6df98dac6c8ea6ac650946ac5e3149ac389fffac1fffb2ac1b3a35
  | 6, 26 => 0xb8b0d9a2b893a8f9b88e7d9fb8817721b87c16d2b81aee53b81649f2b804aeddb7e9f285b7e8663eb7c4c3bdb7bfce98b7b33d9cb7517d52b7409aceb7076a2eb6d3683db6d142b8b6cffbabb6cb362eb6b1a1bbb6acdc3eb6662cbeb645f7c6b62d1fdbb6178b31b6012572b5d61797b5aab425b58fe44ab586cad6b58631e5b55e8770b5398362b4f7fe9ab4e38dcdb4c278d4b4bffec5b4b4a6adb487d357b472d833b45fe2d2b45706ddb429de0db4211040b3dfdacdb3d294beb3b79946b3a91040b378d4a3b37294b6b3711837b370278cb366c638b35c7a5cb2e86137b2b3f8abb29a675cb28a5633b27bb531b2688431b261ab8bb22d4bf5b2260a6b
  | 6, 27 => 0xbcd8682bbcd5fd2bbcbe7e73bcbbf95bbcb43c9abca9d1a9bc922706bc89a709bc5bc974bc40f9adbc391e2dbc1ce76ebc0e6d45bbcf9721bbc468fdbbc139c4bba04f94bb9fd106bb94e257bb868e0dbb80d1e4bb7190cbbb6e1372bb298edcbb0265a1bafad075baebbd33badb3aa3bad58318bab92fbebab30a89ba8c818cba88e31cba8543a3ba67209fba409a6cba3da1b8ba21208fba1442ffba0f9facba01757bb9f5ec8eb9eb7105b9dc2b11b9dbc58fb9d9ae84b9c525b6b98bc24eb97cb57fb97bf6c8b972ba21b94478c8b9436c8db931baa8b9186adcb90b1695b9033e77b8fdb8b7b8fa4c25b8f531c9b8e5b63ab8dcd45db8dbf235b8d8eba2
  | 6, 28 => 0xc413ef68c40f57a6c3f2941fc3c15dcbc3b825d3c3b07b47c3a3d2fdc3a07ee7c38adf02c377e741c366fc2bc347aba4c3362fb1c2b435f5c2a3927fc2834ed7c27a501ec24b2e1ec23c5d61c23807b3c1eb80cbc1cecea6c1993723c18e3040c165b967c11d5b2ac11bbed9c10fce8fc077a717c0272702c01323efc0127e7ec00fc34dc00db739c00b1552c008f1bcbfff3029bfab4dc4bf9b4d1dbf8f52aebf865dcfbf790f5abf6ffabebf6d94c8bf6ac7dbbf6971c4bf62fb41bf317ddfbf0aff3ebf09dc3abec6c7dbbe959525be693db8be606e0dbe46c651be441a03bdeb8a3ebdbf32d1bd991340bd934d47bd4a6355bd3870f7bd378c76bcdaef4b
  | 6, 29 => 0xc9e5f907c9e179d8c9c83021c9c4c38fc9a6699fc99cbcdac938923dc912438ec8e4d72fc8e3c9d3c8dee06fc8c77fcec8c2c84ec872f5e8c86f7047c869bdf0c8331383c829fb68c8188d4dc8037b87c7c685eec7b0785bc79ddfa7c79a7315c77c1925c74b6eb9c73ab0e4c6e7f314c6e32d97c69ed2acc69a0d2fc67464f6c666839dc65606aac6526361c64510cfc63f6d76c6368a06c6359d01c62e3ea9c602beddc5edc273c5ecd4e9c5ceb85ec5b52f7cc5aacc6ec595b59fc57661e4c5748736c5692bb7c560da41c55f6067c53612c4c51d5738c5132b72c4efe745c4eb87aac4d28c5bc4af6c1ac492eaf1c4814f79c46fbcb5c46aab2ec45faa35
  | 6, 30 => 0xd1a6b91bd184a29fd16481c6d162e517d15501ced15307c7d14ebf94d1229a47d11134d3d0f91f45d0dcf5e8d0da5d33d0b09e7bd075c52ed06cecf2d0601cbad0481906d040244fd02c8312d027d55ed024832fcfaf19ffcf993659cf740287cf246f1acf1d593ecf1b6b02cf11fcadcecacdb4ce85b9cace71601bce399999ce2e9e1ece1729f0cdf9813acdc70e88cdb72832cda354cccd90c8f5cd625abecd622448cd5ae871cd24b95fcd193a56cd113a93cce75ed8ccd018facccc670dcccbdc9ecc76b31ecc5b8658cc405069cc232652cb7175c0cb4facb8cadafb09caa6f66cca7d597bca7a0f9dca456bbcca26d59eca0ef032ca0de3f7ca011d10
  | 6, 31 => 0xd8919f4fd8770a81d86d9421d85bf3e8d810f722d805284ed7d8d0e1d7d3d480d7a5a397d79de9ded794b5ffd783d37bd74a1534d71cdacbd70f1a9dd7093210d6fcf024d6c24699d670ba5dd6674ed5d601db27d5f2b8e7d5f003ced5e7cea2d5dcb4bbd5d5a96ad5d00b3ed5cacec8d5999281d57d8bc2d555658fd5173bafd4f47ebad4d009dfd4cc3432d4c46cccd4b558c6d4a425b1d4529d08d4317395d4191629d411068cd37f5248d3640064d35a8fe7d34b58b8d344c788d3366370d31b403ad3104f32d3051ee5d2f99064d2e37f0cd2e0127ad2c84910d2726980d2714928d25bf123d25225d8d2518ce1d232abfbd22c7d9fd2170171d1efbde5
  | 6, 32 => 0xe004344bdfdb1ed4dfbde4b6df7df100df753c2bdf585020df12a890df1242e2deccb662dec44907dec1afb2de77142dde66fa38de5ea0dbde59e6f8de4106fade3b59edde200b41ddfd751fddef2c9fdd5bbeb3dd53a086dd2e4048dd264db8dccfef40dca5fa80dc86d4dddc7abcefdc702dc1dc5800a5dc4cc3b3dc4a21ccdc0b00b6dbf77696dbebe581dbdc9bd8dbd324a5dbcc4ec4db5415badb21a2b6dae18d41dacc58e3dacb947adaca18ffdaa5b390da867ec6da47410ada1c054bda1442bdda0309a7d9ed8288d9e061f6d9d675e3d9cff411d9ae30efd9998420d96b93dbd96ad524d9571308d953191ed90e3bcad8bd8027d8b1d922d89326f7
  | 6, 33 => 0xe645f086e640298ae632a2e3e62cb357e6121aa8e5c6a4fce5c64044e5986bd8e5918acfe58ee436e57c54dce56670ace55d3f1fe525b9d8e5223ad3e51c355de506f79ee50342dbe4cfbeafe4b4ab42e4b02b38e4a1ae3be46f8a1ae46e2959e46a57c6e46907e2e43ae881e42f232ae42b5d0ee426ec89e403c19ae3fe4f6be3b5f879e387ed8ce382b243e379bd5ee356b180e3535220e35287a9e2f1e4e3e2baaaa0e2203333e20dc4d8e1fc9c0fe1bd9cb0e19b9b5ae18ea52de171decde15973b3e13f21efe13d3016e135a46be12916b5e116200ce10b0df1e0d1f76be0c012abe0a9b7a8e0a68581e0599904e02c2911e025acc1e0233f4ae0080556
  | 6, 34 => 0xec3df3a1ec351dd7ebe932f5ebd8ded5ebaefa78eb8bf8fceb89e088eb817cbfeb700ea4eb4146abeb332dd9eb30e8cdeb2c816eeb243947eaef4e73ead69ea0eac3c816eabd17f5eab7f01aeab06442eaa59e17eaa36485ea9a6b7bea812acbea748a91ea7231cfea4e3e79ea11ffa1e9fc872ce9ee0409e9eadc4ce9c2a489e9b2a30de9a4d998e9744500e971ababe96adfeae92639b5e91f39ace916f631e9038820e8ee8154e8cb4603e8701b01e84d7c5fe83c6b22e7de3c41e7da12fce7bec0efe7a2b0a8e790c126e78cbe03e7794975e734855be71c4bb4e718df22e707fc9ee7068e69e6ddf19ee6cbc725e68db108e6722318e65ead90e64ada2a
  | 6, 35 => 0xf4494456f422c572f3e4b011f3cd266cf3c92814f3b6b8dff39b32c9f39654eaf385220af34d38eef344a9a9f3222921f31ef1a6f2d0f7cbf2c7bfd3f2b9c8a4f226cfbef2001247f1b32c7ff1a2d5f2f1991555f15cd53ef1587ac6f140b5cef13b4fd4f124f1daf115197ff0f7edb6f0c1c9d4f0a0638af091a75bf0539d12f0537d7bf03fac37f03ee02ff016b3baeff19a92efebdc27efe0677defd5c1cdefcc191eef949374ef700a3bef64a73bef332bb4ef2e6637ef0eca29ef0b26c0eecd9d3ceeb9a409ee9a3e45ee7db7c7ee790bc4ee0fddfbedfe8b15edb43102edad8af4ed8a82e0ed53b403ed3aa52bece53443ecca297eec972633ec40ec55
  | 6, 36 => 0xfa2e3919fa24b87ff9f6bf98f9d09c13f977435bf94cb26df94a3a3ef913de7cf905e003f8d6254bf8d4b426f8af3a3bf882a432f8105035f7ffd57ef7f633aaf7f2c500f7f1b1f0f7cf9a7cf7cdb544f7ad1342f7ac6f8df77c5361f7482076f730d68bf7277d0af71ff407f6f95f54f6ef0747f6e7b623f6e2df4bf6d6d39ff6d5656af6c9e178f6afbe03f68d8a70f67be79df672afa5f662e342f65de482f65b6100f6562d31f6125b95f60f008bf60776e8f6065acbf5f0b983f5ad935ef5a54a02f5a08485f59f4a6cf58a50faf582c2c8f56ebfc7f52a2113f50221a6f4fec2a8f4de525ef4cf0edaf4bd65a9f4ac8325f49deec0f4881ecef46339f6
  | 6, 37 => 0xfff4aff3ffa81281ff6faa79ff55efb2ff381ac7ff328e7bff2dc8fefefc9648feef5225fec7afb6febef40ffebbe989feb9a006fe28f12cfe1ab73cfe197c94fe00a179fdfd34e7fda3951ffda2d6a1fd962119fd7c61f5fd6d7d12fd647821fd5b9757fd4f6edffd420b28fd3765a9fd17b49ffce44c7efca41bbffc989a20fc9732f4fc8eda18fc5261d8fbf6f8d8fbc8820afbb8a89cfba6bb88fb52117bfb2bd1b5fb1cbfe4faf31048fae4853afabff539fab19638fa9491ecfa852fc8fa610d3b
  | 7, 0 => 0x1a2c5dcf1943b97d18b675471804e7bc17a7488316d39e6616463ad91619e36c15e07c8a156fc06113afef9c136733c71355d8d1133c174a12ad228512a1467012461eb011b6feb8118c6b43116db91810f7918b10c9375f10c692c60eff21c10ec7ac510e1bb5fb0df60a700d603d620d4f12330c99170a0c8f8ce20c5338110bb0ff430b0d3e1c0b085aea09b54d9008f072ce083b58230838bf6e080f00b6080324a1077d2e2107715fa30718dce906c6225406c15cd706605fe6064f7d620629c0a705943552057bc36f05271e1804ef2b3004e11b64042a3ed9040787cf03a4ab5b0381888d035c15e302587f5e02274ca801faf53b01d871d80043396a
  | 7, 1 => 0x370f05cb36fc7e4e36f7b8d136c831cd364db4603490b0e33484217c346e472e345551e23441efc13430462c3392251533170ad732c4db0d328a33f032261acc3086dc3c306ed0592fb477982f6c03422f4a3f3c2f395cb82f04ff6d2eb68aad2e57c6452d8b32a72d81c1522d4f1bbe2b6896532a0c749229e206dc29a42bec2957f7c729186e5428d6cd9d275849e82747676426d2e27b267fab54264b221225f45a0a258313ae244abdba23bc3a9b22dd9ca4227bf98621db51da214c664420b8053b20995310204ce38f204ae9d41f7c0f2b1ee62d651eb9d5f81e20ac6f1e19899d1dec13431d44b5ab1c67ee0b1bb1da701b5608241b0c963c1a3d9d91
  | 7, 2 => 0x53dc7c3d53ac821552feffc15242a530523f3cd552013f2e509a8c8350071d664eef1ea54eddb08a4ea2bb554dc79a8a4d30466f4cdf4d914c93db9b4c7fd29a4bd84eaf4bbb3c214ad47ae34acfecb54a8681084a7d49104a759e8449fb52ee4979593249656ec4490f2e3146d2512246c45366462e950145e338664515da1745093d4044fabd9644f41d0b445e367d43a6af294391c33842e20aab4236b408422df7a841c788de41782dc640d4c2e94014b6a64003d4223fe85f393fd77cb53ee011903e55aa113e3c9fad3da594033d76e5f83d3394073c89f64e3c04803e3b5ae7103b4a048c3a7cbc833a6b1b713a5fb8e93926cec838eb2da837f56e21
  | 7, 3 => 0x76e7eac776bb935a75d049fd75cfcb6c754bf8cc73aa57807351a58f731bbd6f72b13d5d7284e5f0725c7890722e1b317139adce70bd6cab709df2ce6f0a97d76f018e5f6df76dc76d738d916cd73de56cd278686c9c546d6beadd1569ab8c82696f52e968e5567068cf341767ee39f2674561c567347f4166a04211661d735d6546c2d965007d2a64c2a183647ebd886240635161e6c5f3616ad6cd60bfae8a601e48095f32b75e5ea56f395e56e1565e2b7e095e1f4b135e0f38715df839d15dce554d5cb7dc245c9b55a65b9ef24d5a44758559fb86ad590cec52586bdc5858264212581a250b58155f8e56f90c6b56ccb4fe54c0ecfc547c4b6f54687809
  | 7, 4 => 0x93dd575c93bdb5d993b1d15391b556ad9179b1e4916a7771915cd8779141f5f091288c2a90f8d48d90cb0ee88f4fdf338ef976338e9b850a8d99ad0a8d943e6f8cfc79258cdcff488cc61c418c26b56e8c218fa68be7ff488b32a04a8b03fdee8a2be46489b29a0b89a98de08973a6038895658688911e03886308828759c82787271ee1871dc1d086b9d3308634cdb6861b12ef85fd3e04850e409184dfda7984de9fd183a96fbb83a833048337133a81b7988c818518768176b9758159b52980241e067f28e16c7f03d98a7e7f6fcb7e29b78a7db42a847d2307bf7ccd7b8e7cbc990a7cb5547f7bf1981b7bc706d77b4d420b78da622078007311776ab97b
  | 7, 5 => 0xaf9bf0daaf93ea70af84222caf57cabfaf3f809fae1cb33dadf46327adf05bd0ab6e3632aaca5296aa8edb3ca962e3a7a91889b5a90d1b34a8270bc2a7d17460a67e7151a650ab2da62453c0a544bec8a503cea2a4e5cfaca48f84a6a403bdbda3a24136a21ca4bba196db97a1958652a16c1290a02e17639f5840cb9ef53df79ec082bf9e1895e69d523bd39d4afa529d20215c9d0f3ed89cf12cd89cef1a329c8327919bfd17b49bfca26f9aa366279a74054a9a47addd99ffdb2c99f2e1fe99e1e87c99ac438898620f5398029d5f97dece1797cba56e979de81296f7d6d196cb22e996c7b56e9659465695ba35b495b3f9e795aa51e3958633c394509d9a
  | 7, 6 => 0xcb871708ca0de3f7c9c4c38fc9027bfec872f5e8c79a7315c795ad98c7611001c73048d5c5ea55e1c4e163c0c4b264cec4699104c3b07b47c301a74bc28d1a22c2881454c1c2af5fc1a4b069c17fe893c0914c90c009f809bf471f27bea2891abe66fc16bdd4d419bdab1f0abd4a6355bcda4e93bc7c23c6bb3a59e8bb1071bdbaff8f39baf79948ba4a680db9f5ec8eb9d7929eb9475bf0b8c779fdb8c2340bb89ae6efb88e7d9fb76246e4b6e1c6c4b6d6810ab6ae9b28b631ee78b4fb7aabb4e38dcdb4ce3527b4b4a6adb48fc164b41dda91b4047721b3a0afafb29a675cb28a5633b28590b6b26930b2b2517993b13225f5b0c2758fb0278771b0128fac
  | 7, 7 => 0xe707fc9ee6beb36fe5418878e531d6a5e5228cf2e50d16d6e4f63585e36f554fe2d339aae276f2b0e2313b46e1b00d1ae171decde12916b5e0f17148e0d18c89e068bd5cdfef87c1def91588deccbe1bdec720cede55da72dde55a01dd789f2ddc91e419dc5800a5db726faadb4ec04adacb947adaa5b390da7712e5da3f45f2d9f6033ed9e520bad93b0483d8fc6f02d88a11b3d7c1ea25d7784025d736a5c2d72cca32d70f1a9dd6b4cd4bd6177c6fd5f364add5e93bbcd54d5e5cd4581588d4191629d3f3557dd1f4c782d1a26e8ad1229a47d10a79aed0c273b1d037b560cfaf19ffcea83d2cce870163ce4f93c6ce14dabfcd81564ccc662034cbf33e0e
  | 7, 8 => 0xfd89ce1bfd6d7d12fd68232ffd4f6edffd38dddbfd34185efc0dce55fbc51578fb1051ccfafa2682fab9f06efa9491ecf939b6ebf9219bcdf8cb3ae5f8a8b3abf89ee378f7e3568cf7d27408f7892ad9f77f7000f770e0b9f728274df70f6671f70aa0f4f6e4c00af68850edf67be79df6065acbf5584717f4d7710ff438b0cef34d38eef2fbb2b0f2cf5b43f2c01547f22af4d0f1e3a5def19c03f3f18e07f4f15cd53ef0da5903eff19a92ef945754ef7eeb65ef119fd7eeafdf8deeafd16beea04230ee9efd09ee8379feede17b04ed2bffb1ec3ce714ea4e3e79e9f601d5e9c6e66ce99a8effe96adfeae84d7c5fe800c37be7d99207e797c824e718df22
  | 7, 9 => 0xff679edaff632e55feb5ff2afdfd34e7
  | 8, 0 => 0xf9219bcdf438b0ceef945754a4e5cfac8159b529616ad6cd4a759e8420b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4881200003140e201002040620000048c5201000000610300000000060031402201000080a201000400a2010014081200000000a10500000081030014481200004000a201000280e20100400c52010031480201000180a201000000000400414812000010481200000000a102000000000200404c5201000000a103912040e300002040e200951400e300003140a201000008410500000061059540006300
  | 1 => 0x2040620100404c920000008062000004841200000180e201001300a2000021406200003240a201000000000500304062000000084102000000210200000000030021402201000000a10600430412000000000001000080e201812440e3000034481200002044c2000020441200001440a2010013081200000000210300420c5201000000610200424c5201000000000700000021050040006200000440e200
  | 2 => 0x1040e2070034406200000080e2000043049200002040e20100000c8107003244120000314c8201000000e107002040a20000314022000013002200003040e200000000a101000000000000324022000000806201000000a10700140c920000104c5201004244c200001040620000204802010000041102001040e200001400e200004044c200002440e200003040a201001300620000340812010000085103
  | 3 => 0x48c92000023041202003040a200002040a201003148520100204c52010003806200004308520000000c5101003240e200002048c200001344c2000001802201003040620100314c9200001044c200000000e1000002806200003240620100214c5201000484c2000020402201000280e20000104c5207002140a201000180e20000420c120600048c420000200022010000085106002140e2010032406200
  | 4 => 0x204c5200003140a2000030485206003144c20000414c92000034081200003440a201002000e201001040e201002144c200002000620100324022010041480201000180a200003040a20600304c52060031406200003100e200002400e200000000210100240022010031481201000000e101000440a20100314c4200002000a2010000081100001040a200001040a2010004841207000080a2000030481200
  | 5 => 0x4110000324c02000000006101000008510000000c4100000008010100000c110100304c0200000008110100000c910000000c1106003140e20000000491060030406206003244c200001440e200001040a207003040220100324c120000000061060003085203000000a100000000610000044062000021402200001300e200002304120500048c120600310062000014402201002140e2000010402201
  | 6 => 0x8c10000244412000000006107000004d100001000e200002400620100324c5200002100e201001044020000000c110000204022000000005101000008510100400c920000000491000031406201002148420100000c8101000000e10600000c910100000c5100000004110700000021070010440201000004c1000024402200000000210000000851070034406201000004110100000811070000002106
  | 7 => 0x8410100000c010000000401010000040100002100a2010031441201003000e20000304022000034006200001400a2010034002200001000a2010021406201000400e200000004110500204c0200003000a2000031484201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x1090416151401131201110610030f0e0d0c050b0a0901080307060504030201
  | 4, 1 => 0x152206020906090d0921041906201d1f1e071d031c151b1a041a191518170907
  | 4, 2 => 0xa112d0d0d2c2601260c2b2a06290d0628270d261b070a0425072524040d2301
  | 4, 3 => 0x15250709
  | 5, 0 => 0x1c273c143b3a2e39153826113726360a1a351434311933183209311c302f112e
  | 5, 1 => 0x4924481c473b26253030344618051745264443420c1e1e0941400a3f2b3e3d07
  | 5, 2 => 0x582614575655544d53014452030551504f184e3b2c1b29464d264c3b0a4b4a2f
  | 5, 3 => 0x6231611a246054180342264949260546585f185e5d521c5c5b0a0b5a1b032f59
  | 5, 4 => 0x68351e675126020c0366014646495129655e036405352e032637602a634e1a60
  | 5, 5 => 0xa492f1c1c6e0d18416d492f1a6c1a1a6b4f051f1d20010e350d1809406a2669
  | 5, 6 => 0x351342026b030e69622601620f762f2375117473440a51267250573b71701d6f
  | 5, 7 => 0x2f7b37447a511d2e264e11511d733a0602010933117931030e7805775211071f
  | 5, 8 => 0x707024b2e098001353d092f0c7f592f4940057e777d03197c7925366f691a28
  | 5, 9 => 0x1518479150183374940252b2682010e073708517f2f033a260319466f4d2581
  | 5, 10 => 0x195081874549030549512f08012e094d26484b4a260186690151851d2e7f234e
  | 5, 11 => 0x403a01038a11492c37015d30262f3122258589070c091a6b182e3d885e5d112f
  | 5, 12 => 0x8d3a2c23196f44268c0e612686662f6c09261a0126600d312b250181093b8b2d
  | 5, 13 => 0x31d949301849236499130230c483d492e183790018f2f2b42038e2719344d15
  | 5, 14 => 0x49343026951918221d256012492611470e44336649265c6033261119182c0e49
  | 5, 15 => 0x6926342619540587261403021e3b494e44041b96514009515c4526377952374a
  | 5, 16 => 0x975170111f2446265e38263b19510926607f2f052f26513103481e2640071144
  | 5, 17 => 0x6a9a33260531352f1c99272637699807751d013e191a331801095166254e0d19
  | 5, 18 => 0x1c153d6e2f9b9a0523506b061c1c271f0c20231c1b197332501919253384091f
  | 5, 19 => 0x522f9d20091554498c9c26526b1913032f260d74434b3f02520e1507751d3e20
  | 5, 20 => 0x51d600781511c26519e2f3a70092f46152a7b26371c5e0626771e2e19261f2f
  | 5, 21 => 0x1c022b1a194d1c3b4b2f3a1801261f5b1144517f37425926791911013b9f672b
  | 5, 22 => 0x7f854107162603841c1a4b057718012f032527092b1c22a0184d144b33092573
  | 5, 23 => 0x2f5d3e03071526490e01a15709461d535e482e85182690012f41330b83512203
  | 5, 24 => 0xa24e870e1c06471d4c0722704e03513d7f2e26058052722f152e101e0e7d482f
  | 5, 25 => 0x3b09309449330d1d092f1f255d423e8810511e850f58010e09010e2333516344
  | 5, 26 => 0xa701204411751c5c01a65d07a518a423732941663b012b4019a30d35231a511b
  | 5, 27 => 0x2501310709185da609866054a98754351d9c1176414d6d11334fa856012f1852
  | 5, 28 => 0x3257c875d69030e442e47022f1d7911254e60166e26663419110933aa2f2f1a
  | 5, 29 => 0x701b013794804e28621d5156331d2f8a0e6618467d5e236e0d182605ab1f0d23
  | 5, 30 => 0x49062f50050e6e68250d1b3e4901151f54976632ad2326690e011b0974ac2c30
  | 5, 31 => 0x2c5101668aa92f116f0b59141989546b749c2fa36d2e0152510e5e1850111d23
  | 5, 32 => 0x951c0703af3724310d3b25191915500c2f8119061126111823ae4e3d261c7f2b
  | 5, 33 => 0x2b2c1f01b14e0c283c400909173ab058255e4e467f115e26511a264714010811
  | 5, 34 => 0x2698024f0dac019c77012c482f15094db14b404fb22e5e4d6f618779263f4633
  | 5, 35 => 0x26025b6a5d5d26b40b2b525e841fb3071f03090b594851420d260225096b9203
  | 5, 36 => 0x44266f1c42331926024e99
  | 6, 0 => 0xb96fba2fb9318cb81a1a4851517c51231ca9b785622f528c8925b6892f23b551
  | 6, 1 => 0x23316faa5033aabe522fbd666f8c37bcba2309852f6625b55d1b0d8c1a09bbb4
  | 6, 2 => 0x1a52526f52096685b60e01091a771a51850a314023620987334877b64e7727a9
  | 6, 3 => 0x77466f77511523c3b6b9bd2f03c2c189bdbb89bac00907222fbf232f23b62337
  | 6, 4 => 0x3437851a52ba85b5b71a05b64e1a09762344a92faa2f4e0c1a891a8c33c566c4
  | 6, 5 => 0x268909c9226f6f2325b8772f4e8952c20940521ac70777a9c889c78c25c64733
  | 6, 6 => 0x37c51accc289bab6a96abfbd2fcb6f09a944112649518cc299b789ca8552514e
  | 6, 7 => 0x12a6f59cec5bf77bd371c188c514e8937c72f258923cd2f337777554031bd37
  | 6, 8 => 0x9bfb714892f050901b72fbb1a1a8c1bceca26d1bb1a778cb9c634d0cf8c8552
  | 6, 9 => 0xaa52378fbb09257752c709851a3f6f158533092f484f8c2fa9ba07d233a96f46
  | 6, 10 => 0x232f23332fb66fd352d5a950511a0985ac0752d44ea92fc78e0ed3c56f0a6fc7
  | 6, 11 => 0xc305bd8c1a1f09bd20a9d8ccd3c4520d511ad60951481ad718693177371aa9d6
  | 6, 12 => 0x15c7c50951c7091a521a520d0a2f48c5b53351c5bd8c8c7709c7b68c33ac0952
  | 6, 13 => 0x7751514826895033524e486fcc01c26f2ebbb7d98585b65731526f6209092f57
  | 6, 14 => 0xd71ac5aa1a260e8c5207c98c09dbcc3323bfda2f1d5b89ac3160b609238c2385
  | 6, 15 => 0x5285a909496f77bdc285cc895209d6c751c76f11ccd3526233aa7777372f1a0a
  | 6, 16 => 0x521baa513bbf35518c1a1a4037bbbfc7388c23a992261a09bcc5ba5207bc1a33
  | 6, 17 => 0x52ba0149c52fba517709b94e3385cfbfcf6f40cb442f092fdc2f771c2f151d89
  | 6, 18 => 0x5780c74e376f013751098c8c2fde4809c07f5985d6dd5218a9c7092f52c77dc7
  | 6, 19 => 0x3709378caa2f7f4e6f770abf1ab6cc1a4e488c267751811d8cb7b9c507cab627
  | 6, 20 => 0x1aa91a0951c5525137252f0137524e0abad409098c895189cad66fd38751d662
  | 6, 21 => 0x251489c709ba8cb9c7511a85bdaa8cb7850e48ccc9c5bb370923092f578b33a9
  | 6, 22 => 0xc50e8cbfd309235734140a0dd61b51524f9252b9a9d70734526f3323776fd6bd
  | 6, 23 => 0x511abdcbccccba8552033309b7265240771aa97777bdb61d2f376fba09aa2ecb
  | 6, 24 => 0xb70137a9b68c1ab6372f775d1a77d377b5cca92f2552948c1b858cb76f775140
  | 6, 25 => 0xbd3351295233cb858c52370123acba518cac5109522fc4cbd3d3526f52235201
  | 6, 26 => 0xb9c123d38523c2b70937115707233b373351bd8c8cc267bf2f09aacb52033409
  | 6, 27 => 0xc5ba25661ac4bf096f26c7a91a332f6dbd372f6f85271a48bb09a9bd37b82352
  | 6, 28 => 0xdf33bd23316285378c4e89baba09877777bd37b61ab609374ea9aabd6f09628e
  | 6, 29 => 0x4f896f335a091a8cbb51253427ba23b6891aa952e023ac85a9c3bda977bd858c
  | 6, 30 => 0x18092377811923e1b6a935442f2f236f8cb76fa9d18c3433404e40093723775d
  | 6, 31 => 0xb55285518507258914c785bf37186fd57777bde2b66f528a51a937b92fc9ca25
  | 6, 32 => 0x1776f516f09b7576f3785772fbb8c1a522f038c891a3309012f8c23c50701aa
  | 6, 33 => 0x51156909d38c0389bf09bd01a923898ca9dd5223d17725155132895dcc19bde3
  | 6, 34 => 0x8333b748523d01051a2f5109375205d6890e51b63137623769caa90908238577
  | 6, 35 => 0x510ab6b9482333c2ca333323236f1f486fb6bdc96fc7bde42fbb33c63709091b
  | 6, 36 => 0xbcbd3eb68cbdc7035101ac3301092509e53551d3cc376615bd6f09520d015189
  | 6, 37 => 0xc5c59a3b3151330589c7520977112f1b77c2d6d64e221aba1a7f0ab6bd695223
  | 6, 38 => 0x8c115233a925b6d637bb096fa98c372f263123b9502f77331a89482377093384
  | 6, 39 => 0xc79b1a1519c7231a77505234dc2f44092f1f1a8c510a078909522f626fc06f57
  | 6, 40 => 0x33bb6131898c3385863d2f188cb7a95207e609c02fc52589405151318cbd2f35
  | 6, 41 => 0x34222f6f77bd8c8c51b6cb374f091a894860892fbb0981b609371a89192f098c
  | 6, 42 => 0xca310357b7c5ccc41a8cc52faa60e752bc51250ac7bd62dd6fc8dc51cb48092f
  | 6, 43 => 0xba2f2f518c3350099e09bd1952aa0eac1a0909bf1a3709850952bca9a9b58934
  | 6, 44 => 0x90923d36fcc0a312ec733c09f52b723b6319209aa52b6858c1a3334318177d0
  | 6, 45 => 0x8c22092fd62f23ac1ab777a97f2f2fd6a93352b70dd61d852352238c5177b6bd
  | 6, 46 => 0xa5140b6c7b6c36fbd2685318c2f77d3092e8cbcd32377cf40a9c5b902c70952
  | 6, 47 => 0x873b488c31c82fbd85235251bb6f3315521a31376f096f89521a77371b77d609
  | 6, 48 => 0x2f2f076f52ba850915345223847789660d371133bdba8c1aba37c7775226151a
  | 6, 49 => 0xa985778cb715c51a24141aaacb5789b634bd092f3b09528cb72a777733a92f1a
  | 6, 50 => 0x98ca9cca9853777a1314e8509cbd3234885870d092f531ab63709aa37978c09
  | 6, 51 => 0x52bfcf01513415b885850a2f1c891a37e8015d898c2f1a4f33521a2f07d37727
  | 6, 52 => 0x9a91a2f4e8c898c23e351cc372fbd0ec21a89092357bac8b78c891a7701486f
  | 6, 53 => 0xce6251c51c2577bab9c05137d333851b7751bd23aacb37b68cb6baa989a9ba09
  | 6, 54 => 0xcbcc23777709b92548a989b727e9372f8cb71a89a93348891a77bd332f09852f
  | 6, 55 => 0x33bb77330977b91adfc7516fc033c5aa2fd4aa8c1a25d68907c54077091866a9
  | 6, 56 => 0x1aaa51cb07a94e2352ccbd3d2f03092e260da9a9a9091f4385852551bddd2309
  | 6, 57 => 0x7731b931316fc26277d43337522552d3238c3785332351b62537c52326335277
  | 6, 58 => 0xa72f3335acbd7bcb1a376f6f77a93344ea0e2fd15177255148bb2f1a85371abf
  | 6, 59 => 0x6f3b77bd858ca9372f62acc7522f621a7752761a8c0977bdaacd773723bd37a9
  | 6, 60 => 0xc7c62f09525209c3856fd3bd236f22aaba2f5115bacd491a4909d3c2cc89a923
  | 6, 61 => 0x313785b66952332f33027789b9a90937528952d33623bf7f1b621cc5312f891a
  | 6, 62 => 0x23d311c5c5c70d091a0905093dba23251a51091f33095752b62fd3d609b60977
  | 6, 63 => 0x5223526f1977b951378c40b65d09bdeb51773752896fba77ac60012f89a977d6
  | 6, 64 => 0xd62fb6ad3717bf6f5125237752012f23d4a94033bb37236f8cb74e1c0922491a
  | 6, 65 => 0x514e7709520350091a091a8534b709856fcf37373737091c25d71fc4c7c5aa51
  | 6, 66 => 0x8c2fdc7709092315b5526faa34728c2f515151b66fbf011a501ab72f5157232f
  | 6, 67 => 0x1a23332f524427772fc54eaaa9076f15ec251a1abf621a372f5223373785c7b7
  | 6, 68 => 0x2f230909bba9483452d377dd235223bb1a8c8577b97f33c0a909bd2cbd3b8c8c
  | 6, 69 => 0x7723235251b8aabd6009b609b6858c511a0c881f51bfca4852bfc54081853760
  | 6, 70 => 0xd601a9d3c5bcc71bbbb6b9098c09404769c4c50977850185cc0d2fc7070a0d77
  | 6, 71 => 0x514837b7c537c837b58cba37628c6277093352b7b051b62f01ce8c057f77770a
  | 6, 72 => 0x37cd2f85c5cd776f52528c37332f898caacbbd09370adf5151b6c234923325aa
  | 6, 73 => 0x3723235dc223a95a312533c7c9c11923ac52850a37c707b9096fa9c25209c51d
  | 6, 74 => 0xbdd68c81cc1a0923bb2f0951251a1a331abfb677ccbcccc2ba8589ed5d521ab7
  | 6, 75 => 0x18016f184eaacbcb1a33cb858c264e0177
  | 7, 0 => 0xd09bb2f857789b9332f2309aacb1a85232f77372323ba2f23ba2f515151d32f
  | 7, 1 => 0x1a5123b71a5277b9ee511ab62f8c2f332f23ba1aefb71ab6bd332f892f2f23ee
  | 7, 2 => 0x1a515209bb1ac2232f2f2f2f2f2fbf512f1ad3371a231a6f2fbd2f2f231a2f2f
  | 7, 3 => 0xc53723c51a335109d6092351cc8cc28c2f1a1aef3351efbdd3a9c589bf2f512f
  | 7, 4 => 0x2f23c21a1a1a5123bc1aa90909511a5109a9f109ef2f37231af02fb96f375109
  | 7, 5 => 0x8551c2a9ba378c092f51f01ab61a510909bc1a1a1a1a512f0909512f33772f52
  | 7, 6 => 0x2f51cc1a37512f85512f8cf1f13751375151091a85092f1a09aacb77b9372f2f
  | 7, 7 => 0x77b9bf092f332f0951516fba2f2f1ad32f33522f372f3351b62f6f511aee2377
  | 7, 8 => 0x1abc8c518c236f233709b7ccbb2fc52f1a09d637ef2f511abf09232309092323
  | 7, 9 => 0x3351c23709332fcc2f51bd1ad36f1a372f1a2fa9515209c55152511a2fd6c52f
  | 7, 10 => 0x51ef515109bca91a2f23c5335151095233512f51b6cb230933231af0a9235109
  | 7, 11 => 0x2f232309bd5137518509093337515285a951510937518c2309b733bdb6898c23
  | 7, 12 => 0x512f2323511a1a2f1a511a332f2f52852f23850db62fc28caacb5133092fb72f
  | 7, 13 => 0x1a23372f2f37231a2f232f2fbb6fd62f2f1aee332fbd8c892f33b6bd2f511a33
  | 7, 14 => 0x1ad6ee772f51372fbfbd232fbb093351092fcc372ff1091a23512f09bd37bbbf
  | 7, 15 => 0xa9512f1a51ba512fc52f33372f6f2f77f06f23092f2f51372fc5092f23523309
  | 7, 16 => 0x8c091ab637cc775151b7c551f1d333511a5151372f231af077b9232351bd5109
  | 7, 17 => 0xf11a6f23aacb2f37332f0952375151235109a951bc77b63723521a332f232f2f
  | 7, 18 => 0x37852fbd
  | 8, 0 => 0x512f51512f2f512f2f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 2 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 3 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 4 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 5 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 6 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 7 => checkCutEntry dom_58 roots_58 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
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
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 111 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 111 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_464 : ∀ i, 464 ≤ i → i < 468 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 464 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 468 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336))) (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)) (range_split (range_split z5_416 z5_432) (range_split z5_448 z5_464)))))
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
private theorem z6_816 : ∀ i, 816 ≤ i → i < 817 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 816 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 817 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816))))))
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
private theorem z7_240 : ∀ i, 240 ≤ i → i < 252 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 240 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 252 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 25 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 25 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 10 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 10 := S_62.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (14355370109439918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128522__k11_aux

theorem PEqualNP.Outside.V_meta_128522__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355370109439918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355370109439918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128522__k11_aux.upper, PEqualNP.Outside.V_meta_128522__k11_aux.lower⟩
