#include <bits/stdc++.h>
using namespace std;

struct Term {
    long long a; // coefficient
    int b, c, d; // exponents for x, sinx, cosx
};

static inline bool same_kind(const Term &x, const Term &y){
    return x.b==y.b && x.c==y.c && x.d==y.d;
}

static inline bool term_key_desc(const Term &x, const Term &y){
    if(x.b!=y.b) return x.b>y.b;
    if(x.c!=y.c) return x.c>y.c;
    if(x.d!=y.d) return x.d>y.d;
    return false;
}

struct Poly{
    vector<Term> v;

    Poly(){}
    explicit Poly(const vector<Term>& t): v(t) {}

    void simplify(){
        vector<Term> t;
        for(const auto &e: v){
            if(e.a!=0) t.push_back(e);
        }
        if(t.empty()){ v.clear(); return; }
        sort(t.begin(), t.end(), [](const Term &x, const Term &y){
            if(x.b!=y.b) return x.b>y.b;
            if(x.c!=y.c) return x.c>y.c;
            if(x.d!=y.d) return x.d>y.d;
            return false;
        });
        vector<Term> res;
        Term cur = t[0];
        for(size_t i=1;i<t.size();++i){
            if(same_kind(cur, t[i])){
                cur.a += t[i].a;
            }else{
                if(cur.a!=0) res.push_back(cur);
                cur = t[i];
            }
        }
        if(cur.a!=0) res.push_back(cur);
        v.swap(res);
    }

    static Poly add(const Poly &A, const Poly &B){
        Poly R; R.v.reserve(A.v.size()+B.v.size());
        R.v.insert(R.v.end(), A.v.begin(), A.v.end());
        R.v.insert(R.v.end(), B.v.begin(), B.v.end());
        R.simplify();
        return R;
    }

    static Poly sub(const Poly &A, const Poly &B){
        Poly R; R.v.reserve(A.v.size()+B.v.size());
        R.v.insert(R.v.end(), A.v.begin(), A.v.end());
        for(const auto &t: B.v){
            R.v.push_back({-t.a, t.b, t.c, t.d});
        }
        R.simplify();
        return R;
    }

    static Poly mul(const Poly &A, const Poly &B){
        Poly R; R.v.reserve(A.v.size()*B.v.size());
        for(const auto &x: A.v){
            for(const auto &y: B.v){
                long long na = x.a * y.a;
                int nb = x.b + y.b;
                int nc = x.c + y.c;
                int nd = x.d + y.d;
                if(na!=0) R.v.push_back({na, nb, nc, nd});
            }
        }
        R.simplify();
        return R;
    }

    Poly derivate() const{
        Poly R;
        for(const auto &t: v){
            if(t.b>0){
                R.v.push_back({t.a * t.b, t.b-1, t.c, t.d});
            }
            if(t.c>0){
                R.v.push_back({t.a * t.c, t.b, t.c-1, t.d+1});
            }
            if(t.d>0){
                R.v.push_back({-t.a * t.d, t.b, t.c+1, t.d-1});
            }
        }
        R.simplify();
        return R;
    }

    bool is_zero() const { return v.empty(); }

    static Poly from_int(long long x){
        Poly P; if(x!=0) P.v.push_back({x,0,0,0}); return P;
    }

    string to_string_no_paren() const{
        if(v.empty()) return "0"; // caller may override
        string out;
        for(size_t i=0;i<v.size();++i){
            const Term &t = v[i];
            long long coef = t.a;
            bool first = (i==0);
            if(first){
                if(coef<0){ out.push_back('-'); }
            }else{
                out.push_back(coef<0?'-':'+');
            }
            long long abscoef = coef<0?-coef:coef;
            bool is_const = (t.b==0 && t.c==0 && t.d==0);
            bool need_coef = is_const || (abscoef!=1);
            if(need_coef) out += std::to_string(abscoef);
            if(!is_const && abscoef==1){
                // omit '1'
            }
            // factors in order: x, sinx, cosx
            auto append_pow = [&](const char* base, int pow, bool trig){
                if(pow<=0) return;
                if(trig){
                    out += base; // "sin" or "cos"
                    if(pow>1){ out.push_back('^'); out += std::to_string(pow); }
                    out.push_back('x');
                }else{
                    out.push_back('x');
                    if(pow>1){ out.push_back('^'); out += std::to_string(pow); }
                }
            };
            append_pow(nullptr, t.b, false);
            append_pow("sin", t.c, true);
            append_pow("cos", t.d, true);
        }
        return out;
    }
};

struct Frac{
    Poly p, q; // p/q
    Frac(){}
    explicit Frac(long long x){ p = Poly::from_int(x); q = Poly::from_int(1); }
    Frac(const Poly &pp, const Poly &qq){ p = pp; q = qq; p.simplify(); q.simplify(); }

    static Frac add(const Frac &A, const Frac &B){
        Poly np = Poly::add( Poly::mul(A.p, B.q), Poly::mul(B.p, A.q) );
        Poly nq = Poly::mul(A.q, B.q);
        return Frac(np, nq);
    }
    static Frac sub(const Frac &A, const Frac &B){
        Poly np = Poly::sub( Poly::mul(A.p, B.q), Poly::mul(B.p, A.q) );
        Poly nq = Poly::mul(A.q, B.q);
        return Frac(np, nq);
    }
    static Frac mul(const Frac &A, const Frac &B){
        Poly np = Poly::mul(A.p, B.p);
        Poly nq = Poly::mul(A.q, B.q);
        return Frac(np, nq);
    }
    static Frac div(const Frac &A, const Frac &B){
        Poly np = Poly::mul(A.p, B.q);
        Poly nq = Poly::mul(A.q, B.p);
        return Frac(np, nq);
    }
    Frac derivate() const{
        // (p/q)' = (p' * q - q' * p) / (q * q)
        Poly p1 = p.derivate();
        Poly q1 = q.derivate();
        Poly num = Poly::sub( Poly::mul(p1, q), Poly::mul(q1, p) );
        Poly den = Poly::mul(q, q);
        return Frac(num, den);
    }

    bool denom_is_one() const{
        return q.v.size()==1 && q.v[0].a==1 && q.v[0].b==0 && q.v[0].c==0 && q.v[0].d==0;
    }
    bool numer_is_zero() const{
        return p.is_zero();
    }

    string to_string_frac() const{
        if(numer_is_zero()) return string("0");
        if(denom_is_one()){
            return p.to_string_no_paren();
        }
        string s1 = p.to_string_no_paren();
        string s2 = q.to_string_no_paren();
        bool paren_p = p.v.size()>1;
        bool paren_q = q.v.size()>1;
        string out;
        if(paren_p) out.push_back('(');
        out += s1;
        if(paren_p) out.push_back(')');
        out.push_back('/');
        if(paren_q) out.push_back('(');
        out += s2;
        if(paren_q) out.push_back(')');
        return out;
    }
};

struct Parser {
    const string &s; int n; int i;
    Parser(const string &str): s(str), n((int)str.size()), i(0) {}

    void skip(){ while(i<n && isspace((unsigned char)s[i])) ++i; }

    bool is_op_char(char c){ return c=='+'||c=='-'||c=='*'||c=='/'||c==')'||c=='(';
    }

    bool at_end() const { return i>=n; }

    Frac parse_expression(){
        Frac left = parse_term();
        while(true){
            if(i<n && (s[i]=='+' || s[i]=='-')){
                char op = s[i++];
                Frac right = parse_term();
                if(op=='+') left = Frac::add(left, right);
                else left = Frac::sub(left, right);
            }else break;
        }
        return left;
    }

    Frac parse_term(){
        Frac left = parse_factor();
        while(true){
            if(i<n && (s[i]=='*' || s[i]=='/')){
                char op = s[i++];
                Frac right = parse_factor();
                if(op=='*') left = Frac::mul(left, right);
                else left = Frac::div(left, right);
            }else break;
        }
        return left;
    }

    Frac parse_factor(){
        int sign = 1;
        while(i<n && (s[i]=='+' || s[i]=='-')){
            if(s[i]=='-') sign = -sign;
            ++i;
        }
        if(i<n && s[i]=='('){
            ++i; // consume '('
            Frac inside = parse_expression();
            if(i<n && s[i]==')') ++i; // consume ')'
            if(sign==-1){
                // multiply numerator by -1
                Poly np = inside.p; for(auto &t: np.v) t.a = -t.a;
                return Frac(np, inside.q);
            }
            return inside;
        }
        // parse monomial token until next operator or ')'
        int start = i;
        // we'll consume as we parse
        long long coef = 0; bool has_coef=false;
        int b=0,c=0,d=0;
        // parse leading digits for coefficient
        while(i<n && isdigit((unsigned char)s[i])){
            has_coef=true;
            coef = coef*10 + (s[i]-'0');
            ++i;
        }
        if(!has_coef) coef = 1;
        coef *= sign;
        // parse factors
        while(i<n){
            char ch = s[i];
            if(ch=='+'||ch=='-'||ch=='*'||ch=='/'||ch==')') break;
            if(ch=='x'){
                ++i; // consume 'x'
                int expo = 1;
                if(i<n && s[i]=='^'){
                    ++i; int val=0; bool has=false;
                    while(i<n && isdigit((unsigned char)s[i])){ has=true; val=val*10+(s[i]-'0'); ++i; }
                    expo = has?val:1;
                }
                b += expo;
                continue;
            }
            if(ch=='s'){
                if(i+2<n && s.compare(i,3,"sin")==0){
                    i+=3;
                    int expo = 1;
                    if(i<n && s[i]=='^'){
                        ++i; int val=0; bool has=false;
                        while(i<n && isdigit((unsigned char)s[i])){ has=true; val=val*10+(s[i]-'0'); ++i; }
                        expo = has?val:1;
                    }
                    if(i<n && s[i]=='x') ++i; // consume trailing x
                    c += expo;
                    continue;
                }
            }
            if(ch=='c'){
                if(i+2<n && s.compare(i,3,"cos")==0){
                    i+=3;
                    int expo = 1;
                    if(i<n && s[i]=='^'){
                        ++i; int val=0; bool has=false;
                        while(i<n && isdigit((unsigned char)s[i])){ has=true; val=val*10+(s[i]-'0'); ++i; }
                        expo = has?val:1;
                    }
                    if(i<n && s[i]=='x') ++i; // consume trailing x
                    d += expo;
                    continue;
                }
            }
            // If we reach here, it's unexpected character; break to avoid infinite loop
            break;
        }
        Poly np; np.v.push_back({coef, b, c, d}); np.simplify();
        Poly nq = Poly::from_int(1);
        return Frac(np, nq);
    }
};

int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    string expr; if(!std::getline(cin, expr)) return 0; 
    Parser P(expr);
    Frac f = P.parse_expression();
    Frac g = f.derivate();
    cout << f.to_string_frac() << '\n';
    cout << g.to_string_frac() << '\n';
    return 0;
}

